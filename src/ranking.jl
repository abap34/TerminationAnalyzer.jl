# ranking.jl -- Ranking function synthesis for termination proofs
#
# A ranking function maps program states to a well-founded domain (typically ℕ)
# such that the value strictly decreases on every loop iteration.
# If such a function exists, the loop terminates.
#
# We follow COSTA's approach of synthesizing linear ranking functions:
#   f(x₁, ..., xₙ) = a₁·x₁ + ... + aₙ·xₙ + a₀
# subject to:
#   (1) f(x) ≥ 0         at the loop header  (bounded below)
#   (2) f(x) - f(x') ≥ 1 across back edges   (strict decrease)
#
# where x are the loop variables at the header and x' are their values after
# one iteration.
#
# For simple cases (single induction variable with constant stride), we can
# directly construct the ranking function without a constraint solver.
# For more complex cases, we set up and solve linear constraints.

# ---------------------------------------------------------------------------
# Ranking function representation
# ---------------------------------------------------------------------------

"""
    RankingFunction

A linear ranking function f(x) = Σ aᵢ·xᵢ + a₀ where xᵢ are identified
by SSA indices (the PhiNode indices in the loop header).

Fields:
- `coeffs::Dict{Int,Int}` -- Maps PhiNode SSA index to coefficient.
- `offset::Int` -- Constant term.
"""
struct RankingFunction
    coeffs::Dict{Int,Int}
    offset::Int
end

function Base.show(io::IO, rf::RankingFunction)
    parts = String[]
    for (k, v) in sort!(collect(rf.coeffs); by = first)
        name = "%%$k"
        if v == 1
            push!(parts, name)
        elseif v == -1
            push!(parts, "-$name")
        else
            push!(parts, "$v·$name")
        end
    end
    if rf.offset != 0 || isempty(parts)
        push!(parts, string(rf.offset))
    end
    print(io, "rank(", join(parts, " + "), ")")
end

# ---------------------------------------------------------------------------
# Analysis of how induction variables change per iteration
# ---------------------------------------------------------------------------

"""
    InductionVarInfo

Describes how an induction variable changes across one loop iteration.

Fields:
- `phi_idx::Int` -- SSA index of the PhiNode in the header.
- `init_value` -- The initial value (from outside the loop).
- `step_expr` -- How the variable is updated: `(op, operand)` or `nothing`.
- `stride::Union{Int,Nothing}` -- If the step is a constant additive stride.
"""
struct InductionVarInfo
    phi_idx::Int
    init_value::Any
    step_idx::Int          # SSA index of the updated value (back edge input)
    stride::Union{Int,Nothing}  # Constant stride or nothing
end

"""
    analyze_induction_var(ir, loop, phi_idx) -> Union{InductionVarInfo, Nothing}

Analyze a single PhiNode induction variable candidate.
Traces the back-edge value to determine stride.
"""
function analyze_induction_var(
    ir::CC.IRCode, loop::NaturalLoop, phi_idx::Int
)::Union{InductionVarInfo,Nothing}
    phi = stmt_at(ir, phi_idx)
    phi isa Core.PhiNode || return nothing

    edges = phi.edges
    values = phi.values

    @ta_debug "[analyze_iv] phi_idx=$phi_idx edges=$edges nvalues=$(length(values))"

    init_value = nothing
    step_idx = 0

    for k in 1:length(edges)
        isassigned(values, k) || continue
        edge_block = Int(edges[k])
        edge_bb = _edge_to_block(ir, edge_block)
        @ta_debug "[analyze_iv]   edge k=$k edge_stmt_idx=$edge_block -> block=$edge_bb value=$(values[k]) in_loop=$(edge_bb in loop.blocks) is_header=$(edge_bb == loop.header)"
        if edge_bb in loop.blocks && edge_bb != loop.header
            # This is the back-edge input (the updated value)
            v = values[k]
            v isa Core.SSAValue || (@ta_debug "[analyze_iv]   back-edge value is not SSAValue: $(typeof(v))"; return nothing)
            step_idx = v.id
        else
            # This is the initial value (from outside the loop)
            init_value = values[k]
        end
    end

    step_idx == 0 && (@ta_debug "[analyze_iv]   step_idx == 0, no back-edge found"; return nothing)

    # Trace the step to find the stride
    stride = _trace_stride(ir, loop, phi_idx, step_idx)
    @ta_debug "[analyze_iv]   step_idx=$step_idx stride=$stride"

    return InductionVarInfo(phi_idx, init_value, step_idx, stride)
end

"""
    _trace_stride(ir, loop, phi_idx, step_idx) -> Union{Int, Nothing}

Trace the computation chain from the step SSA value back to the phi node
to determine the constant stride.

For example, if `%step = %phi + 1`, the stride is `+1`.
If `%step = %phi - 1`, the stride is `-1`.
"""
function _trace_stride(
    ir::CC.IRCode, loop::NaturalLoop, phi_idx::Int, step_idx::Int
)::Union{Int,Nothing}
    stmt = stmt_at(ir, step_idx)
    @ta_debug "[_trace_stride] step_idx=$step_idx stmt=$(stmt) type=$(typeof(stmt))"
    stmt isa Expr || return nothing
    @ta_debug "[_trace_stride] head=$(stmt.head) args=$(stmt.args)"
    (stmt.head === :call || stmt.head === :invoke) || return nothing

    args = call_args(stmt)
    args === nothing && return nothing
    @ta_debug "[_trace_stride] call_args=$args nargs=$(length(args))"
    length(args) == 2 || return nothing

    cname = callee_name(stmt, ir)
    @ta_debug "[_trace_stride] callee_name=$cname is_add=$(callee_is(stmt, ir, _ADD_NAMES)) is_sub=$(callee_is(stmt, ir, _SUB_NAMES))"

    if callee_is(stmt, ir, _ADD_NAMES)
        return _stride_from_add(args, ir, phi_idx)
    elseif callee_is(stmt, ir, _SUB_NAMES)
        return _stride_from_sub(args, ir, phi_idx)
    end

    return nothing
end

function _stride_from_add(args, ir::CC.IRCode, phi_idx::Int)::Union{Int,Nothing}
    # %step = %phi + C  or  %step = C + %phi
    for (a, b) in ((args[1], args[2]), (args[2], args[1]))
        if _is_ssa_ref(a, phi_idx)
            c = _try_constant_int(b, ir)
            c !== nothing && return c
        end
    end
    return nothing
end

function _stride_from_sub(args, ir::CC.IRCode, phi_idx::Int)::Union{Int,Nothing}
    # %step = %phi - C
    if _is_ssa_ref(args[1], phi_idx)
        c = _try_constant_int(args[2], ir)
        c !== nothing && return -c
    end
    return nothing
end

@inline function _is_ssa_ref(@nospecialize(x), idx::Int)::Bool
    return x isa Core.SSAValue && x.id == idx
end

# ---------------------------------------------------------------------------
# Ranking function synthesis
# ---------------------------------------------------------------------------

"""
    LoopTerminationResult

Result of termination analysis for a single loop.
"""
struct LoopTerminationResult
    loop::NaturalLoop
    terminates::Union{Bool,Nothing}    # true/false/nothing(=unknown)
    ranking_fn::Union{RankingFunction,Nothing}
    induction_vars::Vector{InductionVarInfo}
    reason::String
end

"""
    synthesize_ranking(ir, loop, sizes) -> LoopTerminationResult

Attempt to synthesize a ranking function for a loop.

Strategy (in order of decreasing simplicity):
1. Simple counter loop: single induction variable with constant negative stride
   and a lower bound.
2. Multiple induction variables: attempt a linear combination.
3. Fall back to unknown.
"""
function synthesize_ranking(
    ir::CC.IRCode, loop::NaturalLoop, sizes::Vector{SizeRelation}
)::LoopTerminationResult
    # Find induction variables
    iv_candidates = loop_induction_vars(ir, loop)
    @ta_debug "[synthesize_ranking] loop header=$(loop.header) blocks=$(loop.blocks) exits=$(loop.exits)"
    @ta_debug "[synthesize_ranking] iv_candidates (phi indices)=$iv_candidates"
    ivs = InductionVarInfo[]
    for phi_idx in iv_candidates
        info = analyze_induction_var(ir, loop, phi_idx)
        @ta_debug "[synthesize_ranking] phi_idx=$phi_idx => info=$info"
        info !== nothing && push!(ivs, info)
    end

    isempty(ivs) && return LoopTerminationResult(
        loop, nothing, nothing, ivs,
        "No induction variables found in loop header (block $(loop.header))"
    )

    # Dump IR for debugging
    @ta_debug "[synthesize_ranking] IR dump:" ir

    # Strategy 1: Simple counter loop with constant stride
    for iv in ivs
        result = _try_simple_counter_ranking(ir, loop, iv, ivs)
        @ta_debug "[synthesize_ranking] strategy1 for iv=$(iv.phi_idx) => $(result !== nothing ? "success" : "failed")"
        result !== nothing && return result
    end

    # Strategy 2: Constraint-solver-based synthesis
    result = _try_solver_ranking(ir, loop, ivs, sizes)
    result !== nothing && return result

    # Strategy 3: Try linear combinations heuristic for multiple induction variables
    if length(ivs) >= 2
        result = _try_multi_var_ranking(ir, loop, ivs, sizes)
        result !== nothing && return result
    end

    # Strategy 4: Path-length based termination for data structure traversals
    result = _try_path_length_ranking(ir, loop, sizes)
    result !== nothing && return result

    return LoopTerminationResult(
        loop, nothing, nothing, ivs,
        "Could not synthesize ranking function for loop at block $(loop.header)"
    )
end

"""
    _try_simple_counter_ranking(ir, loop, iv, all_ivs) -> Union{LoopTerminationResult, Nothing}

Try to prove termination via a simple counter pattern:
- Stride < 0: ranking function is the variable itself (counting down to 0)
- Stride > 0: need an upper bound; ranking function is (bound - variable)
"""
function _try_simple_counter_ranking(
    ir::CC.IRCode, loop::NaturalLoop, iv::InductionVarInfo,
    all_ivs::Vector{InductionVarInfo}
)::Union{LoopTerminationResult,Nothing}
    iv.stride === nothing && return nothing

    # Find the loop exit condition to determine the bound
    bound_info = _find_loop_bound(ir, loop, iv)

    if iv.stride < 0
        # Counting down: f(x) = x (assuming x ≥ 0 at loop entry)
        rf = RankingFunction(Dict(iv.phi_idx => 1), 0)
        return LoopTerminationResult(
            loop, true, rf, all_ivs,
            "Simple decreasing counter: %%$(iv.phi_idx) with stride $(iv.stride)"
        )
    elseif iv.stride > 0 && bound_info !== nothing
        bound_var, bound_kind = bound_info
        # Counting up to bound: f(x) = bound - x
        if bound_var isa Int
            # Constant bound
            rf = RankingFunction(Dict(iv.phi_idx => -1), bound_var)
        elseif bound_var isa Core.SSAValue || bound_var isa Core.Argument
            # Variable bound: need to encode as coefficient
            bound_id = _encode_value(bound_var, ir)
            if bound_id != 0
                rf = RankingFunction(Dict(iv.phi_idx => -1, bound_id => 1), 0)
            else
                return nothing
            end
        else
            return nothing
        end
        return LoopTerminationResult(
            loop, true, rf, all_ivs,
            "Simple increasing counter: %%$(iv.phi_idx) with stride +$(iv.stride) up to bound"
        )
    end

    return nothing
end

"""
    _find_loop_bound(ir, loop, iv) -> Union{Tuple{Any, Symbol}, Nothing}

Search for the comparison that controls the loop exit and extract the bound.
Returns `(bound_value, :lt | :le | :gt | :ge)` or `nothing`.
"""
function _find_loop_bound(
    ir::CC.IRCode, loop::NaturalLoop, iv::InductionVarInfo
)::Union{Tuple{Any,Symbol},Nothing}
    @ta_debug "[_find_loop_bound] iv.phi_idx=$(iv.phi_idx) exits=$(loop.exits)"
    # Look at each exit block's terminator for a comparison involving the IV
    for exit_bb in loop.exits
        r = block_stmts(ir, exit_bb)
        isempty(r) && continue
        term_idx = last(r)
        term = stmt_at(ir, term_idx)
        @ta_debug "[_find_loop_bound]   exit_bb=$exit_bb term_idx=$term_idx term=$(term) type=$(typeof(term))"

        # GotoIfNot: conditional branch
        term isa Core.GotoIfNot || continue
        cond = term.cond
        @ta_debug "[_find_loop_bound]   cond=$(cond) type=$(typeof(cond))"
        cond isa Core.SSAValue || continue

        cond_stmt = stmt_at(ir, cond.id)
        @ta_debug "[_find_loop_bound]   cond_stmt=$(cond_stmt) type=$(typeof(cond_stmt))"
        cond_stmt isa Expr || continue
        (cond_stmt.head === :call || cond_stmt.head === :invoke) || continue

        cargs = call_args(cond_stmt)
        cargs === nothing && continue
        @ta_debug "[_find_loop_bound]   cargs=$cargs callee_name=$(callee_name(cond_stmt, ir))"
        length(cargs) == 2 || continue

        @ta_debug "[_find_loop_bound]   lhs=$(cargs[1]) refers_to_phi=$(cargs[1] isa Core.SSAValue ? _refers_to_phi(cargs[1], ir, iv.phi_idx) : false)"
        @ta_debug "[_find_loop_bound]   rhs=$(cargs[2]) refers_to_phi=$(cargs[2] isa Core.SSAValue ? _refers_to_phi(cargs[2], ir, iv.phi_idx) : false)"

        bound = _extract_bound(cond_stmt, cargs, ir, iv.phi_idx)
        @ta_debug "[_find_loop_bound]   bound=$bound"
        bound !== nothing && return bound
    end
    return nothing
end

"""
    _extract_bound(stmt, args, ir, phi_idx) -> Union{Tuple{Any, Symbol}, Nothing}

From a comparison statement, extract the bound value if one operand
is the induction variable. Uses name-based matching for robustness
against intrinsic lowering.
"""
function _extract_bound(@nospecialize(stmt), args, ir::CC.IRCode, phi_idx::Int)
    lhs, rhs = args

    lhs_is_iv = _refers_to_phi(lhs, ir, phi_idx)
    rhs_is_iv = _refers_to_phi(rhs, ir, phi_idx)

    if callee_is(stmt, ir, _LT_NAMES)
        if lhs_is_iv
            return (rhs, :lt)   # iv < bound
        elseif rhs_is_iv
            return (lhs, :gt)   # bound > iv  (i.e. iv < bound)
        end
    elseif callee_is(stmt, ir, _LE_NAMES)
        if lhs_is_iv
            return (rhs, :le)
        elseif rhs_is_iv
            return (lhs, :ge)
        end
    elseif callee_is(stmt, ir, _GT_NAMES)
        if lhs_is_iv
            return (rhs, :gt)
        elseif rhs_is_iv
            return (lhs, :lt)
        end
    elseif callee_is(stmt, ir, _GE_NAMES)
        if lhs_is_iv
            return (rhs, :ge)
        elseif rhs_is_iv
            return (lhs, :le)
        end
    elseif callee_is(stmt, ir, _EQ_NAMES) || callee_is(stmt, ir, _NE_NAMES)
        if lhs_is_iv
            return (rhs, :eq)
        elseif rhs_is_iv
            return (lhs, :eq)
        end
    end

    return nothing
end

"""
    _refers_to_phi(x, ir, phi_idx) -> Bool

Check whether value `x` is or directly refers to the PhiNode at `phi_idx`.
Unwraps PiNodes.
"""
function _refers_to_phi(@nospecialize(x), ir::CC.IRCode, phi_idx::Int)::Bool
    if x isa Core.SSAValue
        x.id == phi_idx && return true
        # Unwrap PiNode chains
        stmt = stmt_at(ir, x.id)
        if stmt isa Core.PiNode
            return _refers_to_phi(stmt.val, ir, phi_idx)
        end
    end
    return false
end

"""
    _try_multi_var_ranking(ir, loop, ivs, sizes) -> Union{LoopTerminationResult, Nothing}

Attempt to find a linear ranking function over multiple induction variables.
Uses a simple heuristic: if any variable has a strictly decreasing stride
and none has an increasing stride without a bound, the loop terminates.
"""
function _try_multi_var_ranking(
    ir::CC.IRCode, loop::NaturalLoop,
    ivs::Vector{InductionVarInfo}, sizes::Vector{SizeRelation}
)::Union{LoopTerminationResult,Nothing}
    has_decreasing = false
    all_bounded = true

    for iv in ivs
        if iv.stride !== nothing
            if iv.stride < 0
                has_decreasing = true
            elseif iv.stride > 0
                bound = _find_loop_bound(ir, loop, iv)
                if bound === nothing
                    all_bounded = false
                end
            end
        else
            all_bounded = false
        end
    end

    if has_decreasing && all_bounded
        # Construct ranking function from the decreasing variable(s)
        coeffs = Dict{Int,Int}()
        for iv in ivs
            if iv.stride !== nothing && iv.stride < 0
                coeffs[iv.phi_idx] = 1
            end
        end
        rf = RankingFunction(coeffs, 0)
        return LoopTerminationResult(
            loop, true, rf, ivs,
            "Multiple induction variables: at least one decreasing, all bounded"
        )
    end

    return nothing
end

# ---------------------------------------------------------------------------
# Transition relation extraction and constraint generation
# (Uses types from constraint_solver.jl which is included before this file,
#  and InductionVarInfo defined above in this file.)
# ---------------------------------------------------------------------------

"""
    LoopTransition

Describes how a loop variable changes across one iteration.

Fields:
- `var_id::Int` -- The variable (PhiNode) being updated.
- `delta::SizeExpr` -- The change: new_value = old_value + delta (if expressible).
- `exact::Bool` -- Whether this is an exact relation or an approximation.
"""
struct LoopTransition
    var_id::Int
    delta::SizeExpr
    exact::Bool
end

"""
    extract_transitions(ir, loop, ivs, sizes) -> Vector{LoopTransition}

For each induction variable, extract the transition relation as a SizeExpr delta.
If the variable at the header is `v` and after one iteration becomes `v'`,
we express `v' - v` as a SizeExpr.
"""
function extract_transitions(
    ir::CC.IRCode, loop::NaturalLoop,
    ivs::Vector{InductionVarInfo}, sizes::Vector{SizeRelation}
)::Vector{LoopTransition}
    transitions = LoopTransition[]

    for iv in ivs
        if iv.stride !== nothing
            # Simple constant stride
            push!(transitions, LoopTransition(iv.phi_idx, size_const(iv.stride), true))
        else
            # Try to use the size relation of the step value
            sid = iv.step_idx
            if 1 <= sid <= length(sizes)
                rel = sizes[sid]
                if rel.expr !== nothing
                    delta = rel.expr - size_var(iv.phi_idx)
                    push!(transitions, LoopTransition(iv.phi_idx, delta, true))
                else
                    push!(transitions, LoopTransition(iv.phi_idx, SizeExpr(), false))
                end
            end
        end
    end

    return transitions
end

"""
    generate_ranking_constraints(transitions, loop, ir) -> RankingConstraints

Generate the constraint system for finding a linear ranking function.

Given transitions vᵢ' = vᵢ + δᵢ, a ranking function f(v) = Σ aᵢ vᵢ + a₀ must
satisfy f(v) - f(v') = -Σ aᵢ δᵢ ≥ 1.
For constant δᵢ = cᵢ this becomes Σ (-cᵢ) aᵢ ≥ 1.
"""
function generate_ranking_constraints(
    transitions::Vector{LoopTransition},
    loop::NaturalLoop,
    ir::CC.IRCode
)::RankingConstraints
    var_ids = [t.var_id for t in transitions if t.exact]

    decrease = LinearConstraint[]
    boundedness = LinearConstraint[]

    const_decreases = Dict{Int,Int}()
    all_const = true
    for t in transitions
        t.exact || continue
        if isempty(t.delta.coeffs) && t.delta.offset != 0
            const_decreases[t.var_id] = -t.delta.offset
        else
            all_const = false
        end
    end

    if all_const && !isempty(const_decreases)
        push!(decrease, LinearConstraint(const_decreases, -1, :ge))
    end

    for vid in var_ids
        push!(boundedness, LinearConstraint(Dict(vid => 1), 0, :ge))
    end

    return RankingConstraints(decrease, boundedness, var_ids)
end

# ---------------------------------------------------------------------------
# Solver-based ranking synthesis
# ---------------------------------------------------------------------------

"""
    _try_solver_ranking(ir, loop, ivs, sizes) -> Union{LoopTerminationResult, Nothing}

Use the constraint solver to find a linear ranking function.
Extracts transition relations from the induction variables and size analysis,
generates the constraint system, and solves by bounded enumeration.
"""
function _try_solver_ranking(
    ir::CC.IRCode, loop::NaturalLoop,
    ivs::Vector{InductionVarInfo}, sizes::Vector{SizeRelation}
)::Union{LoopTerminationResult,Nothing}
    transitions = extract_transitions(ir, loop, ivs, sizes)
    isempty(transitions) && return nothing
    any(t -> t.exact, transitions) || return nothing

    constraints = generate_ranking_constraints(transitions, loop, ir)
    isempty(constraints.decrease_constraints) && return nothing

    rf = solve_ranking_constraints(constraints)
    rf === nothing && return nothing

    return LoopTerminationResult(
        loop, true, rf, ivs,
        "Ranking function found by constraint solver"
    )
end

# ---------------------------------------------------------------------------
# Path-length based ranking for data structure traversals
# ---------------------------------------------------------------------------

"""
    _try_path_length_ranking(ir, loop, sizes) -> Union{LoopTerminationResult, Nothing}

Prove termination of loops that traverse non-cyclic recursive data structures.

The key insight (from COSTA): if a PhiNode in the loop header holds a value
of a recursive struct type (e.g. `Union{Nothing,ListNode}`), and the back-edge
input is derived from a getfield on a self-referential field of the current
value, then the path-length strictly decreases by at least 1 on each iteration.

The loop exits when the value becomes `nothing` (path-length 0), so
path-length is a valid ranking function.
"""
function _try_path_length_ranking(
    ir::CC.IRCode, loop::NaturalLoop, sizes::Vector{SizeRelation}
)::Union{LoopTerminationResult,Nothing}
    struct_vars = loop_structural_vars(ir, loop)
    @ta_debug "[_try_path_length_ranking] structural vars=$struct_vars"
    isempty(struct_vars) && return nothing

    for phi_idx in struct_vars
        phi = stmt_at(ir, phi_idx)
        phi isa Core.PhiNode || continue

        # Find the back-edge value
        back_edge_val = nothing
        for k in 1:length(phi.edges)
            isassigned(phi.values, k) || continue
            edge_bb = _edge_to_block(ir, Int(phi.edges[k]))
            if edge_bb in loop.blocks && edge_bb != loop.header
                back_edge_val = phi.values[k]
            end
        end
        back_edge_val isa Core.SSAValue || continue

        # Check if the back-edge value has a size relation showing decrease
        sid = back_edge_val.id
        if 1 <= sid <= length(sizes)
            rel = sizes[sid]
            if rel.measure == PathLength && rel.expr !== nothing
                coeff = get(rel.expr.coeffs, phi_idx, 0)
                if coeff == 1 && rel.expr.offset < 0
                    other_coeffs = filter(p -> p.first != phi_idx, collect(rel.expr.coeffs))
                    if isempty(other_coeffs)
                        rf = RankingFunction(Dict(phi_idx => 1), 0)
                        return LoopTerminationResult(
                            loop, true, rf, InductionVarInfo[],
                            "Path-length of %%$(phi_idx) decreases by $(abs(rel.expr.offset)) each iteration (getfield on self-referential field)"
                        )
                    end
                end
            end
        end

        # Fallback: trace the back-edge statement directly for getfield pattern
        step_stmt = stmt_at(ir, sid)
        if step_stmt isa Expr && (step_stmt.head === :call || step_stmt.head === :invoke)
            if callee_is(step_stmt, ir, _GETFIELD_NAMES)
                step_args = call_args(step_stmt)
                if step_args !== nothing && length(step_args) >= 2
                    obj = step_args[1]
                    # Check if the object is (transitively) the phi node
                    if _refers_to_phi(obj, ir, phi_idx)
                        obj_type = CC.widenconst(safe_argextype(obj, ir))
                        if obj_type isa Type && _is_recursive_struct(obj_type)
                            result_type = CC.widenconst(type_at(ir, sid))
                            dt = Base.unwrap_unionall(obj_type)
                            if result_type === dt || result_type === Union{Nothing,dt} ||
                               (result_type isa Union && dt in _union_members(result_type))
                                rf = RankingFunction(Dict(phi_idx => 1), 0)
                                return LoopTerminationResult(
                                    loop, true, rf, InductionVarInfo[],
                                    "Path-length of %%$(phi_idx) decreases each iteration (getfield on self-referential field of $(dt.name.name))"
                                )
                            end
                        end
                    end
                end
            end
        end
    end

    return nothing
end
