# recursion.jl -- Recursion termination analysis
#
# This module handles termination analysis for recursive functions.
# Following COSTA's approach, recursive calls are analyzed by tracking
# how the "size" of arguments decreases across recursive invocations.
#
# A recursive function terminates if there exists a well-founded ordering
# on its arguments such that the arguments in recursive calls are strictly
# smaller than the parameters.

# ---------------------------------------------------------------------------
# Recursive call detection
# ---------------------------------------------------------------------------

"""
    RecursiveCall

Describes a recursive call site within a function body.

Fields:
- `stmt_idx::Int` -- SSA index of the call statement.
- `block_idx::Int` -- Basic block containing the call.
- `arg_exprs::Vector{Any}` -- The argument expressions passed to the recursive call.
- `guarded_by::Vector{Int}` -- SSA indices of conditions that guard this call.
"""
struct RecursiveCall
    stmt_idx::Int
    block_idx::Int
    arg_exprs::Vector{Any}
    guarded_by::Vector{Int}
end

"""
    RecursionTerminationResult

Result of recursion termination analysis for a function.

Fields:
- `terminates::Union{Bool,Nothing}` -- true/false/nothing(=unknown)
- `recursive_calls::Vector{RecursiveCall}` -- Detected recursive call sites.
- `decreasing_args::Vector{Int}` -- Argument positions that decrease.
- `reason::String` -- Human-readable explanation.
"""
struct RecursionTerminationResult
    terminates::Union{Bool,Nothing}
    recursive_calls::Vector{RecursiveCall}
    decreasing_args::Vector{Int}
    reason::String
end

"""
    find_recursive_calls(ir::CC.IRCode, target_mi::Core.MethodInstance) -> Vector{RecursiveCall}

Find all call sites within `ir` that call back to the same method instance `target_mi`.
"""
function find_recursive_calls(
    ir::CC.IRCode, target_mi::Core.MethodInstance
)::Vector{RecursiveCall}
    calls = RecursiveCall[]
    target_method = target_mi.def

    for idx in 1:nstmts(ir)
        stmt = stmt_at(ir, idx)
        stmt isa Expr || continue

        if stmt.head === :invoke
            # :invoke has the MethodInstance as first argument
            length(stmt.args) >= 2 || continue
            mi = stmt.args[1]
            mi isa Core.MethodInstance || continue
            if mi.def === target_method
                arg_exprs = Any[stmt.args[i] for i in 3:length(stmt.args)]
                bb = _stmt_to_block(ir, idx)
                guards = _collect_guards(ir, bb)
                push!(calls, RecursiveCall(idx, bb, arg_exprs, guards))
            end
        elseif stmt.head === :call
            # :call -- resolve the callee and check
            length(stmt.args) >= 1 || continue
            f = resolve_callee(stmt, ir)
            f === nothing && continue
            # Check if `f` is the same function defined by target_method
            if _same_function(f, target_method)
                arg_exprs = Any[stmt.args[i] for i in 2:length(stmt.args)]
                bb = _stmt_to_block(ir, idx)
                guards = _collect_guards(ir, bb)
                push!(calls, RecursiveCall(idx, bb, arg_exprs, guards))
            end
        end
    end

    return calls
end

"""
    _same_function(f, method::Method) -> Bool

Check if the resolved function `f` is defined by the given `Method`.
"""
function _same_function(@nospecialize(f), method::Method)::Bool
    f isa Function || return false
    for m in methods(f)
        m === method && return true
    end
    return false
end

"""
    _collect_guards(ir, block_idx) -> Vector{Int}

Collect the SSA indices of conditions that must hold for `block_idx`
to be reached. This is a simplified version that looks at the immediate
dominator chain for GotoIfNot terminators.
"""
function _collect_guards(ir::CC.IRCode, block_idx::Int)::Vector{Int}
    guards = Int[]
    idoms = compute_idom(ir)

    b = block_idx
    while b > 0
        idom_b = idoms[b]
        idom_b == 0 && break

        # Check if the idom block ends with a conditional branch
        r = block_stmts(ir, idom_b)
        isempty(r) && break
        term = stmt_at(ir, last(r))
        if term isa Core.GotoIfNot && term.cond isa Core.SSAValue
            push!(guards, term.cond.id)
        end
        b = idom_b
    end

    return guards
end

# ---------------------------------------------------------------------------
# Argument size decrease analysis
# ---------------------------------------------------------------------------

"""
    analyze_recursion_termination(ir, target_mi, sizes) -> RecursionTerminationResult

Analyze whether recursive calls to `target_mi` within `ir` always decrease
some argument.

The approach: for each recursive call, check whether the actual arguments
are "smaller" than the formal parameters according to the appropriate size
measure. If at least one argument decreases in all recursive call sites
(and is bounded below), the function terminates.
"""
function analyze_recursion_termination(
    ir::CC.IRCode, target_mi::Core.MethodInstance,
    sizes::Vector{SizeRelation}
)::RecursionTerminationResult
    rec_calls = find_recursive_calls(ir, target_mi)

    isempty(rec_calls) && return RecursionTerminationResult(
        true, rec_calls, Int[],
        "No recursive calls detected: function is non-recursive"
    )

    nargs = length(ir.argtypes)
    # For each argument position (skip first = function itself), track decrease
    # An argument "decreases" if in every recursive call, the actual argument
    # is strictly smaller than the formal parameter.

    # arg_decreases[j] = true if arg j decreases in ALL recursive calls
    arg_decreases = fill(true, nargs)
    arg_decreases[1] = false  # First argument is the function itself

    for call in rec_calls
        for j in 2:nargs
            if j - 1 > length(call.arg_exprs)
                arg_decreases[j] = false
                continue
            end
            actual = call.arg_exprs[j - 1]
            decrease = _arg_decreases(ir, j, actual, sizes)
            if !decrease
                arg_decreases[j] = false
            end
        end
    end

    decreasing = [j for j in 2:nargs if arg_decreases[j]]

    if !isempty(decreasing)
        return RecursionTerminationResult(
            true, rec_calls, decreasing,
            "Arguments at positions $(decreasing) decrease in all recursive calls"
        )
    end

    return RecursionTerminationResult(
        nothing, rec_calls, Int[],
        "Could not prove argument decrease for any parameter"
    )
end

"""
    _arg_decreases(ir, formal_pos, actual, sizes) -> Bool

Check whether the actual argument is strictly smaller than the formal parameter
at position `formal_pos`.

Handles common patterns:
- `f(x-1)` where formal is `x` (integer decrease by constant)
- `f(tail(xs))` where formal is `xs` (structural decrease)
- `f(x[2:end])` / `f(view(x, 2:end))` (array length decrease)
"""
function _arg_decreases(
    ir::CC.IRCode, formal_pos::Int, @nospecialize(actual),
    sizes::Vector{SizeRelation}
)::Bool
    formal_id = -formal_pos  # Argument encoding

    # Direct SSA value: trace its definition
    if actual isa Core.SSAValue
        sid = actual.id
        (1 <= sid <= length(sizes)) || return false

        # Check if the size relation indicates a decrease
        rel = sizes[sid]
        if rel.expr !== nothing
            expr = rel.expr
            # Check pattern: size(actual) = size(formal) + negative_constant
            coeff = get(expr.coeffs, formal_id, 0)
            if coeff == 1
                # Only the formal parameter with coefficient 1
                other_coeffs = filter(p -> p.first != formal_id, collect(expr.coeffs))
                if isempty(other_coeffs) && expr.offset < 0
                    return true
                end
            end
        end

        # Trace through the statement itself
        stmt = stmt_at(ir, sid)
        if stmt isa Expr && (stmt.head === :call || stmt.head === :invoke)
            args = call_args(stmt)
            args !== nothing && return _call_decreases(ir, stmt, args, formal_pos, sizes)
        end
    end

    # If actual is the same argument, no decrease
    if actual isa Core.Argument && actual.n == formal_pos
        return false
    end

    return false
end

"""
    _call_decreases(ir, stmt, args, formal_pos, sizes) -> Bool

Check known function patterns that decrease size.
Uses name-based callee matching to handle both high-level functions
and lowered intrinsics (e.g., `sub_int` instead of `Base.:-`).
"""
function _call_decreases(
    ir::CC.IRCode, @nospecialize(stmt), args, formal_pos::Int,
    sizes::Vector{SizeRelation}
)::Bool
    # Pattern: x - constant (where x is the formal parameter)
    # Matches both `-` and `sub_int`
    if callee_is(stmt, ir, _SUB_NAMES) && length(args) == 2
        arg1 = args[1]
        if arg1 isa Core.Argument && arg1.n == formal_pos
            c = _try_constant_int(args[2], ir)
            if c !== nothing && c > 0
                return true
            end
        end
    end

    # Pattern: x + negative_constant
    # Matches both `+` and `add_int`
    if callee_is(stmt, ir, _ADD_NAMES) && length(args) == 2
        for (a, b) in ((args[1], args[2]), (args[2], args[1]))
            if a isa Core.Argument && a.n == formal_pos
                c = _try_constant_int(b, ir)
                if c !== nothing && c < 0
                    return true
                end
            end
        end
    end

    return false
end
