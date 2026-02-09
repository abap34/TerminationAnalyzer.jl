# ir.jl -- Julia SSA IR acquisition and basic utilities
#
# This module provides functions to obtain Julia's IRCode from method signatures
# and exposes accessor utilities that abstract over internal compiler API differences.

import Core.Compiler as CC

# ---------------------------------------------------------------------------
# Debug flag
# ---------------------------------------------------------------------------

"""
    DEBUG_ENABLED :: Ref{Bool}

Module-level debug flag. When `true`, internal tracing messages are emitted
via `@info`. Toggle at runtime with `set_debug!(true/false)`.
"""
const DEBUG_ENABLED = Ref(false)

"""
    set_debug!(flag::Bool)

Enable or disable internal debug logging.
"""
function set_debug!(flag::Bool)
    DEBUG_ENABLED[] = flag
    return flag
end

"""
    @ta_debug expr

Emit `@info expr` only when `DEBUG_ENABLED[]` is true.
The expression is not evaluated at all when debugging is off,
so there is zero overhead in production.
"""
macro ta_debug(args...)
    # Build the @info call from the provided arguments
    info_call = Expr(:macrocall, Symbol("@info"), __source__, args...)
    return esc(:(if $DEBUG_ENABLED[]; $info_call; end))
end

"""
    TAInterpreter

Custom AbstractInterpreter for obtaining IRCode via type inference.
Follows the pattern established in BorrowChecker.jl.
"""
struct TAInterpreter <: CC.AbstractInterpreter
    world::UInt
    inf_params::CC.InferenceParams
    opt_params::CC.OptimizationParams
    inf_cache::Vector{CC.InferenceResult}
end

function TAInterpreter(; world::UInt = Base.get_world_counter())
    return TAInterpreter(
        world,
        CC.InferenceParams(),
        CC.OptimizationParams(),
        CC.InferenceResult[],
    )
end

CC.InferenceParams(interp::TAInterpreter) = interp.inf_params
CC.OptimizationParams(interp::TAInterpreter) = interp.opt_params
CC.get_inference_cache(interp::TAInterpreter) = interp.inf_cache
CC.cache_owner(::TAInterpreter) = :TerminationAnalyzer

# Julia 1.13+ uses get_inference_world instead of get_world_counter
if isdefined(CC, :get_inference_world)
    CC.get_inference_world(interp::TAInterpreter) = interp.world
else
    CC.get_world_counter(interp::TAInterpreter) = interp.world
end

"""
    obtain_ir(tt::Type{<:Tuple}; world, optimize_until) -> Vector{CC.IRCode}

Given a method signature as a Tuple type (e.g., `Tuple{typeof(f), Int}`),
obtain the optimized `IRCode` for all matching methods.

The `optimize_until` parameter controls how far optimization proceeds.
Using `"compact 1"` gives a good balance between readability and optimization.
"""
function obtain_ir(
    tt::Type{<:Tuple};
    world::UInt = Base.get_world_counter(),
    optimize_until::String = "compact 1",
)::Vector{CC.IRCode}
    interp = TAInterpreter(; world)
    matches = Base._methods_by_ftype(tt, -1, world)
    matches === nothing && return CC.IRCode[]

    results = CC.IRCode[]
    for match in matches
        match = match::Core.MethodMatch
        code_ty = CC.typeinf_ircode(interp, match, optimize_until)
        code_ty === nothing && continue
        code, _ty = code_ty
        code isa CC.IRCode || continue
        push!(results, code)
    end
    return results
end

# ---------------------------------------------------------------------------
# IR accessor utilities
# ---------------------------------------------------------------------------

"""
    stmt_at(ir::CC.IRCode, idx::Int)

Return the SSA statement at index `idx`.
"""
@inline function stmt_at(ir::CC.IRCode, idx::Int)
    return ir[Core.SSAValue(idx)][:stmt]
end

"""
    type_at(ir::CC.IRCode, idx::Int)

Return the inferred type of the SSA value at index `idx`.
"""
@inline function type_at(ir::CC.IRCode, idx::Int)
    return ir[Core.SSAValue(idx)][:type]
end

"""
    nstmts(ir::CC.IRCode) -> Int

Return the number of SSA statements.
"""
@inline nstmts(ir::CC.IRCode) = length(ir.stmts)

"""
    nblocks(ir::CC.IRCode) -> Int

Return the number of basic blocks.
"""
@inline nblocks(ir::CC.IRCode) = length(ir.cfg.blocks)

"""
    block_stmts(ir::CC.IRCode, b::Int) -> UnitRange{Int}

Return the range of statement indices belonging to basic block `b`.
"""
@inline block_stmts(ir::CC.IRCode, b::Int) = ir.cfg.blocks[b].stmts

"""
    block_preds(ir::CC.IRCode, b::Int) -> Vector{Int}

Predecessor block indices.
"""
@inline block_preds(ir::CC.IRCode, b::Int) = ir.cfg.blocks[b].preds

"""
    block_succs(ir::CC.IRCode, b::Int) -> Vector{Int}

Successor block indices.
"""
@inline block_succs(ir::CC.IRCode, b::Int) = ir.cfg.blocks[b].succs

"""
    safe_argextype(x, ir::CC.IRCode)

Safely retrieve the type of an SSA value or argument.
Returns `Any` for expressions that have no direct type.
"""
@inline function safe_argextype(@nospecialize(x), ir::CC.IRCode)
    x isa Expr && return Any
    return CC.argextype(x, ir)
end

"""
    resolve_callee(stmt::Expr, ir::CC.IRCode)

Attempt to resolve the callee function from a `:call` or `:invoke` expression.
Returns `nothing` if resolution fails.
"""
function resolve_callee(@nospecialize(stmt), ir::CC.IRCode)
    stmt isa Expr || return nothing
    if stmt.head === :invoke
        length(stmt.args) >= 2 || return nothing
        fexpr = stmt.args[2]
    elseif stmt.head === :call
        length(stmt.args) >= 1 || return nothing
        fexpr = stmt.args[1]
    else
        return nothing
    end
    try
        ft = safe_argextype(fexpr, ir)
        return CC.singleton_type(ft)
    catch
    end
    if fexpr isa GlobalRef
        try
            return getfield(fexpr.mod, fexpr.name)
        catch
        end
    end
    return nothing
end

"""
    call_args(stmt::Expr) -> Union{Nothing, Vector{Any}}

Extract the argument list from a `:call` or `:invoke` expression.
For `:invoke`, skips the MethodInstance; for `:call`, skips the function.
Returns `nothing` for non-call statements.
"""
function call_args(@nospecialize(stmt))
    stmt isa Expr || return nothing
    if stmt.head === :invoke
        # args[1] = MethodInstance, args[2] = function, args[3:end] = arguments
        return stmt.args[3:end]
    elseif stmt.head === :call
        # args[1] = function, args[2:end] = arguments
        return stmt.args[2:end]
    end
    return nothing
end

# ---------------------------------------------------------------------------
# Name-based callee matching
# ---------------------------------------------------------------------------
#
# After optimization ("compact 1"), Julia lowers arithmetic and comparisons to
# intrinsics such as `Base.sub_int`, `Core.Intrinsics.slt_int`, etc.
# `resolve_callee` may fail or return an opaque intrinsic object that doesn't
# match `===` comparisons with `Base.:(+)`.  We therefore provide a robust
# name-based matching layer.

"""
    callee_name(stmt, ir) -> Union{Symbol, Nothing}

Extract the callee name as a Symbol from a `:call` or `:invoke` expression.
Works for GlobalRef, resolved intrinsics, and singleton-typed SSA values.
"""
function callee_name(@nospecialize(stmt), ir::CC.IRCode)::Union{Symbol,Nothing}
    stmt isa Expr || return nothing
    if stmt.head === :call
        fexpr = stmt.args[1]
    elseif stmt.head === :invoke
        length(stmt.args) >= 2 || return nothing
        fexpr = stmt.args[2]
    else
        return nothing
    end

    # Direct GlobalRef
    if fexpr isa GlobalRef
        return fexpr.name
    end

    # Resolved function via type inference
    f = resolve_callee(stmt, ir)
    f === nothing && return nothing

    # For named functions, get the name
    if f isa Function
        return nameof(f)
    end
    # For intrinsics (IntrinsicFunction), try nameof or string conversion
    try
        return nameof(f)
    catch
    end
    try
        s = string(f)
        return Symbol(s)
    catch
    end

    return nothing
end

"""
    callee_is(stmt, ir, names::NTuple{N,Symbol}) -> Bool

Check whether the callee of `stmt` matches any of the given names.
This is the preferred way to match callees, as it handles intrinsics,
GlobalRefs, and resolved functions uniformly.
"""
function callee_is(@nospecialize(stmt), ir::CC.IRCode, names::Tuple)::Bool
    n = callee_name(stmt, ir)
    n === nothing && return false
    return n in names
end

# Convenience: common operation groups
const _ADD_NAMES = (:+, :add_int)
const _SUB_NAMES = (:-, :sub_int)
const _MUL_NAMES = (:*, :mul_int)
const _LT_NAMES  = (:<, :slt_int, :ult_int)
const _LE_NAMES  = (:<=, :sle_int)
const _GT_NAMES  = (:>, :sgt_int)
const _GE_NAMES  = (:>=, :sge_int)
const _EQ_NAMES  = (:(==), :eq_int)
const _NE_NAMES  = (:(!=), :ne_int)
const _GETFIELD_NAMES = (:getfield,)

# ---------------------------------------------------------------------------
# Shared utilities used across analysis passes
# ---------------------------------------------------------------------------

"""
    _stmt_to_block(ir::CC.IRCode, stmt_idx::Int) -> Int

Map a statement index to its containing basic block.
"""
function _stmt_to_block(ir::CC.IRCode, stmt_idx::Int)::Int
    for b in 1:nblocks(ir)
        r = block_stmts(ir, b)
        if stmt_idx in r
            return b
        end
    end
    error("Statement index $stmt_idx not found in any block")
end

"""
    _edge_to_block(ir::CC.IRCode, edge_val::Int) -> Int

Convert a PhiNode edge value to a basic block index.

In Julia's IRCode, PhiNode edges can be either predecessor block indices
(in newer Julia versions) or statement indices (in older versions).
We try block interpretation first (if edge_val ≤ nblocks), then fall back
to statement-to-block mapping.
"""
function _edge_to_block(ir::CC.IRCode, edge_val::Int)::Int
    nb = nblocks(ir)
    # Heuristic: if the value fits as a valid block number AND it also fits
    # as a valid statement index, we need to check. In Julia 1.11+, PhiNode
    # edges are predecessor block indices directly.
    # First, try as a block index (valid if 1 <= edge_val <= nblocks)
    if 1 <= edge_val <= nb
        return edge_val
    end
    # Fallback: treat as statement index
    return _stmt_to_block(ir, edge_val)
end

"""
    _encode_value(x, ir::CC.IRCode) -> Int

Encode an SSA value or Argument into a signed integer scheme:
  SSA value %i => +i
  Argument #j => -j
Returns 0 if the value cannot be encoded.
"""
function _encode_value(@nospecialize(x), ir::CC.IRCode)::Int
    if x isa Core.SSAValue
        return x.id
    elseif x isa Core.Argument
        return -x.n
    end
    return 0
end

"""
    _try_constant_int(x, ir) -> Union{Int, Nothing}

Attempt to extract a constant integer value from an SSA operand.
"""
function _try_constant_int(@nospecialize(x), ir::CC.IRCode)::Union{Int,Nothing}
    if x isa Int
        return x
    end
    if x isa Core.SSAValue
        T = type_at(ir, x.id)
        if T isa CC.Const && T.val isa Integer
            return Int(T.val)
        end
    end
    return nothing
end
