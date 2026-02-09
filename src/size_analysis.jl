# size_analysis.jl -- Size analysis via abstract interpretation
#
# Following COSTA's approach, this module infers how the sizes of variables
# change across statements and across loop iterations. "Size" here is an
# abstract notion: for integers it is the value itself; for arrays it is
# the length; for general objects it could be path-length.
#
# We represent size relations as linear constraints of the form:
#   size(SSA_out) = c₁·size(SSA_in₁) + c₂·size(SSA_in₂) + ... + c₀
# where the cᵢ are integer constants.

# ---------------------------------------------------------------------------
# Size measures
# ---------------------------------------------------------------------------

"""
    SizeMeasure

Enum for the kind of size abstraction applied to a value.
"""
@enum SizeMeasure begin
    IntegerValue   # size = the integer value itself
    ArrayLength    # size = length(array)
    PathLength     # size = max dereference path length (for heap objects)
    Unknown        # no applicable size measure
end

"""
    size_measure_for(@nospecialize(T)) -> SizeMeasure

Determine the appropriate size measure for a type.

For path-length, we detect types that contain self-referential fields
(e.g., linked list nodes, tree nodes). Accessing a field of such a type
that has the same type strictly decreases the path-length, which is
the key insight from COSTA for proving termination of data-structure
traversals.
"""
function size_measure_for(@nospecialize(T))::SizeMeasure
    T = CC.widenconst(T)
    T isa Type || return Unknown
    T <: Integer && return IntegerValue
    T <: AbstractArray && return ArrayLength
    _is_recursive_struct(T) && return PathLength
    return Unknown
end

"""
    _is_recursive_struct(@nospecialize(T)) -> Bool

Check if `T` is a struct type that contains a field of the same type
(directly or wrapped in Union{Nothing, T}). Such types admit a
well-founded path-length measure.
"""
function _is_recursive_struct(@nospecialize(T))::Bool
    T isa Type || return false
    Base.isabstracttype(T) && return false
    T isa Union && return false
    dt = Base.unwrap_unionall(T)
    dt isa DataType || return false
    Base.isconcretetype(dt) || return false

    for i in 1:fieldcount(dt)
        ft = fieldtype(dt, i)
        # Direct self-reference: field is T or Union{Nothing, T}
        if ft === dt || ft === Union{Nothing,dt}
            return true
        end
        # Also check Union{Nothing, T} variants
        if ft isa Union
            # Collect union members
            members = _union_members(ft)
            if dt in members
                return true
            end
        end
    end
    return false
end

"""
    _union_members(T::Union) -> Vector{Any}

Flatten a Union type into its members.
"""
function _union_members(T::Union)::Vector{Any}
    members = Any[]
    current = T
    while current isa Union
        push!(members, current.a)
        current = current.b
    end
    push!(members, current)
    return members
end

"""
    _self_referential_fields(T::DataType) -> Vector{Int}

Return the indices of fields in `T` that have the same type as `T`
(directly or wrapped in Union{Nothing, T}).
"""
function _self_referential_fields(@nospecialize(T))::Vector{Int}
    T isa DataType || return Int[]
    fields = Int[]
    for i in 1:fieldcount(T)
        ft = fieldtype(T, i)
        if ft === T || ft === Union{Nothing,T}
            push!(fields, i)
        elseif ft isa Union
            members = _union_members(ft)
            if T in members
                push!(fields, i)
            end
        end
    end
    return fields
end

# ---------------------------------------------------------------------------
# Linear size expressions
# ---------------------------------------------------------------------------

"""
    SizeExpr

Represents a linear combination of SSA value sizes plus a constant offset:

    offset + Σ(coeffs[ssa_id] * size(ssa_id))

This is intentionally restricted to linear expressions to enable efficient
constraint solving. Non-linear relations are conservatively approximated as ⊤.
"""
struct SizeExpr
    coeffs::Dict{Int,Int}  # SSA id (or negative for Argument) => coefficient
    offset::Int
end

SizeExpr() = SizeExpr(Dict{Int,Int}(), 0)
SizeExpr(offset::Int) = SizeExpr(Dict{Int,Int}(), offset)

"""
    size_var(id::Int) -> SizeExpr

Create a size expression representing exactly one variable with coefficient 1.
Positive `id` for SSA values, negative `id` for function arguments.
"""
function size_var(id::Int)::SizeExpr
    return SizeExpr(Dict{Int,Int}(id => 1), 0)
end

"""
    size_const(c::Int) -> SizeExpr

Create a constant size expression.
"""
size_const(c::Int) = SizeExpr(c)

function Base.:(+)(a::SizeExpr, b::SizeExpr)::SizeExpr
    coeffs = copy(a.coeffs)
    for (k, v) in b.coeffs
        coeffs[k] = get(coeffs, k, 0) + v
        coeffs[k] == 0 && delete!(coeffs, k)
    end
    return SizeExpr(coeffs, a.offset + b.offset)
end

function Base.:(-)(a::SizeExpr, b::SizeExpr)::SizeExpr
    coeffs = copy(a.coeffs)
    for (k, v) in b.coeffs
        coeffs[k] = get(coeffs, k, 0) - v
        coeffs[k] == 0 && delete!(coeffs, k)
    end
    return SizeExpr(coeffs, a.offset - b.offset)
end

function Base.:(*)(c::Int, a::SizeExpr)::SizeExpr
    c == 0 && return SizeExpr()
    coeffs = Dict{Int,Int}(k => c * v for (k, v) in a.coeffs)
    return SizeExpr(coeffs, c * a.offset)
end

Base.:(*)(a::SizeExpr, c::Int) = c * a

function Base.:(==)(a::SizeExpr, b::SizeExpr)::Bool
    return a.offset == b.offset && a.coeffs == b.coeffs
end

function Base.show(io::IO, e::SizeExpr)
    parts = String[]
    for (k, v) in sort!(collect(e.coeffs); by = first)
        name = k >= 0 ? "%%$k" : "arg$(abs(k))"
        if v == 1
            push!(parts, name)
        elseif v == -1
            push!(parts, "-$name")
        else
            push!(parts, "$v·$name")
        end
    end
    if e.offset != 0 || isempty(parts)
        push!(parts, string(e.offset))
    end
    print(io, join(parts, " + "))
end

# ---------------------------------------------------------------------------
# Abstract compilation: infer size relations from IR statements
# ---------------------------------------------------------------------------

"""
    SizeRelation

Records the size relation for a single SSA statement:
the size of the LHS (the SSA value) equals the given expression.
`measure` indicates what notion of "size" is used.
`nothing` expression means the relation is unknown (⊤).
"""
struct SizeRelation
    ssa_id::Int
    measure::SizeMeasure
    expr::Union{SizeExpr,Nothing}
end

# _encode_value is defined in ir.jl

"""
    analyze_sizes(ir::CC.IRCode) -> Vector{SizeRelation}

Perform abstract compilation over the IR to infer size relations.
For each SSA statement, we produce a `SizeRelation` describing how the
output size relates to input sizes.

Currently handles:
- Integer arithmetic: `+`, `-`, `*` with constants
- Array operations: `length`, `getindex`
- Comparison results (no size tracking)
- PhiNodes (joined as ⊤ unless identical on all edges)
"""
function analyze_sizes(ir::CC.IRCode)::Vector{SizeRelation}
    ns = nstmts(ir)
    relations = Vector{SizeRelation}(undef, ns)

    for idx in 1:ns
        stmt = stmt_at(ir, idx)
        T = type_at(ir, idx)
        measure = size_measure_for(T)

        rel = _compile_size_relation(idx, stmt, ir, measure)
        relations[idx] = rel
    end

    return relations
end

"""
    _compile_size_relation(idx, stmt, ir, measure) -> SizeRelation

Infer the size relation for a single statement.
"""
function _compile_size_relation(
    idx::Int, @nospecialize(stmt), ir::CC.IRCode, measure::SizeMeasure
)::SizeRelation
    # Default: unknown
    default = SizeRelation(idx, measure, nothing)

    # Even for Unknown measure, we still analyze calls that might produce
    # path-length relations (getfield on recursive structs).
    # For other Unknown cases, return early.
    if measure == Unknown
        if stmt isa Expr && (stmt.head === :call || stmt.head === :invoke)
            return _call_size_relation(idx, stmt, ir, measure)
        end
        return default
    end

    # PhiNode: take the meet of incoming sizes
    if stmt isa Core.PhiNode
        return _phi_size_relation(idx, stmt, ir, measure)
    end

    # PiNode: same size as the wrapped value
    if stmt isa Core.PiNode
        id = _encode_value(stmt.val, ir)
        id == 0 && return default
        return SizeRelation(idx, measure, size_var(id))
    end

    # Call / invoke expressions
    if stmt isa Expr && (stmt.head === :call || stmt.head === :invoke)
        return _call_size_relation(idx, stmt, ir, measure)
    end

    return default
end

"""
    _phi_size_relation(idx, phi, ir, measure) -> SizeRelation

Handle PhiNode: if all incoming values have the same measure, and
at least one can be expressed, produce a relation.
For termination analysis, PhiNodes in loop headers are especially important.
"""
function _phi_size_relation(
    idx::Int, phi::Core.PhiNode, ir::CC.IRCode, measure::SizeMeasure
)::SizeRelation
    default = SizeRelation(idx, measure, nothing)

    # For now, just record that this is a phi node with the given measure.
    # The ranking function synthesis will handle phi nodes specially
    # by looking at how the value changes across the back edge.
    return default
end

"""
    _call_size_relation(idx, stmt, ir, measure) -> SizeRelation

Infer size relations from call expressions.
Handles known arithmetic and array operations.
"""
function _call_size_relation(
    idx::Int, stmt::Expr, ir::CC.IRCode, measure::SizeMeasure
)::SizeRelation
    default = SizeRelation(idx, measure, nothing)
    args = call_args(stmt)
    args === nothing && return default

    # --- Integer arithmetic (name-based matching for intrinsics) ---
    if measure == IntegerValue
        # x + y  (or add_int)
        if callee_is(stmt, ir, _ADD_NAMES) && length(args) == 2
            return _binop_size(idx, measure, args, ir, +)
        end
        # x - y  (or sub_int)
        if callee_is(stmt, ir, _SUB_NAMES) && length(args) == 2
            return _binop_size(idx, measure, args, ir, -)
        end
        # -x (unary minus) -- only high-level, intrinsics use sub_int(0, x)
        if callee_is(stmt, ir, _SUB_NAMES) && length(args) == 1
            id = _encode_value(args[1], ir)
            id == 0 && return default
            return SizeRelation(idx, measure, -1 * size_var(id))
        end
        # x * constant or constant * x  (or mul_int)
        if callee_is(stmt, ir, _MUL_NAMES) && length(args) == 2
            return _mul_size(idx, measure, args, ir)
        end
    end

    # --- Array length ---
    if callee_is(stmt, ir, (:length,)) && length(args) >= 1
        id = _encode_value(args[1], ir)
        if id != 0
            return SizeRelation(idx, ArrayLength, size_var(id))
        end
    end

    # --- Path-length: getfield on recursive structures ---
    # In COSTA's framework, for a non-cyclic data structure x,
    # path-length(getfield(x, f)) < path-length(x) when the field f
    # has the same type as x. We model this as:
    #   size(result) = size(object) - 1
    if callee_is(stmt, ir, _GETFIELD_NAMES) && length(args) >= 2
        obj = args[1]
        obj_id = _encode_value(obj, ir)
        if obj_id != 0
            obj_type = safe_argextype(obj, ir)
            obj_type = CC.widenconst(obj_type)
            if obj_type isa Type && _is_recursive_struct(obj_type)
                result_type = CC.widenconst(type_at(ir, idx))
                if result_type isa Type
                    # Check if the result type matches the object type
                    # (field dereference on self-referential field)
                    dt = Base.unwrap_unionall(obj_type)
                    if result_type === dt || result_type === Union{Nothing,dt} ||
                       (result_type isa Union && dt in _union_members(result_type))
                        return SizeRelation(idx, PathLength,
                            size_var(obj_id) + size_const(-1))
                    end
                end
            end
        end
    end

    return default
end

"""
    _binop_size(idx, measure, args, ir, op) -> SizeRelation

Handle binary `+` or `-` on integer-sized values.
"""
function _binop_size(idx::Int, measure::SizeMeasure, args, ir::CC.IRCode, op)::SizeRelation
    default = SizeRelation(idx, measure, nothing)

    lhs_id = _encode_value(args[1], ir)
    rhs_id = _encode_value(args[2], ir)

    lhs_const = _try_constant_int(args[1], ir)
    rhs_const = _try_constant_int(args[2], ir)

    # Both constants
    if lhs_const !== nothing && rhs_const !== nothing
        return SizeRelation(idx, measure, size_const(op(lhs_const, rhs_const)))
    end

    # One constant, one variable
    if lhs_const !== nothing && rhs_id != 0
        if op === (+)
            return SizeRelation(idx, measure, size_var(rhs_id) + size_const(lhs_const))
        else  # op === (-)
            return SizeRelation(idx, measure, size_const(lhs_const) - size_var(rhs_id))
        end
    end
    if rhs_const !== nothing && lhs_id != 0
        if op === (+)
            return SizeRelation(idx, measure, size_var(lhs_id) + size_const(rhs_const))
        else
            return SizeRelation(idx, measure, size_var(lhs_id) - size_const(rhs_const))
        end
    end

    # Both variables
    if lhs_id != 0 && rhs_id != 0
        if op === (+)
            return SizeRelation(idx, measure, size_var(lhs_id) + size_var(rhs_id))
        else
            return SizeRelation(idx, measure, size_var(lhs_id) - size_var(rhs_id))
        end
    end

    return default
end

"""
    _mul_size(idx, measure, args, ir) -> SizeRelation

Handle multiplication where at least one operand is a constant.
"""
function _mul_size(idx::Int, measure::SizeMeasure, args, ir::CC.IRCode)::SizeRelation
    default = SizeRelation(idx, measure, nothing)

    lhs_const = _try_constant_int(args[1], ir)
    rhs_const = _try_constant_int(args[2], ir)
    lhs_id = _encode_value(args[1], ir)
    rhs_id = _encode_value(args[2], ir)

    if lhs_const !== nothing && rhs_const !== nothing
        return SizeRelation(idx, measure, size_const(lhs_const * rhs_const))
    end
    if lhs_const !== nothing && rhs_id != 0
        return SizeRelation(idx, measure, lhs_const * size_var(rhs_id))
    end
    if rhs_const !== nothing && lhs_id != 0
        return SizeRelation(idx, measure, rhs_const * size_var(lhs_id))
    end

    return default
end

# _try_constant_int is defined in ir.jl
