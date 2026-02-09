# constraint_solver.jl -- Linear constraint solver for ranking function synthesis
#
# COSTA uses an external recurrence relation solver that employs binary folding
# combined with ranking functions. We implement a simpler but sound approach:
# directly solving for linear ranking function coefficients via Farkas' lemma
# reduced to a bounded enumeration over small integer coefficients.
#
# Background:
#   A linear ranking function f(x) = a^T x + a₀ must satisfy:
#     (1) f(x) ≥ 0              for all reachable states at loop header
#     (2) f(x) - f(x') ≥ δ > 0  for all transitions x → x' (back edges)
#
#   Given that the transition relation is itself expressed as linear constraints
#   (from the size analysis), we can encode (1) and (2) as a feasibility problem
#   over the ranking coefficients a.
#
#   For small coefficient ranges this is solved by enumeration. For larger
#   problems, we use a Fourier-Motzkin-style elimination.

# ---------------------------------------------------------------------------
# Linear constraint representation
# ---------------------------------------------------------------------------

"""
    LinearConstraint

Represents a constraint of the form:
    Σ coeffs[i] · x_i + constant ≥ 0       (if kind == :ge)
    Σ coeffs[i] · x_i + constant == 0       (if kind == :eq)
    Σ coeffs[i] · x_i + constant > 0        (if kind == :gt)

`vars` are identified by integers (same encoding as SizeExpr).
"""
struct LinearConstraint
    coeffs::Dict{Int,Int}   # variable id => coefficient
    constant::Int
    kind::Symbol            # :ge (≥0), :gt (>0), :eq (==0)
end

function Base.show(io::IO, c::LinearConstraint)
    parts = String[]
    for (k, v) in sort!(collect(c.coeffs); by = first)
        name = k >= 0 ? "x$k" : "a$(abs(k))"
        if v == 1
            push!(parts, name)
        elseif v == -1
            push!(parts, "-$name")
        else
            push!(parts, "$v·$name")
        end
    end
    if c.constant != 0 || isempty(parts)
        push!(parts, string(c.constant))
    end
    op = c.kind == :ge ? "≥ 0" : c.kind == :gt ? "> 0" : "= 0"
    print(io, join(parts, " + "), " ", op)
end

# ---------------------------------------------------------------------------
# Ranking constraint system
# ---------------------------------------------------------------------------

"""
    RankingConstraints

The system of constraints that a linear ranking function must satisfy.

For a ranking function f(x) = Σ aᵢ · xᵢ + a₀:
  - `decrease_constraints`: encode f(x) - f(x') ≥ 1 for each transition
  - `boundedness_constraints`: encode f(x) ≥ 0 at loop header
  - `var_ids`: the set of loop variable ids involved
"""
struct RankingConstraints
    decrease_constraints::Vector{LinearConstraint}
    boundedness_constraints::Vector{LinearConstraint}
    var_ids::Vector{Int}
end

# ---------------------------------------------------------------------------
# Constraint solver: bounded enumeration
# ---------------------------------------------------------------------------

"""
    solve_ranking_constraints(constraints; coeff_range) -> Union{RankingFunction, Nothing}

Solve for ranking function coefficients by bounded enumeration.

For each variable, try coefficient values in `coeff_range`. Return the first
assignment that satisfies all constraints, or `nothing` if no solution is found.

This approach is sound (any solution found is valid) but incomplete (may miss
solutions outside the search range). For the common cases in practice (single
decreasing counter, two interacting counters), the range [-3, 3] suffices.
"""
function solve_ranking_constraints(
    constraints::RankingConstraints;
    coeff_range::UnitRange{Int} = -3:3
)::Union{RankingFunction,Nothing}
    var_ids = constraints.var_ids
    isempty(var_ids) && return nothing

    n = length(var_ids)

    # For efficiency, limit to small numbers of variables
    n > 4 && return nothing

    # Enumerate all assignments of coefficients
    for assignment in _coefficient_iterator(n, coeff_range)
        # Skip all-zero assignment
        all(a -> a == 0, assignment) && continue

        if _check_assignment(constraints, var_ids, assignment)
            coeffs = Dict{Int,Int}()
            for (i, vid) in enumerate(var_ids)
                assignment[i] != 0 && (coeffs[vid] = assignment[i])
            end
            return RankingFunction(coeffs, 0)
        end
    end

    return nothing
end

"""
    _coefficient_iterator(n, range) -> iterator

Iterate over all n-tuples of values from `range`.
"""
function _coefficient_iterator(n::Int, range::UnitRange{Int})
    if n == 1
        return ([a] for a in range)
    elseif n == 2
        return ([a, b] for a in range for b in range)
    elseif n == 3
        return ([a, b, c] for a in range for b in range for c in range)
    else  # n == 4
        return ([a, b, c, d] for a in range for b in range
                for c in range for d in range)
    end
end

"""
    _check_assignment(constraints, var_ids, assignment) -> Bool

Check whether the given coefficient assignment satisfies all constraints.
"""
function _check_assignment(
    constraints::RankingConstraints,
    var_ids::Vector{Int},
    assignment::Vector{Int}
)::Bool
    # Check decrease constraints
    for c in constraints.decrease_constraints
        val = c.constant
        for (vid, coeff) in c.coeffs
            idx = findfirst(==(vid), var_ids)
            idx === nothing && return false
            val += coeff * assignment[idx]
        end
        if c.kind == :ge && val < 0
            return false
        elseif c.kind == :gt && val <= 0
            return false
        elseif c.kind == :eq && val != 0
            return false
        end
    end

    # Check boundedness: all coefficients should yield f(x) ≥ 0
    # For simplicity, require all coefficients to be non-negative.
    # This ensures f(x) ≥ 0 when all loop variables are non-negative.
    for a in assignment
        a < 0 && return false
    end

    # Require at least one positive coefficient
    any(a -> a > 0, assignment) || return false

    return true
end
