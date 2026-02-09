# analyzer.jl -- Top-level termination analysis orchestration
#
# This module ties together loop analysis, size analysis, ranking function
# synthesis, and recursion analysis into a unified interface.

# ---------------------------------------------------------------------------
# Analysis result types
# ---------------------------------------------------------------------------

"""
    TerminationVerdict

Overall verdict of termination analysis.
"""
@enum TerminationVerdict begin
    Terminates     # Proven to terminate
    MayDiverge     # Could not prove termination (may or may not terminate)
    NonTerminating # Proven to not terminate (currently not implemented)
end

"""
    TerminationReport

Complete termination analysis report for a method.

Fields:
- `verdict::TerminationVerdict` -- Overall result.
- `method_sig::String` -- Human-readable signature of the analyzed method.
- `loop_results::Vector{LoopTerminationResult}` -- Per-loop analysis results.
- `recursion_result::Union{RecursionTerminationResult,Nothing}` -- Recursion analysis.
- `ir::CC.IRCode` -- The analyzed IR (for debugging / printing).
"""
struct TerminationReport
    verdict::TerminationVerdict
    method_sig::String
    loop_results::Vector{LoopTerminationResult}
    recursion_result::Union{RecursionTerminationResult,Nothing}
    ir::CC.IRCode
end

# ---------------------------------------------------------------------------
# ANSI color helpers
# ---------------------------------------------------------------------------

const _RESET  = "\e[0m"
const _BOLD   = "\e[1m"
const _DIM    = "\e[2m"
const _GREEN  = "\e[32m"
const _RED    = "\e[31m"
const _YELLOW = "\e[33m"
const _CYAN   = "\e[36m"
const _WHITE  = "\e[37m"

_use_color(io::IO) = get(io, :color, false)::Bool

function _verdict_style(verdict::TerminationVerdict, color::Bool)
    if verdict == Terminates
        label = "TERMINATES"
        return color ? "$_BOLD$(_GREEN)$label$_RESET" : label
    elseif verdict == MayDiverge
        label = "MAY DIVERGE"
        return color ? "$_BOLD$(_YELLOW)$label$_RESET" : label
    else
        label = "NON-TERMINATING"
        return color ? "$_BOLD$(_RED)$label$_RESET" : label
    end
end

function _status_icon(terminates::Union{Bool,Nothing}, color::Bool)
    if terminates === true
        return color ? "$(_GREEN)\u2714$_RESET" : "[OK]"
    elseif terminates === false
        return color ? "$(_RED)\u2718$_RESET" : "[FAIL]"
    else
        return color ? "$(_YELLOW)?$_RESET" : "[?]"
    end
end

function _dim(s::String, color::Bool)
    return color ? "$_DIM$s$_RESET" : s
end

function _cyan(s::String, color::Bool)
    return color ? "$_CYAN$s$_RESET" : s
end

function _bold(s::String, color::Bool)
    return color ? "$_BOLD$s$_RESET" : s
end

# ---------------------------------------------------------------------------
# Report display
# ---------------------------------------------------------------------------

function Base.show(io::IO, report::TerminationReport)
    color = _use_color(io)

    # Header line: verdict + method
    verdict_str = _verdict_style(report.verdict, color)
    println(io, "  $verdict_str  ", _cyan(report.method_sig, color))

    # Evidence summary: human-readable "because" explanation
    if report.verdict == Terminates
        reasons = _collect_evidence(report)
        if !isempty(reasons)
            println(io, "    terminates because:")
            for r in reasons
                println(io, "      - $r")
            end
        end
    elseif report.verdict == MayDiverge
        reasons = _collect_failures(report)
        if !isempty(reasons)
            println(io, "    could not prove termination:")
            for r in reasons
                println(io, "      - $r")
            end
        end
    end

    # Detailed loop evidence (only when verbose / debug)
    if DEBUG_ENABLED[]
        if !isempty(report.loop_results)
            println(io)
            println(io, _bold("    Loops (detail)", color))
            for lr in report.loop_results
                icon = _status_icon(lr.terminates, color)
                header_str = "block $(lr.loop.header)"
                blocks_str = "blocks={$(join(sort!(collect(lr.loop.blocks)), ","))}"
                println(io, "      $icon $header_str ", _dim("($blocks_str)", color))

                if lr.ranking_fn !== nothing
                    rf_str = _format_ranking_fn(lr.ranking_fn)
                    println(io, "        ranking function: ", _cyan(rf_str, color))
                end

                if !isempty(lr.induction_vars)
                    for iv in lr.induction_vars
                        stride_str = iv.stride !== nothing ? string(iv.stride) : "non-constant"
                        println(io, "        induction var %%$(iv.phi_idx): stride=$stride_str")
                    end
                end

                println(io, "        ", _dim(lr.reason, color))
            end
        end

        rr = report.recursion_result
        if rr !== nothing
            println(io)
            println(io, _bold("    Recursion (detail)", color))
            icon = _status_icon(rr.terminates, color)
            ncalls = length(rr.recursive_calls)
            println(io, "      $icon $(ncalls) recursive call site(s)")

            for (i, call) in enumerate(rr.recursive_calls)
                println(io, "      call #$i at %%$(call.stmt_idx) ",
                        _dim("(block $(call.block_idx))", color))
            end

            println(io, "      ", _dim(rr.reason, color))
        end
    end

    println(io)
end

"""
    _collect_evidence(report) -> Vector{String}

Collect human-readable explanations for why a function terminates.
"""
function _collect_evidence(report::TerminationReport)::Vector{String}
    reasons = String[]

    for lr in report.loop_results
        lr.terminates === true || continue
        reason = lr.reason

        # Enrich with ranking function info
        if lr.ranking_fn !== nothing
            rf_str = _format_ranking_fn(lr.ranking_fn)
            if contains(reason, "Path-length")
                push!(reasons, "loop at block $(lr.loop.header): $reason")
            elseif contains(reason, "decreasing counter")
                push!(reasons, "loop at block $(lr.loop.header): variable decreases each iteration (ranking: $rf_str)")
            elseif contains(reason, "increasing counter")
                push!(reasons, "loop at block $(lr.loop.header): variable increases toward a fixed bound (ranking: $rf_str)")
            else
                push!(reasons, "loop at block $(lr.loop.header): $reason (ranking: $rf_str)")
            end
        else
            push!(reasons, "loop at block $(lr.loop.header): $reason")
        end
    end

    rr = report.recursion_result
    if rr !== nothing && rr.terminates === true
        if !isempty(rr.decreasing_args)
            args = join(["arg$(a)" for a in rr.decreasing_args], ", ")
            push!(reasons, "recursive calls: $args strictly decreases in every call site")
        else
            push!(reasons, rr.reason)
        end
    end

    return reasons
end

"""
    _collect_failures(report) -> Vector{String}

Collect human-readable explanations for why termination could not be proven.
"""
function _collect_failures(report::TerminationReport)::Vector{String}
    reasons = String[]

    for lr in report.loop_results
        lr.terminates === true && continue
        push!(reasons, "loop at block $(lr.loop.header): $(lr.reason)")
    end

    rr = report.recursion_result
    if rr !== nothing && rr.terminates !== true
        push!(reasons, "recursion: $(rr.reason)")
    end

    return reasons
end

function _format_ranking_fn(rf::RankingFunction)::String
    parts = String[]
    for (k, v) in sort!(collect(rf.coeffs); by = first)
        name = "%%$k"
        if v == 1
            push!(parts, name)
        elseif v == -1
            push!(parts, "-$name")
        else
            push!(parts, "$v*$name")
        end
    end
    if rf.offset != 0 || isempty(parts)
        push!(parts, string(rf.offset))
    end
    return "f(x) = " * join(parts, " + ")
end

# ---------------------------------------------------------------------------
# Main analysis entry point
# ---------------------------------------------------------------------------

"""
    analyze_termination(f, argtypes::Tuple; world, optimize_until) -> Vector{TerminationReport}

Analyze the termination of function `f` with the given argument types.

# Example
```julia
analyze_termination(factorial, (Int,))
```
"""
function analyze_termination(
    @nospecialize(f), argtypes::Tuple;
    world::UInt = Base.get_world_counter(),
    optimize_until::String = "compact 1",
)::Vector{TerminationReport}
    tt = Base.signature_type(f, Tuple{argtypes...})
    return analyze_termination(tt; world, optimize_until)
end

"""
    analyze_termination(tt::Type{<:Tuple}; world, optimize_until) -> Vector{TerminationReport}

Analyze termination for all methods matching the given tuple type signature.
"""
function analyze_termination(
    tt::Type{<:Tuple};
    world::UInt = Base.get_world_counter(),
    optimize_until::String = "compact 1",
)::Vector{TerminationReport}
    reports = TerminationReport[]
    interp = TAInterpreter(; world)
    matches = Base._methods_by_ftype(tt, -1, world)
    matches === nothing && return reports

    for match in matches
        match = match::Core.MethodMatch
        code_ty = CC.typeinf_ircode(interp, match, optimize_until)
        code_ty === nothing && continue
        code, _ty = code_ty
        code isa CC.IRCode || continue

        mi = match.method
        report = _analyze_single_method(code, match, world)
        push!(reports, report)
    end

    return reports
end

"""
    _analyze_single_method(ir, match, world) -> TerminationReport

Perform termination analysis on a single method's IR.
"""
function _analyze_single_method(
    ir::CC.IRCode, match::Core.MethodMatch, world::UInt
)::TerminationReport
    sig_str = string(match.method)

    # Phase 1: Size analysis
    sizes = analyze_sizes(ir)

    # Phase 2: Loop analysis
    loops = detect_loops(ir)
    loop_results = LoopTerminationResult[]
    for loop in loops
        result = synthesize_ranking(ir, loop, sizes)
        push!(loop_results, result)
    end

    # Phase 3: Recursion analysis
    # Reconstruct MethodInstance from match for recursive call detection
    rec_result = nothing
    try
        specTypes = match.spec_types
        mi = CC.specialize_method(match)
        rec_result = analyze_recursion_termination(ir, mi, sizes)
    catch
        # If we can't construct MI, skip recursion analysis
    end

    # Phase 4: Combine verdicts
    verdict = _combine_verdicts(loop_results, rec_result)

    return TerminationReport(verdict, sig_str, loop_results, rec_result, ir)
end

"""
    _combine_verdicts(loop_results, rec_result) -> TerminationVerdict

Combine loop and recursion verdicts into an overall verdict.
The function terminates only if ALL loops terminate AND recursion terminates.
"""
function _combine_verdicts(
    loop_results::Vector{LoopTerminationResult},
    rec_result::Union{RecursionTerminationResult,Nothing}
)::TerminationVerdict
    # Check loops
    for lr in loop_results
        if lr.terminates === false
            return NonTerminating
        end
        if lr.terminates !== true
            return MayDiverge
        end
    end

    # Check recursion
    if rec_result !== nothing
        if rec_result.terminates === false
            return NonTerminating
        end
        if rec_result.terminates !== true
            return MayDiverge
        end
    end

    return Terminates
end

# ---------------------------------------------------------------------------
# Convenience macros
# ---------------------------------------------------------------------------

"""
    @terminates(expr)

Macro that analyzes the termination of a function call expression at compile time.

# Example
```julia
@terminates factorial(::Int)
```
"""
macro terminates(expr)
    if expr isa Expr && expr.head === :call
        f = expr.args[1]
        argtypes = [_annotation_to_type(a) for a in expr.args[2:end]]
        return quote
            reports = analyze_termination($(esc(f)), ($(map(esc, argtypes)...),))
            all(r -> r.verdict == Terminates, reports)
        end
    elseif expr isa Expr && expr.head === :(::)
        # Handle `f(::T1, ::T2)` syntax
        if expr.args[1] isa Expr && expr.args[1].head === :call
            f = expr.args[1].args[1]
            argtypes = [a isa Expr && a.head === :(::) ? a.args[end] : Any
                        for a in expr.args[1].args[2:end]]
            return quote
                reports = analyze_termination($(esc(f)), ($(map(esc, argtypes)...),))
                all(r -> r.verdict == Terminates, reports)
            end
        end
    end
    error("@terminates expects a function call expression, e.g., @terminates f(::Int)")
end

function _annotation_to_type(expr)
    if expr isa Expr && expr.head === :(::)
        return expr.args[end]
    end
    return :Any
end
