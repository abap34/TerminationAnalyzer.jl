using TerminationAnalyzer
using Test

# ============================================================================
# Test helper functions
# ============================================================================

"""Test that a function is analyzed as terminating."""
function assert_terminates(@nospecialize(f), argtypes::Tuple; msg="")
    reports = analyze_termination(f, argtypes)
    @test !isempty(reports)
    for report in reports
        @test report.verdict == Terminates
    end
end

"""Test that a function is analyzed as may-diverge or unknown."""
function assert_may_diverge(@nospecialize(f), argtypes::Tuple; msg="")
    reports = analyze_termination(f, argtypes)
    @test !isempty(reports)
    any_non_term = any(r -> r.verdict != Terminates, reports)
    @test any_non_term
end

# ============================================================================
# Test functions: Simple loops
# ============================================================================

function count_down(n::Int)
    while n > 0
        n -= 1
    end
    return n
end

function count_up(n::Int)
    i = 0
    while i < n
        i += 1
    end
    return i
end

function sum_to_n(n::Int)
    s = 0
    i = 1
    while i <= n
        s += i
        i += 1
    end
    return s
end

function nested_loops(n::Int, m::Int)
    total = 0
    i = 0
    while i < n
        j = 0
        while j < m
            total += 1
            j += 1
        end
        i += 1
    end
    return total
end

# ============================================================================
# Test functions: Recursion
# ============================================================================

function factorial(n::Int)
    n <= 1 && return 1
    return n * factorial(n - 1)
end

function fibonacci(n::Int)
    n <= 1 && return n
    return fibonacci(n - 1) + fibonacci(n - 2)
end

function gcd_rec(a::Int, b::Int)
    b == 0 && return a
    return gcd_rec(b, a % b)
end

function ackermann(m::Int, n::Int)
    m == 0 && return n + 1
    n == 0 && return ackermann(m - 1, 1)
    return ackermann(m - 1, ackermann(m, n - 1))
end

# ============================================================================
# Test functions: Non-terminating / Unknown
# ============================================================================

function infinite_loop()
    while true
        # do nothing
    end
end

function collatz(n::Int)
    while n != 1
        if n % 2 == 0
            n = n ÷ 2
        else
            n = 3n + 1
        end
    end
    return n
end

# ============================================================================
# Test functions: No loops, no recursion (trivially terminates)
# ============================================================================

function add(a::Int, b::Int)
    return a + b
end

function identity_fn(x::Int)
    return x
end

# ============================================================================
# Test suites
# ============================================================================

@testset "TerminationAnalyzer.jl" begin
    @testset "IR Acquisition" begin
        tt = Tuple{typeof(count_down), Int}
        irs = TerminationAnalyzer.obtain_ir(tt)
        @test !isempty(irs)
        @test irs[1] isa Core.Compiler.IRCode
    end

    @testset "Loop Detection" begin
        tt = Tuple{typeof(count_down), Int}
        irs = TerminationAnalyzer.obtain_ir(tt)
        ir = irs[1]
        loops = TerminationAnalyzer.detect_loops(ir)
        @test !isempty(loops)
        @test loops[1].header >= 1

        # Nested loops should detect 2 loops
        tt_nested = Tuple{typeof(nested_loops), Int, Int}
        irs_nested = TerminationAnalyzer.obtain_ir(tt_nested)
        if !isempty(irs_nested)
            loops_nested = TerminationAnalyzer.detect_loops(irs_nested[1])
            @test length(loops_nested) >= 2
        end
    end

    @testset "Size Analysis" begin
        tt = Tuple{typeof(count_down), Int}
        irs = TerminationAnalyzer.obtain_ir(tt)
        ir = irs[1]
        sizes = TerminationAnalyzer.analyze_sizes(ir)
        @test length(sizes) == TerminationAnalyzer.nstmts(ir)
    end

    @testset "Simple Terminating Loops" begin
        @testset "count_down" begin
            assert_terminates(count_down, (Int,))
        end

        @testset "count_up" begin
            assert_terminates(count_up, (Int,))
        end

        @testset "sum_to_n" begin
            assert_terminates(sum_to_n, (Int,))
        end
    end

    @testset "Nested Loops" begin
        @testset "nested_loops" begin
            assert_terminates(nested_loops, (Int, Int))
        end
    end

    @testset "Recursive Functions" begin
        @testset "factorial" begin
            assert_terminates(factorial, (Int,))
        end

        @testset "fibonacci" begin
            assert_terminates(fibonacci, (Int,))
        end
    end

    @testset "Trivially Terminating (no loops/recursion)" begin
        @testset "add" begin
            assert_terminates(add, (Int, Int))
        end

        @testset "identity" begin
            assert_terminates(identity_fn, (Int,))
        end
    end

    @testset "Non-terminating / Unknown" begin
        @testset "infinite_loop" begin
            # This should be detected as non-terminating or unknown
            reports = analyze_termination(infinite_loop, ())
            @test !isempty(reports)
            @test reports[1].verdict != Terminates
        end

        @testset "collatz" begin
            # Collatz conjecture is open; should be unknown
            assert_may_diverge(collatz, (Int,))
        end
    end

    @testset "Report Display" begin
        reports = analyze_termination(count_down, (Int,))
        @test !isempty(reports)
        # Test that show doesn't error
        buf = IOBuffer()
        show(buf, reports[1])
        output = String(take!(buf))
        @test occursin("Termination Analysis", output)
    end
end
