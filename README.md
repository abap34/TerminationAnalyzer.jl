# TerminationAnalyzer

⚠️ This is a very unstable, just a proof of concept
 implementation by Claude helped by @abap34

[![Build Status](https://github.com/abap34/TerminationAnalyzer.jl/actions/workflows/CI.yml/badge.svg?branch=main)](https://github.com/abap34/TerminationAnalyzer.jl/actions/workflows/CI.yml?query=branch%3Amain)

PoC implementation of a termination analyzer for Julia programs, based on the techniques described in the paper [A termination analyzer for Java bytecode based on path-length](https://dl.acm.org/doi/10.1145/1709093.1709095). And implementation is inspired by the [BorrowChecker.jl](https://github.com/MilesCranmer/BorrowChecker.jl).


```julia
julia> function mul(n::Int, m::Int)
           s = 0
           i = 0
           while i < n
               j = 0
               while j < m
                   s += 1
                   j += 1
               end
               i += 1
           end
           return s
       end
mul (generic function with 1 method)

julia> function fibonacci(n::Int)
           n <= 1 && return n
           return fibonacci(n - 1) + fibonacci(n - 2)
       end
fibonacci (generic function with 1 method)

julia> function infloop(n::Int)
           while true
               n += 1
           end
       end
infloop (generic function with 1 method)

julia> analyze_termination(mul, (Int, Int))
1-element Vector{TerminationReport}:
   TERMINATES  mul(n::Int64, m::Int64) @ Main REPL[13]:1
    terminates because:
      - loop at block 2: variable increases toward a fixed bound (ranking: f(x) = %%-2 + -%%2)
      - loop at block 4: variable increases toward a fixed bound (ranking: f(x) = %%-3 + -%%8)
      - No recursive calls detected: function is non-recursive



julia> analyze_termination(fibonacci, (Int,))
1-element Vector{TerminationReport}:
   TERMINATES  fibonacci(n::Int64) @ Main REPL[14]:1
    terminates because:
      - recursive calls: arg2 strictly decreases in every call site



julia> analyze_termination(infloop, (Int,))
1-element Vector{TerminationReport}:
   MAY DIVERGE  infloop(n::Int64) @ Main REPL[15]:1
    could not prove termination:
      - loop at block 2: Could not synthesize ranking function for loop at block 2

```
