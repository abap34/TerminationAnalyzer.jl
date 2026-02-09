using TerminationAnalyzer

if "--debug" in ARGS
    set_debug!(true)
end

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

function nested_loops(n::Int, m::Int)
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

function factorial(n::Int)
    n <= 1 && return 1
    return n * factorial(n - 1)
end

function fibonacci(n::Int)
    n <= 1 && return n
    return fibonacci(n - 1) + fibonacci(n - 2)
end

mutable struct ListNode
    value::Int
    next::Union{Nothing,ListNode}
end

function list_length(node::Union{Nothing,ListNode})
    len = 0
    while node !== nothing
        len += 1
        node = node.next
    end
    return len
end

function list_sum(node::Union{Nothing,ListNode})
    s = 0
    while node !== nothing
        s += node.value
        node = node.next
    end
    return s
end

function infinite_loop()
    while true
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


cio = IOContext(stdout, :color => true)

println(cio, "\e[1m", "=" ^ 60, "\e[0m")
println(cio, "\e[1m  TerminationAnalyzer Demo\e[0m")
println(cio, "\e[1m", "=" ^ 60, "\e[0m")

test_cases = [
    # (function, arg types, label)
    (count_down,    (Int,),         "count_down(n::Int)"),
    (count_up,      (Int,),         "count_up(n::Int)"),
    (nested_loops,  (Int, Int),     "nested_loops(n::Int, m::Int)"),
    (factorial,     (Int,),         "factorial(n::Int)"),
    (fibonacci,     (Int,),         "fibonacci(n::Int)"),
    (list_length,   (Union{Nothing,ListNode},),  "list_length(node)"),
    (list_sum,      (Union{Nothing,ListNode},),  "list_sum(node)"),
    (infinite_loop, (),             "infinite_loop()"),
    (collatz,       (Int,),         "collatz(n::Int)"),
]

for (f, types, label) in test_cases
    println(cio)
    println(cio, "\e[1m--- $label ---\e[0m")
    try
        reports = analyze_termination(f, types)
        for r in reports
            show(cio, r)
        end
    catch e
        printstyled(cio, "  ERROR: $e\n"; color=:red)
        for (exc, bt) in current_exceptions()
            showerror(cio, exc, bt)
            println(cio)
        end
    end
end
