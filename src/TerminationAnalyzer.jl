module TerminationAnalyzer

# IR acquisition and accessor utilities
include("ir.jl")

# Natural loop detection via dominator analysis
include("loops.jl")

# Size analysis via abstract compilation
include("size_analysis.jl")

# Linear constraint solver for ranking function synthesis
include("constraint_solver.jl")

# Ranking function synthesis for loop termination
include("ranking.jl")

# Recursion termination analysis
include("recursion.jl")

# Top-level analyzer orchestration
include("analyzer.jl")

# Public API
export analyze_termination,
       @terminates,
       TerminationReport,
       TerminationVerdict,
       Terminates,
       MayDiverge,
       NonTerminating,
       set_debug!

end # module TerminationAnalyzer
