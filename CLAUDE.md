# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## Project Overview

TerminationAnalyzer.jl is a Julia package for analyzing program termination. The project is in early development stages.

Reference material:
- `docs/COSTA.pdf`: Contains theoretical background on termination analysis
- `docs/BorrowChecker.jl/`: Reference implementation of a borrow checker in Julia, which may inform the use of Julia SSAIR

## Development Commands

### Testing
```bash
# Run all tests
julia --project=. -e 'using Pkg; Pkg.test()'

# Run tests with coverage
julia --project=. --code-coverage=user test/runtests.jl

# Interactive REPL with package loaded
julia --project=.
# Then: using TerminationAnalyzer
```

### Package Management
```bash
# Install/update dependencies
julia --project=. -e 'using Pkg; Pkg.instantiate()'

# Update dependencies
julia --project=. -e 'using Pkg; Pkg.update()'

# Add a new dependency
julia --project=. -e 'using Pkg; Pkg.add("PackageName")'
```

## Project Structure

- `src/TerminationAnalyzer.jl`: Main module file (currently empty, awaiting implementation)
- `test/runtests.jl`: Test suite entry point
- `Project.toml`: Package metadata and dependencies
- `docs/`: Reference materials and documentation

## Julia-Specific Conventions

- This package targets Julia 1.12
- Follow standard Julia naming conventions:
  - Types use PascalCase
  - Functions use snake_case
  - Modules use PascalCase
- Exported functions should be documented with docstrings
- Use `@testset` blocks to organize tests in `test/runtests.jl`
