# loops.jl -- Natural loop detection from Julia SSA IR CFG
#
# Identifies natural loops by finding back edges in the dominator tree,
# then computing the set of basic blocks belonging to each loop.
# This follows the standard compiler technique (Aho, Lam, Sethi, Ullman §9.6).

# ---------------------------------------------------------------------------
# Dominator computation
# ---------------------------------------------------------------------------

"""
    compute_dominators(ir::CC.IRCode) -> Vector{BitSet}

Compute the dominator sets for each basic block using the iterative algorithm.
`doms[b]` is the set of blocks that dominate block `b`.
"""
function compute_dominators(ir::CC.IRCode)::Vector{BitSet}
    nb = nblocks(ir)
    nb == 0 && return BitSet[]

    # Initialize: entry block dominated only by itself; all others by all blocks
    all_blocks = BitSet(1:nb)
    doms = Vector{BitSet}(undef, nb)
    doms[1] = BitSet([1])
    for b in 2:nb
        doms[b] = copy(all_blocks)
    end

    # Iterative fixpoint
    changed = true
    while changed
        changed = false
        for b in 2:nb
            preds = block_preds(ir, b)
            if isempty(preds)
                new_dom = BitSet([b])
            else
                new_dom = copy(all_blocks)
                for p in preds
                    intersect!(new_dom, doms[p])
                end
                push!(new_dom, b)
            end
            if new_dom != doms[b]
                doms[b] = new_dom
                changed = true
            end
        end
    end
    return doms
end

"""
    compute_idom(ir::CC.IRCode) -> Vector{Int}

Compute the immediate dominator for each basic block.
`idom[b]` is the immediate dominator of block `b`.
`idom[1] == 0` (entry has no dominator).
"""
function compute_idom(ir::CC.IRCode)::Vector{Int}
    doms = compute_dominators(ir)
    nb = nblocks(ir)
    idom = zeros(Int, nb)
    for b in 1:nb
        # idom(b) = the dominator of b (other than b itself) that is dominated
        # by all other dominators of b.
        strict_doms = setdiff(doms[b], BitSet([b]))
        if isempty(strict_doms)
            idom[b] = 0
            continue
        end
        # The immediate dominator is the one with the largest dominator set
        # among the strict dominators (closest to b in the dominator tree).
        best = 0
        best_size = -1
        for d in strict_doms
            sz = length(doms[d])
            if sz > best_size
                best = d
                best_size = sz
            end
        end
        idom[b] = best
    end
    return idom
end

# ---------------------------------------------------------------------------
# Natural loop detection
# ---------------------------------------------------------------------------

"""
    NaturalLoop

Represents a natural loop in the CFG.

Fields:
- `header::Int` -- The loop header block (target of the back edge).
- `blocks::BitSet` -- The set of basic blocks forming the loop body.
- `back_edges::Vector{Tuple{Int,Int}}` -- Back edges `(tail, header)`.
- `exits::Vector{Int}` -- Blocks with successors outside the loop.
- `depth::Int` -- Nesting depth (1 = outermost).
"""
struct NaturalLoop
    header::Int
    blocks::BitSet
    back_edges::Vector{Tuple{Int,Int}}
    exits::Vector{Int}
    depth::Int
end

"""
    detect_loops(ir::CC.IRCode) -> Vector{NaturalLoop}

Detect all natural loops in the CFG of the given IRCode.

A natural loop is defined by a back edge `(tail → header)` where `header`
dominates `tail`. The loop body consists of all blocks from which `tail`
can be reached without going through `header`.

Returns loops sorted by descending block count (outermost first),
with nesting depths assigned.
"""
function detect_loops(ir::CC.IRCode)::Vector{NaturalLoop}
    nb = nblocks(ir)
    nb == 0 && return NaturalLoop[]

    doms = compute_dominators(ir)

    # Step 1: Find back edges
    back_edges = Tuple{Int,Int}[]
    for b in 1:nb
        for s in block_succs(ir, b)
            # s dominates b => (b → s) is a back edge
            if s in doms[b]
                push!(back_edges, (b, s))
            end
        end
    end

    isempty(back_edges) && return NaturalLoop[]

    # Step 2: Group back edges by header
    header_edges = Dict{Int,Vector{Int}}()  # header => [tail blocks]
    for (tail, header) in back_edges
        tails = get!(Vector{Int}, header_edges, header)
        push!(tails, tail)
    end

    # Step 3: For each header, compute loop body via reverse reachability
    raw_loops = NaturalLoop[]
    for (header, tails) in header_edges
        body = BitSet([header])
        worklist = Int[]
        for t in tails
            if !(t in body)
                push!(body, t)
                push!(worklist, t)
            end
        end
        # Backward reachability from tails to header
        while !isempty(worklist)
            n = pop!(worklist)
            for p in block_preds(ir, n)
                if !(p in body)
                    push!(body, p)
                    push!(worklist, p)
                end
            end
        end

        # Identify exit blocks
        exits = Int[]
        for b in body
            for s in block_succs(ir, b)
                if !(s in body)
                    push!(exits, b)
                    break
                end
            end
        end

        edges = [(t, header) for t in tails]
        push!(raw_loops, NaturalLoop(header, body, edges, exits, 0))
    end

    # Step 4: Sort by size (descending) and assign nesting depth
    sort!(raw_loops; by = l -> length(l.blocks), rev = true)
    loops = NaturalLoop[]
    for loop in raw_loops
        depth = 1
        for other in loops
            # If this loop is strictly contained within `other`, increment depth
            if issubset(loop.blocks, other.blocks) && loop.header != other.header
                depth = max(depth, other.depth + 1)
            end
        end
        push!(loops, NaturalLoop(
            loop.header, loop.blocks, loop.back_edges, loop.exits, depth
        ))
    end

    return loops
end

"""
    loop_induction_vars(ir::CC.IRCode, loop::NaturalLoop) -> Vector{Int}

Identify candidate induction variables for a loop.

An induction variable is a PhiNode in the loop header whose value changes
monotonically across the back edge. We look for integer-typed PhiNode SSA
values in the header block that receive an update from within the loop.
"""
function loop_induction_vars(ir::CC.IRCode, loop::NaturalLoop)::Vector{Int}
    candidates = Int[]
    header_range = block_stmts(ir, loop.header)

    @ta_debug "[loop_induction_vars] header=$(loop.header) header_range=$header_range"

    for idx in header_range
        stmt = stmt_at(ir, idx)
        stmt isa Core.PhiNode || continue

        # Check that the result type is an integer type
        T = type_at(ir, idx)
        Tw = CC.widenconst(T)
        @ta_debug "[loop_induction_vars] phi idx=$idx type=$T widenconst=$Tw edges=$(stmt.edges)"
        (Tw isa Type && Tw <: Integer) || continue

        # Check that at least one incoming value comes from within the loop
        # (via a back edge) and is itself an SSA value
        edges = stmt.edges
        values = stmt.values
        has_loop_input = false
        has_init_input = false
        for k in 1:length(edges)
            isassigned(values, k) || continue
            edge_val = Int(edges[k])
            # Try interpreting as block number directly first
            edge_bb = _edge_to_block(ir, edge_val)
            @ta_debug "[loop_induction_vars]   k=$k edge_val=$edge_val -> block=$edge_bb value=$(values[k]) in_loop=$(edge_bb in loop.blocks) is_header=$(edge_bb == loop.header)"
            if edge_bb in loop.blocks && edge_bb != loop.header
                v = values[k]
                if v isa Core.SSAValue
                    has_loop_input = true
                end
            else
                has_init_input = true
            end
        end

        @ta_debug "[loop_induction_vars]   has_loop_input=$has_loop_input has_init_input=$has_init_input"
        if has_loop_input && has_init_input
            push!(candidates, idx)
        end
    end

    return candidates
end

"""
    loop_structural_vars(ir::CC.IRCode, loop::NaturalLoop) -> Vector{Int}

Identify PhiNodes in the loop header whose type admits a PathLength size measure
(i.e., recursive data structures like linked lists, trees, etc.).

These are candidates for path-length–based termination proofs: if the loop body
always moves to a "smaller" sub-structure via getfield on a self-referential
field, the path-length strictly decreases on each iteration.
"""
function loop_structural_vars(ir::CC.IRCode, loop::NaturalLoop)::Vector{Int}
    candidates = Int[]
    header_range = block_stmts(ir, loop.header)

    for idx in header_range
        stmt = stmt_at(ir, idx)
        stmt isa Core.PhiNode || continue

        T = type_at(ir, idx)
        Tw = CC.widenconst(T)
        measure = size_measure_for(Tw)
        measure == PathLength || continue

        edges = stmt.edges
        values = stmt.values
        has_loop_input = false
        has_init_input = false
        for k in 1:length(edges)
            isassigned(values, k) || continue
            edge_bb = _edge_to_block(ir, Int(edges[k]))
            if edge_bb in loop.blocks && edge_bb != loop.header
                has_loop_input = true
            else
                has_init_input = true
            end
        end

        if has_loop_input && has_init_input
            push!(candidates, idx)
        end
    end

    return candidates
end

# _stmt_to_block is defined in ir.jl
