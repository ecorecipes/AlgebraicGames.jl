@testset "Bridge 5 — network→graphon coarse-graining" begin
    # A fine 6-group coupling, partitioned into 3 blocks of 2.
    K = 6
    w = [0.1 + 0.01 * (k + l) for k in 1:K, l in 1:K]
    m = [0.1, 0.3, 0.2, 0.2, 0.15, 0.05]
    P = ProfunctorCoupling(K, w, m)
    blocks = [[1, 2], [3, 4], [5, 6]]
    cg = coarse_grain(P, blocks)

    @test cg.K == 3
    @test cg.m ≈ [sum(m[B]) for B in blocks]          # block masses
    @test sum(cg.m) ≈ sum(m)                          # total mass preserved

    # CONSISTENCY: for a block-constant feature, the block-summed fine pressure
    # equals the coarse pressure exactly (the coend respects coarse-graining).
    cvals = [2.0, -1.0, 0.5]                           # one value per block
    feat = [cvals[findfirst(B -> l in B, blocks)] for l in 1:K]
    Zf = coend(P, feat)
    Zc = coend(cg, block_feature(feat, blocks, m))
    for (b, B) in enumerate(blocks)
        @test sum(m[k] * Zf[k] for k in B) ≈ cg.m[b] * Zc[b] atol = 1.0e-12
    end
    # ... and the TOTAL weighted pressure is preserved.
    @test sum(m[k] * Zf[k] for k in 1:K) ≈ sum(cg.m[b] * Zc[b] for b in 1:3) atol = 1.0e-12

    # SBM recovery: a block-structured matrix coarse-grains back to its parameters.
    a, b = 0.8, 0.2
    blk(i) = (i - 1) ÷ 2 + 1
    wsbm = [blk(i) == blk(j) ? a : b for i in 1:K, j in 1:K]
    csbm = coarse_grain(ProfunctorCoupling(K, wsbm, fill(1 / K, K)), blocks)
    for B in 1:3, C in 1:3
        @test csbm.w[B, C] ≈ (B == C ? a : b) atol = 1.0e-12
    end

    # network_to_graphon wraps a contact matrix with uniform measure.
    g = network_to_graphon(wsbm, blocks)
    @test g.K == 3 && g.m ≈ fill(1 / 3, 3)
end
