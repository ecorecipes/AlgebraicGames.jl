@testset "Bridge 9 — epidemic externality decomposition" begin
    d = externality_decomposition(; β = 0.5, γ = 0.25, c_I = 1.0, c_u = 2.0, T = 50.0, Δt = 0.5)
    @test d.nash.converged && d.so.converged

    # Price of Anarchy ≥ 1: the uninternalised externality makes Nash welfare worse.
    @test d.poa >= 1.0 - 1.0e-6
    @test d.welfare_gap >= -1.0e-9

    # The externality λ_I − J_I is nonnegative: the planner values avoiding an
    # infection at least as much as the individual (who ignores onward transmission).
    @test all(d.externality .>= -1.0e-9)
    @test d.peak_externality > 0          # there genuinely is an externality
    @test d.mean_externality > 0

    # It vanishes as transmission → 0 (no onward-infection cost to internalise).
    d0 = externality_decomposition(; β = 0.01, γ = 0.25, c_I = 1.0, c_u = 2.0, T = 50.0, Δt = 0.5)
    @test d0.peak_externality < 0.25 * d.peak_externality
    @test d0.poa <= 1.001

    # Series lengths are consistent with the time grid.
    @test length(d.externality) == length(d.ts)
    @test length(d.control_gap) == length(d.ts) - 1
end
