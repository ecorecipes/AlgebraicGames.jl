@testset "Bridge 4 — compositional policy institutions" begin
    m = strategic_vaccination_incorp()

    # Each lever changes exactly its intended incentive parameter.
    @test apply_institution(vaccination_subsidy(; rate = 0.5), m).c_ν ≈ 0.5 .* m.c_ν
    @test all(apply_institution(distancing_guideline(; level = 0.6), m).λS .== 0.6)
    @test apply_institution(information_campaign(; factor = 1.25), m).c_I ≈ 1.25 .* m.c_I

    # Targeting: only the named groups change.
    sub1 = apply_institution(vaccination_subsidy(; rate = 0.5, groups = [1]), m)
    @test sub1.c_ν[1] ≈ 0.5 * m.c_ν[1]
    @test sub1.c_ν[2:end] ≈ m.c_ν[2:end]

    # Institutions compose associatively via Catlab.⋅ / compose_institutions.
    i1 = vaccination_subsidy(; rate = 0.3)
    i2 = information_campaign(; factor = 1.2)
    i3 = distancing_guideline(; level = 0.5)
    left = apply_institution((i1 ⋅ i2) ⋅ i3, m)
    right = apply_institution(i1 ⋅ (i2 ⋅ i3), m)
    @test left.c_ν ≈ right.c_ν
    @test left.c_I ≈ right.c_I
    @test left.λS ≈ right.λS

    # Identity institution is a unit.
    @test apply_institution(identity_institution ⋅ i1, m).c_ν ≈ apply_institution(i1, m).c_ν
    @test apply_institution(i1 ⋅ identity_institution, m).c_ν ≈ apply_institution(i1, m).c_ν

    # Welfare effect (one solve): a vaccination subsidy lowers c_ν, so agents
    # vaccinate for LONGER (the bang-bang jump time moves later).
    base = strategic_vaccination_single()
    subsidised = apply_institution(vaccination_subsidy(; rate = 0.9), base)
    sb = solve_strategic_vaccination(base; T = 80.0, Δt = 0.2, damping = 0.5)
    ss = solve_strategic_vaccination(subsidised; T = 80.0, Δt = 0.2, damping = 0.5)
    @test sb.converged && ss.converged
    @test sv_jump_time(ss, 1) > sv_jump_time(sb, 1)
end
