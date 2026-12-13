@testset "Ethical Epidemics" begin

    # ═══════════════════════════════════════════════════════════════
    # Offspring distributions
    # ═══════════════════════════════════════════════════════════════

    @testset "Offspring distributions" begin
        p = PoissonOffspring(2.5)
        @test mean_Rc(p) == 2.5
        @test pgf(p, 1.0) ≈ 1.0  # PGF at 1 = 1 always
        @test pgf(p, 0.0) ≈ exp(-2.5)

        nb = NegBinomialOffspring(2.5, 0.16)
        @test mean_Rc(nb) == 2.5
        @test pgf(nb, 1.0) ≈ 1.0
        @test pgf(nb, 0.0) ≈ (0.16 / (0.16 + 2.5))^0.16

        # Validation
        @test_throws ArgumentError PoissonOffspring(-1.0)
        @test_throws ArgumentError NegBinomialOffspring(2.0, -0.1)
        @test_throws ArgumentError NegBinomialOffspring(2.0, 0.0)
    end

    # ═══════════════════════════════════════════════════════════════
    # Attack rate
    # ═══════════════════════════════════════════════════════════════

    @testset "Attack rate" begin
        # Rc ≤ 1: no epidemic
        @test attack_rate(0.5) == 0.0
        @test attack_rate(1.0) == 0.0
        @test attack_rate(0.0) == 0.0

        # Rc > 1: non-trivial attack rate
        A_2 = attack_rate(2.0)
        @test 0.0 < A_2 < 1.0
        # Known: for Rc=2, A ≈ 0.7968
        @test A_2 ≈ 0.7968 atol = 0.001

        # Verify implicit equation: A = 1 - exp(-Rc*A)
        for Rc in [1.5, 2.0, 3.0, 5.0]
            A = attack_rate(Rc)
            @test A ≈ 1.0 - exp(-Rc * A) atol = 1.0e-10
        end

        # Monotonicity
        @test attack_rate(1.5) < attack_rate(2.0) < attack_rate(3.0)

        # High Rc → A → 1
        @test attack_rate(10.0) > 0.99
    end

    # ═══════════════════════════════════════════════════════════════
    # Epidemic probability
    # ═══════════════════════════════════════════════════════════════

    @testset "Epidemic probability" begin
        # Rc ≤ 1: no epidemic
        @test epidemic_probability(PoissonOffspring(0.5)) == 0.0
        @test epidemic_probability(PoissonOffspring(1.0)) == 0.0

        # Poisson Rc > 1
        P_p = epidemic_probability(PoissonOffspring(2.5))
        @test 0.0 < P_p < 1.0

        # NegBin: lower epidemic probability due to superspreading
        P_nb = epidemic_probability(NegBinomialOffspring(2.5, 0.16))
        @test 0.0 < P_nb < P_p  # NB always lower

        # Verify PGF fixed point: q = pgf(d, q), P = 1 - q
        for d in [PoissonOffspring(2.0), NegBinomialOffspring(2.0, 0.16)]
            P = epidemic_probability(d)
            q = 1.0 - P
            @test pgf(d, q) ≈ q atol = 1.0e-10
        end

        # Monotonicity in Rc
        @test epidemic_probability(PoissonOffspring(1.5)) <
            epidemic_probability(PoissonOffspring(2.5))
    end

    # ═══════════════════════════════════════════════════════════════
    # Final reproduction number
    # ═══════════════════════════════════════════════════════════════

    @testset "Final reproduction number" begin
        # Rc ≤ 1: R∞ = Rc (no epidemic, full susceptibility remains)
        @test final_reproduction_number(0.5) ≈ 0.5
        @test final_reproduction_number(1.0) ≈ 1.0

        # Rc > 1: R∞ < 1 (herd immunity)
        R_inf = final_reproduction_number(2.0)
        @test R_inf < 1.0
        @test R_inf > 0.0
    end

    # ═══════════════════════════════════════════════════════════════
    # Averted by isolation: F(Rc)
    # ═══════════════════════════════════════════════════════════════

    @testset "Averted by isolation F(Rc)" begin
        # Rc = 0
        @test averted_by_isolation(0.0) == 0.0

        # Rc < 1: F = Rc/(1-Rc)
        @test averted_by_isolation(0.5) ≈ 0.5 / 0.5 atol = 1.0e-10
        @test averted_by_isolation(0.8) ≈ 0.8 / 0.2 atol = 1.0e-10

        # Rc = 1: divergent
        @test averted_by_isolation(1.0) == Inf

        # Rc > 1: finite, uses R∞
        F_2 = averted_by_isolation(2.0)
        @test isfinite(F_2)
        @test F_2 > 0

        # Verify formula: F = R∞/(1-R∞) for Rc > 1
        for Rc in [1.5, 2.0, 3.0]
            R_inf = final_reproduction_number(Rc)
            expected = R_inf / (1.0 - R_inf)
            @test averted_by_isolation(Rc) ≈ expected atol = 1.0e-10
        end

        # F(Rc) is independent of offspring distribution (paper's key result)
        # — this is tested indirectly since averted_by_isolation takes only Rc

        # Non-monotonicity: F peaks near Rc=1 and decreases for large Rc
        @test averted_by_isolation(1.1) > averted_by_isolation(3.0)
        @test averted_by_isolation(1.1) > averted_by_isolation(0.5)
    end

    # ═══════════════════════════════════════════════════════════════
    # Averted by vaccination
    # ═══════════════════════════════════════════════════════════════

    @testset "Averted by vaccination" begin
        # Rc ≤ 1: no epidemic, A = 0
        r = averted_by_vaccination(0.5)
        @test r.total == 0.0
        @test r.direct == 0.0
        @test r.indirect == 0.0

        # Rc > 1: total ≥ 1 (key paper result)
        r2 = averted_by_vaccination(2.0)
        @test r2.total >= 1.0
        @test r2.direct ≈ attack_rate(2.0) atol = 1.0e-10
        @test r2.indirect ≈ attack_rate(2.0) * averted_by_isolation(2.0) atol = 1.0e-10
        @test r2.total ≈ r2.direct + r2.indirect atol = 1.0e-10

        # For Rc → 1+: total → 2 (paper's limit result)
        r_near = averted_by_vaccination(1.01)
        @test r_near.total > 1.5  # approaching 2

        # For large Rc: total ≈ 1 (mostly direct)
        r_large = averted_by_vaccination(10.0)
        @test r_large.total > 1.0
        @test r_large.direct / r_large.total > 0.9  # mostly direct benefit
    end

    # ═══════════════════════════════════════════════════════════════
    # Quarantine benefit
    # ═══════════════════════════════════════════════════════════════

    @testset "Quarantine benefit" begin
        d = PoissonOffspring(1.5)  # moderate Rc so quarantine matters
        P = epidemic_probability(d)

        # All quarantine: no epidemic
        b = quarantine_benefit(d, 5, 5)
        @test b.with_quarantine == 0.0
        @test b.reduction ≈ b.baseline atol = 1.0e-10

        # None quarantine: baseline
        b0 = quarantine_benefit(d, 5, 0)
        @test b0.reduction == 0.0
        @test b0.with_quarantine ≈ b0.baseline atol = 1.0e-10

        # One quarantines out of a few: measurable benefit
        b1 = quarantine_benefit(d, 5, 1)
        @test b1.reduction > 0
        @test b1.reduction < b1.baseline

        # Synergy: per-quarantiner benefit increases with more quarantiners
        # Use small M so overdetermination doesn't overwhelm everything
        b_few = quarantine_benefit(d, 10, 2)
        b_many = quarantine_benefit(d, 10, 8)
        @test b_many.per_quarantiner > b_few.per_quarantiner

        # Validation
        @test_throws ArgumentError quarantine_benefit(d, 5, 6)
        @test_throws ArgumentError quarantine_benefit(d, -1, 0)
    end

    # ═══════════════════════════════════════════════════════════════
    # Communal isolation benefit
    # ═══════════════════════════════════════════════════════════════

    @testset "Isolation benefit" begin
        Rc = 2.5

        # c = 0: no benefit
        b0 = isolation_benefit(Rc, 0.0)
        @test b0.total_averted_fraction == 0.0
        @test b0.attack_rate_with_isolation ≈ attack_rate(Rc) atol = 1.0e-10

        # c > 0: attack rate decreases
        b1 = isolation_benefit(Rc, 0.3)
        @test b1.attack_rate_with_isolation < attack_rate(Rc)
        @test b1.total_averted_fraction > 0

        # Synergy: per-isolator benefit increases with c
        b_low = isolation_benefit(Rc, 0.1)
        b_high = isolation_benefit(Rc, 0.5)
        @test b_high.per_isolator > b_low.per_isolator

        # At threshold c = 1 - 1/Rc: Rc_eff = 1, marginal → Inf
        c_thresh = 1.0 - 1.0 / Rc
        b_thresh = isolation_benefit(Rc, c_thresh)
        @test b_thresh.effective_Rc ≈ 1.0 atol = 1.0e-10

        # Beyond threshold: no epidemic
        b_beyond = isolation_benefit(Rc, c_thresh + 0.05)
        @test b_beyond.attack_rate_with_isolation == 0.0

        # Validation
        @test_throws ArgumentError isolation_benefit(Rc, -0.1)
        @test_throws ArgumentError isolation_benefit(Rc, 1.1)
    end

    # ═══════════════════════════════════════════════════════════════
    # Communal vaccination benefit
    # ═══════════════════════════════════════════════════════════════

    @testset "Vaccination benefit" begin
        Rc = 2.5

        # v = 0: no benefit
        b0 = vaccination_benefit(Rc, 0.0)
        @test b0.total_averted_fraction == 0.0
        @test b0.total_infected_fraction ≈ attack_rate(Rc) atol = 1.0e-10

        # v > 0: infections decrease
        b1 = vaccination_benefit(Rc, 0.3)
        @test b1.total_infected_fraction < attack_rate(Rc)
        @test b1.total_averted_fraction > 0

        # Marginal total > 1 below threshold (key paper result)
        b_low = vaccination_benefit(Rc, 0.1)
        @test b_low.marginal_total >= 1.0

        # At herd immunity threshold: v = 1 - 1/Rc, no more epidemic
        v_thresh = 1.0 - 1.0 / Rc
        b_thresh = vaccination_benefit(Rc, v_thresh)
        @test b_thresh.effective_Rc ≈ 1.0 atol = 1.0e-10

        # Beyond threshold
        b_beyond = vaccination_benefit(Rc, v_thresh + 0.05)
        @test b_beyond.total_infected_fraction == 0.0

        # Validation
        @test_throws ArgumentError vaccination_benefit(Rc, -0.1)
        @test_throws ArgumentError vaccination_benefit(Rc, 1.1)
    end

    # ═══════════════════════════════════════════════════════════════
    # Averted distribution (PGF recursion)
    # ═══════════════════════════════════════════════════════════════

    @testset "Averted distribution" begin
        # Rc ≤ 1 with psuc=1: unconditional total progeny minus 1
        # For Rc=0.5 Poisson: P(0 averted) = P(offspring=0) = exp(-0.5) ≈ 0.607
        dist_sub = averted_distribution(PoissonOffspring(0.5); maxsize = 20, M = 512)
        @test dist_sub[1] ≈ exp(-0.5) atol = 0.02  # P(0 averted)
        @test sum(dist_sub) > 0.95  # most mass captured

        # Rc > 1: AlgebraicGames-001 — proper (non-defective) distribution with escape probability 1 - A(Rc)
        dist_p = averted_distribution(PoissonOffspring(2.0); maxsize = 150, M = 512)
        @test all(dist_p .>= -1.0e-10)  # non-negative
        @test sum(dist_p) ≈ 1.0 atol = 1.0e-6
        mean_averted = sum((s - 1) * dist_p[s] for s in eachindex(dist_p))
        @test mean_averted ≈ averted_by_isolation(2.0) atol = 1.0e-5
        @test mean_averted ≈ 0.684567 atol = 1.0e-4

        # NB distribution: heavier tail (more mass at 0 averted) and still proper
        dist_nb = averted_distribution(NegBinomialOffspring(2.0, 0.16); maxsize = 150, M = 512)
        @test sum(dist_nb) ≈ 1.0 atol = 1.0e-3
        @test dist_nb[1] > dist_p[1]  # more probability of 0 averted with NB
    end

    # ═══════════════════════════════════════════════════════════════
    # Compliance game
    # ═══════════════════════════════════════════════════════════════

    @testset "Compliance game" begin
        # Isolation game: Nash = 0 (no private benefit)
        g_iso = ComplianceGame(Isolation(), 2.5; compliance_cost = 0.1)
        @test nash_compliance(g_iso) == 0.0
        @test social_compliance(g_iso) > 0.0  # social optimum isolates

        # Vaccination game: Nash > 0 (private benefit from avoiding infection)
        g_vax = ComplianceGame(Vaccination(), 2.5; compliance_cost = 0.1)
        cn = nash_compliance(g_vax)
        cs = social_compliance(g_vax)
        @test cn > 0.0  # some vaccinate at Nash
        @test cs >= cn   # social optimum vaccinates at least as much

        # High compliance cost: no one vaccinates
        g_expensive = ComplianceGame(Vaccination(), 2.5; compliance_cost = 2.0)
        @test nash_compliance(g_expensive) == 0.0

        # Welfare metrics
        w = compliance_welfare(g_vax)
        @test w.price_of_anarchy >= 1.0
        @test 0.0 <= w.nash <= 1.0
        @test 0.0 <= w.social <= 1.0
        @test w.nash_cost >= w.social_cost - 1.0e-10

        # Rc ≤ 1: no game to play
        g_sub = ComplianceGame(Vaccination(), 0.8; compliance_cost = 0.1)
        @test nash_compliance(g_sub) == 0.0
        @test social_compliance(g_sub) == 0.0
    end

    # ═══════════════════════════════════════════════════════════════
    # Cross-validation: mathematical invariants
    # ═══════════════════════════════════════════════════════════════

    @testset "Mathematical invariants" begin
        # For all Rc > 1: total averted by vaccination ≥ 1
        for Rc in [1.01, 1.1, 1.5, 2.0, 3.0, 5.0, 10.0]
            @test averted_by_vaccination(Rc).total >= 1.0 - 1.0e-10
        end

        # F(Rc) is symmetric about Rc=1 in the sense that
        # F(Rc) for Rc<1 uses Rc/(1-Rc) and for Rc>1 uses R∞/(1-R∞)
        # Both formulas give the same value at Rc=1-ε and Rc=1+ε for small ε? No.
        # But F should be large near Rc=1 from both sides
        @test averted_by_isolation(0.99) > 50.0  # Rc/(1-Rc) = 99
        # Note: Rc=1.01 should also be large
        @test averted_by_isolation(1.01) > 50.0

        # Attack rate: A(Rc) + (1-A(Rc)) = 1 (trivially true)
        # More useful: A(Rc) is the unique positive root of A = 1-exp(-Rc*A) for Rc > 1
        for Rc in [1.5, 2.0, 3.0]
            A = attack_rate(Rc)
            @test abs(A - (1.0 - exp(-Rc * A))) < 1.0e-10
        end

        # Vaccination benefit decomposition: total = direct + indirect
        for Rc in [1.5, 2.5, 4.0]
            r = averted_by_vaccination(Rc)
            @test r.total ≈ r.direct + r.indirect atol = 1.0e-10
        end
    end
end
