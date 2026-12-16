using AlgebraicGames
using Test

@testset "AlgebraicGames.jl" begin
    include("test_aqua.jl")
    include("test_jet.jl")

    @testset "Lenses" begin
        # Identity lens
        id = identity_lens()
        y, back = id.run(42)
        @test y == 42
        @test back(10) == 10

        # Pure lens (independent forward/backward)
        l = pure_lens(x -> x + 1, r -> r * 2)
        y, back = l.run(5)
        @test y == 6
        @test back(3) == 6

        # Stateful lens (backward depends on forward input)
        l = stateful_lens(x -> x^2, (x, r) -> x + r)
        y, back = l.run(3)
        @test y == 9
        @test back(1) == 4  # 3 + 1

        # Sequential composition
        l1 = pure_lens(x -> x + 1, r -> r * 2)
        l2 = pure_lens(x -> x * 3, r -> r - 1)
        l12 = compose_seq(l1, l2)
        y, back = l12.run(5)
        @test y == 18  # (5+1)*3
        @test back(10) == 18  # (10-1)*2

        # Parallel composition
        la = pure_lens(x -> x + 1, identity)
        lb = pure_lens(x -> x * 2, identity)
        lab = compose_par(la, lb)
        y, back = lab.run((5, 3))
        @test y == (6, 6)
        @test back((10, 20)) == (10, 20)

        # Payoff lens
        pl = payoff_lens(x -> x * 10)
        y, back = pl.run(5)
        @test y === nothing
        @test back(nothing) == 50
    end

    @testset "Prisoner's Dilemma" begin
        pd = prisoners_dilemma()

        # (D, D) is Nash equilibrium
        strat_dd = Dict("player1" => _ -> :D, "player2" => _ -> :D)
        @test is_game_equilibrium(pd, strat_dd; state = (nothing, nothing))

        # (C, C) is NOT Nash equilibrium
        strat_cc = Dict("player1" => _ -> :C, "player2" => _ -> :C)
        @test !is_game_equilibrium(pd, strat_cc; state = (nothing, nothing))

        # (C, D) is NOT Nash equilibrium
        strat_cd = Dict("player1" => _ -> :C, "player2" => _ -> :D)
        @test !is_game_equilibrium(pd, strat_cd; state = (nothing, nothing))

        # Check payoffs
        diags = check_equilibrium(pd, strat_dd; state = (nothing, nothing))
        @test length(diags) == 2
        @test diags[1].current_payoff == 1.0  # P=1
        @test diags[2].current_payoff == 1.0
    end

    @testset "Coordination Game" begin
        cg = coordination_game()

        # (A, A) is Nash equilibrium
        strat_aa = Dict("player1" => _ -> :A, "player2" => _ -> :A)
        @test is_game_equilibrium(cg, strat_aa; state = (nothing, nothing))

        # (B, B) is Nash equilibrium
        strat_bb = Dict("player1" => _ -> :B, "player2" => _ -> :B)
        @test is_game_equilibrium(cg, strat_bb; state = (nothing, nothing))

        # (A, B) is NOT Nash equilibrium
        strat_ab = Dict("player1" => _ -> :A, "player2" => _ -> :B)
        @test !is_game_equilibrium(cg, strat_ab; state = (nothing, nothing))
    end

    @testset "Trust Game" begin
        tg = trust_game(; endowment = 10.0, multiplier = 3.0, granularity = 1.0)

        # SPE: investor sends 0, trustee returns 0
        strat_spe = Dict(
            "investor" => _ -> 0.0,
            "trustee" => _ -> 0.0
        )
        @test is_game_equilibrium(tg, strat_spe; state = nothing)

        # Cooperative: investor sends 10, trustee returns 10
        # This is NOT an equilibrium (trustee wants to keep everything)
        strat_coop = Dict(
            "investor" => _ -> 10.0,
            "trustee" => _ -> 10.0
        )
        @test !is_game_equilibrium(tg, strat_coop; state = nothing)
    end

    @testset "SIR NPI Nash MFG" begin
        # Small problem for testing
        prob = sir_npi_nash(; T = 50.0, Δt = 0.5)
        sol = solve_nash_mfg(prob; maxiter = 100, tol = 1.0e-3)

        @test sol.converged
        @test sol.cost > 0
        # Infected should decrease over time (eventually)
        @test sol.m_traj[end][2] < sol.m_traj[1][2]  # I(T) < I(0) ... may not hold, check peak
        # Peak infected should be less than uncontrolled
        peak_I = maximum(m[2] for m in sol.m_traj)
        @test peak_I < 0.5  # With distancing, peak should be controlled
        # Control should be non-negative
        @test all(u[1] >= -1.0e-10 for u in sol.u_traj)
    end

    @testset "SIR NPI Social Optimum" begin
        nash_prob = sir_npi_nash(; T = 50.0, Δt = 0.5)
        so_prob = sir_npi_social_optimum(; T = 50.0, Δt = 0.5)

        nash_sol = solve_nash_mfg(nash_prob; maxiter = 100, tol = 1.0e-3)
        so_sol = solve_social_optimum(so_prob; maxiter = 100, tol = 1.0e-3)

        @test nash_sol.converged
        @test so_sol.converged

        # Social optimum should have lower cost (PoA >= 1)
        metrics = welfare_metrics(; nash = nash_sol, social_optimum = so_sol)
        @test metrics.PoA >= 1.0 - 1.0e-6
    end

    @testset "MFG as Lens" begin
        prob = sir_npi_nash(; T = 10.0, Δt = 0.5)
        sol = solve_nash_mfg(prob; maxiter = 50, tol = 1.0e-3)
        lens = mfg_as_lens(prob, sol.u_traj)

        # Run forward
        m_final, back = lens.run(prob.m0)
        @test length(m_final) == 3
        @test sum(m_final) ≈ 1.0 atol = 0.01  # S + I + R ≈ 1

        # Run backward
        J0 = back(prob.J_terminal)
        @test length(J0) == 3

        # Sequential composition of two MFG lenses should work
        l2 = compose_seq(lens, lens)
        m_final2, back2 = l2.run(prob.m0)
        @test length(m_final2) == 3
    end

    @testset "Composition operators" begin
        # Test that sequential composition of open games works
        p1 = decision("p1", [:A, :B])
        p2 = decision("p2", [:X, :Y])
        g = compose_sequential(p1, p2)
        @test length(g.players) == 2
        @test "p1" in g.players
        @test "p2" in g.players

        # Test that parallel composition works
        g2 = compose_parallel(p1, p2)
        @test length(g2.players) == 2
    end

    include("category_laws_tests.jl")

    include("regression_tests.jl")

    # Pure-Julia FBSDE equation unit tests always run; Lux/Enzyme training tests are
    # gated inside fbsde_tests.jl via AG_TEST_FBSDE=true.
    include("fbsde_tests.jl")

    include("ethical_tests.jl")

    include("strategic_vaccination_tests.jl")

    include("categorical_constructions_tests.jl")

    include("mixed_games_tests.jl")

    include("fixedpoint_tests.jl")
    include("externality_tests.jl")
    include("coarsegrain_tests.jl")
    include("institutions_tests.jl")
    include("rewiring_tests.jl")
    include("observation_tests.jl")
    include("code_review_regression_tests.jl")
    include("test_p2_gaps.jl")
end  # @testset "AlgebraicGames.jl"
