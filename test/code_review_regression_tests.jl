using Random
using EcologicalInterfaces: AbstractEcologicalAction, apply_action

@testset "Code review regressions (P0/P1 hardening)" begin
    @testset "OpenGames action feasibility, SPE & continuation" begin
        # Illegal action must NEVER pass equilibrium check even with high payoff
        d = decision("p1", [:A, :B])
        @test !is_game_equilibrium(d, Dict("p1" => _ -> :ILLEGAL);
                                   state=nothing,
                                   continuation=a -> a == :ILLEGAL ? 100.0 : 1.0)
        @test is_game_equilibrium(d, Dict("p1" => _ -> :A);
                                  state=nothing, continuation=a -> a == :A ? 2.0 : 1.0)
        @test_throws EquilibriumCheckError check_equilibrium(decision("p1", Symbol[]),
                                                             Dict("p1" => _ -> :A);
                                                             state=nothing)

        # Illegal action rejected in simultaneous_game
        pd = prisoners_dilemma()
        @test !is_game_equilibrium(pd, Dict("player1" => _ -> :D, "player2" => _ -> :D);
                                   state=(nothing, nothing)) == false
        g_sim = simultaneous_game(["p1", "p2"], [[:A, :B], [:A, :B]],
                                  (a, b) -> (a == :CHEAT ? 99.0 : 1.0, 1.0))
        @test !is_game_equilibrium(g_sim, Dict("p1" => _ -> :CHEAT, "p2" => _ -> :A);
                                   state=(nothing, nothing))

        # Off-path non-credible threat rejected under subgame_perfect=true
        seq_spe = sequential_game(; players=["leader", "follower"],
                                  action_spaces=[[:In, :Out], [:Fight, :Accommodate]],
                                  payoffs=(l, f) -> l == :Out ? (0.0, 2.0) :
                                                    (f == :Fight ? (-1.0, -1.0) :
                                                     (2.0, 1.0)),
                                  subgame_perfect=true)
        # Non-credible threat: leader chooses Out because follower threatens Fight if In
        threat = Dict("leader" => _ -> :Out, "follower" => _ -> :Fight)
        @test !is_game_equilibrium(seq_spe, threat; state=nothing)
        # Genuine SPE: leader chooses In, follower chooses Accommodate
        genuine_spe = Dict("leader" => _ -> :In, "follower" => _ -> :Accommodate)
        @test is_game_equilibrium(seq_spe, genuine_spe; state=nothing)
        # Play lens backward returns payoffs
        acts, back = seq_spe.play(genuine_spe).run(nothing)
        @test acts == (:In, :Accommodate)
        @test back(nothing) == (2.0, 1.0)
    end

    @testset "Genuine pushout, disjoint tensor & relabelling-invariant isomorphism" begin
        # Two SIR nets with identical interior compartment names [:S, :I, :R]
        g1 = open_game_net(sir_game(; β=0.5, γ=0.25); left=[:S], right=[:S])
        g2 = open_game_net(sir_game(; β=0.4, γ=0.20); left=[:S], right=[:S])

        # Pushout glues :S while keeping interior :I, :R disjoint (5 states, NOT 3!)
        gh = g1 ⋄ g2
        @test length(cospan_states(gh)) == 5
        @test gh.left == [:S] && gh.right == [:S]

        # Non-monic leg: h.left = [:a, :a] glued to g.right = [:x, :y] identifies :x ~ :y
        dg_l = DynamicGameNet([:x, :y, :z])
        dg_r = DynamicGameNet([:a, :b])
        cl = open_game_net(CostGameNet(dg_l); left=[:z], right=[:x, :y])
        cr = open_game_net(CostGameNet(dg_r); left=[:a, :a], right=[:b])
        glued = cl ⋄ cr
        @test length(cospan_states(glued)) == 3  # {x,y,a}, {z}, {b}

        # Disjoint union tensor: g1 ⊠ g1 MUST double state count from 3 to 6
        gt = g1 ⊠ g1
        @test length(cospan_states(gt)) == 6
        @test length(gt.left) == 2 && length(gt.right) == 2

        # Relabelling-invariant cospan_isomorphic: renaming interior states preserves iso
        r1 = open_game_net(relabel(sir_game(; β=0.5, γ=0.25), Dict(:I => :Inf, :R => :Rec));
                           left=[:S], right=[:S])
        @test cospan_isomorphic(g1, r1)
        # Different rates are NOT isomorphic
        @test !cospan_isomorphic(g1, g2)
    end

    @testset "MixedGames unit law on .net and ⊚ operator" begin
        leader, follower = stackelberg_morphisms(; λ=0.3, c_reg=2.0, social_value=0.5)
        stack = leader ⊚ follower
        @test stack.dom == leader.dom && stack.cod == follower.cod
        # Left unit law does NOT inject phantom :λ state into follower.net
        id_fol = identity_morphism(follower.dom) ⊚ follower
        @test sort(id_fol.net.dynamics.states) == sort(follower.net.dynamics.states)
        @test !(:λ in id_fol.net.dynamics.states)
    end

    @testset "Rewiring relabel preserves initial, observes & state costs" begin
        g = nash_npi_game()
        g.dynamics.initial[:S] = 0.98
        g.dynamics.initial[:I] = 0.02
        g.dynamics.initial[:R] = 0.0
        r = relabel(g, Dict(:S => :Sus, :I => :Inf, :R => :Rec))
        @test r.dynamics.initial[:Sus] ≈ 0.98
        @test r.dynamics.initial[:Inf] ≈ 0.02
        @test all(o -> o in (:Sus, :Inf, :Rec), r.dynamics.form.decisions[1].observes)
        state_targets = [c.target for c in r.costs if c.type == :linear_state]
        @test :Inf in state_targets && !(:I in state_targets)
        @test_throws InvalidGameNetError retarget_control(g, :nonexistent, :infection)
        @test_throws InvalidGameNetError retarget_control(g, :distancing, :nonexistent)
    end

    @testset "SEIR analytical HJB does not zero out J_E" begin
        g = EpiGameNet([:S, :E, :I, :R])
        add_transition!(g, :infection, 0.5, [:S, :I], [:E, :I])
        add_transition!(g, :progression, 0.2, [:E], [:I])
        add_transition!(g, :recovery, 0.25, [:I], [:R])
        add_player!(g, :ind)
        add_control!(g, :u, :ind, :infection; lb=0.0, ub=0.8, modifier=:complement)
        add_cost!(g, :inf_c, :ind, :linear_state, :I, 1.0)
        add_cost!(g, :ctrl_c, :ind, :quadratic_control, :u, 2.0)
        set_initial!(g, :S, 0.98)
        set_initial!(g, :E, 0.01)
        set_initial!(g, :I, 0.01)
        prob = to_mfg_problem(g; T=20.0, Δt=0.5, type=:nash, player=:ind)
        sol = solve_nash_mfg(prob; maxiter=80, tol=1e-4)
        # Exposed compartment E leads to costly I, so J_E(0) MUST be strictly positive!
        @test sol.J_traj[1][2] > 0.1
        @test maximum(u[1] for u in sol.u_traj) > 0.0
    end

    @testset "EthicalEpidemics PoA >= 1, stable tail & Quarantine welfare" begin
        for Rc in (2.0, 3.0, 4.0), cc in (0.05, 0.3, 0.8, 1.5, 2.5)
            gv = ComplianceGame(Vaccination(), Rc; compliance_cost=cc)
            wv = compliance_welfare(gv)
            @test wv.social_cost <= wv.nash_cost + 1e-10
            @test wv.price_of_anarchy >= 1.0 - 1e-10

            gi = ComplianceGame(Isolation(), Rc; compliance_cost=cc)
            wi = compliance_welfare(gi)
            @test wi.social_cost <= wi.nash_cost + 1e-10
        end
        # Stable tail for large maxsize (no 10^9 blowup)
        dist_large = averted_distribution(PoissonOffspring(2.0); maxsize=150, M=512)
        @test all(isfinite, dist_large)
        @test all(p -> 0.0 <= p <= 1.0, dist_large)
        # Quarantine compliance_welfare does not error or conflate with isolation
        gq = ComplianceGame(Quarantine(), 2.5; compliance_cost=0.1)
        wq = compliance_welfare(gq)
        @test isfinite(wq.nash_attack_rate) && isfinite(wq.social_attack_rate)
    end

    @testset "Mean-field residual, Arena equality, CoarseGrain defect & EcologicalInterfaces" begin
        # True fixed-point residual check under small damping
        res = mean_field_trace(x -> 0.5 * x + 1.0, 0.0; damping=0.05, tol=1e-6,
                               maxiter=5000)
        @test res.converged
        @test abs((0.5 * res.fixedpoint + 1.0) - res.fixedpoint) < 1e-6

        @test Arena([:S, :I], [:J]) == Arena([:S, :I], [:J])
        @test player_actions(GameForm(), :nobody) == Symbol[]

        # Seeded SEIRD Gillespie reproducibility
        eq = SEIRDContactEquation(0.25, 0.1, 2.0, 0.01, 0.01, 1.0, 10.0, 1.0, 20.0, 20.0,
                                  [0.2, 0.2, 1.0], [1.0, 1.0, 0.7])
        st = [1, 2, 3, 3, 5]
        P = [0.2, 0.2, 0.4, 0.0, 0.2]
        Ts = [0.5, 0.6, 0.2, 0.3, 0.8]
        r1 = AlgebraicGames.step_X_seird(eq, st, Ts, P, 1.0, 0.7, 30.0;
                                         rng=MersenneTwister(42))
        r2 = AlgebraicGames.step_X_seird(eq, st, Ts, P, 1.0, 0.7, 30.0;
                                         rng=MersenneTwister(42))
        @test r1 == r2

        # Coarsening defect vanishes on block-constant profunctor and is positive otherwise
        W_const = [0.8 0.8 0.2 0.2;
                   0.8 0.8 0.2 0.2;
                   0.2 0.2 0.6 0.6;
                   0.2 0.2 0.6 0.6]
        Pc = ProfunctorCoupling(4, W_const, fill(0.25, 4))
        @test coarsening_defect(Pc, [[1, 2], [3, 4]]) == 0.0
        W_pert = copy(W_const)
        W_pert[1, 1] += 0.2
        @test coarsening_defect(ProfunctorCoupling(4, W_pert, fill(0.25, 4)),
                                [[1, 2], [3, 4]]) > 0.0

        # Institution implements EcologicalInterfaces.AbstractEcologicalAction & apply_action
        m = strategic_vaccination_incorp()
        sub = vaccination_subsidy(; rate=0.5)
        @test sub isa AbstractEcologicalAction
        @test apply_action(m, sub).c_ν ≈ 0.5 .* m.c_ν
    end
end
