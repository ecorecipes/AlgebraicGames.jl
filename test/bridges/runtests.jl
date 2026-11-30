using Test
using AlgebraicGames
import SocioEcologicalGames as SEG
import WildlifeEpidemiology as WE
import EcologicalMonitoring as EM
import CategoricalInfluenceDiagrams as CID
import CategoricalDecisionAnalysis as CDA
using HiGHS

@testset "AlgebraicGames.jl ↔ ecorecipes bridges" begin
    @testset "SocioEcologicalGames bridge" begin
        # 1. BimatrixGame -> OpenGame matches pure Nash equilibrium
        A = [3.0 0.0; 5.0 1.0]
        B = [3.0 5.0; 0.0 1.0]
        bg = SEG.BimatrixGame(A, B; row_actions=[:C, :D], col_actions=[:C, :D],
                              players=(:fisher1, :fisher2))
        og = to_open_game(bg)
        @test og.players == ["fisher1", "fisher2"]
        @test is_nash_equilibrium(og, Dict("fisher1" => _ -> :D, "fisher2" => _ -> :D);
                                  state=(nothing, nothing))
        @test !is_nash_equilibrium(og, Dict("fisher1" => _ -> :C, "fisher2" => _ -> :C);
                                   state=(nothing, nothing))

        # 2. 3-player NormalFormGame -> OpenGame
        P1 = zeros(2, 2, 2)
        P1[2, :, :] .= 1.0
        P2 = zeros(2, 2, 2)
        P2[:, 2, :] .= 1.0
        P3 = zeros(2, 2, 2)
        P3[:, :, 2] .= 1.0
        nfg = SEG.NormalFormGame([P1, P2, P3];
                                 actions=[[:a, :b], [:a, :b], [:a, :b]],
                                 players=[:p1, :p2, :p3])
        og3 = to_open_game(nfg)
        @test is_nash_equilibrium(og3,
                                  Dict("p1" => _ -> :b, "p2" => _ -> :b, "p3" => _ -> :b);
                                  state=(nothing, nothing, nothing))

        # 3. StackelbergGame -> sequential OpenGame matches Stackelberg SPE
        L = [2.0 4.0; 3.0 1.0]
        F = [1.0 0.0; 0.0 2.0]
        sg = SEG.StackelbergGame(L, F; leader_actions=[:L1, :L2],
                                 follower_actions=[:F1, :F2])
        sog = to_open_game(sg)
        @test sog.players == ["leader", "follower"]
        # Follower BR: L1 -> F1 (1 > 0), L2 -> F2 (2 > 0); Leader prefers L1 (2 > 1)
        spe = Dict("leader" => _ -> :L1,
                   "follower" => obs -> obs[1] == :L1 ? :F1 : :F2)
        @test is_nash_equilibrium(sog, spe; state=nothing)
        seg_sol = SEG.solve_stackelberg_pure(sg)
        @test seg_sol.leader_payoff ≈ 2.0

        # 4. ConservationEnforcementGame -> OpenGame
        ceg = SEG.ConservationEnforcementGame(;
                                              site_names=[:north, :south],
                                              ecological_value=[10.0, 6.0],
                                              poacher_reward=[5.0, 4.0],
                                              poacher_penalty=[8.0, 6.0],
                                              ranger_interdiction_bonus=[2.0, 1.5],
                                              detection_prob=[0.8, 0.7],
                                              patrol_budget=1.0)
        ceg_og = to_open_game(ceg)
        @test ceg_og.players == ["leader", "follower"]

        # 5. DiscreteMarkovGame -> OpenGameMorphism (decorated cospan + Bellman lens)
        T = zeros(2, 2, 2, 2)
        T[:, 1, :, :] .= [0.8, 0.2]
        T[:, 2, :, :] .= [0.3, 0.7]
        R1 = ones(2, 2, 2)
        R2 = 2.0 .* ones(2, 2, 2)
        dmg = SEG.DiscreteMarkovGame([:low, :high], [:c, :d], [:c, :d], T, R1, R2;
                                     discount=0.9)
        m = to_open_game_morphism(dmg)
        @test m isa OpenGameMorphism
        m2 = hcompose(m, m)
        d0 = [0.6, 0.4]
        d1, b1 = semantics(m).run(d0)
        @test sum(d1) ≈ 1.0
        v1, v2 = b1(([0.0, 0.0], [0.0, 0.0]))
        @test v1 ≈ [1.0, 1.0]
        @test v2 ≈ [2.0, 2.0]
        d2, _ = semantics(m2).run(d0)
        @test sum(d2) ≈ 1.0

        # 6. OstromCPRModel -> CostGameNet & composable Institution monoid
        cpr = SEG.OstromCPRModel(; r=0.5, K=100.0, n_users=10.0, e_c=0.4, e_d=1.0,
                                 alpha=0.6, q=0.05, price=2.0, wage=0.5,
                                 ostracism_max=1.2, ostracism_steepness=5.0,
                                 ostracism_threshold=0.5, adaptation_rate=0.2,
                                 initial_state=[60.0, 0.5])
        net = to_game_net(cpr)
        @test net isa CostGameNet
        @test :resource in net.dynamics.states
        @test :cooperators in net.dynamics.states
        inst1 = ostrom_institution(; sanction_scale=1.5)
        inst2 = ostrom_institution(; wage_scale=1.2)
        @test ((inst1 ⊕ inst2)(cpr)).ostracism_max ≈ inst2(inst1(cpr)).ostracism_max
        @test (identity_institution(cpr)).ostracism_max == cpr.ostracism_max

        # 7. GreatFishWarModel -> MFGProblem
        gfw = SEG.GreatFishWarModel(2, 0.6, 0.9)
        mfg = fishery_mfg(gfw; n_steps=10, x0=0.5)
        @test mfg isa MFGProblem
        m_traj = forward_sweep(mfg, fill([0.2], 10))
        @test length(m_traj) == 11
        @test all(v -> v[1] > 0.0, m_traj)
    end

    @testset "WildlifeEpidemiology bridge" begin
        mh = WE.MultiHostEnvModel([:deer, :cattle], :SIR, :frequency,
                                  [0.25 0.05; 0.04 0.20], [0.0, 0.0], [0.1, 0.1],
                                  [0.0, 0.0],
                                  [0.0, 0.0], [0.0, 0.0], [0.0, 0.0],
                                  [0.01, 0.02], [0.0, 0.0], [0.0, 0.0], [0.0, 0.0],
                                  true, [0.05, 0.02], [0.02, 0.03], 0.1, 0.1,
                                  [0.9, 0.1, 0.0, 0.95, 0.05, 0.0, 0.01])
        net = to_game_net(mh)
        @test net isa CostGameNet
        @test :deer_S in net.dynamics.states
        @test :cattle_I in net.dynamics.states
        @test :EnvPathogen in net.dynamics.states

        mfg = wildlife_vaccination_mfg(mh; focal_species=2, T=10.0, Δt=0.5)
        @test mfg isa MFGProblem
        sol = solve_nash_mfg(mfg; maxiter=30, tol=1e-3)
        @test length(sol.m_traj) == mfg.n_steps + 1

        bi1 = biosecurity_institution(; biosecurity_boost=0.2)
        bi2 = biosecurity_institution(; vaccination_boost=0.05)
        mh_post = (bi1 ⊕ bi2)(mh)
        @test mh_post.biosecurity_reduction ≈ 0.3
        @test mh_post.vaccination_rate ≈ [0.06, 0.07]
    end

    @testset "EcologicalMonitoring bridge" begin
        c1 = EM.edna_availability_channel(3 // 4, 2)
        c2 = EM.edna_pcr_channel(2 // 3, 2, 2)
        c12 = EM.compose_channels(c1, c2)

        l1 = observation_lens(c1)
        l2 = observation_lens(c2)
        l12 = observation_lens(c12)
        l_comp = l1 ⋅ l2

        p = [1 // 3, 2 // 3]
        r = [1 // 1, 2 // 1, 3 // 1]
        y_direct, back_direct = l12.run(p)
        y_comp, back_comp = l_comp.run(p)
        @test y_direct == y_comp
        @test back_direct(r) == back_comp(r)

        # Identity functoriality
        id_ch = EM.identity_channel([:unoccupied, :occupied])
        id_l = observation_lens(id_ch)
        y_id, b_id = id_l.run(p)
        @test y_id == p
        @test b_id([5 // 1, 7 // 1]) == [5 // 1, 7 // 1]

        # Surveillance-observed MFG
        prob = sir_npi_nash(; T=10.0, Δt=0.5)
        ch = EM.ObservationChannel([:S, :I, :R], [:S_obs, :I_obs, :R_obs],
                                   [1.0 0.4 0.0; 0.0 0.6 0.0; 0.0 0.0 1.0])
        obs_prob = surveillance_observed_mfg(prob, ch)
        @test obs_prob isa MFGProblem
        sol = solve_nash_mfg(obs_prob; maxiter=40, tol=1e-3)
        @test sol.converged
    end

    @testset "CategoricalInfluenceDiagrams bridge" begin
        um = CID.umbrella_model()
        sol = CID.optimize(um)
        og = open_game_from_influence_diagram(um)
        @test length(og.players) == 1
        dname = og.players[1]
        opt_pol = sol.strategy.policies[Symbol(dname)]
        @test is_nash_equilibrium(og, Dict(dname => _ -> opt_pol); state=nothing)
        diags = check_equilibrium(og, Dict(dname => _ -> opt_pol); state=nothing)
        @test diags[1].current_payoff ≈ Float64(sol.expected_utility) atol = 1e-10
    end

    @testset "CategoricalDecisionAnalysis bridge" begin
        L = [4.0 1.0; 2.0 3.0]
        F = [1.0 0.0; 0.0 1.0]
        sg = SEG.StackelbergGame(L, F; leader_actions=[:strict, :lax],
                                 follower_actions=[:comply, :evade])
        sog = to_open_game(sg)
        prior = CDA.FiniteBelief([:high_compliance, :low_compliance], [1 // 2, 1 // 2])
        payoff_fn = (a, s) -> (a == :strict ? (s == :high_compliance ? 4 // 1 : 1 // 1) :
                               (s == :high_compliance ? 2 // 1 : 3 // 1))
        pt = equilibrium_payoff_table(sog, [:strict, :lax],
                                      [:high_compliance, :low_compliance],
                                      payoff_fn)
        @test pt isa CDA.PayoffTable
        @test eltype(pt.Q) == Rational{Int}
        pipe = game_decision_pipeline(sog, prior, [:strict, :lax], payoff_fn; baseline=:lax)
        @test pipe isa CDA.DecisionPipeline
        @test CDA.pipeline_value(CDA.bind_policy(pipe, :decide => [1 // 1, 0 // 1])) ==
              5 // 2
        res = CDA.decide(CDA.decision_problem(pipe), CDA.MaxExpectedUtility())
        @test res.chosen == [:strict, :lax]
        @test res.scores[1] == 5 // 2
    end
end
