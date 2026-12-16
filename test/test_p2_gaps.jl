@testset "Priority 2 feature gaps: pure NE enumerator, bimatrix bridge, Holling-II GameNets" begin
    # --------------------------------------------------------------------------
    # 1. Pure-strategy Nash equilibrium enumerator (N-player) & bimatrix adapters
    # --------------------------------------------------------------------------
    @testset "enumerate_pure_equilibria & lossless bimatrix adapter" begin
        # 2-player Prisoner's Dilemma (unique NE: (:D, :D))
        pd = prisoners_dilemma()
        eqs_pd = enumerate_pure_equilibria(pd, [[:C, :D], [:C, :D]])
        @test length(eqs_pd) == 1
        @test eqs_pd[1] isa PureEquilibrium
        @test eqs_pd[1].profile == [:D, :D]
        @test eqs_pd[1].players == ["player1", "player2"]
        @test eqs_pd[1].payoffs == [1.0, 1.0]
        @test eqs_pd[1].welfare == 2.0
        # Unexported compatibility alias matches identically
        @test AlgebraicGames.pure_nash_equilibria(pd, [[:C, :D], [:C, :D]])[1].profile == [:D, :D]

        # Dict-keyed action_spaces
        eqs_pd_dict = enumerate_pure_equilibria(
            pd, Dict("player1" => [:C, :D], "player2" => [:C, :D])
        )
        @test length(eqs_pd_dict) == 1
        @test eqs_pd_dict[1].profile == [:D, :D]

        # Coordination Game (2 pure NEs: (:A, :A) and (:B, :B))
        cg = coordination_game()
        eqs_cg = enumerate_pure_equilibria(cg, [[:A, :B], [:A, :B]])
        @test length(eqs_cg) == 2
        profs_cg = Set(Tuple(e.profile) for e in eqs_cg)
        @test (:A, :A) in profs_cg
        @test (:B, :B) in profs_cg

        # Matching Pennies (0 pure NEs)
        A_mp = [1.0 -1.0; -1.0 1.0]
        B_mp = [-1.0 1.0; 1.0 -1.0]
        @test isempty(enumerate_pure_equilibria(A_mp, B_mp; row_actions = [:H, :T], col_actions = [:H, :T]))

        # Lossless bimatrix_open_game <-> to_bimatrix_payoffs round-trip
        A_p24 = [0.3036 0.0500; 0.4120 0.1764]
        B_p24 = [0.3036 0.4120; 0.0500 0.1764]
        og_p24 = bimatrix_open_game(
            A_p24, B_p24;
            row_actions = [:habitat, :focal], col_actions = [:habitat, :focal],
            players = (:PatchA, :PatchB)
        )
        bm_rt = to_bimatrix_payoffs(og_p24, [:habitat, :focal], [:habitat, :focal])
        @test bm_rt.A == A_p24
        @test bm_rt.B == B_p24
        @test bm_rt.row_actions == [:habitat, :focal]
        @test bm_rt.col_actions == [:habitat, :focal]
        @test bm_rt.players == ("PatchA", "PatchB")

        eqs_p24 = enumerate_pure_equilibria(og_p24, [[:habitat, :focal], [:habitat, :focal]])
        @test length(eqs_p24) == 1
        @test eqs_p24[1].profile == [:focal, :focal]
        @test eqs_p24[1].welfare ≈ 0.3528

        # Symmetric single-matrix constructor
        og_sym = bimatrix_open_game([3.0 0.0; 5.0 1.0]; actions = [:C, :D])
        bm_sym = to_bimatrix_payoffs(og_sym, [:C, :D], [:C, :D])
        @test bm_sym.A == [3.0 0.0; 5.0 1.0]
        @test bm_sym.B == [3.0 5.0; 0.0 1.0]

        # Composed (decision ⊗ decision) ⋅ counit game extraction & NE enumeration
        lens_game = (decision("PatchA", [:habitat, :focal]) ⊗ decision("PatchB", [:habitat, :focal])) ⋅
            counit(
            acts -> begin
                i = acts[1] == :habitat ? 1 : 2
                j = acts[2] == :habitat ? 1 : 2
                (A_p24[i, j], B_p24[i, j])
            end
        )
        bm_lens = to_bimatrix_payoffs(lens_game, [:habitat, :focal], [:habitat, :focal])
        @test bm_lens.A == A_p24
        @test bm_lens.B == B_p24
        eqs_lens = enumerate_pure_equilibria(lens_game, [[:habitat, :focal], [:habitat, :focal]])
        @test length(eqs_lens) == 1
        @test eqs_lens[1].profile == [:focal, :focal]

        # 3-player public-good game (payoff-tensor overload & OpenGame overload)
        U1 = zeros(2, 2, 2)
        U2 = zeros(2, 2, 2)
        U3 = zeros(2, 2, 2)
        for a1 in 1:2, a2 in 1:2, a3 in 1:2
            nc = (a1 == 1) + (a2 == 1) + (a3 == 1)
            pub = 1.5 * nc
            U1[a1, a2, a3] = 1.0 + pub - (a1 == 1 ? 2.0 : 0.0)
            U2[a1, a2, a3] = 1.0 + pub - (a2 == 1 ? 2.0 : 0.0)
            U3[a1, a2, a3] = 1.0 + pub - (a3 == 1 ? 2.0 : 0.0)
        end
        eqs3 = enumerate_pure_equilibria(
            [U1, U2, U3];
            action_spaces = [[:conserve, :exploit], [:conserve, :exploit], [:conserve, :exploit]],
            players = ["north", "central", "south"]
        )
        @test length(eqs3) == 1
        @test eqs3[1].profile == [:exploit, :exploit, :exploit]
        @test eqs3[1].payoffs == [1.0, 1.0, 1.0]
        @test eqs3[1].welfare == 3.0

        # 3-player coordination OpenGame with 2 pure equilibria
        og3 = simultaneous_game(
            ["p1", "p2", "p3"],
            [[:L, :R], [:L, :R], [:L, :R]],
            (a1, a2, a3) -> (a1 == a2 == a3) ? (a1 == :L ? (3.0, 3.0, 3.0) : (2.0, 2.0, 2.0)) : (0.0, 0.0, 0.0)
        )
        eqs3_coord = enumerate_pure_equilibria(og3, [[:L, :R], [:L, :R], [:L, :R]])
        @test length(eqs3_coord) == 2
        @test Set(Tuple(e.profile) for e in eqs3_coord) == Set([(:L, :L, :L), (:R, :R, :R)])

        # Bridge stub throws typed MissingBridgeExtensionError without SocioEcologicalGames
        @test_throws MissingBridgeExtensionError to_bimatrix_game(og_p24, [:habitat, :focal], [:habitat, :focal])
        # Validation errors
        @test_throws EquilibriumCheckError bimatrix_open_game([1.0 2.0], [1.0; 2.0;;])
        @test_throws EquilibriumCheckError enumerate_pure_equilibria(pd, [[:C, :D]])
    end

    # --------------------------------------------------------------------------
    # 2. Non-polynomial / Holling-II saturating transitions in DynamicGameNet & EpiGameNet
    # --------------------------------------------------------------------------
    @testset "Holling-II & CustomRateLaw transitions in DynamicGameNet and GameNets" begin
        # Exact backward compatibility of 4-arg DynamicTransition & Transition
        tr_ma = DynamicTransition(:inf, 0.5, [:S, :I], [:I, :I])
        @test tr_ma.rate_law isa MassActionRate
        tr_epi = Transition(:inf, 0.5, [:S, :I], [:I, :I])
        @test tr_epi.rate_law isa MassActionRate

        # Holling Type-II consumer-resource uptake: a * x * R / (K + R)
        a, K = 1.6, 0.4
        dg = DynamicGameNet([:x, :R])
        add_holling_transition!(
            dg, :uptake, a, [:x, :R], [:x, :x];
            half_saturation = K, saturating_state = :R
        )
        vf = generate_vectorfield(dg)
        # At x = 0.5, R = 0.0 -> flux = 0
        @test vf([0.5, 0.0], Float64[], 0.0) ≈ [0.0, 0.0]
        # At x = 0.5, R = K -> half-maximal flux = 0.5 * a * x = 0.4
        @test vf([0.5, K], Float64[], 0.0) ≈ [0.4, -0.4]
        # At x = 0.5, R = 1.2 -> exact a * x * R / (K + R) = 1.6 * 0.5 * 1.2 / 1.6 = 0.6
        @test vf([0.5, 1.2], Float64[], 0.0) ≈ [0.6, -0.6]

        # Control modifier on Holling-II transition: (1 - u) * a * x * R / (K + R)
        add_player!(dg, :manager)
        add_game_decision!(dg, :quota, :manager; observes = [:R], actions = [:low, :high])
        add_control_link!(dg, :quota, :uptake; modifier = :complement)
        vf_ctrl = generate_vectorfield(CostGameNet(dg))
        @test vf_ctrl([0.5, 1.2], [0.25], 0.0) ≈ [0.45, -0.45]

        # Paper 24 shared-pool patch with mass-action growth + Holling-II Allee mortality sink a*x2/(h+x2)
        g1, g2, d1, d2, q1, q2 = 1.0, 1.0, 0.2, 0.25, 0.8, 0.8
        a_allee, h_allee = 0.16, 0.22
        I0, delta, c1, c2 = 1.2, 0.5, 0.4, 0.3

        patch = DynamicGameNet([:x1, :x2, :R])
        # x1: g1*x1*R - d1*x1 - q1*x1^2
        add_transition!(patch, :grow1, g1, [:x1, :R], [:x1, :x1, :R])
        add_transition!(patch, :mort1, d1, [:x1], Symbol[])
        add_transition!(patch, :comp1, q1, [:x1, :x1], [:x1])
        # x2: g2*x2*R - d2*x2 - q2*x2^2 - a*x2/(h + x2)
        add_transition!(patch, :grow2, g2, [:x2, :R], [:x2, :x2, :R])
        add_transition!(patch, :mort2, d2, [:x2], Symbol[])
        add_transition!(patch, :comp2, q2, [:x2, :x2], [:x2])
        add_holling_transition!(
            patch, :allee2, a_allee, [:x2], Symbol[];
            half_saturation = h_allee, saturating_state = :x2
        )
        # R: I0 - delta*R - c1*x1*R - c2*x2*R
        add_transition!(patch, :inflow, I0, Symbol[], [:R])
        add_transition!(patch, :decay, delta, [:R], Symbol[])
        add_transition!(patch, :uptake1, c1, [:x1, :R], [:x1])
        add_transition!(patch, :uptake2, c2, [:x2, :R], [:x2])

        vf_patch = generate_vectorfield(patch)
        u_test = [0.6, 0.35, 0.9]
        x1, x2, R = u_test
        expected_dm = [
            x1 * (g1 * R - d1 - q1 * x1),
            x2 * (g2 * R - d2 - q2 * x2) - a_allee * x2 / (h_allee + x2),
            I0 - delta * R - (c1 * x1 + c2 * x2) * R,
        ]
        @test vf_patch(u_test, Float64[], 0.0) ≈ expected_dm atol = 1.0e-14

        # Categorical pushout (compose_cospan / ⋄) glues two Holling-II patches on shared pool :R
        cg_patch = CostGameNet(patch)
        cA = open_game_net(cg_patch; left = Symbol[], right = [:R])
        cB = open_game_net(cg_patch; left = [:R], right = Symbol[])
        glued = cA ⋄ cB
        @test length(cospan_states(glued)) == 5  # x1, x2, R, x1_2, x2_2
        vf_glued = cospan_vectorfield(glued)
        # Order of states: [:x1, :x2, :R, :x1_2, :x2_2]
        st_glued = [0.6, 0.35, 0.9, 0.4, 0.25]
        dm_glued = vf_glued(st_glued, Float64[], 0.0)
        # Patch B's Allee sink must saturate on renamed :x2_2, NOT :x2!
        x1b, x2b = 0.4, 0.25
        @test dm_glued[2] ≈ x2 * (g2 * R - d2 - q2 * x2) - a_allee * x2 / (h_allee + x2) atol = 1.0e-14
        @test dm_glued[5] ≈ x2b * (g2 * R - d2 - q2 * x2b) - a_allee * x2b / (h_allee + x2b) atol = 1.0e-14
        @test cospan_isomorphic(glued, glued)

        # Relabel preserves HollingTypeIIRate saturating_state functorially
        relab = relabel(cg_patch, Dict(:x2 => :native, :R => :pool))
        allee_tr = only(filter(t -> t.name == :allee2, relab.dynamics.transitions))
        @test allee_tr.rate_law isa HollingTypeIIRate
        @test allee_tr.rate_law.saturating_state == :native
        @test generate_vectorfield(relab)(u_test, Float64[], 0.0) ≈ expected_dm atol = 1.0e-14

        # Stratification preserves HollingTypeIIRate per group
        strat = stratify_game_net(cg_patch, [:north, :south])
        vf_strat = generate_vectorfield(strat)
        dm_strat = vf_strat(vcat(u_test, [0.4, 0.25, 0.8]), Float64[], 0.0)
        @test dm_strat[1:3] ≈ expected_dm atol = 1.0e-14

        # Hill Type-III (hill_exponent = 2.0) and external inhibitory saturation
        dg_hill = DynamicGameNet([:x, :R, :inh])
        add_holling_transition!(
            dg_hill, :hill3, 2.0, [:x, :R], [:x, :x];
            half_saturation = 0.5, saturating_state = :R, hill_exponent = 2.0
        )
        add_holling_transition!(
            dg_hill, :inhibited, 1.0, [:x], Symbol[];
            half_saturation = 0.5, saturating_state = :inh
        )
        vf_hill = generate_vectorfield(dg_hill)
        # At x=1.0, R=0.5, inh=1.5: hill3 = 2.0*1.0*(0.25/(0.25+0.25)) = 1.0; inhibited = 1.0*1.0/(0.5+1.5) = 0.5
        @test vf_hill([1.0, 0.5, 1.5], Float64[], 0.0) ≈ [0.5, -1.0, 0.0] atol = 1.0e-14

        # CustomRateLaw with functorial relabelling
        dg_cust = DynamicGameNet([:x, :R])
        add_transition!(
            dg_cust, :michaelis, 2.0, [:x, :R], [:x, :x];
            rate_law = CustomRateLaw((r, x, R) -> r * x * R / (0.5 + R), [:x, :R]; label = :mm)
        )
        cg_cust = CostGameNet(dg_cust)
        @test generate_vectorfield(cg_cust)([0.5, 0.5], Float64[], 0.0) ≈ [0.5, -0.5]
        cg_cust_r = relabel(cg_cust, Dict(:x => :consumer, :R => :resource))
        @test generate_vectorfield(cg_cust_r)([0.5, 0.5], Float64[], 0.0) ≈ [0.5, -0.5]

        # EpiGameNet (GameNets.jl) Holling-II saturating incidence: β * S * I / (K + I)
        epi = EpiGameNet([:S, :I, :R])
        add_holling_transition!(
            epi, :infection, 0.8, [:S, :I], [:I, :I];
            half_saturation = 0.2, saturating_state = :I
        )
        add_transition!(epi, :recovery, 0.25, [:I], [:R])
        add_player!(epi, :individual)
        add_control!(epi, :distancing, :individual, :infection; lb = 0.0, ub = 1.0, modifier = :complement)
        add_cost!(epi, :inf_cost, :individual, :linear_state, :I, 1.0)
        add_cost!(epi, :ctrl_cost, :individual, :quadratic_control, :distancing, 1.0)
        fwd = generate_forward(epi)
        # S=0.8, I=0.2, R=0.0, u=0.5 -> inf = 0.8*(1-0.5)*0.8*(0.2/(0.2+0.2)) = 0.16; rec = 0.05
        @test fwd([0.8, 0.2, 0.0], [0.5], 0.0) ≈ [-0.16, 0.11, 0.05] atol = 1.0e-14
        # Exact analytical derivative in _transition_rate matches finite difference
        tr_h = epi.transitions[1]
        m0 = [0.8, 0.2, 0.0]
        gc = (name, player) -> 0.5
        dI_exact = AlgebraicGames._transition_rate(epi, tr_h, m0, gc; skip_input = :I)
        eps_fd = 1.0e-7
        dI_fd = (
            AlgebraicGames._transition_rate(epi, tr_h, [0.8, 0.2 + eps_fd, 0.0], gc) -
                AlgebraicGames._transition_rate(epi, tr_h, [0.8, 0.2 - eps_fd, 0.0], gc)
        ) / (2.0 * eps_fd)
        @test dI_exact ≈ dI_fd atol = 1.0e-8

        # Invalid parameters throw InvalidGameNetError
        @test_throws InvalidGameNetError HollingTypeIIRate(0.0, :R)
        @test_throws InvalidGameNetError HollingTypeIIRate(-1.0, :R)
        @test_throws InvalidGameNetError HollingTypeIIRate(1.0, :R; hill_exponent = 0.0)

        # Show formatting includes HollingII info
        @test occursin("HollingII", sprint(show, dg))
        @test occursin("HollingII", sprint(show, epi))
    end

    # --------------------------------------------------------------------------
    # 3. Docstrings on all newly exported symbols
    # --------------------------------------------------------------------------
    @testset "Docstrings on new Priority 2 exports" begin
        for sym in (
                :PureEquilibrium, :enumerate_pure_equilibria,
                :bimatrix_open_game, :to_bimatrix_payoffs, :to_bimatrix_game,
                :AbstractRateLaw, :MassActionRate, :HollingTypeIIRate,
                :CustomRateLaw, :add_holling_transition!,
            )
            @test sym in names(AlgebraicGames)
            @test sym ∉ Base.Docs.undocumented_names(AlgebraicGames)
        end
    end
end
