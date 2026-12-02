@testset "Categorical constructions (composition / stratification / coupling)" begin

    # Helper: an SIR region on distinctly-named compartments exposing port(s).
    function _region(tag, β, γ)
        S, I, R = Symbol(tag, :_S), Symbol(tag, :_I), Symbol(tag, :_R)
        dg = DynamicGameNet([S, I, R])
        add_transition!(dg, Symbol(tag, :_inf), β, [S, I], [I, I])
        add_transition!(dg, Symbol(tag, :_rec), γ, [I], [R])
        set_initial!(dg, S, 0.99)
        set_initial!(dg, I, 0.01)
        set_initial!(dg, R, 0.0)
        return CostGameNet(dg)
    end

    @testset "Item 1 — pushout composition of open game nets" begin
        g = open_game_net(_region(:a, 0.5, 0.25); left = [:a_S], right = [:a_S])
        h = open_game_net(_region(:b, 0.4, 0.2); left = [:b_S], right = [:b_S])
        k = open_game_net(_region(:c, 0.3, 0.1); left = [:c_S], right = [:c_S])

        # Pushout gluing: h.left identified with g.right; b_S becomes a_S.
        gh = g ⋄ h
        @test length(cospan_states(gh)) == 5          # a_S,a_I,a_R,b_I,b_R
        @test :a_S in cospan_states(gh)
        @test !(:b_S in cospan_states(gh))            # glued away
        @test gh.left == [:a_S] && gh.right == [:a_S] # right foot transported through pushout

        # Category laws (up to decorated-cospan isomorphism).
        @test cospan_isomorphic((g ⋄ h) ⋄ k, g ⋄ (h ⋄ k))             # associativity
        @test cospan_isomorphic(identity_cospan([:a_S]) ⋄ g, g)        # left unit
        @test cospan_isomorphic(g ⋄ identity_cospan([:a_S]), g)        # right unit

        # Monoidal product.
        gt = g ⊠ h
        @test length(cospan_states(gt)) == 6
        @test gt.left == [:a_S, :b_S] && gt.right == [:a_S, :b_S]

        # Functoriality of semantics: conservation composes (Σ dm = 0 on the apex).
        vf = cospan_vectorfield(gh)
        ns = length(cospan_states(gh))
        @test abs(sum(vf(fill(0.3, ns), Float64[], 0.0))) < 1.0e-12

        # Non-composable feet are rejected.
        wide = open_game_net(_region(:d, 0.5, 0.25); left = [:d_S, :d_I], right = [:d_R])
        @test_throws GameInterfaceMismatchError g ⋄ wide
    end

    @testset "Item 2 — typed-pullback stratification" begin
        model = strategic_vaccination_incorp()

        # Stratifying the SIR-with-vaccination base over the six groups *recovers*
        # the hand-assembled product net (same compartments, same transitions).
        strat = strategic_vaccination_stratified(model)
        prod = strategic_vaccination_graphon(model).product
        sig(net) = (
            sort(net.dynamics.states),
            sort(
                [
                    (tr.rate, sort(tr.inputs), sort(tr.outputs))
                        for tr in net.dynamics.transitions
                ]
            ),
        )
        @test AlgebraicGames.nstates(strat) == 18
        @test sig(strat) == sig(prod)

        # The stratified dynamics conserve mass within every group.
        vf = generate_vectorfield(strat)
        nd = length(AlgebraicGames.all_decisions(strat))
        dm = vf(fill(0.3, 18), fill(0.5, nd), 0.0)
        for k in 0:5                          # six groups, three compartments each
            @test abs(sum(dm[(3k + 1):(3k + 3)])) < 1.0e-12
        end

        # Genuine pullback (fibered product), not a blind product: a base SIR typed
        # by health state, pulled back against a 3-group demographic object typed by
        # health state, keeps only type-compatible pairs.
        sirnet = strategic_vaccination_game(model; group = 1).net
        ty(s) = Symbol(split(String(s), "_")[end])     # g1_S ↦ :S
        G = typed_game_net(sirnet; types = ty)
        demo = DynamicGameNet([Symbol(g, :_, h) for g in [:a, :b, :c] for h in [:S, :I, :R]])
        A = typed_game_net(CostGameNet(demo); types = ty)
        pb = pullback_states(G, A)
        @test length(pb) == 9                                   # 3 health × 3 groups
        @test all(type_of(G, c) == type_of(A, a) for (c, a) in pb)
        @test length(pb) < AlgebraicGames.nstates(sirnet) * 9   # < blind product (27)

        # Untyped compartments are rejected.
        @test_throws InvalidGameNetError typed_game_net(sirnet; types = Dict(:g1_S => :S))
    end

    @testset "Item 3 — mean-field coupling as a profunctor coend" begin
        model = strategic_vaccination_incorp()
        gg = strategic_vaccination_graphon(model)
        sol = solve_strategic_vaccination(model; T = 100.0, Δt = 100 / 9999, damping = 0.5)
        P = sol.p[100]

        # The graphon coupling Zᵏ is exactly the coend over the contact profunctor.
        @test maximum(abs.(mean_field_coend(gg, P) .- graphon_pressure(gg, P))) < 1.0e-14

        # Coend is bilinear in the feature functor (a profunctor/colimit property).
        Pc = ProfunctorCoupling(3, [1.0 0.5 0.2; 0.3 1.0 0.4; 0.1 0.6 1.0], [0.3, 0.3, 0.4])
        f1 = [0.1, 0.2, 0.3]
        f2 = [0.5, 0.1, 0.4]
        @test coend(Pc, 2.0 .* f1 .+ 3.0 .* f2) ≈
            2.0 .* coend(Pc, f1) .+ 3.0 .* coend(Pc, f2)

        # Positivity: a nonnegative profunctor against a nonnegative feature.
        @test all(coend(Pc, [0.1, 0.2, 0.3]) .>= 0)

        # Graphon (continuum) limit: the discrete coend Riemann-converges to the
        # integral coend Z(x) = ∫₀¹ kernel(x,y)·feature(y) dy as K → ∞.
        kernel(x, y) = 0.5 + 0.4 * x * y
        feature(y) = y^2 + 0.1
        x0 = 0.3
        Z_int = graphon_coend(kernel, feature, x0; n = 200_000)
        errs = map((10, 100, 1000, 10_000)) do K
            Pk = sample_graphon(kernel, K)
            feat = [feature((l - 0.5) / K) for l in 1:K]
            kidx = argmin(abs.([(l - 0.5) / K for l in 1:K] .- x0))
            return abs(coend(Pk, feat)[kidx] - Z_int)
        end
        @test issorted(errs, rev = true)     # monotone convergence
        @test errs[end] < 1.0e-4             # accurate in the limit
    end
end
