@testset "Category operators and laws" begin
    lens_io(l, x, r) = begin
        y, back = l.run(x)
        (y, back(r))
    end

    open_io(g, x, r; strategies=Dict{String,Function}()) = begin
        lens = g.play(strategies)
        y, back = lens.run(x)
        (y, back(r))
    end

    @testset "Lens category operators" begin
        l1 = pure_lens(x -> x + 1, r -> r + 2)
        l2 = pure_lens(x -> 3x, r -> 2r)
        l3 = pure_lens(x -> x - 4, r -> r - 5)

        @test lens_io((l1 ⋅ l2) ⋅ l3, 5, 7) == lens_io(l1 ⋅ (l2 ⋅ l3), 5, 7)
        @test lens_io(l1 ⋅ 𝟙(Lens), 5, 7) == lens_io(l1, 5, 7)
        @test lens_io(𝟙(Lens) ⋅ l1, 5, 7) == lens_io(l1, 5, 7)
        @test lens_io(l2 ∘ l1, 5, 7) == lens_io(l1 ⋅ l2, 5, 7)

        la = pure_lens(x -> x + 1, r -> r + 10)
        lb = pure_lens(x -> 2x, r -> 3r)
        lc = pure_lens(x -> x - 2, r -> r - 1)
        ld = pure_lens(x -> x^2, r -> r ÷ 2)

        lhs = (la ⋅ lb) ⊗ (lc ⋅ ld)
        rhs = (la ⊗ lc) ⋅ (lb ⊗ ld)
        @test lens_io(lhs, (2, 5), (12, 8)) == lens_io(rhs, (2, 5), (12, 8))

        @test lens_io(braid(Lens) ⋅ braid(Lens), (:left, :right), (1, 2)) ==
              ((:left, :right), (1, 2))
    end

    @testset "Open game category operators" begin
        g1 = structural(x -> x + 1, r -> r + 2)
        g2 = structural(x -> 3x, r -> 2r)
        g3 = structural(x -> x - 4, r -> r - 5)

        @test open_io((g1 ⋅ g2) ⋅ g3, 5, 7) == open_io(g1 ⋅ (g2 ⋅ g3), 5, 7)
        @test open_io(g1 ⋅ 𝟙(OpenGame), 5, 7) == open_io(g1, 5, 7)
        @test open_io(𝟙(OpenGame) ⋅ g1, 5, 7) == open_io(g1, 5, 7)
        @test open_io(g2 ∘ g1, 5, 7) == open_io(g1 ⋅ g2, 5, 7)

        h1 = structural(x -> x + 1, r -> r + 10)
        h2 = structural(x -> 2x, r -> 3r)
        h3 = structural(x -> x - 2, r -> r - 1)
        h4 = structural(x -> x^2, r -> r ÷ 2)

        lhs = (h1 ⋅ h2) ⊗ (h3 ⋅ h4)
        rhs = (h1 ⊗ h3) ⋅ (h2 ⊗ h4)
        @test open_io(lhs, (2, 5), (12, 8)) == open_io(rhs, (2, 5), (12, 8))

        @test open_io(braid(OpenGame) ⋅ braid(OpenGame), (:left, :right), (1, 2)) ==
              ((:left, :right), (1, 2))

        p1 = decision("p1", [:A, :B])
        p2 = decision("p2", [:X, :Y])
        @test (p1 ⋅ p2).players == ["p1", "p2"]
        @test (p2 ∘ p1).players == ["p1", "p2"]
        @test (p1 ⊗ p2).players == ["p1", "p2"]
    end

    @testset "Schema-level operator aliases" begin
        ax = Arena(:x, :sx)
        ay = Arena(:y, :sy)
        axy = ax ⊗ ay
        @test axy.fwd == [:x, :y]
        @test axy.bwd == [:sx, :sy]
        @test isempty(𝟙(Arena).fwd)
        @test isempty(𝟙(Arena).bwd)

        g = nash_npi_game()
        seq_named = compose_games_sequential(g, g)
        seq_op = g ⋅ g
        @test [d.name for d in seq_op.dynamics.form.decisions] ==
              [d.name for d in seq_named.dynamics.form.decisions]
        @test [(cl.decision, cl.transition) for cl in seq_op.dynamics.control_links] ==
              [(cl.decision, cl.transition) for cl in seq_named.dynamics.control_links]

        par_named = compose_games_parallel(g, g)
        par_op = g ⊗ g
        @test game_players(par_op) == game_players(par_named)
        @test AlgebraicGames.all_decisions(par_op) ==
              AlgebraicGames.all_decisions(par_named)
    end
end

@testset "Symmetric monoidal coherence (lenses)" begin
    # Runtime counterpart of proofs/AlgebraicGamesProofs/MonoidalLens.lean:
    # the executable lens category satisfies the same coherence laws.
    lens_io(l, x, r) = begin
        y, back = l.run(x)
        (y, back(r))
    end

    # Associator is an isomorphism (both composites are the identity).
    @test lens_io(compose_seq(assoc_lens(), assoc_inv_lens()), ((1, 2), 3), ((4, 5), 6)) ==
          (((1, 2), 3), ((4, 5), 6))
    @test lens_io(compose_seq(assoc_inv_lens(), assoc_lens()), (1, (2, 3)), (4, (5, 6))) ==
          ((1, (2, 3)), (4, (5, 6)))

    # Triangle identity: α ; (id ⊗ λ) = (ρ ⊗ id).
    tri_lhs = compose_seq(assoc_lens(), compose_par(identity_lens(), left_unitor_lens()))
    tri_rhs = compose_par(right_unitor_lens(), identity_lens())
    @test lens_io(tri_lhs, ((1, nothing), 2), (4, 5)) ==
          lens_io(tri_rhs, ((1, nothing), 2), (4, 5))

    # Pentagon identity (associator coherence on four objects).
    pent_lhs = compose_seq(compose_seq(compose_par(assoc_lens(), identity_lens()),
                                       assoc_lens()),
                           compose_par(identity_lens(), assoc_lens()))
    pent_rhs = compose_seq(assoc_lens(), assoc_lens())
    @test lens_io(pent_lhs, (((1, 2), 3), 4), (10, (20, (30, 40)))) ==
          lens_io(pent_rhs, (((1, 2), 3), 4), (10, (20, (30, 40))))

    # Hexagon identity (braiding/associator coherence).
    hex_lhs = compose_seq(compose_seq(assoc_lens(), braid_lens()), assoc_lens())
    hex_rhs = compose_seq(compose_seq(compose_par(braid_lens(), identity_lens()),
                                      assoc_lens()),
                          compose_par(identity_lens(), braid_lens()))
    @test lens_io(hex_lhs, ((1, 2), 3), (2, (3, 1))) ==
          lens_io(hex_rhs, ((1, 2), 3), (2, (3, 1)))

    # Braiding naturality: (l₁ ⊗ l₂) ; σ = σ ; (l₂ ⊗ l₁).
    l1 = pure_lens(x -> x + 1, r -> r + 10)
    l2 = pure_lens(x -> 2x, r -> 3r)
    bn_lhs = compose_seq(compose_par(l1, l2), braid_lens())
    bn_rhs = compose_seq(braid_lens(), compose_par(l2, l1))
    @test lens_io(bn_lhs, (3, 5), (7, 9)) == lens_io(bn_rhs, (3, 5), (7, 9))
end

@testset "Category laws on strategic (decision) nodes" begin
    open_io(g, x, r; strategies=Dict{String,Function}()) = begin
        lens = g.play(strategies)
        y, back = lens.run(x)
        (y, back(r))
    end

    d1 = decision("d1", [0])
    d2 = decision("d2", [0])
    d3 = decision("d3", [0])
    strat = Dict{String,Function}("d1" => (x -> x + 1), "d2" => (x -> x * 2),
                                  "d3" => (x -> x - 3))

    # Sequential composition of strategic decision nodes is associative on the
    # play lens (forward strategy threading + backward residual).
    @test open_io((d1 ⋅ d2) ⋅ d3, 5, 7; strategies=strat) ==
          open_io(d1 ⋅ (d2 ⋅ d3), 5, 7; strategies=strat)
    @test ((d1 ⋅ d2) ⋅ d3).players == (d1 ⋅ (d2 ⋅ d3)).players == ["d1", "d2", "d3"]

    # The equilibrium predicate composes: a 2-stage sequential strategic game
    # yields one diagnostic per decision, reassociation-invariant in count/names.
    comp1 = compose_sequential(d1, compose_sequential(d2, d3))
    comp2 = compose_sequential(compose_sequential(d1, d2), d3)
    diags1 = check_equilibrium(comp1, strat; state=5, continuation=(y -> 0.0))
    diags2 = check_equilibrium(comp2, strat; state=5, continuation=(y -> 0.0))
    @test [d.player for d in diags1] == [d.player for d in diags2] == ["d1", "d2", "d3"]
end

@testset "Schema → OpenGame functor" begin
    # Identity preservation: a dynamics-only game (no decisions) ↦ identity game.
    @test to_open_game(sir_game()).players == String[]

    # One executable player node per schema decision, in order.
    g = nash_npi_game()
    @test to_open_game(g).players == ["distancing"]

    # Monoidal/arity preservation under (renaming) sequential schema composition.
    g2 = compose_games_sequential(g, g)
    og2 = to_open_game(g2)
    @test length(og2.players) == 2 * length(to_open_game(g).players)
    @test og2.players == ["distancing", "distancing_2"]
end

@testset "Mean-field trace (fixed-point combinator)" begin
    # Scalar contraction: 0.5 m + 0.25 has unique fixed point m* = 0.5.
    res = mean_field_trace(m -> 0.5 * m + 0.25, 0.0; damping=1.0, tol=1e-12)
    @test res.converged
    @test res.fixedpoint ≈ 0.5 atol = 1e-9

    # Vector contraction: componentwise fixed points (0.5, 1.0).
    res2 = mean_field_trace(m -> 0.5 .* m .+ [0.25, 0.5], [0.0, 0.0];
                            damping=1.0, tol=1e-12)
    @test res2.converged
    @test res2.fixedpoint ≈ [0.5, 1.0] atol = 1e-8
end
