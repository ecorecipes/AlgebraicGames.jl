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
        @test AlgebraicGames.all_decisions(par_op) == AlgebraicGames.all_decisions(par_named)
    end
end
