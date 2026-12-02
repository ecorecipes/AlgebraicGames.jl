@testset "Mixed ACSet/open-game category (boundary-decorated morphisms)" begin
    lio(l, x, r) = begin
        (yv, bk) = l.run(x)
        (yv, bk(r))
    end
    _net(states) = CostGameNet(DynamicGameNet(collect(Symbol, states)))

    B0 = GameBoundary(; forward = [:p0], backward = [:q0])
    B1 = GameBoundary(; forward = [:p1], backward = [:q1])
    B2 = GameBoundary(; forward = [:p2], backward = [:q2])
    B3 = GameBoundary(; forward = [:p3], backward = [:q3])
    a = open_morphism(
        _net([:p0, :p1]); dom = B0, cod = B1,
        lens = pure_lens(x -> x + 1, r -> r * 2)
    )
    b = open_morphism(
        _net([:p1, :p2]); dom = B1, cod = B2,
        lens = pure_lens(x -> x * 3, r -> r - 1)
    )
    c = open_morphism(
        _net([:p2, :p3]); dom = B2, cod = B3,
        lens = pure_lens(x -> x - 4, r -> r + 5)
    )

    # Item 4 — the semantics functor is functorial: semantics(g∘h) = semantics(g) ⋅ semantics(h).
    @test lio(semantics(hcompose(a, b)), 5, 7) ==
        lio(compose_seq(semantics(a), semantics(b)), 5, 7)
    @test hcompose(a, b).dom == B0 && hcompose(a, b).cod == B2          # boundary bookkeeping
    @test length(cospan_states(open_game_net(hcompose(a, b).net; left = [:p0]))) == 3  # glued: p0,p1,p2

    # Category laws (read off the lens semantics).
    @test lio(semantics(hcompose(hcompose(a, b), c)), 5, 7) ==
        lio(semantics(hcompose(a, hcompose(b, c))), 5, 7)             # associativity
    @test lio(semantics(hcompose(identity_morphism(B0), a)), 5, 7) ==
        lio(semantics(a), 5, 7)  # left unit
    @test lio(semantics(hcompose(a, identity_morphism(B1))), 5, 7) ==
        lio(semantics(a), 5, 7)  # right unit

    # Non-composable boundaries are rejected.
    @test_throws GameInterfaceMismatchError hcompose(a, c)

    # Double-category INTERCHANGE (item 2) via the lens interchange law.
    h1 = open_morphism(
        _net([:c0, :c1]);
        dom = GameBoundary(; forward = [:c0], backward = [:d0]),
        cod = GameBoundary(; forward = [:c1], backward = [:d1]),
        lens = pure_lens(x -> x + 10, r -> r + 1)
    )
    h2 = open_morphism(
        _net([:c1, :c2]);
        dom = GameBoundary(; forward = [:c1], backward = [:d1]),
        cod = GameBoundary(; forward = [:c2], backward = [:d2]),
        lens = pure_lens(x -> 2x, r -> 3r)
    )
    lhs = tensor_morphism(hcompose(a, b), hcompose(h1, h2))
    rhs = hcompose(tensor_morphism(a, h1), tensor_morphism(b, h2))
    @test lio(semantics(lhs), (5, 3), (7, 9)) == lio(semantics(rhs), (5, 3), (7, 9))
    @test lhs.dom == rhs.dom && lhs.cod == rhs.cod

    # Item 1 — backward/payoff wiring: the Stackelberg example threads value backward.
    leader, follower = stackelberg_morphisms(; λ = 0.3, c_reg = 2.0, social_value = 0.5)
    @test leader.cod == follower.dom                       # composable game interface (fwd λ, bwd value)
    stack = hcompose(leader, follower)
    @test stack.dom == GameBoundary(; forward = Symbol[], backward = [:reg_cost])
    @test stack.cod == GameBoundary(; forward = [:outcome], backward = Symbol[])
    y, regcost = semantics(stack).run(nothing)
    @test y ≈ 0.7                       # outcome = 1 − λ  (forward state flows right)
    @test regcost(nothing) ≈ 1.0        # reg_cost = c_reg · social_value  (payoff flows left)
end
