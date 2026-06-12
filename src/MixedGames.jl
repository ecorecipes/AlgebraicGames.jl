#=
MixedGames: tooling for the mixed ACSet / open-game category flagged in the
README note. It supplies the structure that bare state-gluing (`GameCospan`,
`OpenACSetTypes`) lacks:

  * **Item 1 — a boundary exposing forward AND backward ports.** A `GameBoundary`
    has `forward` ports (states / observations flowing right) *and* `backward`
    ports (payoffs / costates / continuation wires flowing left).
  * **Items 2–3 — decorated cospans + composition with laws.** An
    `OpenGameMorphism` is a game net over a boundary cospan, *decorated* by a
    `Lens` (its executable behaviour). `hcompose` glues the structural nets along
    the shared forward ports by pushout and threads the decoration as lens
    composition — including the **backward / payoff** channel that `⋄` on
    `GameCospan` could not. `tensor_morphism` is the monoidal product; the
    double-category **interchange** law relates the two.
  * **Item 4 — a functor to the executable layer.** `semantics` sends a morphism
    to its `Lens`; it is functorial by construction (`semantics(g ⊚ h) =
    semantics(g) ⋅ semantics(h)`), and the category / interchange laws follow from
    the lens laws (`proofs/.../MixedGames.lean`).

Item 5 (mean-field feedback as a Banach fixed point, *not* a categorical trace)
is handled by `FixedPoint.jl` / `mean_field_trace`.
=#

"""
    GameBoundary(; forward=Symbol[], backward=Symbol[])

A game interface: `forward` ports carry states / observations rightward, `backward`
ports carry payoffs / costates / continuation values leftward. This is the boundary
schema two open game morphisms are glued along.
"""
struct GameBoundary
    forward::Vector{Symbol}
    backward::Vector{Symbol}
end
GameBoundary(; forward=Symbol[], backward=Symbol[]) =
    GameBoundary(collect(Symbol, forward), collect(Symbol, backward))
Base.:(==)(a::GameBoundary, b::GameBoundary) =
    a.forward == b.forward && a.backward == b.backward

"""
    OpenGameMorphism

A horizontal morphism `dom → cod` in the mixed category: a game `net` over the
boundary cospan `dom → net ← cod`, decorated by its executable `lens` (forward
`dom.forward → cod.forward`, backward `cod.backward → dom.backward`).
"""
struct OpenGameMorphism
    net::CostGameNet
    dom::GameBoundary
    cod::GameBoundary
    lens::Lens
end

"""
    open_morphism(net; dom, cod, lens) -> OpenGameMorphism

Present a game `net` as an open morphism with the given forward/backward boundary
and executable `lens` decoration.
"""
open_morphism(net::CostGameNet; dom::GameBoundary, cod::GameBoundary, lens::Lens) =
    OpenGameMorphism(net, dom, cod, lens)

"""
    identity_morphism(b::GameBoundary) -> OpenGameMorphism

The identity morphism on a boundary: a bare net with the boundary's forward
compartments, `dom = cod = b`, and the identity lens. Unit for `hcompose`.
"""
function identity_morphism(b::GameBoundary)
    net = CostGameNet(DynamicGameNet(copy(b.forward)))
    OpenGameMorphism(net, b, b, identity_lens())
end

"""The forward / backward boundary of a morphism."""
boundary(m::OpenGameMorphism) = (dom=m.dom, cod=m.cod)

"""
    semantics(m::OpenGameMorphism) -> Lens

The **semantics functor** to the executable layer: a morphism's behaviour is its
lens. Functorial — `semantics(hcompose(g, h)) = semantics(g) ⋅ semantics(h)`.
"""
semantics(m::OpenGameMorphism) = m.lens

"""
    hcompose(g, h) -> OpenGameMorphism
    g ⊚ h

Horizontal composition `dom(g) → cod(h)`. Requires `cod(g) == dom(h)`. The
structural nets are glued along the shared forward ports by **pushout** (reusing
`compose_cospan`); the decoration is threaded by lens composition, wiring both the
forward states and the **backward payoff/costate** ports.
"""
function hcompose(g::OpenGameMorphism, h::OpenGameMorphism)
    g.cod == h.dom ||
        error("non-composable: cod(g) = $(g.cod) ≠ dom(h) = $(h.dom)")
    gs = Set(g.net.dynamics.states)
    hs = Set(h.net.dynamics.states)
    # Glue the structural nets along forward ports that are genuine STATES of both
    # nets; purely informational ports (controls / observations / payoffs) carry no
    # dynamics and live only on the lens decoration.
    glue = [i for i in eachindex(g.cod.forward)
            if g.cod.forward[i] in gs && h.dom.forward[i] in hs]
    gc = open_game_net(g.net; left=filter(in(gs), g.dom.forward),
                              right=[g.cod.forward[i] for i in glue])
    hc = open_game_net(h.net; left=[h.dom.forward[i] for i in glue],
                              right=filter(in(hs), h.cod.forward))
    net = compose_cospan(gc, hc).apex
    OpenGameMorphism(net, g.dom, h.cod, compose_seq(g.lens, h.lens))
end

"""
    tensor_morphism(g, h) -> OpenGameMorphism

Monoidal product: disjoint boundaries (forward/backward ports concatenated),
disjoint nets, and the parallel (tensor) product of the lens decorations.
"""
function tensor_morphism(g::OpenGameMorphism, h::OpenGameMorphism)
    gs = Set(g.net.dynamics.states)
    hs = Set(h.net.dynamics.states)
    gc = open_game_net(g.net; left=filter(in(gs), g.dom.forward),
                              right=filter(in(gs), g.cod.forward))
    hc = open_game_net(h.net; left=filter(in(hs), h.dom.forward),
                              right=filter(in(hs), h.cod.forward))
    net = tensor_cospan(gc, hc).apex
    dom = GameBoundary(vcat(g.dom.forward, h.dom.forward),
                       vcat(g.dom.backward, h.dom.backward))
    cod = GameBoundary(vcat(g.cod.forward, h.cod.forward),
                       vcat(g.cod.backward, h.cod.backward))
    OpenGameMorphism(net, dom, cod, compose_par(g.lens, h.lens))
end

"""
    stackelberg_morphisms(; λ=0.3, c_reg=2.0, outcome=identity) -> (leader, follower)

A worked example exercising the **backward / payoff wiring** (note item 1). The
`leader` outputs a control `λ` on its forward port and receives a social value on
its backward port (converting it to a regulator cost); the `follower` consumes `λ`
forward, produces an outcome, and emits a social value backward. Composing
`leader ⊚ follower` threads `λ` forward AND the value backward — the Stackelberg
forward–backward structure realised at the morphism level.
"""
function stackelberg_morphisms(; λ::Float64=0.3, c_reg::Float64=2.0,
                                 social_value::Float64=0.5)
    leader_net = CostGameNet(DynamicGameNet([:reg]))
    follower_net = CostGameNet(DynamicGameNet([:S, :I, :R]))
    leader = open_morphism(leader_net;
        dom=GameBoundary(forward=Symbol[], backward=[:reg_cost]),
        cod=GameBoundary(forward=[:λ], backward=[:social_value]),
        lens=Lens(_ -> (λ, value -> c_reg * value)))      # forward: choose λ; backward: reg cost
    follower = open_morphism(follower_net;
        dom=GameBoundary(forward=[:λ], backward=[:social_value]),
        cod=GameBoundary(forward=[:outcome], backward=Symbol[]),
        lens=Lens(lam -> (1.0 - lam, _ -> social_value)))  # forward: outcome; backward: value
    (leader=leader, follower=follower)
end
