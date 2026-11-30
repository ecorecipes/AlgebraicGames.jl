#=
MixedGames: tooling for the mixed ACSet / open-game category.

- `GameBoundary`: forward ports (states/observations flowing right) and backward ports
  (payoffs/costates/continuation wires flowing left).
- `OpenGameMorphism`: a game net over a boundary cospan decorated by its executable `Lens`.
- `hcompose` (`⊚`): glues structural nets along shared forward state ports by genuine
  pushout (`compose_cospan`) and composes lens decorations sequentially.
- `tensor_morphism`: disjoint union of boundaries/nets and parallel tensor of lenses.
- `semantics`: functor sending `OpenGameMorphism` to its executable `Lens`.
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
function GameBoundary(; forward=Symbol[], backward=Symbol[])
    return GameBoundary(collect(Symbol, forward), collect(Symbol, backward))
end
function Base.:(==)(a::GameBoundary, b::GameBoundary)
    return a.forward == b.forward && a.backward == b.backward
end
function Base.hash(a::GameBoundary, h::UInt)
    return hash(a.forward, hash(a.backward, hash(:GameBoundary, h)))
end

"""
    OpenGameMorphism

A horizontal morphism `dom → cod` in the mixed category: a game `net` over the
boundary cospan `dom → net ← cod`, decorated by its executable `lens` (forward
`dom.forward → cod.forward`, backward `cod.backward → dom.backward`).
"""
struct OpenGameMorphism{L<:Lens}
    net::CostGameNet
    dom::GameBoundary
    cod::GameBoundary
    lens::L
end

"""
    open_morphism(net::CostGameNet; dom::GameBoundary, cod::GameBoundary, lens::Lens) -> OpenGameMorphism

Present a game `net` as an open morphism with the given forward/backward boundary
and executable `lens` decoration.
"""
open_morphism(net::CostGameNet; dom::GameBoundary, cod::GameBoundary, lens::Lens) = OpenGameMorphism(net,
                                                                                                     dom,
                                                                                                     cod,
                                                                                                     lens)

"""
    identity_morphism(b::GameBoundary) -> OpenGameMorphism

The identity morphism on a boundary `b`: an empty-apex net with `dom = cod = b` and
the identity lens. Acts as an exact left and right unit for [`hcompose`](@ref) on both
the lens semantics and the underlying structural `CostGameNet` (without injecting phantom
informational ports as states).
"""
function identity_morphism(b::GameBoundary)
    net = CostGameNet(DynamicGameNet(Symbol[]))
    return OpenGameMorphism(net, b, b, identity_lens())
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
    hcompose(g::OpenGameMorphism, h::OpenGameMorphism) -> OpenGameMorphism
    g ⊚ h

Horizontal composition `dom(g) → cod(h)`. Requires `cod(g) == dom(h)`. The
structural nets are glued along the shared forward state ports by pushout
([`compose_cospan`](@ref)); the decoration is threaded by lens composition, wiring
both the forward states and the backward payoff/costate ports.
"""
function hcompose(g::OpenGameMorphism, h::OpenGameMorphism)
    g.cod == h.dom ||
        throw(GameInterfaceMismatchError("hcompose",
                                         "non-composable boundaries: cod(g) = $(g.cod) != dom(h) = $(h.dom)"))
    gs = Set(g.net.dynamics.states)
    hs = Set(h.net.dynamics.states)
    glue = [i
            for i in eachindex(g.cod.forward)
            if g.cod.forward[i] in gs && h.dom.forward[i] in hs]
    gc = open_game_net(g.net; left=filter(in(gs), g.dom.forward),
                       right=[g.cod.forward[i] for i in glue])
    hc = open_game_net(h.net; left=[h.dom.forward[i] for i in glue],
                       right=filter(in(hs), h.cod.forward))
    net = compose_cospan(gc, hc).apex
    return OpenGameMorphism(net, g.dom, h.cod, compose_seq(g.lens, h.lens))
end

"""
    g ⊚ h

Infix alias for [`hcompose`](@ref)`(g, h)`, horizontal composition of open game morphisms.
"""
const ⊚ = hcompose

"""
    tensor_morphism(g::OpenGameMorphism, h::OpenGameMorphism) -> OpenGameMorphism

Monoidal product: disjoint boundaries (forward/backward ports concatenated),
disjoint union of apex nets, and the parallel (tensor) product of the lens decorations.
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
    return OpenGameMorphism(net, dom, cod, compose_par(g.lens, h.lens))
end

"""
    stackelberg_morphisms(; λ=0.3, c_reg=2.0, social_value=0.5) -> (leader, follower)

A worked example exercising backward / payoff wiring. The `leader` outputs a control
`λ` on its forward port and receives a social value on its backward port (converting it
to a regulator cost `c_reg * social_value`); the `follower` consumes `λ` forward,
produces `outcome = 1 - λ`, and emits `social_value` backward. Composing
`leader ⊚ follower` threads `λ` forward and the value backward.
"""
function stackelberg_morphisms(; λ::Float64=0.3, c_reg::Float64=2.0,
                               social_value::Float64=0.5)
    leader_net = CostGameNet(DynamicGameNet([:reg]))
    follower_net = CostGameNet(DynamicGameNet([:S, :I, :R]))
    leader = open_morphism(leader_net;
                           dom=GameBoundary(; forward=Symbol[], backward=[:reg_cost]),
                           cod=GameBoundary(; forward=[:λ], backward=[:social_value]),
                           lens=Lens(_ -> (λ, value -> c_reg * value)))
    follower = open_morphism(follower_net;
                             dom=GameBoundary(; forward=[:λ], backward=[:social_value]),
                             cod=GameBoundary(; forward=[:outcome], backward=Symbol[]),
                             lens=Lens(lam -> (1.0 - lam, _ -> social_value)))
    return (leader=leader, follower=follower)
end
