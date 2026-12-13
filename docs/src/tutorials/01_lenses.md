# Lenses: Bidirectional Computation Primitives
Simon Frost

## Introduction

In many mathematical problems, information flows in two directions. In
**game theory**, players observe the state of the world (forward) and
receive utility signals about the consequences of their actions
(backward). In **optimal control**, the population state evolves forward
in time while the adjoint/costate variables propagate cost information
backward. In **automatic differentiation**, primals flow forward while
adjoints flow backward.

A **lens** captures this bidirectional structure as a single object. It
packages a forward computation `x → y` with a backward computation
`r → s`, where the backward pass may depend on information from the
forward pass (the “residual”). Lenses compose sequentially (modeling
time-stepping or leader-follower structure) and in parallel (modeling
simultaneous actions or multi-group dynamics).

This vignette introduces the lens as the fundamental building block of
the AlgebraicGames framework. Everything else — open games, mean field
games, Stackelberg equilibria — is built on top of lenses.

## Setup

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add("Catlab")
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
```

## Identity Lens

The simplest lens passes everything through unchanged — it is the
identity morphism in the lens category. No transformation forward, no
transformation backward.

``` julia
id = identity_lens()
y, back = id.run(42)
```

    (42, identity)

    Forward:  42 → 42
    Backward: 10 → 10

## Pure Lens

A `pure_lens(f, g)` applies independent functions in each direction. The
backward function `g` does **not** depend on the forward input — there
is no shared state between the two passes. This is the simplest
non-trivial lens.

``` julia
double_halve = pure_lens(x -> 2x, r -> r / 2)
y, back = double_halve.run(5)
```

    (10, var"#5#6"())

    Forward:  5 → 10  (doubled)
    Backward: 8 → 4.0  (halved)

## Stateful Lens

A `stateful_lens(get, set)` is the classic getter/setter pattern from
functional programming. Crucially, the backward function depends on the
forward input `x` — this is the **residual**, captured in a closure.
This is what makes lenses more powerful than pairs of independent
functions.

In optimal control, the residual is the forward trajectory that the
backward (adjoint) pass needs to compute costates.

``` julia
sq_lens = stateful_lens(x -> x^2, (x, r) -> x + r)
y, back = sq_lens.run(3)
```

    (9, AlgebraicGames.var"#stateful_lens##2#stateful_lens##3"{Int64, var"#11#12"}(3, var"#11#12"()))

    Forward:  3 → 9  (squared)
    Backward: 1 → 4  (3 + 1 = 4, using residual x=3)

The backward function “remembers” `x = 3` from the forward pass. This is
exactly how adjoint methods work — the forward trajectory is stored and
reused during the backward sweep.

## Sequential Composition

Sequential composition chains two lenses: `l1` then `l2`. The forward
pass composes covariantly (`l2 ∘ l1`), while the backward pass composes
**contravariantly** — in reverse order (`back1 ∘ back2`). This reversal
is fundamental: it is why the backward sweep in optimal control goes
from time $T$ back to time $0$.

``` julia
l1 = pure_lens(x -> x + 1, r -> r * 2)   # forward: +1, backward: ×2
l2 = pure_lens(x -> x * 3, r -> r - 1)   # forward: ×3, backward: -1
l12 = compose_seq(l1, l2)

y, back = l12.run(5)
```

    (18, AlgebraicGames.var"#compose_seq##2#compose_seq##3"{var"#23#24", var"#17#18"}(var"#23#24"(), var"#17#18"()))

    Forward:  5 →(+1)→ 6 →(×3)→ 18
    Backward: 10 →(-1)→ 9 →(×2)→ 18

### Associativity

Lens composition is associative — `(l1;l2);l3 = l1;(l2;l3)`. This is
proved formally in `LensCategory.lean` (Result 5) and is what makes
lenses the morphisms of a category.

``` julia
l3 = pure_lens(x -> x - 2, r -> r + 5)
way1 = compose_seq(compose_seq(l1, l2), l3)
way2 = compose_seq(l1, compose_seq(l2, l3))

y1, b1 = way1.run(10)
y2, b2 = way2.run(10)
```

    (31, AlgebraicGames.var"#compose_seq##2#compose_seq##3"{AlgebraicGames.var"#compose_seq##2#compose_seq##3"{var"#29#30", var"#23#24"}, var"#17#18"}(AlgebraicGames.var"#compose_seq##2#compose_seq##3"{var"#29#30", var"#23#24"}(var"#29#30"(), var"#23#24"()), var"#17#18"()))

    ((l1;l2);l3)(10) = 31,  backward(0) = 8
    (l1;(l2;l3))(10) = 31,  backward(0) = 8
    Associative: true

## Parallel Composition

Parallel composition runs two lenses side-by-side on tuples — the
monoidal product `⊗`. This models **simultaneous** independent
computations: two players choosing actions at the same time, or two
population groups evolving in parallel.

``` julia
la = pure_lens(x -> x + 1, identity)
lb = pure_lens(x -> x * 2, identity)
lab = compose_par(la, lb)

y, back = lab.run((5, 3))
```

    ((6, 6), AlgebraicGames.var"#compose_par##2#compose_par##3"{typeof(identity), typeof(identity)}(identity, identity))

    Forward:  (5, 3) → (6, 6)
    Backward: (10, 20) → (10, 20)

## Payoff Lens

A `payoff_lens(f)` converts forward output into backward payoff — it
“closes” a computation by bending the forward wire into the backward
channel. In game theory, this is the **counit**: it takes the players’
actions and returns their payoffs, which then flow backward to inform
future decisions.

``` julia
pl = payoff_lens(x -> x * 10)
y, back = pl.run(5)
```

    (nothing, AlgebraicGames.var"#payoff_lens##2#payoff_lens##3"{Int64, var"#38#39"}(5, var"#38#39"()))

    Forward:  5 → nothing  (nothing — terminal)
    Backward: anything → 50  (payoff = 5 × 10)

## Connection to the MFG Forward-Backward Sweep

The lens structure directly encodes the forward-backward ODE sweep used
in mean field games. Each Euler time step of the SIR model is a
**stateful lens**: the forward pass advances the population state
$(S, I, R)$, and the backward pass propagates the value function
$(J_S, J_I, J_R)$ using the population state as a residual.

``` julia
β, γ, Δt = 0.5, 0.25, 0.1
euler_step = stateful_lens(
    m -> [m[1] - β*m[1]*m[2]*Δt, m[2] + (β*m[1]*m[2] - γ*m[2])*Δt, m[3] + γ*m[2]*Δt],
    (m, J) -> J .+ [0.0, 1.0, 0.0] .* Δt
)

m0 = [0.99, 0.01, 0.0]
m1, back = euler_step.run(m0)
println("Forward: S₀=$(m0[1]) → S₁=$(round(m1[1], digits=4))")
println("         I₀=$(m0[2]) → I₁=$(round(m1[2], digits=4))")
J1 = [0.0, 0.0, 0.0]
J0 = back(J1)
```

    Forward: S₀=0.99 → S₁=0.9895
             I₀=0.01 → I₁=0.0102

    3-element Vector{Float64}:
     0.0
     0.1
     0.0

    Backward: J(1)=[0.0, 0.0, 0.0] → J(0)=[0.0, 0.1, 0.0]

The key insight: **composing $N$ Euler step lenses gives the full
forward-backward sweep**. The forward sweep computes
$m(0) \to m(1) \to \ldots \to m(T)$, and the backward sweep computes
$J(T) \to J(T{-}1) \to \ldots \to J(0)$, with each backward step using
the stored forward state as its residual. This is proved formally in
`ForwardBackward.lean` (Results 27b–27d).

## Summary

| Constructor               | Forward     | Backward    | Shared state? |
|---------------------------|-------------|-------------|---------------|
| `identity_lens()`         | `id`        | `id`        | No            |
| `pure_lens(f, g)`         | `f`         | `g`         | No            |
| `stateful_lens(get, set)` | `get(x)`    | `set(x, r)` | Yes (`x`)     |
| `payoff_lens(f)`          | `→ nothing` | `→ f(x)`    | Yes (`x`)     |

| Composition | Forward | Backward | Models |
|----|----|----|----|
| `compose_seq(l1, l2)` | `l2 ∘ l1` | `back1 ∘ back2` | Stackelberg, time stepping |
| `compose_par(l1, l2)` | `(l1, l2)` | `(back1, back2)` | Simultaneous moves, multi-group |
