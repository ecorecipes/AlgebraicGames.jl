# Lenses: Bidirectional Computation Primitives
Simon Frost

## Introduction

A **lens** is a bidirectional transformation — the fundamental building
block of compositional game theory. It captures the forward-backward
structure shared by game theory (observations forward, utilities
backward), optimal control (states forward, costates backward), and
automatic differentiation (primals forward, adjoints backward).

A `Lens` packages `run(x) -> (y, backward)` where `backward(r) -> s`:

- **Forward**: `x → y` (covariant flow)
- **Backward**: `r → s` (contravariant flow, may depend on `x` via
  closure)

## Setup

``` julia
using Pkg
Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../.."));
    Pkg.add("Catlab")
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
```

## Identity Lens

The simplest lens passes everything through unchanged — the identity
morphism.

``` julia
id = identity_lens()
y, back = id.run(42)
println("Forward:  42 → $y")
println("Backward: 10 → $(back(10))")
```

    Forward:  42 → 42
    Backward: 10 → 10

## Pure Lens

A `pure_lens(f, g)` applies independent functions forward and backward —
no shared state.

``` julia
double_halve = pure_lens(x -> 2x, r -> r / 2)
y, back = double_halve.run(5)
println("Forward:  5 → $y  (doubled)")
println("Backward: 8 → $(back(8))  (halved)")
```

    Forward:  5 → 10  (doubled)
    Backward: 8 → 4.0  (halved)

## Stateful Lens

A `stateful_lens(get, set)` is the classic getter/setter pattern. The
backward function depends on the forward input — the “residual” captured
in the closure.

``` julia
# get: extract the square, set: add the backward signal to the original input
sq_lens = stateful_lens(x -> x^2, (x, r) -> x + r)
y, back = sq_lens.run(3)
println("Forward:  3 → $y  (squared)")
println("Backward: 1 → $(back(1))  (3 + 1 = 4, using residual x=3)")
```

    Forward:  3 → 9  (squared)
    Backward: 1 → 4  (3 + 1 = 4, using residual x=3)

The backward function “remembers” `x = 3` from the forward pass. This is
exactly how adjoint methods work in optimal control — the forward
trajectory is stored and reused during the backward sweep.

## Sequential Composition

Sequential composition chains two lenses: `l1` then `l2`. Forward
composes covariantly, backward composes contravariantly (in reverse
order).

``` julia
l1 = pure_lens(x -> x + 1, r -> r * 2)   # forward: +1, backward: ×2
l2 = pure_lens(x -> x * 3, r -> r - 1)   # forward: ×3, backward: -1
l12 = compose_seq(l1, l2)

y, back = l12.run(5)
println("Forward:  5 →(+1)→ 6 →(×3)→ $y")
println("Backward: 10 →(-1)→ 9 →(×2)→ $(back(10))")
```

    Forward:  5 →(+1)→ 6 →(×3)→ 18
    Backward: 10 →(-1)→ 9 →(×2)→ 18

### Associativity

Composition is associative — this is proved formally in
`LensCategory.lean` (Result 5).

``` julia
l3 = pure_lens(x -> x - 2, r -> r + 5)
way1 = compose_seq(compose_seq(l1, l2), l3)
way2 = compose_seq(l1, compose_seq(l2, l3))

y1, b1 = way1.run(10)
y2, b2 = way2.run(10)
println("((l1;l2);l3)(10) = $y1,  backward(0) = $(b1(0))")
println("(l1;(l2;l3))(10) = $y2,  backward(0) = $(b2(0))")
println("Associative: $(y1 == y2 && b1(0) == b2(0))")
```

    ((l1;l2);l3)(10) = 31,  backward(0) = 8
    (l1;(l2;l3))(10) = 31,  backward(0) = 8
    Associative: true

## Parallel Composition

Parallel composition runs two lenses side-by-side on tuples — the
monoidal product `⊗`.

``` julia
la = pure_lens(x -> x + 1, identity)
lb = pure_lens(x -> x * 2, identity)
lab = compose_par(la, lb)

y, back = lab.run((5, 3))
println("Forward:  (5, 3) → $y")
println("Backward: (10, 20) → $(back((10, 20)))")
```

    Forward:  (5, 3) → (6, 6)
    Backward: (10, 20) → (10, 20)

## Payoff Lens

A `payoff_lens(f)` converts forward output into backward payoff — it
“closes” a computation by bending the forward wire into the backward
channel.

``` julia
pl = payoff_lens(x -> x * 10)
y, back = pl.run(5)
println("Forward:  5 → $y  (nothing — terminal)")
println("Backward: anything → $(back(:ignored))  (payoff = 5 × 10)")
```

    Forward:  5 → nothing  (nothing — terminal)
    Backward: anything → 50  (payoff = 5 × 10)

This is the **counit** of the game framework: it takes actions and
returns payoffs.

## Connection to the MFG Forward-Backward Sweep

The lens structure directly encodes the forward-backward ODE sweep used
in mean field games:

``` julia
# A single Euler step as a stateful lens
# Forward: m(t) → m(t+1)  (population dynamics)
# Backward: J(t+1) → J(t)  (value function, using m(t) as residual)
β, γ, Δt = 0.5, 0.25, 0.1
euler_step = stateful_lens(
    m -> [m[1] - β*m[1]*m[2]*Δt, m[2] + (β*m[1]*m[2] - γ*m[2])*Δt, m[3] + γ*m[2]*Δt],
    (m, J) -> J .+ [0.0, 1.0, 0.0] .* Δt   # simplified backward
)

m0 = [0.99, 0.01, 0.0]
m1, back = euler_step.run(m0)
println("Forward: S₀=$(m0[1]) → S₁=$(round(m1[1], digits=4))")
println("         I₀=$(m0[2]) → I₁=$(round(m1[2], digits=4))")
J1 = [0.0, 0.0, 0.0]
J0 = back(J1)
println("Backward: J(1)=$J1 → J(0)=$(round.(J0, digits=4))")
```

    Forward: S₀=0.99 → S₁=0.9895
             I₀=0.01 → I₁=0.0102
    Backward: J(1)=[0.0, 0.0, 0.0] → J(0)=[0.0, 0.1, 0.0]

The key insight: **composing N Euler step lenses gives the full
forward-backward sweep**. This is proved formally in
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
