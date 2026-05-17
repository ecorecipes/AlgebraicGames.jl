# Game Nets: Schema-Based Game Construction
Simon Frost

## Introduction

In the previous vignettes, games were built from functions. This works,
but makes the game **opaque**: you cannot inspect its structure, query
its components, or compose it programmatically.

Following the pattern of
[AlgebraicPetri.jl](https://github.com/AlgebraicJulia/AlgebraicPetri.jl),
we represent games as **attributed C-sets** (ACSets) using
[Catlab.jl](https://github.com/AlgebraicJulia/Catlab.jl). A `GameNet`
extends a Petri net (epidemiological dynamics) with game-theoretic
structure: players, decisions, control links, and costs. The game is
**data, not code** — every component is a queryable database table, and
all solvers are generated automatically from the schema.

| Table    | Role                    | AlgebraicPetri analogue |
|----------|-------------------------|-------------------------|
| `S`      | States (compartments)   | Species                 |
| `T`      | Transitions (reactions) | Transitions             |
| `I`, `O` | Input/output arcs       | Input/output arcs       |
| `P`      | Players                 | — (new)                 |
| `D`      | Decisions (controls)    | — (new)                 |
| `CL`     | Control links           | — (new)                 |
| `K`      | Cost terms              | — (new)                 |

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add(["Catlab", "Plots"])
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using Plots
```

## Building an SIR Game from Scratch

### Step 1: Petri net (dynamics only)

We start with the SIR model as a Petri net. **Infection**
($S + I \to I + I$ at rate $\beta$) is catalytic: the infected
individual triggers a susceptible-to-infected transition without being
consumed. **Recovery** ($I \to R$ at rate $\gamma$) is spontaneous. No
players, no decisions — just disease dynamics.

``` julia
game = GameNet([:S, :I, :R],
    (:infection, 0.5) => ((:S, :I) => (:I, :I)),
    (:recovery, 0.25) => (:I => :R))
```

<div class="c-set">
<span class="c-set-summary">AlgebraicGames.GameNetACSet {S:3, T:2, I:3, O:3, P:0, D:0, CL:0, K:0, Name:0, Rate:0, Weight:0, Bound:0, CostType:0, Modifier:0, Target:0}</span>

|   S | sname |
|----:|------:|
|   1 |     S |
|   2 |     I |
|   3 |     R |

|   T |     tname | trate |
|----:|----------:|------:|
|   1 | infection |   0.5 |
|   2 |  recovery |  0.25 |

|   I |  it |  is |
|----:|----:|----:|
|   1 |   1 |   1 |
|   2 |   1 |   2 |
|   3 |   2 |   2 |

|   O |  ot |  os |
|----:|----:|----:|
|   1 |   1 |   2 |
|   2 |   1 |   2 |
|   3 |   2 |   3 |

</div>

    GameNet with 3 states, 2 transitions, 0 players, 0 decisions, 0 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5]
      recovery: I → R  [rate=0.25]

### Step 2: Add a player with a decision

We add a representative **individual** who chooses distancing
$u \in [0, 1]$. The control link with modifier `:complement` means the
effective transmission becomes $\beta(1-u)SI$ — when $u = 0$ there is no
distancing, when $u = 1$ the individual is completely isolated.

``` julia
add_player!(game, :individual)
add_decision!(game, :u, :individual; lb=0.0, ub=1.0)
add_control_link!(game, :u, :infection; modifier=:complement)
add_cost!(game, :infection_cost, :individual, :linear_state, :I, 1.0)
add_cost!(game, :distancing_cost, :individual, :quadratic_control, :u, 2.0)
```

    2

    GameNet with 3 states, 2 transitions, 1 players, 1 decisions, 2 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5 × (1-u)]
      recovery: I → R  [rate=0.25]
      Player :individual
        Decision :u ∈ [0.0, 1.0] modifies infection
        Cost :infection_cost = 1.0·linear_state(I)
        Cost :distancing_cost = 2.0·quadratic_control(u)

The printout now shows the control modifier:
`infection: S + I → I + I [rate=0.5 × (1-u)]`.

### Step 3: Query the ACSet

Because the game is a Catlab ACSet, every component is queryable.

    Tables: S=3 T=2 P=1 D=1 K=2
    States:      [:S, :I, :R]
    Players:     [:individual]
    Infection inputs:   [:S, :I]
    Infection controls: [:u]

### Step 4: One decision can drive multiple transition links

Control **links** and control **variables** are not the same thing. The
ACSet can attach the same decision to multiple transitions, possibly
with different modifiers. The control vector is ordered by
`dnames(game)`, so one decision still occupies **one slot** even if it
appears in several links.

``` julia
linked_game = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)
add_control_link!(linked_game, :u, :recovery; modifier=:direct)
```

    2

    GameNet with 3 states, 2 transitions, 1 players, 1 decisions, 2 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5 × (1-u)]
      recovery: I → R  [rate=0.25 × (u)]
      Player :individual
        Decision :u ∈ [0.0, 1.0] modifies infection, recovery
        Cost :infection_cost = 1.0·linear_state(I)
        Cost :distancing_cost = 2.0·quadratic_control(u)

    Decision order: [:u]  → control vectors are indexed as [u]

Here the same distancing/treatment decision `:u` reduces infection
through `(1-u)` and scales recovery through `u`. Even though there are
two control links, `acset_vectorfield` still expects a
**single-element** control vector.

## Composition: Add a Leader → Stackelberg

We add a government **regulator** with lockdown $\lambda \in [0, 0.5]$.
The effective rate becomes $\beta(1-u)(1-\lambda)SI$. The regulator
minimizes hospital overload ($\frac{c_{\text{inf}}}{2} I^2$) plus
economic damage ($\frac{c_\lambda}{2} \lambda^2$).

``` julia
add_player!(game, :regulator)
add_decision!(game, :λ, :regulator; lb=0.0, ub=0.5)
add_control_link!(game, :λ, :infection; modifier=:complement)
add_cost!(game, :reg_infection, :regulator, :quadratic_state, :I, 5.0)
add_cost!(game, :lockdown_cost, :regulator, :quadratic_control, :λ, 0.5)
```

    4

    GameNet with 3 states, 2 transitions, 2 players, 2 decisions, 4 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5 × (1-u) × (1-λ)]
      recovery: I → R  [rate=0.25]
      Player :individual
        Decision :u ∈ [0.0, 1.0] modifies infection
        Cost :infection_cost = 1.0·linear_state(I)
        Cost :distancing_cost = 2.0·quadratic_control(u)
      Player :regulator
        Decision :λ ∈ [0.0, 0.5] modifies infection
        Cost :reg_infection = 5.0·quadratic_state(I)
        Cost :lockdown_cost = 0.5·quadratic_control(λ)

The infection transition now has **two** modifiers: `(1-u) × (1-λ)`.

## Code Generation

The framework reads the schema to generate executable functions — no
hand-written ODEs.

For ACSet-generated functions, the control vector is ordered by decision
order. In the Stackelberg example below, that means `[u, λ]` because
`dnames(game) == [:u, :λ]`.

``` julia
vf = acset_vectorfield(game)
m = [0.99, 0.01, 0.0]
```

    3-element Vector{Float64}:
     0.99
     0.01
     0.0

    No controls:        dm = [-0.00495, 0.00245, 0.0025]
    Distancing u=0.3:   dm = [-0.003465, 0.000965, 0.0025]
    + lockdown λ=0.2:   dm = [-0.002772, 0.000272, 0.0025]

    Shared control u=0.3 on infection + recovery: dm = [-0.003465, 0.002715, 0.00075]

``` julia
cost_ind = acset_running_cost(game, :individual)
cost_reg = acset_running_cost(game, :regulator)
```

    #acset_running_cost##2 (generic function with 1 method)

    Individual cost(I=0.1, u=0.3): 0.19
    Regulator cost(I=0.1, λ=0.2):  0.035

## Convenience Constructors

``` julia
nash = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)
stack = StackelbergNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0, c_inf=5.0, c_lam=0.5)
```

<div class="c-set">
<span class="c-set-summary">AlgebraicGames.GameNetACSet {S:3, T:2, I:3, O:3, P:2, D:2, CL:2, K:4, Name:0, Rate:0, Weight:0, Bound:0, CostType:0, Modifier:0, Target:0}</span>

|   S | sname |
|----:|------:|
|   1 |     S |
|   2 |     I |
|   3 |     R |

|   T |     tname | trate |
|----:|----------:|------:|
|   1 | infection |   0.5 |
|   2 |  recovery |  0.25 |

|   I |  it |  is |
|----:|----:|----:|
|   1 |   1 |   1 |
|   2 |   1 |   2 |
|   3 |   2 |   2 |

|   O |  ot |  os |
|----:|----:|----:|
|   1 |   1 |   2 |
|   2 |   1 |   2 |
|   3 |   2 |   3 |

|   P |      pname |
|----:|-----------:|
|   1 | individual |
|   2 |  regulator |

|   D |  dp | dname | dlb | dub |
|----:|----:|------:|----:|----:|
|   1 |   1 |     u | 0.0 | 1.0 |
|   2 |   2 |     λ | 0.0 | 0.5 |

|  CL | cld | clt |      clmod |
|----:|----:|----:|-----------:|
|   1 |   1 |   1 | complement |
|   2 |   2 |   1 | complement |

|   K |  kp |           kname | kweight |             ktype | ktarget |
|----:|----:|----------------:|--------:|------------------:|--------:|
|   1 |   1 |  infection_cost |     1.0 |      linear_state |       I |
|   2 |   1 | distancing_cost |     2.0 | quadratic_control |       u |
|   3 |   2 |   reg_infection |     5.0 |   quadratic_state |       I |
|   4 |   2 |   lockdown_cost |     0.5 | quadratic_control |       λ |

</div>

    Nash:       1 player,  1 decision,  2 costs
    Stackelberg: 2 players, 2 decisions, 4 costs

## Summary

The schema is the **only specification**. From it, the framework
generates forward dynamics, backward costates, first-order conditions,
running costs, and MFG solvers. The transition from Nash to Stackelberg
is `add_player!` + `add_decision!` + `add_control_link!` + `add_cost!`.
