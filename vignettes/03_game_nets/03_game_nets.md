# Game Nets: Schema-Based Game Construction
Simon Frost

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

## What is a Game Net?

A `GameNet` is a Catlab ACSet — a labelled Petri net extended with
players, decisions, control links, and costs. It is the **single
specification** from which all solvers are generated.

## Building from Scratch

### Step 1: Petri net (dynamics only)

``` julia
game = GameNet([:S, :I, :R],
    (:infection, 0.5) => ((:S, :I) => (:I, :I)),
    (:recovery, 0.25) => (:I => :R))
show(stdout, MIME"text/plain"(), game)
```

    GameNet with 3 states, 2 transitions, 0 players, 0 decisions, 0 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5]
      recovery: I → R  [rate=0.25]

### Step 2: Add a player with a decision and cost

``` julia
add_player!(game, :individual)
add_decision!(game, :u, :individual; lb=0.0, ub=1.0)
add_control_link!(game, :u, :infection; modifier=:complement)
add_cost!(game, :infection_cost, :individual, :linear_state, :I, 1.0)
add_cost!(game, :distancing_cost, :individual, :quadratic_control, :u, 2.0)
show(stdout, MIME"text/plain"(), game)
```

    GameNet with 3 states, 2 transitions, 1 players, 1 decisions, 2 costs
      States: S, I, R
      infection: S + I → I + I  [rate=0.5 × (1-u)]
      recovery: I → R  [rate=0.25]
      Player :individual
        Decision :u ∈ [0.0, 1.0] modifies infection
        Cost :infection_cost = 1.0·linear_state(I)
        Cost :distancing_cost = 2.0·quadratic_control(u)

The transition now shows its control modifier:
`infection: S + I → I + I [rate=0.5 × (1-u)]`.

### Step 3: Query the ACSet

``` julia
println("Tables: S=$(ns(game)) T=$(nt(game)) P=$(np(game)) D=$(nd(game)) K=$(nk(game))")
println("States:      ", snames(game))
println("Players:     ", pnames(game))
println("Decisions:   ", dnames(game))
println("Infection inputs:   ", [sname(game, s) for s in tinputs(game, 1)])
println("Infection controls: ", [dname(game, subpart(game, cl, :cld)) for cl in tcontrols(game, 1)])
```

    Tables: S=3 T=2 P=1 D=1 K=2
    States:      [:S, :I, :R]
    Players:     [:individual]
    Decisions:   [:u]
    Infection inputs:   [:S, :I]
    Infection controls: [:u]

## Composition: Add a Leader → Stackelberg

``` julia
add_player!(game, :regulator)
add_decision!(game, :λ, :regulator; lb=0.0, ub=0.5)
add_control_link!(game, :λ, :infection; modifier=:complement)
add_cost!(game, :reg_infection, :regulator, :quadratic_state, :I, 5.0)
add_cost!(game, :lockdown_cost, :regulator, :quadratic_control, :λ, 0.5)
show(stdout, MIME"text/plain"(), game)
```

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

The infection transition now has **two** modifiers:
`rate=0.5 × (1-u) × (1-λ)`.

## Code Generation

### Vectorfield (forward dynamics)

``` julia
vf = acset_vectorfield(game)
m = [0.99, 0.01, 0.0]

println("No controls:        dm = ", round.(vf(m, [0.0, 0.0], 0), digits=6))
println("Distancing u=0.3:   dm = ", round.(vf(m, [0.3, 0.0], 0), digits=6))
println("+ lockdown λ=0.2:   dm = ", round.(vf(m, [0.3, 0.2], 0), digits=6))
```

    No controls:        dm = [-0.00495, 0.00245, 0.0025]
    Distancing u=0.3:   dm = [-0.003465, 0.000965, 0.0025]
    + lockdown λ=0.2:   dm = [-0.002772, 0.000272, 0.0025]

### Running cost

``` julia
cost_ind = acset_running_cost(game, :individual)
cost_reg = acset_running_cost(game, :regulator)
println("Individual cost(I=0.1, u=0.3): ", round(cost_ind([0.9,0.1,0.0], [0.3,0.0], 0), digits=4))
println("Regulator cost(I=0.1, λ=0.2):  ", round(cost_reg([0.9,0.1,0.0], [0.0,0.2], 0), digits=4))
```

    Individual cost(I=0.1, u=0.3): 0.19
    Regulator cost(I=0.1, λ=0.2):  0.035

## Convenience Constructors

``` julia
nash = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)
stack = StackelbergNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0, c_inf=5.0, c_lam=0.5)
println("Nash:       $(np(nash)) player,  $(nd(nash)) decision,  $(nk(nash)) costs")
println("Stackelberg: $(np(stack)) players, $(nd(stack)) decisions, $(nk(stack)) costs")
```

    Nash:       1 player,  1 decision,  2 costs
    Stackelberg: 2 players, 2 decisions, 4 costs

## Summary

| Component             | ACSet Table       | Purpose                          |
|-----------------------|-------------------|----------------------------------|
| States `S`            | Compartments      | SIR population dynamics          |
| Transitions `T`       | Reactions         | Mass-action rate processes       |
| Input/Output `I`, `O` | Stoichiometry     | What’s consumed/produced         |
| Players `P`           | Decision makers   | Who optimizes                    |
| Decisions `D`         | Control variables | What they choose                 |
| Control links `CL`    | Modifiers         | How decisions affect transitions |
| Costs `K`             | Objectives        | What they minimize               |

The schema is the **only specification**. Everything else — dynamics,
costates, FOCs, JuMP models — is generated from it.
