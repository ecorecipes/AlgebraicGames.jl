# AlgebraicGames.jl

A compositional game theory framework for Julia, combining category theory (lenses, open games) with epidemiological mean field games.

## Features

- **Lenses**: Bidirectional transformations with sequential and parallel composition
- **Open Games**: Strategy-parameterized lenses with Nash equilibrium checking
- **Game Nets (ACSets)**: Transparent, inspectable game schemas using [Catlab.jl](https://github.com/AlgebraicJulia/Catlab.jl), following the [AlgebraicPetri.jl](https://github.com/AlgebraicJulia/AlgebraicPetri.jl) pattern
- **Mean Field Games**: Forward-backward ODE solvers for Nash, Social Optimum, and Stackelberg equilibria
- **Formal Proofs**: Lean 4 verification of categorical and game-theoretic properties

## Quick Start

```julia
using AlgebraicGames

# Build an SIR game from the schema
game = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)

# Inspect
show(stdout, MIME"text/plain"(), game)

# Solve Nash equilibrium
prob = acset_to_mfg_problem(game, Dict(:S=>0.99, :I=>0.01, :R=>0.0);
                            T=100.0, Δt=0.1, type=:nash, player=:individual)
sol = solve_nash_mfg(prob)

# Compose: add a leader → Stackelberg
stack = StackelbergNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0, c_inf=5.0, c_lam=0.5)
```

## Category-Theoretic Interface

The executable layers expose standard categorical operators:

```julia
l1 ⋅ l2        # left-to-right sequential composition
l2 ∘ l1        # Base Julia right-to-left composition
l1 ⊗ l2        # monoidal / parallel composition
𝟙(Lens)        # identity lens
𝟙(OpenGame)    # identity open game
braid(Lens)    # tensor symmetry
braid(OpenGame)
```

For schema-level game nets, `⋅` and `⊗` are currently thin aliases for the existing
`compose_games_sequential` and `compose_games_parallel` functions. These preserve
the current name-merging semantics, but they are not yet a substitute for a
pushout-based Catlab composition over a fully open game boundary.

### Note: tooling needed for a mixed ACSet/open-game category

`OpenACSetTypes(GameNetUntyped, :S)` supports AlgebraicPetri-style stratification
by gluing shared state variables. A category that genuinely combines ACSets with
open games needs more structure:

1. A boundary schema exposing not only states, but also observations, decisions,
   actions, control links, payoff/costate ports, and continuation wires.
2. A double-category or decorated-cospan/equipment formulation where horizontal
   morphisms are open game ACSets, vertical morphisms are boundary maps, and
   2-cells are ACSet homomorphisms preserving game data.
3. Pushout-based composition over the chosen boundary schema, replacing ad hoc
   name-mangling with law-tested associativity and unit isomorphisms.
4. Lax/strong monoidal functors from schema morphisms to executable `OpenGame`,
   `Lens`, and `MFGProblem` targets, with functoriality tests.
5. A separate fixed-point algebra for mean-field feedback; this should not be
   advertised as a categorical trace unless the trace axioms are satisfied.

## Vignettes

| # | Title | Topics |
|---|-------|--------|
| 01 | Lenses | Bidirectional computation, composition laws |
| 02 | Classic Games | Open-game primitives, PD, coordination, trust game, simultaneous/sequential composition |
| 03 | Game Nets | ACSet schema, inspection, shared controls, modifiers, composition, code generation |
| 04 | Epidemic Games | Nash, SO, Stackelberg from one schema, calibrated welfare comparison |
| 05 | Optimal Control | JuMP/Ipopt lockdown, vaccination, flattening (EpiPolicies) |
| 06 | Validation | FB sweep vs JuMP for Nash/SO, plus Stackelberg MPEC benchmark |
| 07 | Vaccination Games | Nash, Social Optimum, finite-N DP, mean-field convergence, Price of Anarchy |
| 08 | FBSDE Stackelberg | Stochastic particle solver (Lux.jl + Enzyme), SIR and SEIRD, comparison with deterministic |
| 09 | Ethical Interventions | Quarantine, isolation, vaccination benefit quantification, compliance games, Price of Anarchy |
| 10 | SIR Ethical Interventions | ODE dynamics, peak prevalence, curve flattening, capacity-aware planning, SIR–branching process equivalence |

## Package Structure

```
src/
  AlgebraicGames.jl    # Main module
  Lenses.jl            # Bidirectional transformations
  OpenGames.jl         # Open games, composition, decision nodes
  Equilibria.jl        # Nash equilibrium checking
  MeanFieldGames.jl    # Forward-backward ODE solvers
  GameNets.jl          # Schema-based game representation (plain structs)
  CategoricalGames.jl  # General categorical game framework
  ACSetGames.jl        # Catlab ACSet game schema
  Examples.jl          # PD, coordination, trust game
proofs/
  AlgebraicGamesProofs/ # Lean 4 formal proofs
vignettes/
  01-06                 # Quarto vignettes (Julia engine)
```

## References

- Ghani, Hedges, Winschel & Zahn (2018), "Compositional Game Theory"
- Aurell, Carmona, Dayanıklı & Laurière (2022), "Optimal incentives to mitigate epidemics"
- Libkind et al. (2022), "An Algebraic Framework for Structured Epidemic Modeling"

## License

MIT
