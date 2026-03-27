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

## Vignettes

| # | Title | Topics |
|---|-------|--------|
| 01 | Lenses | Bidirectional computation, composition laws |
| 02 | Classic Games | PD, coordination, trust game, compositional construction |
| 03 | Game Nets | ACSet schema, inspection, composition, code generation |
| 04 | Epidemic Games | Nash, SO, Stackelberg from one schema, welfare hierarchy |
| 05 | Optimal Control | JuMP/Ipopt lockdown, vaccination, flattening (EpiPolicies) |
| 06 | Validation | FB sweep matches JuMP for all game types |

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
