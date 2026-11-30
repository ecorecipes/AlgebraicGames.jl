# AlgebraicGames.jl

Compositional game theory, open game nets, policy institutions, profunctor mean-field
coupling, and formal Lean 4 proofs for the [`ecorecipes`](https://ecorecipes.github.io/)
Julia ecosystem.

## Core Layers

- **Symmetric Monoidal Lenses (`Lens{F}`)** — parametric bidirectional transformations
  composing sequentially (`⋅`, `∘`) and in parallel (`⊗`) with verified associator,
  unitor, braiding, triangle, pentagon, and hexagon laws.
- **Open Games (`OpenGame`)** — strategy-parameterised lenses with feasible best-response
  diagnostics ([`check_equilibrium`](@ref), [`is_game_equilibrium`](@ref)), simultaneous
  games, and sequential / subgame-perfect games.
- **Structured & Decorated Cospans (`GameCospan`, `OpenGameMorphism`)** — genuine
  union-find pushout composition (`⋄`), disjoint-union tensor (`⊠`), relabelling-invariant
  isomorphism checks ([`cospan_isomorphic`](@ref)), horizontal decorated-cospan composition
  (`⊚`), and Catlab ACSet schemas ([`SchLabelledGameNet`](@ref), [`GameNetACSet`](@ref)).
- **Mean-Field Games, Institutions & Coupling** — forward-backward ODE solvers,
  [`Institution`](@ref) endomorphisms subtyping `EcologicalInterfaces.AbstractEcologicalAction`,
  [`ProfunctorCoupling`](@ref) coends and measure-weighted [`coarse_grain`](@ref) with
  exact [`coarsening_defect`](@ref), reporting lenses, and optional neural FBSDE solvers.
- **Lean 4.30 Proofs & SA-PASS Shadows (`proofs/`)** — machine-checked Lean 4 formalisation
  with 100% axiom audit (`propext`, `Classical.choice`, `Quot.sound`) and ShadowBench
  SA-PASS semantic-alignment shadow modules.
