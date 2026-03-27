/-!
# AlgebraicGamesProofs

Formal verification of the mathematical foundations of `AlgebraicGames.jl`,
a compositional game theory framework for mean field epidemic games.

## Structure

| Module | Claims | Status |
|--------|--------|--------|
| **LensCategory** | Lenses form a category (identity, associativity) | ✓ Proved |
| **MonoidalLens** | Parallel composition gives symmetric monoidal structure | ✓ Proved |
| **NashEquilibrium** | Nash equilibrium definition, PD and coordination examples | ✓ Proved |
| **WelfareOrdering** | Price of Anarchy ≥ 1, welfare hierarchy SO ≤ Stack ≤ Nash | ✓ Proved |
| **SIRDynamics** | SIR conservation law, analytical J_I solution, FOC derivations | ✓ Proved |
| **ForwardBackward** | MFG forward-backward = lens composition (Result 27) | ✓ Proved |

## References

- Ghani, Hedges, Winschel & Zahn (2018), "Compositional Game Theory"
- Atkey et al. (2020), "Compositional Game Theory, Compositionally"
- Capucci et al. (2021), "Towards Foundations of Categorical Cybernetics"
- `AlgebraicGames.jl` source code in `../src/`
-/

import AlgebraicGamesProofs.LensCategory
import AlgebraicGamesProofs.MonoidalLens
import AlgebraicGamesProofs.NashEquilibrium
import AlgebraicGamesProofs.WelfareOrdering
import AlgebraicGamesProofs.SIRDynamics
import AlgebraicGamesProofs.ForwardBackward
