import AlgebraicGamesProofs.LensCategory
import AlgebraicGamesProofs.MonoidalLens
import AlgebraicGamesProofs.NashEquilibrium
import AlgebraicGamesProofs.WelfareOrdering
import AlgebraicGamesProofs.SIRDynamics
import AlgebraicGamesProofs.ForwardBackward
import AlgebraicGamesProofs.DiscreteTimeOpenGames
import AlgebraicGamesProofs.OpenGameCospan
import AlgebraicGamesProofs.Stratification
import AlgebraicGamesProofs.Coend
import AlgebraicGamesProofs.MixedGames
import AlgebraicGamesProofs.FixedPoint
import AlgebraicGamesProofs.Externality
import AlgebraicGamesProofs.CoarseGrain
import AlgebraicGamesProofs.Institutions
import AlgebraicGamesProofs.Rewiring
import AlgebraicGamesProofs.Observation
import AlgebraicGamesProofs.CooperativeGames
import AlgebraicGamesProofs.MechanismDesign
import AlgebraicGamesProofs.SocialChoice

/-!
# AlgebraicGamesProofs

Formal verification of the mathematical foundations of `AlgebraicGames.jl`,
a compositional game theory framework for mean field epidemic games.

## Structure

| Module | Claims | Status |
|--------|--------|--------|
| **LensCategory** | Lenses form a category; pure lens, payoff lens | ✓ 10 results |
| **MonoidalLens** | Parallel composition, interchange, swap | ✓ 4 results |
| **NashEquilibrium** | Nash/SPE definitions, PD, coordination, backward induction | ✓ 10 results |
| **WelfareOrdering** | PoA ≥ 1, welfare hierarchy SO ≤ Stack ≤ Nash | ✓ 5 results |
| **SIRDynamics** | Conservation, J_I, FOC, costates, Euler, stoichiometry | ✓ 15 results |
| **ForwardBackward** | MFG forward-backward = lens composition | ✓ 8 results |
| **DiscreteTimeOpenGames** | Deterministic stages as open games, Bellman recursion | ✓ 13 results |
| **OpenGameCospan** | Composition by pushout: universal property, unit iso, conservation | ✓ |
| **Stratification** | Typed-pullback stratification: pullback UP, identity-leg iso | ✓ |
| **Coend** | Mean-field coupling as a coend: bilinearity, graphon-limit exactness | ✓ |
| **MixedGames** | Open-game decoration: semantics functor functorial, interchange | ✓ |
| **FixedPoint** | Banach: contraction ⇒ unique fixed point, geometric Picard steps | ✓ |
| **Externality** | Externality decomposition, accumulated nonnegativity, PoA ≥ 1 | ✓ |
| **CoarseGrain** | Network→graphon block-average: constant-recovery consistency | ✓ |
| **Institutions** | Policy institutions: composition associative/unital, subsidy reduces cost | ✓ |
| **Rewiring** | Local rewiring preserves per-transition mass balance | ✓ |
| **Observation** | Reporting channels compose; belief update is convex | ✓ |

## References

- Ghani, Hedges, Winschel & Zahn (2018), "Compositional Game Theory"
- Atkey et al. (2020), "Compositional Game Theory, Compositionally"
- Capucci et al. (2021), "Towards Foundations of Categorical Cybernetics"
- `AlgebraicGames.jl` source code in `../src/`
-/
