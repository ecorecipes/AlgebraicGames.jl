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

Formal verification of the mathematical foundations of `AlgebraicGames.jl` for the
`ecorecipes` Julia 1.13 ecosystem. All 20 modules compile under Lean 4.30.0 with
`set_option autoImplicit false`, targeted Mathlib imports, zero `sorry`/`admit`/`axiom`,
100% axiom auditing in `Audit.lean`, and full ShadowBench SA-PASS semantic-alignment
verification in `AlgebraicGamesProofs/Shadows/*.lean`.

## Structure

| Module | Verified claims |
|--------|-----------------|
| **LensCategory** | Category laws for sequential lenses, pure-lens functoriality, payoff counit |
| **MonoidalLens** | Symmetric monoidal lenses: interchange, unitors, associator, braiding, triangle/pentagon/hexagon |
| **NashEquilibrium** | 2-player Nash/SPE, PD & Coordination benchmarks, uniqueness of strict-dominant NE |
| **WelfareOrdering** | `StackelbergGame` welfare ordering `C_SO ≤ C_Stack ≤ C_Nash`, PoA/PoS/VoR bounds & factorisation |
| **SIRDynamics** | SIR/lockdown/SEIRD conservation, N-step Euler conservation, Nash FOC, clamped quadratic optimality |
| **ForwardBackward** | N-step forward-backward MFG sweep = sequential Euler-lens composition |
| **DiscreteTimeOpenGames** | Deterministic stages as open games, Bellman recursion, finite-horizon rollout & backward induction |
| **OpenGameCospan** | Pushout universal property (existence & uniqueness), unit equivalence, compositional conservation |
| **Stratification** | Typed-pullback universal property, identity-leg equivalence, stratified conservation |
| **Coend** | Profunctor coend bilinearity & monotonicity, midpoint quadrature affine exactness (graphon limit) |
| **MixedGames** | `DecoratedOpenMorphism` pushout state equivalences (left/right unit & assoc), conservation, semantics functoriality, double-category interchange |
| **FixedPoint** | Banach fixed-point existence, uniqueness, geometric decay, a-priori & a-posteriori residual bounds |
| **Externality** | Discrete backward costate gap `λ_I - J_I` exact discounted sum, nonnegativity/positivity, SO ≥ Nash effort, PoA lower bound |
| **CoarseGrain** | SBM block-constant exactness plus quantitative per-group & global L1 coarsening error bounds (`coarseningDefect`) |
| **Institutions** | `PolicyInstitution` monoid, multiplicative subsidy composition, commutativity, monotone vaccination switching threshold |
| **Rewiring** | State-labelled `PetriTrans` relabelling preserves balance & zero total stoichiometric flow; `sir_to_seir` conservation |
| **Observation** | Scalar & matrix observation lenses (`linearObsLens_comp`), two-sided convex belief update & error contraction |
| **CooperativeGames** | Shapley axioms, permutation = coalition-subset equivalence, convex ↔ supermodular, Core convexity, Shapley 1971 Core theorem |
| **MechanismDesign** | VCG allocation existence, allocative efficiency, IR, tie-breaking-independent DSIC, nonnegative info rent |
| **SocialChoice** | PROMETHEE zero-sum & `[-1, 1]` bounds, Floyd–Warshall `schulzeIter_ultrametric`, unconditional strict order, Condorcet consistency |
-/
