import AlgebraicGamesProofs.ForwardBackward
import AlgebraicGamesProofs.SIRDynamics

/-!
# SA-PASS shadow module: Forward-Backward Lens Sweep & SIR/SEIRD Conservation

Claim `ag.fb-sir`, from `ForwardBackward.lean` and `SIRDynamics.lean`:
N-step forward-backward MFG sweep equals sequential Euler-lens composition, SIR and SEIRD
dynamics conserve total population mass across arbitrary steps, and clamped quadratic
controls attain optimality on `[lo, hi]`.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.ForwardBackwardAndSIR

open AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {State Costate : Type} (steps : List (EulerStep State Costate))
      (m₀ : State) (J_T : Costate),
      (composeSteps steps).view m₀ = forwardSweep steps m₀ ∧
      (composeSteps steps).update m₀ J_T =
        backwardSweep steps (forwardTrajectory steps m₀) J_T) ∧
  (∀ (β σ γ δ u lam S E I : ℝ),
      (-β * (1 - u) * S * I) + (β * (1 - u) * S * I - γ * I) + (γ * I) = 0 ∧
      (-β * (1 - lam) * (1 - u) * S * I) +
        (β * (1 - lam) * (1 - u) * S * I - γ * I) + (γ * I) = 0 ∧
      (-β * (1 - u) * S * I) + (β * (1 - u) * S * I - σ * E) +
        (σ * E - γ * I - δ * I) + (γ * I) + (δ * I) = 0) ∧
  (∀ (c b lo hi x : ℝ),
      0 < c → lo ≤ hi → lo ≤ x → x ≤ hi →
      c / 2 * (max lo (min (b / c) hi)) ^ 2 - b * (max lo (min (b / c) hi)) ≤
        c / 2 * x ^ 2 - b * x)

/-- Sequential lens composition of Euler steps computes exact forward and backward sweeps. -/
abbrev Shadow1 : Prop :=
  ∀ {State Costate : Type} (steps : List (EulerStep State Costate))
    (m₀ : State) (J_T : Costate),
    (composeSteps steps).view m₀ = forwardSweep steps m₀ ∧
    (composeSteps steps).update m₀ J_T =
      backwardSweep steps (forwardTrajectory steps m₀) J_T

/-- Exact continuous-rate population conservation for SIR, lockdown SIR, and SEIRD. -/
abbrev Shadow2 : Prop :=
  ∀ (β σ γ δ u lam S E I : ℝ),
    (-β * (1 - u) * S * I) + (β * (1 - u) * S * I - γ * I) + (γ * I) = 0 ∧
    (-β * (1 - lam) * (1 - u) * S * I) +
      (β * (1 - lam) * (1 - u) * S * I - γ * I) + (γ * I) = 0 ∧
    (-β * (1 - u) * S * I) + (β * (1 - u) * S * I - σ * E) +
      (σ * E - γ * I - δ * I) + (γ * I) + (δ * I) = 0

/-- Clamping the unconstrained FOC `b / c` to `[lo, hi]` minimizes the quadratic objective. -/
abbrev Shadow3 : Prop :=
  ∀ (c b lo hi x : ℝ),
    0 < c → lo ≤ hi → lo ≤ x → x ≤ hi →
    c / 2 * (max lo (min (b / c) hi)) ^ 2 - b * (max lo (min (b / c) hi)) ≤
      c / 2 * x ^ 2 - b * x

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ steps m₀ J_T
    exact mfg_lens_decomposition steps m₀ J_T
  · intro β σ γ δ u lam S E I
    exact ⟨sir_conservation β γ u S I,
           sir_conservation_lockdown β γ u lam S I,
           seird_conservation β σ γ δ u S E I 0 0⟩
  · intro c b lo hi x hc hlo hxlo hxhi
    exact clamp_convex_optimum hc hlo x hxlo hxhi

end AlgebraicGamesProofs.Shadows.ForwardBackwardAndSIR
