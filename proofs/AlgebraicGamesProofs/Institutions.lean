import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Compositional Policy Institutions & Monotone Switching Thresholds

Formalises the policy-institution algebra of `src/Institutions.jl`:

* **`PolicyInstitution M`**: a composable policy endomorphism `act : M → M` with
  left-to-right sequential composition (`PolicyInstitution.comp`, matching `i1 ⋅ i2` in
  `src/Institutions.jl`) and identity unit (`PolicyInstitution.id`), proved to form a monoid.
* **`VaccinationModel`**: parameter bundle `(c_ν, c_I, κ, β, γ)` matching the single-group
  Liu & Dayanıklı (2026) strategic vaccination & socialisation MFG (`StrategicVaccinationMFG`).
* **`vaccinationSubsidy`** and **`distancingGuideline`**: concrete policy institutions.
* **`subsidy_compose_multiplicative`**: sequential subsidies with rates `r₁` and `r₂`
  compose to a single subsidy with effective rate `r₁ + r₂ - r₁ * r₂`.
* **`subsidy_commutes_guideline`**: vaccination subsidies and distancing guidelines act on
  orthogonal parameters and therefore commute.
* **`subsidy_lowers_switching_threshold`** & **`subsidy_expands_active_region`**: a subsidy
  with `rate ∈ [0, 1]` lowers the bang-bang vaccination threshold `c_ν / κ`, so every state
  where vaccination is active before the subsidy remains active after it.
-/

namespace AlgebraicGamesProofs

universe u

/-- A composable policy lever acting as an endomorphism on game models `M`. -/
structure PolicyInstitution (M : Type u) where
  act : M → M

/-- The identity policy institution (no intervention). -/
def PolicyInstitution.id (M : Type u) : PolicyInstitution M where
  act := _root_.id

/-- Sequential (left-to-right) composition of policy institutions: apply `i₁`, then `i₂`. -/
def PolicyInstitution.comp {M : Type u} (i₁ i₂ : PolicyInstitution M) : PolicyInstitution M where
  act := fun m => i₂.act (i₁.act m)

/-- **Associativity of policy institution composition.** -/
theorem policyInstitution_comp_assoc {M : Type u} (i₁ i₂ i₃ : PolicyInstitution M) :
    PolicyInstitution.comp (PolicyInstitution.comp i₁ i₂) i₃ =
      PolicyInstitution.comp i₁ (PolicyInstitution.comp i₂ i₃) :=
  rfl

/-- **Left unit law for `PolicyInstitution.id`.** -/
theorem policyInstitution_id_left {M : Type u} (i : PolicyInstitution M) :
    PolicyInstitution.comp (PolicyInstitution.id M) i = i := by
  cases i; rfl

/-- **Right unit law for `PolicyInstitution.id`.** -/
theorem policyInstitution_id_right {M : Type u} (i : PolicyInstitution M) :
    PolicyInstitution.comp i (PolicyInstitution.id M) = i := by
  cases i; rfl

/-- Parameterised strategic vaccination & socialisation MFG model (Liu & Dayanıklı 2026). -/
structure VaccinationModel where
  c_ν : ℝ
  c_I : ℝ
  κ : ℝ
  β : ℝ
  γ : ℝ

/-- Vaccination subsidy institution: scales vaccination cost `c_ν` by `1 - rate`. -/
def vaccinationSubsidy (rate : ℝ) : PolicyInstitution VaccinationModel where
  act m := { m with c_ν := (1 - rate) * m.c_ν }

/-- Distancing guideline institution: scales effective transmission `β` by `1 - factor`. -/
def distancingGuideline (factor : ℝ) : PolicyInstitution VaccinationModel where
  act m := { m with β := (1 - factor) * m.β }

/-- **Multiplicative composition of vaccination subsidies**:
applying subsidy `r₁` then subsidy `r₂` equals a single subsidy with combined rate
`r₁ + r₂ - r₁ * r₂`. -/
theorem subsidy_compose_multiplicative (r₁ r₂ : ℝ) :
    PolicyInstitution.comp (vaccinationSubsidy r₁) (vaccinationSubsidy r₂) =
      vaccinationSubsidy (r₁ + r₂ - r₁ * r₂) := by
  unfold PolicyInstitution.comp vaccinationSubsidy
  congr 1
  funext m
  dsimp only
  congr 1
  ring

/-- **Orthogonal policy levers commute**: a vaccination subsidy and a distancing guideline
commute under sequential composition. -/
theorem subsidy_commutes_guideline (r f : ℝ) :
    PolicyInstitution.comp (vaccinationSubsidy r) (distancingGuideline f) =
      PolicyInstitution.comp (distancingGuideline f) (vaccinationSubsidy r) := by
  rfl

/-- Bang-bang vaccination switching condition (Liu & Dayanıklı 2026, Thm. 2.5):
vaccination is active (`ν = V`) whenever marginal vaccination benefit `κ · Δu` exceeds `c_ν`. -/
def vaccActive (m : VaccinationModel) (Δu : ℝ) : Prop :=
  m.c_ν < m.κ * Δu

/-- Switching threshold `c_ν / κ` above which bang-bang vaccination turns on. -/
noncomputable def vaccThreshold (m : VaccinationModel) : ℝ :=
  m.c_ν / m.κ

/-- **A vaccination subsidy lowers the bang-bang switching threshold**:
for `c_ν ≥ 0`, `κ > 0`, and `rate ∈ [0, 1]`, subsidising vaccination reduces `c_ν / κ`
by `rate · c_ν / κ`. -/
theorem subsidy_lowers_switching_threshold (m : VaccinationModel) (rate : ℝ)
    (hc : 0 ≤ m.c_ν) (hκ : 0 < m.κ) (hr0 : 0 ≤ rate) :
    vaccThreshold ((vaccinationSubsidy rate).act m) ≤ vaccThreshold m := by
  unfold vaccThreshold vaccinationSubsidy
  dsimp only
  apply div_le_div_of_nonneg_right _ (le_of_lt hκ)
  nlinarith

/-- **Monotone expansion of the active vaccination region**:
every value differential `Δu` at which agents vaccinate without a subsidy remains strictly
in the active vaccination region after applying any subsidy `rate ≥ 0` (`c_ν ≥ 0`). -/
theorem subsidy_expands_active_region (m : VaccinationModel) (rate Δu : ℝ)
    (hc : 0 ≤ m.c_ν) (hr0 : 0 ≤ rate) (hact : vaccActive m Δu) :
    vaccActive ((vaccinationSubsidy rate).act m) Δu := by
  unfold vaccActive vaccinationSubsidy at *
  dsimp only
  have hle : (1 - rate) * m.c_ν ≤ m.c_ν := by nlinarith
  linarith

/-- Backward-compatible function-level associativity. -/
theorem institution_comp_assoc {M : Type u} (i j k : M → M) : (k ∘ j) ∘ i = k ∘ (j ∘ i) := rfl

/-- Backward-compatible function-level left unit. -/
theorem institution_id_left {M : Type u} (i : M → M) : _root_.id ∘ i = i := rfl

/-- Backward-compatible function-level right unit. -/
theorem institution_id_right {M : Type u} (i : M → M) : i ∘ _root_.id = i := rfl

/-- Scaling a nonnegative cost by `q ≤ 1` cannot increase it. -/
theorem subsidy_reduces {c q : ℝ} (hc : 0 ≤ c) (hq1 : q ≤ 1) : q * c ≤ c := by
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) hc]

end AlgebraicGamesProofs
