import AlgebraicGamesProofs.FixedPoint
import AlgebraicGamesProofs.Institutions
import AlgebraicGamesProofs.Observation

/-!
# SA-PASS shadow module: Banach Fixed Point, Policy Institutions & Observation Lenses

Claim `ag.fp-inst-obs`, from `FixedPoint.lean`, `Institutions.lean`, and `Observation.lean`:
Banach fixed-point existence, uniqueness, a-priori and a-posteriori residual bounds;
policy institution monoid laws, multiplicative subsidy composition, and monotone
bang-bang switching thresholds; and matrix observation-lens functoriality with two-sided
convex belief-update contraction.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.FixedPointInstitutionsObservation

open AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {f : ℝ → ℝ} {q : ℝ}, 0 ≤ q → q < 1 → (∀ x y, |f x - f y| ≤ q * |x - y|) →
      (∃! xstar : ℝ, f xstar = xstar) ∧
      (∀ xstar, f xstar = xstar → ∀ x n,
        |iter f n x - xstar| ≤ |iter f (n + 1) x - iter f n x| / (1 - q) ∧
        |iter f n x - xstar| ≤ q ^ n * |f x - x| / (1 - q))) ∧
  (∀ (m : VaccinationModel) (r₁ r₂ f Δu : ℝ),
      PolicyInstitution.comp (vaccinationSubsidy r₁) (vaccinationSubsidy r₂) =
        vaccinationSubsidy (r₁ + r₂ - r₁ * r₂) ∧
      PolicyInstitution.comp (vaccinationSubsidy r₁) (distancingGuideline f) =
        PolicyInstitution.comp (distancingGuideline f) (vaccinationSubsidy r₁) ∧
      (0 ≤ m.c_ν → 0 < m.κ → 0 ≤ r₁ →
        vaccThreshold ((vaccinationSubsidy r₁).act m) ≤ vaccThreshold m) ∧
      (0 ≤ m.c_ν → 0 ≤ r₁ → vaccActive m Δu →
        vaccActive ((vaccinationSubsidy r₁).act m) Δu)) ∧
  ((∀ {n m p : ℕ} (H₁ : Fin m → Fin n → ℝ) (H₂ : Fin p → Fin m → ℝ),
      Lens.comp (linearObsLens H₁) (linearObsLens H₂) = linearObsLens (obsMatMul H₂ H₁)) ∧
   (∀ {prior obs t : ℝ}, 0 ≤ t → t ≤ 1 →
      min prior obs ≤ beliefUpdate prior obs t ∧
      beliefUpdate prior obs t ≤ max prior obs ∧
      |beliefUpdate prior obs t - obs| = (1 - t) * |prior - obs|))

/-- Banach fixed-point existence, uniqueness, and a-posteriori / a-priori error bounds. -/
abbrev Shadow1 : Prop :=
  ∀ {f : ℝ → ℝ} {q : ℝ}, 0 ≤ q → q < 1 → (∀ x y, |f x - f y| ≤ q * |x - y|) →
    (∃! xstar : ℝ, f xstar = xstar) ∧
    (∀ xstar, f xstar = xstar → ∀ x n,
      |iter f n x - xstar| ≤ |iter f (n + 1) x - iter f n x| / (1 - q) ∧
      |iter f n x - xstar| ≤ q ^ n * |f x - x| / (1 - q))

/-- Policy institutions: multiplicative subsidies, commutativity, and threshold monotonicity. -/
abbrev Shadow2 : Prop :=
  ∀ (m : VaccinationModel) (r₁ r₂ f Δu : ℝ),
    PolicyInstitution.comp (vaccinationSubsidy r₁) (vaccinationSubsidy r₂) =
      vaccinationSubsidy (r₁ + r₂ - r₁ * r₂) ∧
    PolicyInstitution.comp (vaccinationSubsidy r₁) (distancingGuideline f) =
      PolicyInstitution.comp (distancingGuideline f) (vaccinationSubsidy r₁) ∧
    (0 ≤ m.c_ν → 0 < m.κ → 0 ≤ r₁ →
      vaccThreshold ((vaccinationSubsidy r₁).act m) ≤ vaccThreshold m) ∧
    (0 ≤ m.c_ν → 0 ≤ r₁ → vaccActive m Δu →
      vaccActive ((vaccinationSubsidy r₁).act m) Δu)

/-- Matrix observation-lens functoriality and two-sided convex belief-update contraction. -/
abbrev Shadow3 : Prop :=
  (∀ {n m p : ℕ} (H₁ : Fin m → Fin n → ℝ) (H₂ : Fin p → Fin m → ℝ),
    Lens.comp (linearObsLens H₁) (linearObsLens H₂) = linearObsLens (obsMatMul H₂ H₁)) ∧
  (∀ {prior obs t : ℝ}, 0 ≤ t → t ≤ 1 →
    min prior obs ≤ beliefUpdate prior obs t ∧
    beliefUpdate prior obs t ≤ max prior obs ∧
    |beliefUpdate prior obs t - obs| = (1 - t) * |prior - obs|)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · intro _ _ hq0 hq1 hf
    exact ⟨contraction_exists_unique_fixed_point hq0 hq1 hf,
           fun _ hfp x n => ⟨iter_aposteriori_error_bound hq0 hq1 hf hfp x n,
                             iter_apriori_error_bound hq0 hq1 hf hfp x n⟩⟩
  · intro m r₁ r₂ f Δu
    exact ⟨subsidy_compose_multiplicative r₁ r₂,
           subsidy_commutes_guideline r₁ f,
           fun hc hκ hr0 => subsidy_lowers_switching_threshold m r₁ hc hκ hr0,
           fun hc hr0 hact => subsidy_expands_active_region m r₁ Δu hc hr0 hact⟩
  · intro _ _ _ H₁ H₂
    exact linearObsLens_comp H₁ H₂
  · intro prior obs _ h0 h1
    have hb := beliefUpdate_between (prior := prior) (obs := obs) h0 h1
    have he := beliefUpdate_error_shrinks (prior := prior) (obs := obs) h0 h1
    exact ⟨hb.1, hb.2, he.1⟩

end AlgebraicGamesProofs.Shadows.FixedPointInstitutionsObservation
