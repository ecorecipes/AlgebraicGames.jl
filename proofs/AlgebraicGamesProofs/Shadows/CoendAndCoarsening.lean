import AlgebraicGamesProofs.Coend
import AlgebraicGamesProofs.CoarseGrain

/-!
# SA-PASS shadow module: Profunctor Coend Coupling & Quantitative L1 Coarse-Graining Bound

Claim `ag.coend-coarse`, from `Coend.lean` and `CoarseGrain.lean`:
coend bilinearity/monotonicity, midpoint affine exactness for the graphon continuum limit,
exact SBM recovery on block-constant couplings, and per-group & global L1 coarsening
error bounds matching `ResilienceCore.CoarseningBound`.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.CoendAndCoarsening

open Finset AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {K : ℕ} (w : Fin K → Fin K → ℝ) (f₁ f₂ m : Fin K → ℝ) (c : ℝ) (k : Fin K),
      coend w (fun l => f₁ l + f₂ l) m k = coend w f₁ m k + coend w f₂ m k ∧
      coend w (fun l => c * f₁ l) m k = c * coend w f₁ m k ∧
      ((∀ a b, 0 ≤ w a b) → (∀ l, 0 ≤ m l) → (∀ l, f₁ l ≤ f₂ l) →
        coend w f₁ m k ≤ coend w f₂ m k)) ∧
  (∀ (a b : ℝ) {n : ℕ}, 0 < n →
      (1 / (n : ℝ)) * ∑ l ∈ Finset.range n, (a * (((l : ℝ) + 1 / 2) / n) + b) = a / 2 + b) ∧
  (∀ {K B : ℕ} (w : Fin K → Fin K → ℝ) (W : Fin B → Fin B → ℝ)
      (f m : Fin K → ℝ) (blockOf : Fin K → Fin B),
      (∀ k l, w k l = W (blockOf k) (blockOf l)) →
      (∀ b, blockMass m blockOf b ≠ 0) →
      ∀ k, coend w f m k =
        coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)) ∧
  (∀ {K B : ℕ} (w : Fin K → Fin K → ℝ) (f m : Fin K → ℝ)
      (blockOf : Fin K → Fin B) {M : ℝ},
      (∀ l, 0 ≤ m l) →
      (∀ b, blockMass m blockOf b ≠ 0) →
      (∀ l, |f l| ≤ M) →
      (∀ k, |coend w f m k -
        coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)| ≤
          M * rowCoarseningDefect w m blockOf k) ∧
      (∑ k : Fin K, m k * |coend w f m k -
        coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)| ≤
          M * coarseningDefect w m blockOf))

/-- Coend bilinearity (additivity, homogeneity) and order monotonicity in features. -/
abbrev Shadow1 : Prop :=
  ∀ {K : ℕ} (w : Fin K → Fin K → ℝ) (f₁ f₂ m : Fin K → ℝ) (c : ℝ) (k : Fin K),
    coend w (fun l => f₁ l + f₂ l) m k = coend w f₁ m k + coend w f₂ m k ∧
    coend w (fun l => c * f₁ l) m k = c * coend w f₁ m k ∧
    ((∀ a b, 0 ≤ w a b) → (∀ l, 0 ≤ m l) → (∀ l, f₁ l ≤ f₂ l) →
      coend w f₁ m k ≤ coend w f₂ m k)

/-- Graphon midpoint quadrature is exact for all affine integrands on `[0, 1]`. -/
abbrev Shadow2 : Prop :=
  ∀ (a b : ℝ) {n : ℕ}, 0 < n →
    (1 / (n : ℝ)) * ∑ l ∈ Finset.range n, (a * (((l : ℝ) + 1 / 2) / n) + b) = a / 2 + b

/-- Exactness of measure-weighted block coarsening on block-constant profunctor couplings. -/
abbrev Shadow3 : Prop :=
  ∀ {K B : ℕ} (w : Fin K → Fin K → ℝ) (W : Fin B → Fin B → ℝ)
    (f m : Fin K → ℝ) (blockOf : Fin K → Fin B),
    (∀ k l, w k l = W (blockOf k) (blockOf l)) →
    (∀ b, blockMass m blockOf b ≠ 0) →
    ∀ k, coend w f m k =
      coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)

/-- Quantitative per-group and global L1 coarsening error bounds controlled by `coarseningDefect`. -/
abbrev Shadow4 : Prop :=
  ∀ {K B : ℕ} (w : Fin K → Fin K → ℝ) (f m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) {M : ℝ},
    (∀ l, 0 ≤ m l) →
    (∀ b, blockMass m blockOf b ≠ 0) →
    (∀ l, |f l| ≤ M) →
    (∀ k, |coend w f m k -
      coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)| ≤
        M * rowCoarseningDefect w m blockOf k) ∧
    (∑ k : Fin K, m k * |coend w f m k -
      coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)| ≤
        M * coarseningDefect w m blockOf)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ w f₁ f₂ m c k
    exact ⟨coend_add_feature w f₁ f₂ m k, coend_smul_feature w c f₁ m k,
           fun hw hm hle => coend_mono hw hm hle⟩
  · intro a b _ hn
    exact midpoint_exact_affine a b hn
  · intro _ _ w W f m blockOf hconst hmass k
    exact coarse_coend_exact_of_block_constant w W f m blockOf hconst hmass k
  · intro _ _ w f m blockOf _ hm hmass hf
    exact ⟨fun k => coend_coarsening_row_bound w f m blockOf hm hmass hf k,
           coend_coarsening_l1_bound w f m blockOf hm hmass hf⟩

end AlgebraicGamesProofs.Shadows.CoendAndCoarsening
