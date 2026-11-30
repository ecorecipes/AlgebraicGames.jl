import AlgebraicGamesProofs.CooperativeGames

/-!
# SA-PASS shadow module: Cooperative TU Games, Shapley Value & Core Theorem

Claim `ag.coop-shapley-core`, from `CooperativeGames.lean`:
Shapley's four characterising axioms (efficiency, null-player, linearity, symmetry),
exact equivalence between permutation-average and coalition-subset formulas,
equivalence of convexity (monotone marginals) with supermodularity, Core convexity,
and Shapley's 1971 convex-game Core membership theorem.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.CooperativeShapleyCore

open Finset AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {n : ℕ} (g g₁ g₂ : TUGame n) (a b : ℝ) (i j : Fin n),
      (∑ k : Fin n, shapleyValue g k = g.v Finset.univ) ∧
      (IsNullPlayer g i → shapleyValue g i = 0) ∧
      shapleyValue ((g₁.smul a).add (g₂.smul b)) i = a * shapleyValue g₁ i + b * shapleyValue g₂ i ∧
      (IsSymmetric g i j → shapleyValue g i = shapleyValue g j)) ∧
  (∀ {n : ℕ} (g : TUGame n) (i : Fin n),
      shapleyValue g i = shapleySubsetSum g i) ∧
  (∀ {n : ℕ} (g : TUGame n),
      IsConvexGame g ↔ ∀ S T : Finset (Fin n), g.v S + g.v T ≤ g.v (S ∪ T) + g.v (S ∩ T)) ∧
  (∀ {n : ℕ} (g : TUGame n),
      (∀ (x y : Fin n → ℝ) (t : ℝ), InCore g x → InCore g y → 0 ≤ t → t ≤ 1 →
        InCore g (fun i => (1 - t) * x i + t * y i)) ∧
      (IsConvexGame g → InCore g (shapleyValue g)))

/-- The four Shapley axioms: efficiency, null player, linearity, and symmetry. -/
abbrev Shadow1 : Prop :=
  ∀ {n : ℕ} (g g₁ g₂ : TUGame n) (a b : ℝ) (i j : Fin n),
    (∑ k : Fin n, shapleyValue g k = g.v Finset.univ) ∧
    (IsNullPlayer g i → shapleyValue g i = 0) ∧
    shapleyValue ((g₁.smul a).add (g₂.smul b)) i = a * shapleyValue g₁ i + b * shapleyValue g₂ i ∧
    (IsSymmetric g i j → shapleyValue g i = shapleyValue g j)

/-- Permutation-average Shapley value equals the explicit coalition-subset weighted sum. -/
abbrev Shadow2 : Prop :=
  ∀ {n : ℕ} (g : TUGame n) (i : Fin n),
    shapleyValue g i = shapleySubsetSum g i

/-- Convex TU game (monotone marginal contributions) is equivalent to supermodularity. -/
abbrev Shadow3 : Prop :=
  ∀ {n : ℕ} (g : TUGame n),
    IsConvexGame g ↔ ∀ S T : Finset (Fin n), g.v S + g.v T ≤ g.v (S ∪ T) + g.v (S ∩ T)

/-- Core is convex and always contains the Shapley value for every convex TU game (Shapley 1971). -/
abbrev Shadow4 : Prop :=
  ∀ {n : ℕ} (g : TUGame n),
    (∀ (x y : Fin n → ℝ) (t : ℝ), InCore g x → InCore g y → 0 ≤ t → t ≤ 1 →
      InCore g (fun i => (1 - t) * x i + t * y i)) ∧
    (IsConvexGame g → InCore g (shapleyValue g))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ g g₁ g₂ a b i j
    exact ⟨shapley_efficiency g, shapley_null_player g i,
           shapley_linear a b g₁ g₂ i, shapley_symmetry g i j⟩
  · intro _ g i
    exact shapleyValue_eq_subset_sum g i
  · intro _ g
    exact isConvexGame_iff_supermodular g
  · intro _ g
    exact ⟨fun _ _ _ hx hy ht0 ht1 => inCore_convex hx hy ht0 ht1,
           fun hconv => shapley_mem_core_of_convex g hconv⟩

end AlgebraicGamesProofs.Shadows.CooperativeShapleyCore
