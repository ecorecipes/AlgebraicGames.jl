import AlgebraicGamesProofs.MechanismDesign
import AlgebraicGamesProofs.SocialChoice

/-!
# SA-PASS shadow module: VCG Procurement Auctions, PROMETHEE & Schulze Social Choice

Claim `ag.vcg-social-choice`, from `MechanismDesign.lean` and `SocialChoice.lean`:
VCG allocation existence, individual rationality, and tie-breaking-independent DSIC;
PROMETHEE II zero-sum and `[-1, 1]` net-flow bounds; Floyd–Warshall `schulzeIter`
ultrametric soundness and unconditional strict beatpath transitivity; and end-to-end
Condorcet consistency of `schulzeIter (schulzeInit d) m`.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.VCGAndSocialChoice

open Finset AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {n : ℕ} (F : Finset (Finset (Fin n))) (b r : Fin n → ℝ),
      (F.Nonempty → ∃ Sstar, IsEfficientAlloc F b r Sstar) ∧
      (∀ (c_i ri' : ℝ) (i : Fin n) (S_truth S_dev S_minus_truth S_minus_dev : Finset (Fin n)),
        IsEfficientAlloc F b (updateBid r i c_i) S_truth →
        IsEfficientAlloc F b (updateBid r i ri') S_dev →
        IsEfficientAlloc (exclFeasible F i) b (updateBid r i c_i) S_minus_truth →
        IsEfficientAlloc (exclFeasible F i) b (updateBid r i ri') S_minus_dev →
        0 ≤ vcgSurplus b (updateBid r i c_i) c_i S_truth S_minus_truth i ∧
        vcgSurplus b (updateBid r i ri') c_i S_dev S_minus_dev i ≤
          vcgSurplus b (updateBid r i c_i) c_i S_truth S_minus_truth i)) ∧
  (∀ {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ),
      (∑ a : Fin m, prometheeNetFlow P scale a = 0) ∧
      (2 ≤ m → (∀ a b, 0 ≤ P a b) → (∀ a b, P a b ≤ 1) → (∀ a, P a a = 0) →
        ∀ a, -1 ≤ prometheeNetFlow P (1 / ((m : ℝ) - 1)) a ∧
             prometheeNetFlow P (1 / ((m : ℝ) - 1)) a ≤ 1)) ∧
  (∀ {m : ℕ} (p₀ : Fin m → Fin m → ℝ),
      IsUltrametric (schulzeIter p₀ m) ∧
      (∀ a, ¬ SchulzeBeats (schulzeIter p₀ m) a a) ∧
      (∀ a b, SchulzeBeats (schulzeIter p₀ m) a b → ¬ SchulzeBeats (schulzeIter p₀ m) b a) ∧
      (∀ a b c, SchulzeBeats (schulzeIter p₀ m) a b → SchulzeBeats (schulzeIter p₀ m) b c →
        SchulzeBeats (schulzeIter p₀ m) a c)) ∧
  (∀ {m : ℕ} (d : Fin m → Fin m → ℝ) (w : Fin m),
      (∀ a b, 0 ≤ d a b) → IsCondorcetWinner d w →
      (∀ w', IsCondorcetWinner d w' → w = w') ∧
      (∀ y, y ≠ w → SchulzeBeats (schulzeIter (schulzeInit d) m) w y))

/-- VCG reverse procurement: allocation existence, truthful IR, and tie-breaking-independent DSIC. -/
abbrev Shadow1 : Prop :=
  ∀ {n : ℕ} (F : Finset (Finset (Fin n))) (b r : Fin n → ℝ),
    (F.Nonempty → ∃ Sstar, IsEfficientAlloc F b r Sstar) ∧
    (∀ (c_i ri' : ℝ) (i : Fin n) (S_truth S_dev S_minus_truth S_minus_dev : Finset (Fin n)),
      IsEfficientAlloc F b (updateBid r i c_i) S_truth →
      IsEfficientAlloc F b (updateBid r i ri') S_dev →
      IsEfficientAlloc (exclFeasible F i) b (updateBid r i c_i) S_minus_truth →
      IsEfficientAlloc (exclFeasible F i) b (updateBid r i ri') S_minus_dev →
      0 ≤ vcgSurplus b (updateBid r i c_i) c_i S_truth S_minus_truth i ∧
      vcgSurplus b (updateBid r i ri') c_i S_dev S_minus_dev i ≤
        vcgSurplus b (updateBid r i c_i) c_i S_truth S_minus_truth i)

/-- PROMETHEE II net flows sum to zero and lie in `[-1, 1]`. -/
abbrev Shadow2 : Prop :=
  ∀ {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ),
    (∑ a : Fin m, prometheeNetFlow P scale a = 0) ∧
    (2 ≤ m → (∀ a b, 0 ≤ P a b) → (∀ a b, P a b ≤ 1) → (∀ a, P a a = 0) →
      ∀ a, -1 ≤ prometheeNetFlow P (1 / ((m : ℝ) - 1)) a ∧
           prometheeNetFlow P (1 / ((m : ℝ) - 1)) a ≤ 1)

/-- Floyd–Warshall `schulzeIter p₀ m` is ultrametric, yielding an unconditional strict partial order. -/
abbrev Shadow3 : Prop :=
  ∀ {m : ℕ} (p₀ : Fin m → Fin m → ℝ),
    IsUltrametric (schulzeIter p₀ m) ∧
    (∀ a, ¬ SchulzeBeats (schulzeIter p₀ m) a a) ∧
    (∀ a b, SchulzeBeats (schulzeIter p₀ m) a b → ¬ SchulzeBeats (schulzeIter p₀ m) b a) ∧
    (∀ a b c, SchulzeBeats (schulzeIter p₀ m) a b → SchulzeBeats (schulzeIter p₀ m) b c →
      SchulzeBeats (schulzeIter p₀ m) a c)

/-- Uniqueness of Condorcet winners and end-to-end Schulze Condorcet consistency. -/
abbrev Shadow4 : Prop :=
  ∀ {m : ℕ} (d : Fin m → Fin m → ℝ) (w : Fin m),
    (∀ a b, 0 ≤ d a b) → IsCondorcetWinner d w →
    (∀ w', IsCondorcetWinner d w' → w = w') ∧
    (∀ y, y ≠ w → SchulzeBeats (schulzeIter (schulzeInit d) m) w y)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ F b r
    refine ⟨fun hF => exists_efficientAlloc hF b r, ?_⟩
    intro c_i ri' i S_truth S_dev S_minus_truth S_minus_dev ht hd hmt hmd
    have hmt_F : S_minus_truth ∈ F := (Finset.mem_filter.mp hmt.1).1
    have htruth_eq : updateBid r i c_i i = c_i := by simp [updateBid]
    exact ⟨vcg_individually_rational F b (updateBid r i c_i) c_i S_truth S_minus_truth i
             htruth_eq ht hmt_F,
           vcg_truthful_dominant_general F b r c_i ri' i S_truth S_dev S_minus_truth S_minus_dev
             ht hd hmt hmd⟩
  · intro _ P scale
    exact ⟨promethee_netFlow_sum_zero P scale,
           fun hm h0 h1 hdiag a => promethee_netFlow_bounds hm P h0 h1 hdiag a⟩
  · intro _ p₀
    exact ⟨schulzeIter_ultrametric p₀,
           schulze_beats_irrefl (schulzeIter p₀ _),
           fun _ _ hab => schulze_beats_asymm (schulzeIter p₀ _) hab,
           fun _ _ _ hab hbc => schulze_beats_trans_of_iter p₀ hab hbc⟩
  · intro _ d w hnn hcw
    exact ⟨fun _ hcw' => condorcet_winner_unique d hcw hcw',
           schulze_condorcet_consistent_of_winner d w hnn hcw⟩

end AlgebraicGamesProofs.Shadows.VCGAndSocialChoice
