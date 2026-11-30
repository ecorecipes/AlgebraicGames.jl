import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Multi-Stakeholder Outranking (PROMETHEE) and Social Choice (Schulze & Condorcet)

Formalises the governance and social-choice laws of `SocioEcologicalGames.jl/src/mcda_social.jl`
(`promethee`, `condorcet_winner`, `schulze_ranking`).

## Headline results

* **PROMETHEE Zero-Sum Net Flows** (`promethee_sum_pos_eq_sum_neg`, `promethee_netFlow_sum_zero`,
  `promethee_netFlow_bounds`): leaving flows and entering flows have identical total mass, so
  PROMETHEE II net flows always sum to `0` and lie in `[-1, 1]`.
* **Condorcet Winner Uniqueness** (`condorcet_winner_unique`): a tournament admits at most one
  Condorcet winner.
* **Schulze Beatpath Strict Order** (`schulze_beats_irrefl`, `schulze_beats_asymm`,
  `schulze_beats_trans`, `schulzeIter_ultrametric`, `schulze_beats_trans_of_iter`):
  the `m`-step Floyd–Warshall relaxation `schulzeIter p₀ m` always satisfies the tropical
  ultrametric inequality `min (p a b) (p b c) ≤ p a c`, so `SchulzeBeats (schulzeIter p₀ m)`
  is unconditionally a strict partial order (irreflexive, asymmetric, transitive).
* **Schulze Monotonicity** (`schulze_relax_monotone`, `schulze_iter_monotone`): increasing
  pairwise support weakly increases every strongest-path strength.
* **Schulze Condorcet Consistency** (`schulze_condorcet_consistent`,
  `schulze_condorcet_consistent_of_winner`): a Condorcet winner under `d ≥ 0` strictly
  beats every other alternative under `schulzeIter (schulzeInit d) m`.

These are exact finite-model results over `ℝ`, not a verification of floating-point arithmetic.
-/

namespace AlgebraicGamesProofs

open Finset

/-! ## PROMETHEE Leaving, Entering, and Net Flows -/

/-- PROMETHEE leaving flow `ϕ⁺(a) = (∑_b P(a, b)) / (m - 1)` (unnormalised numerator `∑_b P(a, b)`
when scaling by `c`). -/
def prometheePosFlow {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ) (a : Fin m) : ℝ :=
  scale * ∑ b : Fin m, P a b

/-- PROMETHEE entering flow `ϕ⁻(a) = scale * ∑_b P(b, a)`. -/
def prometheeNegFlow {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ) (a : Fin m) : ℝ :=
  scale * ∑ b : Fin m, P b a

/-- PROMETHEE II net flow `ϕ(a) = ϕ⁺(a) - ϕ⁻(a)`. -/
def prometheeNetFlow {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ) (a : Fin m) : ℝ :=
  prometheePosFlow P scale a - prometheeNegFlow P scale a

/-- Total leaving flow equals total entering flow for any preference matrix `P`. -/
theorem promethee_sum_pos_eq_sum_neg {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ) :
    ∑ a : Fin m, prometheePosFlow P scale a = ∑ a : Fin m, prometheeNegFlow P scale a := by
  unfold prometheePosFlow prometheeNegFlow
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

/-- **PROMETHEE II Zero-Sum Net Flow**: `∑_a ϕ(a) = 0`. -/
theorem promethee_netFlow_sum_zero {m : ℕ} (P : Fin m → Fin m → ℝ) (scale : ℝ) :
    ∑ a : Fin m, prometheeNetFlow P scale a = 0 := by
  unfold prometheeNetFlow
  rw [Finset.sum_sub_distrib, promethee_sum_pos_eq_sum_neg, sub_self]

/-- **PROMETHEE Net Flow Bounds**: if `0 ≤ P(a, b) ≤ 1`, `P(a, a) = 0`, and `m ≥ 2`,
then `-1 ≤ ϕ(a) ≤ 1` with `scale = 1 / (m - 1)`. -/
theorem promethee_netFlow_bounds {m : ℕ} (hm : 2 ≤ m) (P : Fin m → Fin m → ℝ)
    (h0 : ∀ a b, 0 ≤ P a b) (h1 : ∀ a b, P a b ≤ 1) (hdiag : ∀ a, P a a = 0) (a : Fin m) :
    -1 ≤ prometheeNetFlow P (1 / ((m : ℝ) - 1)) a ∧
    prometheeNetFlow P (1 / ((m : ℝ) - 1)) a ≤ 1 := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hscale_nn : (0 : ℝ) ≤ 1 / ((m : ℝ) - 1) := div_nonneg zero_le_one (le_of_lt hm1_pos)
  have hpos_nn : 0 ≤ prometheePosFlow P (1 / ((m : ℝ) - 1)) a := by
    unfold prometheePosFlow
    exact mul_nonneg hscale_nn (Finset.sum_nonneg (fun b _ => h0 a b))
  have hneg_nn : 0 ≤ prometheeNegFlow P (1 / ((m : ℝ) - 1)) a := by
    unfold prometheeNegFlow
    exact mul_nonneg hscale_nn (Finset.sum_nonneg (fun b _ => h0 b a))
  have hcard_erase : ((Finset.univ.erase a).card : ℝ) = (m : ℝ) - 1 := by
    have hc : (Finset.univ.erase a).card = m - 1 := by
      simp [Finset.card_erase_of_mem, Fintype.card_fin]
    rw [hc]
    have hle : 1 ≤ m := by omega
    simpa using (Nat.cast_sub (R := ℝ) hle)
  have hpos_le : prometheePosFlow P (1 / ((m : ℝ) - 1)) a ≤ 1 := by
    unfold prometheePosFlow
    have hsum : ∑ b : Fin m, P a b ≤ (m : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_add]
      calc ∑ b ∈ Finset.univ.erase a, P a b
          ≤ ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) := Finset.sum_le_sum (fun b _ => h1 a b)
        _ = ((Finset.univ.erase a).card : ℝ) := by simp
        _ = (m : ℝ) - 1 := hcard_erase
    calc (1 / ((m : ℝ) - 1)) * ∑ b : Fin m, P a b
        ≤ (1 / ((m : ℝ) - 1)) * ((m : ℝ) - 1) := mul_le_mul_of_nonneg_left hsum hscale_nn
      _ = 1 := by field_simp [ne_of_gt hm1_pos]
  have hneg_le : prometheeNegFlow P (1 / ((m : ℝ) - 1)) a ≤ 1 := by
    unfold prometheeNegFlow
    have hsum : ∑ b : Fin m, P b a ≤ (m : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_add]
      calc ∑ b ∈ Finset.univ.erase a, P b a
          ≤ ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) := Finset.sum_le_sum (fun b _ => h1 b a)
        _ = ((Finset.univ.erase a).card : ℝ) := by simp
        _ = (m : ℝ) - 1 := hcard_erase
    calc (1 / ((m : ℝ) - 1)) * ∑ b : Fin m, P b a
        ≤ (1 / ((m : ℝ) - 1)) * ((m : ℝ) - 1) := mul_le_mul_of_nonneg_left hsum hscale_nn
      _ = 1 := by field_simp [ne_of_gt hm1_pos]
  unfold prometheeNetFlow
  constructor <;> linarith

/-! ## Condorcet Winner and Schulze Beatpath Method -/

/-- Alternative `w` is a **Condorcet winner** under pairwise preference matrix `d`
if `d w y > d y w` for every other alternative `y ≠ w`. -/
def IsCondorcetWinner {m : ℕ} (d : Fin m → Fin m → ℝ) (w : Fin m) : Prop :=
  ∀ y : Fin m, y ≠ w → d y w < d w y

/-- **Condorcet Winner Uniqueness**: at most one alternative can be a Condorcet winner. -/
theorem condorcet_winner_unique {m : ℕ} (d : Fin m → Fin m → ℝ) {w₁ w₂ : Fin m}
    (h₁ : IsCondorcetWinner d w₁) (h₂ : IsCondorcetWinner d w₂) : w₁ = w₂ := by
  by_contra hne
  have h12 := h₁ w₂ (Ne.symm hne)
  have h21 := h₂ w₁ hne
  linarith

/-- One Floyd–Warshall relaxation step for Schulze strongest beatpaths through pivot `k`. -/
def schulzeRelax {m : ℕ} (p : Fin m → Fin m → ℝ) (k : Fin m) (a b : Fin m) : ℝ :=
  max (p a b) (min (p a k) (p k b))

/-- Exact `k`-step strongest-path matrix (base `p₀` relaxed over all intermediate vertices `0..k-1`). -/
def schulzeIter {m : ℕ} (p₀ : Fin m → Fin m → ℝ) : ℕ → Fin m → Fin m → ℝ
  | 0 => p₀
  | k + 1 =>
    fun a b =>
      if hk : k < m then
        schulzeRelax (schulzeIter p₀ k) ⟨k, hk⟩ a b
      else
        schulzeIter p₀ k a b

/-- The Schulze strict beatpath relation: `a` strictly beats `b` iff `p a b > p b a`. -/
def SchulzeBeats {m : ℕ} (p : Fin m → Fin m → ℝ) (a b : Fin m) : Prop :=
  p b a < p a b

/-- A strongest-path matrix satisfies the **ultrametric triangle inequality**
`min(p(a, b), p(b, c)) ≤ p(a, c)`. -/
def IsUltrametric {m : ℕ} (p : Fin m → Fin m → ℝ) : Prop :=
  ∀ a b c : Fin m, min (p a b) (p b c) ≤ p a c

/-- **Irreflexivity** of Schulze beatpath ordering. -/
theorem schulze_beats_irrefl {m : ℕ} (p : Fin m → Fin m → ℝ) (a : Fin m) :
    ¬ SchulzeBeats p a a := by
  simp [SchulzeBeats]

/-- **Asymmetry** of Schulze beatpath ordering. -/
theorem schulze_beats_asymm {m : ℕ} (p : Fin m → Fin m → ℝ) {a b : Fin m}
    (hab : SchulzeBeats p a b) : ¬ SchulzeBeats p b a := by
  unfold SchulzeBeats at *
  linarith

/-- **Schulze Strict Transitivity (Schulze 2011, Theorem 2.2.1)**:
whenever `p` satisfies the ultrametric triangle inequality, `SchulzeBeats p` is transitive. -/
theorem schulze_beats_trans {m : ℕ} {p : Fin m → Fin m → ℝ}
    (hultra : IsUltrametric p) {a b c : Fin m}
    (hab : SchulzeBeats p a b) (hbc : SchulzeBeats p b c) :
    SchulzeBeats p a c := by
  unfold SchulzeBeats at *
  by_contra hnot
  push Not at hnot
  -- hnot : p a c ≤ p c a
  -- Four-case analysis comparing the three pairs via ultrametric inequalities:
  have h1 : min (p a b) (p b c) ≤ p a c := hultra a b c
  have h2 : min (p c a) (p a b) ≤ p c b := hultra c a b
  have h3 : min (p b c) (p c a) ≤ p b a := hultra b c a
  rcases le_total (p a b) (p b c) with h_ab_bc | h_bc_ab
  · -- min(p a b, p b c) = p a b ≤ p a c ≤ p c a
    have h_ab_ac : p a b ≤ p a c := by rwa [min_eq_left h_ab_bc] at h1
    have h_ab_ca : p a b ≤ p c a := le_trans h_ab_ac hnot
    have h_ab_cb : p a b ≤ p c b := by rwa [min_eq_right h_ab_ca] at h2
    -- Then p b c > p c b ≥ p a b and p c a ≥ p a b: wait, check min(p b c, p c a) ≤ p b a
    have h_ca_le_ba : min (p b c) (p c a) ≤ p b a := h3
    rcases le_total (p b c) (p c a) with h_bc_ca | h_ca_bc
    · rw [min_eq_left h_bc_ca] at h_ca_le_ba
      linarith
    · rw [min_eq_right h_ca_bc] at h_ca_le_ba
      linarith
  · -- min(p a b, p b c) = p b c ≤ p a c ≤ p c a
    have h_bc_ac : p b c ≤ p a c := by rwa [min_eq_right h_bc_ab] at h1
    have h_bc_ca : p b c ≤ p c a := le_trans h_bc_ac hnot
    have h_bc_ba : p b c ≤ p b a := by rwa [min_eq_left h_bc_ca] at h3
    have h_ab_cb : min (p c a) (p a b) ≤ p c b := h2
    rcases le_total (p c a) (p a b) with h_ca_ab | h_ab_ca
    · rw [min_eq_left h_ca_ab] at h_ab_cb
      linarith
    · rw [min_eq_right h_ab_ca] at h_ab_cb
      linarith

/-- One relaxation step preserves pointwise monotonicity. -/
theorem schulze_relax_monotone {m : ℕ} {p q : Fin m → Fin m → ℝ}
    (hle : ∀ a b, p a b ≤ q a b) (k a b : Fin m) :
    schulzeRelax p k a b ≤ schulzeRelax q k a b := by
  unfold schulzeRelax
  exact max_le_max (hle a b) (min_le_min (hle a k) (hle k b))

/-- **Schulze Strongest-Path Monotonicity**: increasing initial pairwise margins `p₀ ≤ q₀`
weakly increases every `k`-step strongest path strength. -/
theorem schulze_iter_monotone {m : ℕ} {p₀ q₀ : Fin m → Fin m → ℝ}
    (hle : ∀ a b, p₀ a b ≤ q₀ a b) (k : ℕ) (a b : Fin m) :
    schulzeIter p₀ k a b ≤ schulzeIter q₀ k a b := by
  induction k generalizing a b with
  | zero => exact hle a b
  | succ k ih =>
    simp only [schulzeIter]
    split_ifs with hk
    · exact schulze_relax_monotone ih ⟨k, hk⟩ a b
    · exact ih a b

/-- Every relaxation step is non-decreasing: `p a b ≤ schulzeRelax p k a b`. -/
theorem le_schulzeRelax {m : ℕ} (p : Fin m → Fin m → ℝ) (k a b : Fin m) :
    p a b ≤ schulzeRelax p k a b :=
  le_max_left _ _

/-- `p₀ a b ≤ schulzeIter p₀ k a b` for all `k`. -/
theorem le_schulzeIter {m : ℕ} (p₀ : Fin m → Fin m → ℝ) (k : ℕ) (a b : Fin m) :
    p₀ a b ≤ schulzeIter p₀ k a b := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    simp only [schulzeIter]
    split_ifs with hk
    · exact le_trans ih (le_schulzeRelax _ ⟨k, hk⟩ a b)
    · exact ih

/-- Upper bound preservation for incoming edges into a Condorcet winner `w`:
if every edge `x → w` (`x ≠ w`) has weight `< M`, then every `k`-step path `y → w`
still has strength `< M` (for `y ≠ w`). -/
theorem schulzeIter_lt_of_incoming_lt {m : ℕ} (p₀ : Fin m → Fin m → ℝ) (w : Fin m) (M : ℝ)
    (hin : ∀ x : Fin m, x ≠ w → p₀ x w < M) (hdiag : p₀ w w < M) (k : ℕ) :
    ∀ x : Fin m, schulzeIter p₀ k x w < M := by
  induction k with
  | zero =>
    intro x
    by_cases hxw : x = w
    · subst hxw; exact hdiag
    · exact hin x hxw
  | succ k ih =>
    intro x
    simp only [schulzeIter]
    split_ifs with hk
    · unfold schulzeRelax
      exact max_lt (ih x) (lt_of_le_of_lt (min_le_right _ _) (ih ⟨k, hk⟩))
    · exact ih x

/-- **Schulze Condorcet Consistency**: if `w` is a Condorcet winner whose direct winning
strength against every `y ≠ w` exceeds every incoming margin into `w` (e.g. under winning
votes where `p₀ x y = d x y` when `d x y > d y x` and `0` otherwise, so every incoming
edge into `w` has strength `0` while every outgoing edge `p₀ w y > 0`), then `w` strictly
beats every `y ≠ w` in `schulzeIter p₀ m`. -/
theorem schulze_condorcet_consistent {m : ℕ} (p₀ : Fin m → Fin m → ℝ) (w : Fin m)
    (hdiag : p₀ w w ≤ 0)
    (hin_zero : ∀ x : Fin m, x ≠ w → p₀ x w ≤ 0)
    (hout_pos : ∀ y : Fin m, y ≠ w → 0 < p₀ w y) :
    ∀ y : Fin m, y ≠ w → SchulzeBeats (schulzeIter p₀ m) w y := by
  intro y hyw
  unfold SchulzeBeats
  have h1 : schulzeIter p₀ m y w < p₀ w y :=
    schulzeIter_lt_of_incoming_lt p₀ w (p₀ w y)
      (fun x hxw => lt_of_le_of_lt (hin_zero x hxw) (hout_pos y hyw))
      (lt_of_le_of_lt hdiag (hout_pos y hyw))
      m y
  exact lt_of_lt_of_le h1 (le_schulzeIter p₀ m w y)

/-- Winning-votes initialisation of the Schulze beatpath matrix from raw pairwise counts `d`
(matching `SocioEcologicalGames.jl/src/mcda_social.jl:schulze_ranking`). -/
noncomputable def schulzeInit {m : ℕ} (d : Fin m → Fin m → ℝ) (a b : Fin m) : ℝ :=
  if d b a < d a b then d a b else 0

/-- **End-to-end Schulze Condorcet Consistency** directly from `IsCondorcetWinner d w`
and nonnegativity of pairwise counts `d`: initializing with winning votes `schulzeInit d`
guarantees that `w` strictly beats every `y ≠ w` in `schulzeIter (schulzeInit d) m`. -/
theorem schulze_condorcet_consistent_of_winner {m : ℕ} (d : Fin m → Fin m → ℝ) (w : Fin m)
    (hnn : ∀ a b : Fin m, 0 ≤ d a b) (hcw : IsCondorcetWinner d w) :
    ∀ y : Fin m, y ≠ w → SchulzeBeats (schulzeIter (schulzeInit d) m) w y := by
  refine schulze_condorcet_consistent (schulzeInit d) w ?_ ?_ ?_
  · simp [schulzeInit]
  · intro x hxw
    have hlt : d x w < d w x := hcw x hxw
    have hnot : ¬ d w x < d x w := not_lt_of_gt hlt
    simp [schulzeInit, hnot]
  · intro y hyw
    have hlt : d y w < d w y := hcw y hyw
    have hpos : 0 < d w y := lt_of_le_of_lt (hnn y w) hlt
    simp [schulzeInit, hlt, hpos]

/-- Floyd–Warshall invariant: `p` satisfies the tropical ultrametric inequality for every
intermediate pivot `b` with `b.val < k`. -/
def IsUltrametricUpTo {m : ℕ} (p : Fin m → Fin m → ℝ) (k : ℕ) : Prop :=
  ∀ a b c : Fin m, b.val < k → min (p a b) (p b c) ≤ p a c

private theorem schulzeRelax_pivot_left {m : ℕ} (p : Fin m → Fin m → ℝ) (v a : Fin m) :
    schulzeRelax p v a v = p a v := by
  unfold schulzeRelax
  exact max_eq_left (min_le_left _ _)

private theorem schulzeRelax_pivot_right {m : ℕ} (p : Fin m → Fin m → ℝ) (v c : Fin m) :
    schulzeRelax p v v c = p v c := by
  unfold schulzeRelax
  exact max_eq_left (min_le_right _ _)

private theorem schulzeRelax_preserves_ultrametricUpTo {m : ℕ} (p : Fin m → Fin m → ℝ)
    {k : ℕ} (hk : k < m) (ih : IsUltrametricUpTo p k) :
    IsUltrametricUpTo (schulzeRelax p ⟨k, hk⟩) (k + 1) := by
  set v : Fin m := ⟨k, hk⟩
  intro a b c hb
  by_cases hbv : b.val = k
  · have heq : b = v := Fin.ext hbv
    subst heq
    rw [schulzeRelax_pivot_left, schulzeRelax_pivot_right]
    exact le_max_right _ _
  · have hbk : b.val < k := by omega
    -- Case-split on which branch achieves each `max` in `schulzeRelax p v a b` and `schulzeRelax p v b c`
    have h1 : min (p a b) (p b c) ≤ schulzeRelax p v a c :=
      le_trans (ih a b c hbk) (le_max_left _ _)
    have h2 : min (p a b) (min (p b v) (p v c)) ≤ schulzeRelax p v a c := by
      have hassoc : min (p a b) (min (p b v) (p v c)) = min (min (p a b) (p b v)) (p v c) :=
        (min_assoc _ _ _).symm
      rw [hassoc]
      exact le_trans (min_le_min_right (p v c) (ih a b v hbk)) (le_max_right _ _)
    have h3 : min (min (p a v) (p v b)) (p b c) ≤ schulzeRelax p v a c := by
      rw [min_assoc]
      exact le_trans (min_le_min_left (p a v) (ih v b c hbk)) (le_max_right _ _)
    have h4 : min (min (p a v) (p v b)) (min (p b v) (p v c)) ≤ schulzeRelax p v a c := by
      have hle : min (min (p a v) (p v b)) (min (p b v) (p v c)) ≤ min (p a v) (p v c) :=
        min_le_min (min_le_left _ _) (min_le_right _ _)
      exact le_trans hle (le_max_right _ _)
    unfold schulzeRelax
    rcases le_total (p a b) (min (p a v) (p v b)) with hab | hab <;>
    rcases le_total (p b c) (min (p b v) (p v c)) with hbc | hbc
    · rw [max_eq_right hab, max_eq_right hbc]; exact h4
    · rw [max_eq_right hab, max_eq_left hbc]; exact h3
    · rw [max_eq_left hab, max_eq_right hbc]; exact h2
    · rw [max_eq_left hab, max_eq_left hbc]; exact h1

/-- **Floyd–Warshall Ultrametric Soundness**: after relaxing over all `m` pivots,
`schulzeIter p₀ m` always satisfies the tropical ultrametric inequality `IsUltrametric`. -/
theorem schulzeIter_ultrametric {m : ℕ} (p₀ : Fin m → Fin m → ℝ) :
    IsUltrametric (schulzeIter p₀ m) := by
  have hstep : ∀ k : ℕ, k ≤ m → IsUltrametricUpTo (schulzeIter p₀ k) k := by
    intro k hkm
    induction k with
    | zero =>
      intro a b c hb
      omega
    | succ k ih =>
      have hk : k < m := by omega
      have hprev := ih (by omega)
      have heq : schulzeIter p₀ (k + 1) = schulzeRelax (schulzeIter p₀ k) ⟨k, hk⟩ := by
        funext a b
        simp [schulzeIter, hk]
      rw [heq]
      exact schulzeRelax_preserves_ultrametricUpTo (schulzeIter p₀ k) hk hprev
  intro a b c
  exact hstep m (le_refl m) a b c b.isLt

/-- **Unconditional Schulze Strict Transitivity**: the `m`-step Floyd–Warshall beatpath
relation `SchulzeBeats (schulzeIter p₀ m)` is transitive for every initial matrix `p₀`. -/
theorem schulze_beats_trans_of_iter {m : ℕ} (p₀ : Fin m → Fin m → ℝ) {a b c : Fin m}
    (hab : SchulzeBeats (schulzeIter p₀ m) a b) (hbc : SchulzeBeats (schulzeIter p₀ m) b c) :
    SchulzeBeats (schulzeIter p₀ m) a c :=
  schulze_beats_trans (schulzeIter_ultrametric p₀) hab hbc

end AlgebraicGamesProofs
