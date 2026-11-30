import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import AlgebraicGamesProofs.Coend

set_option autoImplicit false

/-!
# Coarse-Graining Profunctor Couplings & Quantitative L1 Error Bound

Formalises `src/CoarseGrain.jl` (`coarse_grain`, `block_feature`, `coarsening_defect`)
and `ext/AlgebraicGamesResilienceCoreExt.jl` (`game_coarsening_bound`):

* **`block_sum_const`** & **`block_avg_const`**: stochastic-block-model consistency — the
  measure-weighted block average of a constant interaction equals that constant.
* **`coarse_coend_exact_of_block_constant`**: whenever `w k l = W (blockOf k) (blockOf l)`
  is block-constant, coarse-graining preserves the coend infection pressure *exactly* for
  every feature vector `f` (not just block-constant features).
* **`coend_sub_coarse_eq`**: exact discrepancy identity showing that the difference between
  the fine coend and the coarse-grained coend is the `f`-weighted integral of the kernel
  discrepancy `w k l - coarseW (blockOf k) (blockOf l)`.
* **`coend_coarsening_row_bound`** & **`coend_coarsening_l1_bound`**: quantitative error
  bounds proving that for any bounded feature `|f l| ≤ M`, the per-group coend discrepancy
  is bounded by `M · rowCoarseningDefect` and the measure-weighted L1 discrepancy across all
  groups is bounded by `M · coarseningDefect` (matching `ResilienceCore.CoarseningBound`).
-/

namespace AlgebraicGamesProofs

open Finset

/-- **Block sum of a constant interaction factors** as `c · m_B · m_C`. -/
theorem block_sum_const {ι κ : Type*} (B : Finset ι) (C : Finset κ)
    (m : ι → ℝ) (m' : κ → ℝ) (c : ℝ) :
    (∑ k ∈ B, ∑ l ∈ C, m k * c * m' l)
      = c * ((∑ k ∈ B, m k) * (∑ l ∈ C, m' l)) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)

/-- **The measure-weighted block average of a constant interaction is that constant**
(stochastic-block-model consistency). -/
theorem block_avg_const {ι κ : Type*} (B : Finset ι) (C : Finset κ)
    (m : ι → ℝ) (m' : κ → ℝ) (c : ℝ)
    (hden : (∑ k ∈ B, m k) * (∑ l ∈ C, m' l) ≠ 0) :
    (∑ k ∈ B, ∑ l ∈ C, m k * c * m' l) / ((∑ k ∈ B, m k) * (∑ l ∈ C, m' l)) = c := by
  rw [block_sum_const, mul_div_assoc, div_self hden, mul_one]

section QuantitativeCoarsening

variable {K B : ℕ}

/-- The fibre (block) of fine groups mapped to coarse block `b`. -/
def blockSet (blockOf : Fin K → Fin B) (b : Fin B) : Finset (Fin K) :=
  Finset.univ.filter (fun k => blockOf k = b)

/-- Total measure mass of coarse block `b`. -/
def blockMass (m : Fin K → ℝ) (blockOf : Fin K → Fin B) (b : Fin B) : ℝ :=
  ∑ k ∈ blockSet blockOf b, m k

/-- Measure-weighted average of feature `f` over coarse block `b` (`src/CoarseGrain.jl:block_feature`). -/
noncomputable def blockFeature (f m : Fin K → ℝ) (blockOf : Fin K → Fin B) (b : Fin B) : ℝ :=
  (∑ l ∈ blockSet blockOf b, f l * m l) / blockMass m blockOf b

/-- Measure-weighted block-averaged profunctor (`src/CoarseGrain.jl:coarse_grain`). -/
noncomputable def coarseW (w : Fin K → Fin K → ℝ) (m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) (a b : Fin B) : ℝ :=
  (∑ k ∈ blockSet blockOf a, ∑ l ∈ blockSet blockOf b, m k * w k l * m l) /
    (blockMass m blockOf a * blockMass m blockOf b)

/-- Per-group L1 coarsening defect of profunctor `w` relative to partition `blockOf`. -/
noncomputable def rowCoarseningDefect (w : Fin K → Fin K → ℝ) (m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) (k : Fin K) : ℝ :=
  ∑ l : Fin K, |w k l - coarseW w m blockOf (blockOf k) (blockOf l)| * m l

/-- Total measure-weighted L1 coarsening defect (`src/CoarseGrain.jl:coarsening_defect`). -/
noncomputable def coarseningDefect (w : Fin K → Fin K → ℝ) (m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) : ℝ :=
  ∑ k : Fin K, m k * rowCoarseningDefect w m blockOf k

/-- Coarse-grained coend lifts back to a fine sum against the piecewise-constant kernel
`coarseW (blockOf k) (blockOf l)`. -/
theorem coarse_coend_eq_fine_sum (w : Fin K → Fin K → ℝ) (f m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) (hmass : ∀ b : Fin B, blockMass m blockOf b ≠ 0) (k : Fin K) :
    coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k) =
      ∑ l : Fin K, coarseW w m blockOf (blockOf k) (blockOf l) * f l * m l := by
  unfold coend blockFeature
  have hterm : ∀ b : Fin B,
      coarseW w m blockOf (blockOf k) b *
        ((∑ l ∈ blockSet blockOf b, f l * m l) / blockMass m blockOf b) *
        blockMass m blockOf b =
      ∑ l ∈ blockSet blockOf b, coarseW w m blockOf (blockOf k) (blockOf l) * f l * m l := by
    intro b
    have hne := hmass b
    have hcancel :
        coarseW w m blockOf (blockOf k) b *
          ((∑ l ∈ blockSet blockOf b, f l * m l) / blockMass m blockOf b) *
          blockMass m blockOf b =
        coarseW w m blockOf (blockOf k) b * (∑ l ∈ blockSet blockOf b, f l * m l) := by
      field_simp [hne]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hbl : blockOf l = b := (Finset.mem_filter.mp hl).2
    rw [hbl]
    ring
  calc
    ∑ b : Fin B,
        coarseW w m blockOf (blockOf k) b *
          ((∑ l ∈ blockSet blockOf b, f l * m l) / blockMass m blockOf b) *
          blockMass m blockOf b
        = ∑ b : Fin B, ∑ l ∈ blockSet blockOf b,
            coarseW w m blockOf (blockOf k) (blockOf l) * f l * m l :=
          Finset.sum_congr rfl (fun b _ => hterm b)
    _ = ∑ l : Fin K, coarseW w m blockOf (blockOf k) (blockOf l) * f l * m l := by
          simpa [blockSet] using
            (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
              (g := blockOf) (fun _ _ => Finset.mem_univ _)
              (fun l => coarseW w m blockOf (blockOf k) (blockOf l) * f l * m l))

/-- **Exact coend coarsening discrepancy**: `coend_fine - coend_coarse` equals the
feature-weighted integral of the kernel discrepancy `w - coarseW`. -/
theorem coend_sub_coarse_eq (w : Fin K → Fin K → ℝ) (f m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) (hmass : ∀ b : Fin B, blockMass m blockOf b ≠ 0) (k : Fin K) :
    coend w f m k -
      coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k) =
      ∑ l : Fin K, (w k l - coarseW w m blockOf (blockOf k) (blockOf l)) * f l * m l := by
  rw [coarse_coend_eq_fine_sum w f m blockOf hmass k]
  unfold coend
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => by ring

/-- **Exact coarse-graining on block-constant couplings**: if `w k l = W (blockOf k) (blockOf l)`
and all blocks have nonzero mass, then `coarseW w = W` and the coarse-grained coend matches
the fine coend *identically* for every feature `f`. -/
theorem coarse_coend_exact_of_block_constant (w : Fin K → Fin K → ℝ) (W : Fin B → Fin B → ℝ)
    (f m : Fin K → ℝ) (blockOf : Fin K → Fin B)
    (hconst : ∀ k l : Fin K, w k l = W (blockOf k) (blockOf l))
    (hmass : ∀ b : Fin B, blockMass m blockOf b ≠ 0) (k : Fin K) :
    coend w f m k =
      coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k) := by
  have hcw : ∀ a b : Fin B, coarseW w m blockOf a b = W a b := by
    intro a b
    unfold coarseW blockMass
    have hnum :
        (∑ k' ∈ blockSet blockOf a, ∑ l' ∈ blockSet blockOf b, m k' * w k' l' * m l') =
          ∑ k' ∈ blockSet blockOf a, ∑ l' ∈ blockSet blockOf b, m k' * W a b * m l' := by
      refine Finset.sum_congr rfl fun k' hk' => Finset.sum_congr rfl fun l' hl' => ?_
      have ha : blockOf k' = a := (Finset.mem_filter.mp hk').2
      have hb : blockOf l' = b := (Finset.mem_filter.mp hl').2
      rw [hconst k' l', ha, hb]
    rw [hnum]
    exact block_avg_const (blockSet blockOf a) (blockSet blockOf b) m m (W a b)
      (mul_ne_zero (hmass a) (hmass b))
  have hdiff := coend_sub_coarse_eq w f m blockOf hmass k
  have hzero :
      (∑ l : Fin K, (w k l - coarseW w m blockOf (blockOf k) (blockOf l)) * f l * m l) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hcw (blockOf k) (blockOf l), hconst k l, sub_self, zero_mul, zero_mul]
  linarith

/-- **Per-group quantitative coarsening error bound**: for any bounded feature `|f l| ≤ M`,
nonnegative measure `m`, and nonzero block masses, the coend discrepancy at group `k` is
at most `M · rowCoarseningDefect w m blockOf k`. -/
theorem coend_coarsening_row_bound (w : Fin K → Fin K → ℝ) (f m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) {M : ℝ}
    (hm : ∀ l : Fin K, 0 ≤ m l)
    (hmass : ∀ b : Fin B, blockMass m blockOf b ≠ 0)
    (hf : ∀ l : Fin K, |f l| ≤ M) (k : Fin K) :
    |coend w f m k -
      coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)| ≤
      M * rowCoarseningDefect w m blockOf k := by
  rw [coend_sub_coarse_eq w f m blockOf hmass k]
  unfold rowCoarseningDefect
  rw [Finset.mul_sum]
  calc
    |∑ l : Fin K, (w k l - coarseW w m blockOf (blockOf k) (blockOf l)) * f l * m l|
        ≤ ∑ l : Fin K, |(w k l - coarseW w m blockOf (blockOf k) (blockOf l)) * f l * m l| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ l : Fin K, |w k l - coarseW w m blockOf (blockOf k) (blockOf l)| * |f l| * m l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hm l)]
    _ ≤ ∑ l : Fin K, M * (|w k l - coarseW w m blockOf (blockOf k) (blockOf l)| * m l) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hwm : 0 ≤ |w k l - coarseW w m blockOf (blockOf k) (blockOf l)| * m l :=
            mul_nonneg (abs_nonneg _) (hm l)
          have hstep := mul_le_mul_of_nonneg_left (hf l) hwm
          linarith

/-- **Global measure-weighted L1 coarsening bound** (`ResilienceCore.CoarseningBound`):
the measure-weighted L1 coend error across all groups is at most `M · coarseningDefect`. -/
theorem coend_coarsening_l1_bound (w : Fin K → Fin K → ℝ) (f m : Fin K → ℝ)
    (blockOf : Fin K → Fin B) {M : ℝ}
    (hm : ∀ l : Fin K, 0 ≤ m l)
    (hmass : ∀ b : Fin B, blockMass m blockOf b ≠ 0)
    (hf : ∀ l : Fin K, |f l| ≤ M) :
    ∑ k : Fin K, m k *
      |coend w f m k -
        coend (coarseW w m blockOf) (blockFeature f m blockOf) (blockMass m blockOf) (blockOf k)| ≤
      M * coarseningDefect w m blockOf := by
  unfold coarseningDefect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hrow := coend_coarsening_row_bound w f m blockOf hm hmass hf k
  have hstep := mul_le_mul_of_nonneg_left hrow (hm k)
  linarith

end QuantitativeCoarsening

end AlgebraicGamesProofs
