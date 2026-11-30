import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# VCG Reverse Conservation Procurement Auctions

Formalises the reverse Vickrey–Clarke–Groves (VCG) conservation procurement mechanism
of `SocioEcologicalGames.jl/src/mechanisms.jl` (`reverse_auction_vcg`).

A conservation agency chooses a feasible subset `S ∈ F` of landowners to fund (covering
unconstrained welfare, habitat-target, and cardinality-constrained procurement uniformly).
Landowner `i` delivers ecological benefit `b i` at private cost `c i` and submits bid `r i`.

## Headline results

* **Allocative Efficiency** (`vcg_allocatively_efficient`): under truthful bidding, the VCG
  allocation maximizes true net ecological welfare `∑_{j ∈ S} (b j - c j)`.
* **Payment Covers Bid** (`vcg_payment_ge_bid`): every selected landowner receives payment at
  least their bid `r i`.
* **Individual Rationality** (`vcg_individually_rational`): a truthful bidder always obtains
  non-negative quasi-linear surplus `u_i ≥ 0`.
* **Dominant-Strategy Incentive Compatibility** (`vcg_truthful_dominant`): truthful bidding
  `r i = c i` weakly dominates every misreport `r_i'`, regardless of all other bids `r_{-i}`.
* **Non-negative Information Rent** (`vcg_info_rent_nonneg`): total information rent paid
  above true conservation costs is non-negative under truthful bidding.

These are exact finite-model results over `ℝ`, not a verification of floating-point MILP solvers.
-/

namespace AlgebraicGamesProofs

open Finset

/-- Net reported ecological surplus of selecting coalition `S` under benefits `b` and bids `r`. -/
def vcgWelfare {n : ℕ} (b r : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, (b j - r j)

/-- A feasible allocation `S*` is welfare-maximizing over `F` under `(b, r)`. -/
def IsEfficientAlloc {n : ℕ} (F : Finset (Finset (Fin n))) (b r : Fin n → ℝ)
    (Sstar : Finset (Fin n)) : Prop :=
  Sstar ∈ F ∧ ∀ S ∈ F, vcgWelfare b r S ≤ vcgWelfare b r Sstar

/-- Feasible allocations excluding landowner `i`. -/
def exclFeasible {n : ℕ} (F : Finset (Finset (Fin n))) (i : Fin n) :
    Finset (Finset (Fin n)) :=
  F.filter (fun S => i ∉ S)

/-- Reverse VCG (Clarke pivot) payment to landowner `i`, given winning allocation `S*`
and best without-`i` allocation `S_minus`. Equals `0` if `i ∉ S*`, and
`r i + (W(S*) - W(S_minus))` if `i ∈ S*`. -/
noncomputable def vcgPayment {n : ℕ} (b r : Fin n → ℝ)
    (Sstar Sminus : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ Sstar then
    r i + (vcgWelfare b r Sstar - vcgWelfare b r Sminus)
  else
    0

/-- Quasi-linear surplus `p_i - c_i ⋅ 1_{i ∈ S*}` of landowner `i` with true cost `c_i`. -/
noncomputable def vcgSurplus {n : ℕ} (b r : Fin n → ℝ) (c_i : ℝ)
    (Sstar Sminus : Finset (Fin n)) (i : Fin n) : ℝ :=
  vcgPayment b r Sstar Sminus i - (if i ∈ Sstar then c_i else 0)

/-- Updating landowner `i`'s bid in profile `r` to `ri'`. -/
def updateBid {n : ℕ} [DecidableEq (Fin n)] (r : Fin n → ℝ) (i : Fin n) (ri' : ℝ) : Fin n → ℝ :=
  Function.update r i ri'

theorem vcgWelfare_update_not_mem {n : ℕ} (b r : Fin n → ℝ) (i : Fin n) (ri' : ℝ)
    {S : Finset (Fin n)} (hi : i ∉ S) :
    vcgWelfare b (updateBid r i ri') S = vcgWelfare b r S := by
  unfold vcgWelfare updateBid
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [Function.update_of_ne hji]

theorem vcgWelfare_update_mem {n : ℕ} (b r : Fin n → ℝ) (i : Fin n) (ri' : ℝ)
    {S : Finset (Fin n)} (hi : i ∈ S) :
    vcgWelfare b (updateBid r i ri') S = vcgWelfare b r S + (r i - ri') := by
  unfold vcgWelfare updateBid
  rw [← Finset.insert_erase hi, Finset.sum_insert (Finset.notMem_erase i S),
      Finset.sum_insert (Finset.notMem_erase i S)]
  have hrest :
      ∑ j ∈ S.erase i, (b j - Function.update r i ri' j) =
      ∑ j ∈ S.erase i, (b j - r j) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [Function.update_of_ne hji]
  rw [hrest, Function.update_self]
  ring

/-- **Key VCG Surplus Identity**: landowner `i`'s true quasi-linear surplus when bidding `r i`
equals the true-cost social welfare of the induced allocation `S*` minus the baseline welfare
without `i` (`W(S_minus)`). -/
theorem vcgSurplus_eq_welfare_diff {n : ℕ} (b r : Fin n → ℝ) (c_i : ℝ)
    (Sstar Sminus : Finset (Fin n)) (i : Fin n) (hi_minus : i ∉ Sminus) :
    vcgSurplus b r c_i Sstar Sminus i =
      if i ∈ Sstar then
        vcgWelfare b (updateBid r i c_i) Sstar - vcgWelfare b (updateBid r i c_i) Sminus
      else
        0 := by
  unfold vcgSurplus vcgPayment
  split_ifs with hi
  · rw [vcgWelfare_update_mem b r i c_i hi, vcgWelfare_update_not_mem b r i c_i hi_minus]
    ring
  · ring

/-- **Allocative Efficiency**: if every bidder reports truthfully (`r = c`), an efficient VCG
allocation maximizes true net ecological welfare over `F`. -/
theorem vcg_allocatively_efficient {n : ℕ} (F : Finset (Finset (Fin n)))
    (b c : Fin n → ℝ) (Sstar : Finset (Fin n))
    (heff : IsEfficientAlloc F b c Sstar) :
    ∀ S ∈ F, vcgWelfare b c S ≤ vcgWelfare b c Sstar :=
  heff.2

/-- **Payment Covers Bid**: for any winning bidder `i ∈ S*`, if `S_minus ∈ F`,
the VCG payment is at least `r i`. -/
theorem vcg_payment_ge_bid {n : ℕ} (F : Finset (Finset (Fin n)))
    (b r : Fin n → ℝ) (Sstar Sminus : Finset (Fin n)) (i : Fin n)
    (heff : IsEfficientAlloc F b r Sstar)
    (hminus_mem : Sminus ∈ F)
    (hi : i ∈ Sstar) :
    r i ≤ vcgPayment b r Sstar Sminus i := by
  unfold vcgPayment
  rw [if_pos hi]
  have hle := heff.2 Sminus hminus_mem
  linarith

/-- **Unselected Zero Payment**: non-selected landowners receive `0`. -/
theorem vcg_payment_zero_of_not_mem {n : ℕ} (b r : Fin n → ℝ)
    (Sstar Sminus : Finset (Fin n)) (i : Fin n) (hi : i ∉ Sstar) :
    vcgPayment b r Sstar Sminus i = 0 := by
  simp [vcgPayment, hi]

/-- **Individual Rationality (IR)**: a truthful bidder (`r i = c_i`) always receives
non-negative quasi-linear surplus. -/
theorem vcg_individually_rational {n : ℕ} (F : Finset (Finset (Fin n)))
    (b r : Fin n → ℝ) (c_i : ℝ) (Sstar Sminus : Finset (Fin n)) (i : Fin n)
    (htruth : r i = c_i)
    (heff : IsEfficientAlloc F b r Sstar)
    (hminus_mem : Sminus ∈ F) :
    0 ≤ vcgSurplus b r c_i Sstar Sminus i := by
  unfold vcgSurplus
  by_cases hi : i ∈ Sstar
  · rw [if_pos hi]
    have hp := vcg_payment_ge_bid F b r Sstar Sminus i heff hminus_mem hi
    linarith
  · rw [if_neg hi, vcg_payment_zero_of_not_mem b r Sstar Sminus i hi]
    linarith

/-- **Dominant-Strategy Incentive Compatibility (DSIC / Truthfulness)**:
for any bid profile `r_{-i}` of the other landowners and any unilateral misreport `ri'`,
bidding truthfully `r i = c_i` yields weakly higher quasi-linear surplus than bidding `ri'`. -/
theorem vcg_truthful_dominant {n : ℕ} (F : Finset (Finset (Fin n)))
    (b r : Fin n → ℝ) (c_i ri' : ℝ) (i : Fin n)
    (S_truth S_dev S_minus : Finset (Fin n))
    (h_truth_eff : IsEfficientAlloc F b (updateBid r i c_i) S_truth)
    (h_dev_eff : IsEfficientAlloc F b (updateBid r i ri') S_dev)
    (h_minus_eff : IsEfficientAlloc (exclFeasible F i) b (updateBid r i c_i) S_minus) :
    vcgSurplus b (updateBid r i ri') c_i S_dev S_minus i ≤
      vcgSurplus b (updateBid r i c_i) c_i S_truth S_minus i := by
  have hminus_in : S_minus ∈ F ∧ i ∉ S_minus := by
    simpa [exclFeasible, mem_filter] using h_minus_eff.1
  have hminus_not : i ∉ S_minus := hminus_in.2
  have hminus_F : S_minus ∈ F := hminus_in.1
  -- Rewrite both surpluses using the welfare-difference identity
  have h_upd_id : updateBid (updateBid r i ri') i c_i = updateBid r i c_i := by
    funext j; simp [updateBid]
  have h_upd_self : updateBid (updateBid r i c_i) i c_i = updateBid r i c_i := by
    funext j; simp [updateBid]
  rw [vcgSurplus_eq_welfare_diff b (updateBid r i ri') c_i S_dev S_minus i hminus_not,
      vcgSurplus_eq_welfare_diff b (updateBid r i c_i) c_i S_truth S_minus i hminus_not,
      h_upd_id, h_upd_self]
  -- Case split on whether i wins under truthful bid and under deviation
  by_cases hwin_truth : i ∈ S_truth <;> by_cases hwin_dev : i ∈ S_dev
  · -- Wins under both: S_truth maximizes true welfare over all F, including S_dev
    rw [if_pos hwin_dev, if_pos hwin_truth]
    have hle := h_truth_eff.2 S_dev h_dev_eff.1
    linarith
  · -- Wins under truthful, loses under deviation: truthful surplus ≥ 0
    rw [if_neg hwin_dev, if_pos hwin_truth]
    have hle := h_truth_eff.2 S_minus hminus_F
    linarith
  · -- Loses under truthful (so S_truth ∈ exclFeasible F i), wins under deviation:
    -- deviation surplus = W_true(S_dev) - W_true(S_minus) ≤ W_true(S_truth) - W_true(S_minus) ≤ 0
    rw [if_pos hwin_dev, if_neg hwin_truth]
    have h1 : vcgWelfare b (updateBid r i c_i) S_dev ≤ vcgWelfare b (updateBid r i c_i) S_truth :=
      h_truth_eff.2 S_dev h_dev_eff.1
    have h_truth_excl : S_truth ∈ exclFeasible F i := by
      simp [exclFeasible, h_truth_eff.1, hwin_truth]
    have h2 : vcgWelfare b (updateBid r i c_i) S_truth ≤ vcgWelfare b (updateBid r i c_i) S_minus :=
      h_minus_eff.2 S_truth h_truth_excl
    linarith
  · -- Loses under both: 0 ≤ 0
    rw [if_neg hwin_dev, if_neg hwin_truth]

/-- **Existence of an efficient allocation**: whenever the feasible collection `F` is
nonempty, there exists a welfare-maximizing allocation `S* ∈ F`. -/
theorem exists_efficientAlloc {n : ℕ} {F : Finset (Finset (Fin n))} (hF : F.Nonempty)
    (b r : Fin n → ℝ) :
    ∃ Sstar : Finset (Fin n), IsEfficientAlloc F b r Sstar := by
  obtain ⟨Sstar, hmem, hmax⟩ := Finset.exists_max_image F (vcgWelfare b r) hF
  exact ⟨Sstar, hmem, hmax⟩

/-- **Tie-breaking-independent DSIC**: even if the without-`i` solver selects different
maximizers `S_minus_truth` and `S_minus_dev` in `exclFeasible F i` under the truthful
and deviated bid profiles, truthful bidding still weakly dominates every misreport `ri'`. -/
theorem vcg_truthful_dominant_general {n : ℕ} (F : Finset (Finset (Fin n)))
    (b r : Fin n → ℝ) (c_i ri' : ℝ) (i : Fin n)
    (S_truth S_dev S_minus_truth S_minus_dev : Finset (Fin n))
    (h_truth_eff : IsEfficientAlloc F b (updateBid r i c_i) S_truth)
    (h_dev_eff : IsEfficientAlloc F b (updateBid r i ri') S_dev)
    (h_minus_truth : IsEfficientAlloc (exclFeasible F i) b (updateBid r i c_i) S_minus_truth)
    (h_minus_dev : IsEfficientAlloc (exclFeasible F i) b (updateBid r i ri') S_minus_dev) :
    vcgSurplus b (updateBid r i ri') c_i S_dev S_minus_dev i ≤
      vcgSurplus b (updateBid r i c_i) c_i S_truth S_minus_truth i := by
  have hnot_dev : i ∉ S_minus_dev := (Finset.mem_filter.mp h_minus_dev.1).2
  have hnot_truth : i ∉ S_minus_truth := (Finset.mem_filter.mp h_minus_truth.1).2
  -- On `exclFeasible F i`, bidder `i`'s report does not affect welfare, so both without-`i`
  -- optima achieve the exact same baseline welfare.
  have h1 : vcgWelfare b (updateBid r i ri') S_minus_truth ≤
      vcgWelfare b (updateBid r i ri') S_minus_dev :=
    h_minus_dev.2 S_minus_truth h_minus_truth.1
  have h2 : vcgWelfare b (updateBid r i c_i) S_minus_dev ≤
      vcgWelfare b (updateBid r i c_i) S_minus_truth :=
    h_minus_truth.2 S_minus_dev h_minus_dev.1
  rw [vcgWelfare_update_not_mem b r i ri' hnot_truth,
      vcgWelfare_update_not_mem b r i ri' hnot_dev] at h1
  rw [vcgWelfare_update_not_mem b r i c_i hnot_dev,
      vcgWelfare_update_not_mem b r i c_i hnot_truth] at h2
  have heq_w : vcgWelfare b (updateBid r i ri') S_minus_dev =
      vcgWelfare b (updateBid r i ri') S_minus_truth := by
    rw [vcgWelfare_update_not_mem b r i ri' hnot_dev,
        vcgWelfare_update_not_mem b r i ri' hnot_truth]
    linarith
  have hsurp_eq :
      vcgSurplus b (updateBid r i ri') c_i S_dev S_minus_dev i =
      vcgSurplus b (updateBid r i ri') c_i S_dev S_minus_truth i := by
    unfold vcgSurplus vcgPayment
    rw [heq_w]
  rw [hsurp_eq]
  exact vcg_truthful_dominant F b r c_i ri' i S_truth S_dev S_minus_truth
    h_truth_eff h_dev_eff h_minus_truth

/-- **Non-negative Information Rent**: under truthful bidding, the total payment above
true conservation costs across all winning landowners is non-negative. -/
theorem vcg_info_rent_nonneg {n : ℕ} (F : Finset (Finset (Fin n)))
    (b c : Fin n → ℝ) (Sstar : Finset (Fin n)) (Sminus : Fin n → Finset (Fin n))
    (heff : IsEfficientAlloc F b c Sstar)
    (hminus_F : ∀ i ∈ Sstar, Sminus i ∈ F) :
    0 ≤ ∑ i ∈ Sstar, (vcgPayment b c Sstar (Sminus i) i - c i) := by
  refine Finset.sum_nonneg ?_
  intro i hi
  have hp := vcg_payment_ge_bid F b c Sstar (Sminus i) i heff (hminus_F i hi) hi
  linarith

end AlgebraicGamesProofs
