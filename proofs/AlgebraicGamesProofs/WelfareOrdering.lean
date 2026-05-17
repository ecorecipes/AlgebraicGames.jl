import Mathlib

/-!
# Welfare Ordering and Price of Anarchy

We prove the welfare hierarchy `W_SO ≤ W_Stack ≤ W_Nash` and the
key consequence that the Price of Anarchy is at least 1.

## Results

| # | Result | Status |
|---|--------|--------|
| 17 | Social optimum ≤ Nash cost (PoA ≥ 1) | ✓ |
| 18 | Social optimum ≤ Stackelberg cost (PoS ≥ 1) | ✓ |
| 19 | Stackelberg ≤ Nash cost (VoR ≥ 1) | ✓ |
| 20 | PoA = PoS × VoR | ✓ |
| 21 | Welfare ordering: SO ≤ Stack ≤ Nash | ✓ |

## Connection to `AlgebraicGames.jl`

- `social_optimum_le_nash` ↔ `test/runtests.jl` line 133:
  `@test metrics.PoA >= 1.0 - 1e-6`
- `welfare_ordering` ↔ `initial_plan.md` lines 66–74
- `poa_eq_pos_mul_vor` ↔ `src/MeanFieldGames.jl` line 353:
  `PoA = PoS * VoR` (implicit in the definitions)
-/

namespace AlgebraicGamesProofs

/-! ## Setup: Abstract optimization framework

The welfare ordering follows from the nesting of feasible sets:
- Social optimum minimizes over ALL feasible controls (unconstrained)
- Stackelberg minimizes over controls satisfying follower rationality
- Nash is a fixed point of individual best responses (most constrained)

Since SO has the largest feasible set, it achieves the lowest cost. -/

/-! ## Result 17: Price of Anarchy ≥ 1 -/

/-- **Social optimum achieves weakly lower cost than any feasible strategy.**
Since the Nash equilibrium strategy is feasible, `C(u_SO) ≤ C(u_Nash)`,
hence `PoA = C(u_Nash) / C(u_SO) ≥ 1`.

This is the fundamental welfare bound verified in `test/runtests.jl` line 133. -/
theorem social_optimum_le_nash {α : Type*} {S : Set α} {C : α → ℝ}
    {u_so u_nash : α}
    (h_so_feas : u_so ∈ S)
    (h_nash_feas : u_nash ∈ S)
    (h_so_opt : ∀ u ∈ S, C u_so ≤ C u) :
    C u_so ≤ C u_nash :=
  h_so_opt u_nash h_nash_feas

/-- **Price of Anarchy ≥ 1** when the social optimum cost is positive. -/
theorem poa_ge_one {α : Type*} {S : Set α} {C : α → ℝ}
    {u_so u_nash : α}
    (h_so_feas : u_so ∈ S)
    (h_nash_feas : u_nash ∈ S)
    (h_so_opt : ∀ u ∈ S, C u_so ≤ C u)
    (h_pos : 0 < C u_so) :
    1 ≤ C u_nash / C u_so := by
  have h_cost : C u_so ≤ C u_nash := h_so_opt u_nash h_nash_feas
  have h_div : C u_so / C u_so ≤ C u_nash / C u_so :=
    div_le_div_of_nonneg_right h_cost (le_of_lt h_pos)
  simpa [div_self (ne_of_gt h_pos)] using h_div

/-! ## Result 18: Price of Stackelberg ≥ 1 -/

/-- **Stackelberg cost ≥ SO cost**: the Stackelberg leader is constrained by
follower rationality, so it cannot do better than the unconstrained SO.

Formally: if `S_stack ⊆ S_so` and SO minimizes over `S_so`, then
`C(u_so) ≤ C(u_stack)`. -/
theorem social_optimum_le_stackelberg {α : Type*} {S_so S_stack : Set α} {C : α → ℝ}
    {u_so u_stack : α}
    (h_subset : S_stack ⊆ S_so)
    (h_so_feas : u_so ∈ S_so)
    (h_stack_feas : u_stack ∈ S_stack)
    (h_so_opt : ∀ u ∈ S_so, C u_so ≤ C u) :
    C u_so ≤ C u_stack :=
  h_so_opt u_stack (h_subset h_stack_feas)

/-! ## Result 19: Value of Regulation ≥ 1 -/

/-- **Nash cost ≥ Stackelberg cost**: the Stackelberg leader can always choose
`λ = 0` to recover the Nash outcome, so the Stackelberg equilibrium is
at least as good as Nash.

Formally: if the Nash outcome is feasible for the Stackelberg leader
(by setting `λ = 0`), then `C(u_stack) ≤ C(u_nash)`. -/
theorem stackelberg_le_nash {α : Type*} {S_stack : Set α} {C : α → ℝ}
    {u_stack u_nash : α}
    (h_nash_in_stack : u_nash ∈ S_stack)
    (h_stack_opt : ∀ u ∈ S_stack, C u_stack ≤ C u) :
    C u_stack ≤ C u_nash :=
  h_stack_opt u_nash h_nash_in_stack

/-! ## Result 20: PoA = PoS × VoR -/

/-- **PoA decomposes as PoS × VoR**: the Price of Anarchy equals the
Price of Stackelberg times the Value of Regulation.

`C_Nash / C_SO = (C_Stack / C_SO) × (C_Nash / C_Stack)` -/
theorem poa_eq_pos_mul_vor {C_so C_stack C_nash : ℝ}
    (h_so_pos : C_so ≠ 0) (h_stack_pos : C_stack ≠ 0) :
    C_nash / C_so = (C_stack / C_so) * (C_nash / C_stack) := by
  field_simp
  ring

/-! ## Result 21: Full welfare ordering -/

/-- **Welfare ordering**: `C_SO ≤ C_Stack ≤ C_Nash`.
This is the central welfare result from `initial_plan.md` line 66. -/
theorem welfare_ordering {α : Type*} {S_so S_stack : Set α} {C : α → ℝ}
    {u_so u_stack u_nash : α}
    (h_subset : S_stack ⊆ S_so)
    (h_so_feas : u_so ∈ S_so)
    (h_stack_feas : u_stack ∈ S_stack)
    (h_nash_in_stack : u_nash ∈ S_stack)
    (h_so_opt : ∀ u ∈ S_so, C u_so ≤ C u)
    (h_stack_opt : ∀ u ∈ S_stack, C u_stack ≤ C u) :
    C u_so ≤ C u_stack ∧ C u_stack ≤ C u_nash :=
  ⟨social_optimum_le_stackelberg h_subset h_so_feas h_stack_feas h_so_opt,
   stackelberg_le_nash h_nash_in_stack h_stack_opt⟩

end AlgebraicGamesProofs
