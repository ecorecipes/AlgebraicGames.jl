import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Welfare Ordering, Stackelberg Games, and Price of Anarchy

Formalises the welfare hierarchy `C_SO ≤ C_Stack ≤ C_Nash` directly from the game-theoretic
definitions of a leader–follower **`StackelbergGame`** (rather than assuming abstract set
inclusions externally):

* **`StackelbergGame L F`**: leader policy space `L` containing a laissez-faire / unregulated
  baseline `lam₀ : L`, follower strategy space `F`, follower cost `J : L → F → ℝ`, and
  social cost `C : L → F → ℝ`.
* **`IsFollowerBR`**: follower strategy `u` minimizes `J lam ·`.
* **`IsNashOutcome`**: follower best-responds under the unregulated baseline `lam₀`.
* **`IsStackelbergOutcome`**: `(lam, u)` minimizes `C` over all follower-rational pairs.
* **`IsSocialOptimum`**: `(lam, u)` minimizes `C` over all pairs `(lam', u')`.

From these definitions alone we prove:
* `so_le_stackelberg_game`: `C(l_SO, u_SO) ≤ C(l_Stack, u_Stack)`
* `stackelberg_le_nash_game`: `C(l_Stack, u_Stack) ≤ C(lam₀, u_Nash)`
* `game_welfare_ordering`: `C_SO ≤ C_Stack ≤ C_Nash`
* `game_poa_ge_one`, `game_pos_ge_one`, `game_vor_ge_one`, and `poa_eq_pos_mul_vor`
  (`PoA = PoS · VoR`).
-/

namespace AlgebraicGamesProofs

universe u v

/-- A leader–follower strategic game with unregulated baseline `lam₀`, follower cost `J`,
and social planner cost `C`. Models `StackelbergMFG` in `src/MeanFieldGames.jl`. -/
structure StackelbergGame (L : Type u) (F : Type v) where
  lam₀ : L
  J : L → F → ℝ
  C : L → F → ℝ

/-- Follower best-response condition under leader policy `lam`. -/
def IsFollowerBR {L : Type u} {F : Type v} (G : StackelbergGame L F) (lam : L) (u : F) : Prop :=
  ∀ u' : F, G.J lam u ≤ G.J lam u'

/-- Unregulated (Nash) outcome: followers best-respond to the laissez-faire policy `lam₀`. -/
def IsNashOutcome {L : Type u} {F : Type v} (G : StackelbergGame L F) (u : F) : Prop :=
  IsFollowerBR G G.lam₀ u

/-- Stackelberg equilibrium: leader chooses `lam` and followers play a best response `u`
minimizing social cost among all follower-rational outcomes. -/
def IsStackelbergOutcome {L : Type u} {F : Type v} (G : StackelbergGame L F)
    (lam : L) (u : F) : Prop :=
  IsFollowerBR G lam u ∧ ∀ lam' u', IsFollowerBR G lam' u' → G.C lam u ≤ G.C lam' u'

/-- Social optimum: `(lam, u)` minimizes social cost without the follower-rationality constraint. -/
def IsSocialOptimum {L : Type u} {F : Type v} (G : StackelbergGame L F)
    (lam : L) (u : F) : Prop :=
  ∀ lam' u', G.C lam u ≤ G.C lam' u'

/-- **Social optimum weakly dominates Stackelberg** directly from the game definitions. -/
theorem so_le_stackelberg_game {L : Type u} {F : Type v} (G : StackelbergGame L F)
    {l_so l_st : L} {u_so u_st : F}
    (hso : IsSocialOptimum G l_so u_so) (_hst : IsStackelbergOutcome G l_st u_st) :
    G.C l_so u_so ≤ G.C l_st u_st :=
  hso l_st u_st

/-- **Stackelberg weakly dominates Nash** directly from the game definitions:
the leader can always pick `lam₀`, under which `u_nash` is follower-rational. -/
theorem stackelberg_le_nash_game {L : Type u} {F : Type v} (G : StackelbergGame L F)
    {l_st : L} {u_st u_n : F}
    (hst : IsStackelbergOutcome G l_st u_st) (hn : IsNashOutcome G u_n) :
    G.C l_st u_st ≤ G.C G.lam₀ u_n :=
  hst.2 G.lam₀ u_n hn

/-- **Full game-theoretic welfare ordering**: `C_SO ≤ C_Stack ≤ C_Nash`. -/
theorem game_welfare_ordering {L : Type u} {F : Type v} (G : StackelbergGame L F)
    {l_so l_st : L} {u_so u_st u_n : F}
    (hso : IsSocialOptimum G l_so u_so)
    (hst : IsStackelbergOutcome G l_st u_st)
    (hn : IsNashOutcome G u_n) :
    G.C l_so u_so ≤ G.C l_st u_st ∧ G.C l_st u_st ≤ G.C G.lam₀ u_n :=
  ⟨so_le_stackelberg_game G hso hst, stackelberg_le_nash_game G hst hn⟩

/-- **Price of Anarchy ≥ 1** for a `StackelbergGame`. -/
theorem game_poa_ge_one {L : Type u} {F : Type v} (G : StackelbergGame L F)
    {l_so : L} {u_so u_n : F}
    (hso : IsSocialOptimum G l_so u_so) (hpos : 0 < G.C l_so u_so) :
    1 ≤ G.C G.lam₀ u_n / G.C l_so u_so := by
  have hle : G.C l_so u_so ≤ G.C G.lam₀ u_n := hso G.lam₀ u_n
  exact (one_le_div hpos).mpr hle

/-- **Price of Stackelberg ≥ 1** for a `StackelbergGame`. -/
theorem game_pos_ge_one {L : Type u} {F : Type v} (G : StackelbergGame L F)
    {l_so l_st : L} {u_so u_st : F}
    (hso : IsSocialOptimum G l_so u_so) (hst : IsStackelbergOutcome G l_st u_st)
    (hpos : 0 < G.C l_so u_so) :
    1 ≤ G.C l_st u_st / G.C l_so u_so :=
  (one_le_div hpos).mpr (so_le_stackelberg_game G hso hst)

/-- **Value of Regulation ≥ 1** for a `StackelbergGame`. -/
theorem game_vor_ge_one {L : Type u} {F : Type v} (G : StackelbergGame L F)
    {l_st : L} {u_st u_n : F}
    (hst : IsStackelbergOutcome G l_st u_st) (hn : IsNashOutcome G u_n)
    (hpos : 0 < G.C l_st u_st) :
    1 ≤ G.C G.lam₀ u_n / G.C l_st u_st :=
  (one_le_div hpos).mpr (stackelberg_le_nash_game G hst hn)

/-- **PoA decomposes as PoS × VoR**: `C_Nash / C_SO = (C_Stack / C_SO) · (C_Nash / C_Stack)`. -/
theorem poa_eq_pos_mul_vor {C_so C_stack C_nash : ℝ}
    (h_so_pos : C_so ≠ 0) (h_stack_pos : C_stack ≠ 0) :
    C_nash / C_so = (C_stack / C_so) * (C_nash / C_stack) := by
  field_simp

/-- Backward-compatible abstract feasibility-set versions. -/
theorem social_optimum_le_nash {α : Type*} {S : Set α} {C : α → ℝ}
    {u_so u_nash : α}
    (_h_so_feas : u_so ∈ S) (h_nash_feas : u_nash ∈ S)
    (h_so_opt : ∀ u ∈ S, C u_so ≤ C u) :
    C u_so ≤ C u_nash :=
  h_so_opt u_nash h_nash_feas

theorem poa_ge_one {α : Type*} {S : Set α} {C : α → ℝ}
    {u_so u_nash : α}
    (_h_so_feas : u_so ∈ S) (h_nash_feas : u_nash ∈ S)
    (h_so_opt : ∀ u ∈ S, C u_so ≤ C u) (h_pos : 0 < C u_so) :
    1 ≤ C u_nash / C u_so := by
  have h_cost : C u_so ≤ C u_nash := h_so_opt u_nash h_nash_feas
  exact (one_le_div h_pos).mpr h_cost

theorem social_optimum_le_stackelberg {α : Type*} {S_so S_stack : Set α} {C : α → ℝ}
    {u_so u_stack : α}
    (h_subset : S_stack ⊆ S_so) (_h_so_feas : u_so ∈ S_so)
    (h_stack_feas : u_stack ∈ S_stack) (h_so_opt : ∀ u ∈ S_so, C u_so ≤ C u) :
    C u_so ≤ C u_stack :=
  h_so_opt u_stack (h_subset h_stack_feas)

theorem stackelberg_le_nash {α : Type*} {S_stack : Set α} {C : α → ℝ}
    {u_stack u_nash : α}
    (h_nash_in_stack : u_nash ∈ S_stack) (h_stack_opt : ∀ u ∈ S_stack, C u_stack ≤ C u) :
    C u_stack ≤ C u_nash :=
  h_stack_opt u_nash h_nash_in_stack

theorem welfare_ordering {α : Type*} {S_so S_stack : Set α} {C : α → ℝ}
    {u_so u_stack u_nash : α}
    (h_subset : S_stack ⊆ S_so) (h_so_feas : u_so ∈ S_so)
    (h_stack_feas : u_stack ∈ S_stack) (h_nash_in_stack : u_nash ∈ S_stack)
    (h_so_opt : ∀ u ∈ S_so, C u_so ≤ C u) (h_stack_opt : ∀ u ∈ S_stack, C u_stack ≤ C u) :
    C u_so ≤ C u_stack ∧ C u_stack ≤ C u_nash :=
  ⟨social_optimum_le_stackelberg h_subset h_so_feas h_stack_feas h_so_opt,
   stackelberg_le_nash h_nash_in_stack h_stack_opt⟩

end AlgebraicGamesProofs
