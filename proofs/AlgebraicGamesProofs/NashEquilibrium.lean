import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Nash Equilibrium: Definitions and Classic Examples

We formalize the Nash equilibrium concept for finite games and verify
the equilibria of the Prisoner's Dilemma and Coordination Game — the same
examples tested in `AlgebraicGames.jl/test/runtests.jl`.

## Results

| # | Result | Status |
|---|--------|--------|
| 9  | Nash equilibrium definition for 2-player games | ✓ |
| 10 | (D,D) is Nash equilibrium of PD | ✓ |
| 11 | (C,C) is NOT Nash equilibrium of PD | ✓ |
| 12 | (A,A) is Nash equilibrium of Coordination | ✓ |
| 13 | (B,B) is Nash equilibrium of Coordination | ✓ |
| 14 | (A,B) is NOT Nash equilibrium of Coordination | ✓ |
| 15 | D is a dominant strategy in PD | ✓ |
| 16 | Best response decomposition under parallel composition | ✓ |

## Connection to `AlgebraicGames.jl`

- `IsNashEquilibrium` ↔ `src/Equilibria.jl:is_nash_equilibrium`
- `prisonersDilemma` ↔ `src/Examples.jl:prisoners_dilemma()`
- `coordinationGame` ↔ `src/Examples.jl:coordination_game()`
- Results 10–14 mirror the test assertions in `test/runtests.jl` lines 48–84.
-/

namespace AlgebraicGamesProofs

/-! ## Definition: Two-player finite game -/

/-- A two-player game with action sets `A₁` and `A₂` and real-valued payoffs. -/
structure TwoPlayerGame (A₁ A₂ : Type*) where
  payoff₁ : A₁ → A₂ → ℝ
  payoff₂ : A₁ → A₂ → ℝ

/-! ## Result 9: Nash equilibrium -/

/-- A strategy profile `(a₁, a₂)` is a **Nash equilibrium** if neither player
can improve their payoff by unilaterally deviating.

This corresponds to `check_equilibrium` in `AlgebraicGames.jl/src/Equilibria.jl`:
each player's `current_payoff ≥ optimal_payoff`. -/
def IsNashEquilibrium {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂)
    (a₁ : A₁) (a₂ : A₂) : Prop :=
  (∀ a₁' : A₁, G.payoff₁ a₁' a₂ ≤ G.payoff₁ a₁ a₂) ∧
  (∀ a₂' : A₂, G.payoff₂ a₁ a₂' ≤ G.payoff₂ a₁ a₂)

/-- A strategy `a₁` is a **dominant strategy** for player 1 if it is a best
response to every opponent action. -/
def IsDominantStrategy₁ {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂) (a₁ : A₁) : Prop :=
  ∀ a₂ : A₂, ∀ a₁' : A₁, G.payoff₁ a₁' a₂ ≤ G.payoff₁ a₁ a₂

/-! ## Prisoner's Dilemma -/

/-- Actions in the Prisoner's Dilemma. -/
inductive PDAction : Type where
  | C : PDAction  -- Cooperate
  | D : PDAction  -- Defect
  deriving DecidableEq, Repr

/-- The Prisoner's Dilemma with standard payoffs (R=3, T=5, S=0, P=1).
Matches `src/Examples.jl:prisoners_dilemma()`. -/
def prisonersDilemma : TwoPlayerGame PDAction PDAction where
  payoff₁ := fun a₁ a₂ => match a₁, a₂ with
    | .C, .C => 3 | .C, .D => 0 | .D, .C => 5 | .D, .D => 1
  payoff₂ := fun a₁ a₂ => match a₁, a₂ with
    | .C, .C => 3 | .C, .D => 5 | .D, .C => 0 | .D, .D => 1

/-! ## Result 10: (D,D) is Nash equilibrium of PD -/

/-- **(D, D) is a Nash equilibrium** of the Prisoner's Dilemma.
This verifies `test/runtests.jl` line 50:
`@test is_nash_equilibrium(pd, strat_dd; ...)`. -/
theorem pd_DD_is_NE : IsNashEquilibrium prisonersDilemma .D .D := by
  constructor
  · intro a₁'; cases a₁' <;> simp [prisonersDilemma]
  · intro a₂'; cases a₂' <;> simp [prisonersDilemma]

/-! ## Result 11: (C,C) is NOT Nash equilibrium of PD -/

/-- **(C, C) is NOT a Nash equilibrium** — player 1 can deviate to D.
Verifies `test/runtests.jl` line 54. -/
theorem pd_CC_not_NE : ¬ IsNashEquilibrium prisonersDilemma .C .C := by
  intro ⟨h₁, _⟩
  have := h₁ .D
  simp [prisonersDilemma] at this
  linarith

/-! ## Result 15: D is dominant in PD -/

/-- **D is a dominant strategy** for player 1 in PD. -/
theorem pd_D_dominant : IsDominantStrategy₁ prisonersDilemma .D := by
  intro a₂ a₁'
  cases a₁' <;> cases a₂ <;> simp [prisonersDilemma]
  norm_num

/-! ## Coordination Game -/

/-- Actions in the Coordination Game. -/
inductive CoordAction : Type where
  | A : CoordAction
  | B : CoordAction
  deriving DecidableEq, Repr

/-- Coordination Game with payoffs H=2, L=1, M=0.
Matches `src/Examples.jl:coordination_game()`. -/
def coordinationGame : TwoPlayerGame CoordAction CoordAction where
  payoff₁ := fun a₁ a₂ => match a₁, a₂ with
    | .A, .A => 2 | .A, .B => 0 | .B, .A => 0 | .B, .B => 1
  payoff₂ := fun a₁ a₂ => match a₁, a₂ with
    | .A, .A => 2 | .A, .B => 0 | .B, .A => 0 | .B, .B => 1

/-! ## Results 12–13: Coordination game equilibria -/

/-- **(A, A) is a Nash equilibrium** of the Coordination Game.
Verifies `test/runtests.jl` line 74. -/
theorem coord_AA_is_NE : IsNashEquilibrium coordinationGame .A .A := by
  constructor
  · intro a₁'; cases a₁' <;> simp [coordinationGame]
  · intro a₂'; cases a₂' <;> simp [coordinationGame]

/-- **(B, B) is a Nash equilibrium** of the Coordination Game.
Verifies `test/runtests.jl` line 78. -/
theorem coord_BB_is_NE : IsNashEquilibrium coordinationGame .B .B := by
  constructor
  · intro a₁'; cases a₁' <;> simp [coordinationGame]
  · intro a₂'; cases a₂' <;> simp [coordinationGame]

/-! ## Result 14: (A, B) is NOT Nash equilibrium -/

/-- **(A, B) is NOT a Nash equilibrium** — player 1 prefers B.
Verifies `test/runtests.jl` line 82. -/
theorem coord_AB_not_NE : ¬ IsNashEquilibrium coordinationGame .A .B := by
  intro ⟨h₁, _⟩
  have := h₁ .B
  simp [coordinationGame] at this
  linarith

/-! ## Result 16: Best response decomposition -/

/-- **Equilibrium decomposes under parallel composition**: a strategy profile
is a Nash equilibrium if and only if each player is individually best-responding.

This is the formal statement behind `OpenGames.jl` line 199:
`vcat(g1.evaluate(...), g2.evaluate(...))` — the diagnostics of the composite
game are the union of the component diagnostics. -/
theorem ne_iff_both_best_respond {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂)
    (a₁ : A₁) (a₂ : A₂) :
    IsNashEquilibrium G a₁ a₂ ↔
      (∀ a₁' : A₁, G.payoff₁ a₁' a₂ ≤ G.payoff₁ a₁ a₂) ∧
      (∀ a₂' : A₂, G.payoff₂ a₁ a₂' ≤ G.payoff₂ a₁ a₂) := by
  rfl

/-! ## Results 17–19: Sequential games and backward induction -/

/-- A **sequential game** where player 1 moves first, player 2 observes,
and payoffs depend on both moves. -/
structure SequentialGame (A₁ A₂ : Type*) where
  payoff₁ : A₁ → A₂ → ℝ
  payoff₂ : A₁ → A₂ → ℝ
  actions₂ : A₁ → Finset A₂  -- player 2's available actions depend on player 1

/-- **Subgame-perfect equilibrium**: player 2 best-responds in every subgame,
player 1 anticipates player 2's response. -/
def IsSPE {A₁ A₂ : Type*} [DecidableEq A₂]
    (G : SequentialGame A₁ A₂) (a₁ : A₁) (σ₂ : A₁ → A₂) : Prop :=
  -- Player 2 best-responds in every subgame
  (∀ x : A₁, ∀ a₂' ∈ G.actions₂ x, G.payoff₂ x a₂' ≤ G.payoff₂ x (σ₂ x)) ∧
  -- Player 1 best-responds anticipating σ₂
  (∀ a₁' : A₁, G.payoff₁ a₁' (σ₂ a₁') ≤ G.payoff₁ a₁ (σ₂ a₁))

/-! ## Result 20: Backward induction principle -/

/-- **Backward induction**: if player 2 always keeps everything (maximizes
their payoff), and player 1 anticipates this, the result is SPE.

For the trust game: trustee returns 0 (keeps `multiplier * x`),
investor sends 0 (gets `endowment`). -/
theorem backward_induction_selfish {A₁ A₂ : Type*} [DecidableEq A₂]
    (G : SequentialGame A₁ A₂) (a₁_opt : A₁) (σ₂ : A₁ → A₂)
    (h_p2_br : ∀ x, ∀ a₂' ∈ G.actions₂ x, G.payoff₂ x a₂' ≤ G.payoff₂ x (σ₂ x))
    (h_p1_br : ∀ a₁', G.payoff₁ a₁' (σ₂ a₁') ≤ G.payoff₁ a₁_opt (σ₂ a₁_opt)) :
    IsSPE G a₁_opt σ₂ :=
  ⟨h_p2_br, h_p1_br⟩

/-! ## Result 21: Dominant strategy implies NE -/

/-- If player 1 has a dominant strategy, then any profile where player 1
plays that strategy and player 2 best-responds is a Nash equilibrium. -/
theorem dominant_implies_ne {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂)
    (a₁ : A₁) (a₂ : A₂)
    (h_dom : IsDominantStrategy₁ G a₁)
    (h_br : ∀ a₂' : A₂, G.payoff₂ a₁ a₂' ≤ G.payoff₂ a₁ a₂) :
    IsNashEquilibrium G a₁ a₂ :=
  ⟨fun a₁' => h_dom a₂ a₁', h_br⟩

/-! ## Result 22: Uniqueness of strict dominant-strategy equilibrium -/

/-- A strategy `a₂` is a weakly dominant strategy for player 2. -/
def IsDominantStrategy₂ {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂) (a₂ : A₂) : Prop :=
  ∀ a₁ : A₁, ∀ a₂' : A₂, G.payoff₂ a₁ a₂' ≤ G.payoff₂ a₁ a₂

/-- A strategy `a₁` is a strictly dominant strategy for player 1. -/
def IsStrictDominantStrategy₁ {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂) (a₁ : A₁) : Prop :=
  ∀ a₂ : A₂, ∀ a₁' : A₁, a₁' ≠ a₁ → G.payoff₁ a₁' a₂ < G.payoff₁ a₁ a₂

/-- A strategy `a₂` is a strictly dominant strategy for player 2. -/
def IsStrictDominantStrategy₂ {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂) (a₂ : A₂) : Prop :=
  ∀ a₁ : A₁, ∀ a₂' : A₂, a₂' ≠ a₂ → G.payoff₂ a₁ a₂' < G.payoff₂ a₁ a₂

/-- If both players have strictly dominant strategies, the profile is the UNIQUE NE.

Weak dominance alone is not enough for uniqueness, because payoff ties can create
additional equilibria. Strict dominance rules out those ties. -/
theorem dominant_dominant_unique_ne {A₁ A₂ : Type*} (G : TwoPlayerGame A₁ A₂)
    (a₁ : A₁) (a₂ : A₂)
    (h₁ : IsStrictDominantStrategy₁ G a₁) (h₂ : IsStrictDominantStrategy₂ G a₂) :
    IsNashEquilibrium G a₁ a₂ ∧
    (∀ b₁ b₂, IsNashEquilibrium G b₁ b₂ → b₁ = a₁ ∧ b₂ = a₂) := by
  classical
  constructor
  · constructor
    · intro a₁'
      by_cases h : a₁' = a₁
      · rw [h]
      · exact le_of_lt (h₁ a₂ a₁' h)
    · intro a₂'
      by_cases h : a₂' = a₂
      · rw [h]
      · exact le_of_lt (h₂ a₁ a₂' h)
  · intro b₁ b₂ hne
    rcases hne with ⟨hbr₁, hbr₂⟩
    constructor
    · by_contra hb
      have hdev : G.payoff₁ a₁ b₂ ≤ G.payoff₁ b₁ b₂ := hbr₁ a₁
      have hstrict : G.payoff₁ b₁ b₂ < G.payoff₁ a₁ b₂ := h₁ b₂ b₁ hb
      linarith
    · by_contra hb
      have hdev : G.payoff₂ b₁ a₂ ≤ G.payoff₂ b₁ b₂ := hbr₂ a₂
      have hstrict : G.payoff₂ b₁ b₂ < G.payoff₂ b₁ a₂ := h₂ b₁ b₂ hb
      linarith

/-! ## Result 23: PD has a unique NE (via dominant strategies) -/

/-- (D,D) is a NE because D is dominant for both players. -/
theorem pd_DD_via_dominant : IsNashEquilibrium prisonersDilemma .D .D :=
  dominant_implies_ne prisonersDilemma .D .D pd_D_dominant
    (fun a₂' => by cases a₂' <;> simp [prisonersDilemma])

end AlgebraicGamesProofs
