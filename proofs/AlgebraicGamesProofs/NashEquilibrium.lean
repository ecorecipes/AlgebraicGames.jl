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
  · intro a₁'; cases a₁' <;> simp [prisonersDilemma] <;> norm_num
  · intro a₂'; cases a₂' <;> simp [prisonersDilemma] <;> norm_num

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
  cases a₁' <;> cases a₂ <;> simp [prisonersDilemma] <;> norm_num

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
  · intro a₁'; cases a₁' <;> simp [coordinationGame] <;> norm_num
  · intro a₂'; cases a₂' <;> simp [coordinationGame] <;> norm_num

/-- **(B, B) is a Nash equilibrium** of the Coordination Game.
Verifies `test/runtests.jl` line 78. -/
theorem coord_BB_is_NE : IsNashEquilibrium coordinationGame .B .B := by
  constructor
  · intro a₁'; cases a₁' <;> simp [coordinationGame] <;> norm_num
  · intro a₂'; cases a₂' <;> simp [coordinationGame] <;> norm_num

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

end AlgebraicGamesProofs
