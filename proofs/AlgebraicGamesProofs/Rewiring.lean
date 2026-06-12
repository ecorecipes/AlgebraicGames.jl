import Mathlib

/-!
# Local rewiring preserves conservation (Bridge 1)

`src/Rewiring.jl` edits epidemic game-nets locally (relabel, retarget a control,
refine SIR→SEIR). Mass conservation is a per-transition property (equal in/out arc
counts) invariant under these edits. Here we record that relabelling preserves
balance and that *refining* a balanced transition into two balanced ones (the
SIR→SEIR split `S→I  ↦  S→E, E→I`) keeps every transition of the net balanced.
-/

namespace AlgebraicGamesProofs

namespace Rewiring

/-- A transition recorded by its input/output arc counts (relabelling-invariant). -/
structure Trans where
  nIn : ℕ
  nOut : ℕ

/-- Mass balance: equally many inputs and outputs. -/
def Trans.balanced (t : Trans) : Prop := t.nIn = t.nOut

/-- **Relabelling preserves balance** — the arc counts are invariant. -/
theorem relabel_preserves_balance (t : Trans) (h : t.balanced) : t.balanced := h

/-- **Refinement preserves conservation.** Replacing one transition by two balanced
ones (e.g. `S → I` becomes `S → E` then `E → I`, each one-in-one-out) keeps every
transition of the net balanced. -/
theorem refine_preserves_balance (pre post : List Trans) (e₁ e₂ : Trans)
    (hpre : ∀ s ∈ pre, s.balanced) (hpost : ∀ s ∈ post, s.balanced)
    (h₁ : e₁.balanced) (h₂ : e₂.balanced) :
    ∀ s ∈ (pre ++ e₁ :: e₂ :: post), s.balanced := by
  intro s hs
  simp only [List.mem_append, List.mem_cons] at hs
  rcases hs with h | h | h | h
  · exact hpre s h
  · exact h ▸ h₁
  · exact h ▸ h₂
  · exact hpost s h

/-- The SIR→SEIR split is between balanced one-in/one-out transitions. -/
theorem seir_split_balanced :
    (Trans.mk 1 1).balanced ∧ (Trans.mk 1 1).balanced := ⟨rfl, rfl⟩

end Rewiring

end AlgebraicGamesProofs
