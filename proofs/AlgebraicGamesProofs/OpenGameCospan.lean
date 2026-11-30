import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Open game nets compose by pushout (Item 1)

The structured-cospan composition in `src/OpenGameComposition.jl` glues two open
game nets along shared boundary compartments via the **pushout** of the
underlying compartment sets. Here we construct that pushout and prove:

* its **universal property** (existence + uniqueness of the mediating map), so the
  composition is genuinely a colimit rather than ad-hoc name-mangling;
* **unitality** — gluing along an identity leg recovers the other object up to
  canonical isomorphism (the identity open game net is a unit for `⋄`);
* **conservation composes** — mass balance (per-transition input/output balance)
  is preserved by composition, and the total stoichiometric change of a composed
  net is zero.

The pushout is the colimit underlying the `compose_cospan` algorithm; computing it
on the boundary and transporting the decoration is the decorated-cospan recipe.
-/

namespace AlgebraicGamesProofs

universe u v

/-! ## The pushout of compartment sets -/

section Pushout
variable {I A B : Type u}

/-- One-step gluing relation: the left image `inl (f i)` is identified with the
right image `inr (g i)` for each interface element `i`. -/
inductive PushoutRel (f : I → A) (g : I → B) : (A ⊕ B) → (A ⊕ B) → Prop
  | glue (i : I) : PushoutRel f g (Sum.inl (f i)) (Sum.inr (g i))

/-- The pushout `A +_I B` of a span `A ←f— I —g→ B`: the quotient of `A ⊕ B` by
the gluing relation. This is the compartment set of `compose_cospan`. -/
def Pushout (f : I → A) (g : I → B) : Type u := Quot (PushoutRel f g)

/-- Left injection into the pushout. -/
def Pushout.inl (f : I → A) (g : I → B) (a : A) : Pushout f g := Quot.mk _ (Sum.inl a)

/-- Right injection into the pushout. -/
def Pushout.inr (f : I → A) (g : I → B) (b : B) : Pushout f g := Quot.mk _ (Sum.inr b)

/-- **The pushout square commutes**: `inl ∘ f = inr ∘ g`. -/
theorem Pushout.comm (f : I → A) (g : I → B) (i : I) :
    Pushout.inl f g (f i) = Pushout.inr f g (g i) :=
  Quot.sound (PushoutRel.glue i)

/-- **Universal property, existence.** Any cocone `(C, p, q)` with `p ∘ f = q ∘ g`
factors through the pushout. -/
def Pushout.lift {C : Type v} (f : I → A) (g : I → B)
    (p : A → C) (q : B → C) (h : ∀ i, p (f i) = q (g i)) : Pushout f g → C :=
  Quot.lift (Sum.elim p q) (by
    intro x y r
    cases r with
    | glue i => exact h i)

@[simp] theorem Pushout.lift_inl {C : Type v} (f : I → A) (g : I → B)
    (p : A → C) (q : B → C) (h) (a : A) :
    Pushout.lift f g p q h (Pushout.inl f g a) = p a := rfl

@[simp] theorem Pushout.lift_inr {C : Type v} (f : I → A) (g : I → B)
    (p : A → C) (q : B → C) (h) (b : B) :
    Pushout.lift f g p q h (Pushout.inr f g b) = q b := rfl

/-- **Universal property, uniqueness.** A map out of the pushout is determined by
its action on the two injections. -/
theorem Pushout.hom_ext {C : Type v} (f : I → A) (g : I → B) (m₁ m₂ : Pushout f g → C)
    (hl : ∀ a, m₁ (Pushout.inl f g a) = m₂ (Pushout.inl f g a))
    (hr : ∀ b, m₁ (Pushout.inr f g b) = m₂ (Pushout.inr f g b)) :
    ∀ x, m₁ x = m₂ x := by
  intro x
  induction x using Quot.ind with
  | _ s => cases s with
            | inl a => exact hl a
            | inr b => exact hr b

end Pushout

/-! ## Unitality: gluing along an identity leg is the identity

Composing an open game net with the identity open game net on its boundary glues
along an identity leg. The pushout `A +_I I` along `id : I → I` collapses the
interface into `A`, so the result is canonically isomorphic to `A`. -/

section Unit
variable {I A : Type u}

/-- Gluing `A ←f— I —id→ I` along the identity recovers `A` up to canonical
isomorphism — the **right unit law** for cospan composition. -/
def Pushout.unitId (f : I → A) : Pushout f (id : I → I) ≃ A where
  toFun := Pushout.lift f id (fun a => a) f (fun _ => rfl)
  invFun := Pushout.inl f id
  left_inv := by
    refine Pushout.hom_ext f id _ _ (fun a => ?_) (fun i => ?_)
    · simp
    · -- inr i collapses onto inl (f i)
      show Pushout.inl f id (Pushout.lift f id (fun a => a) f _ (Pushout.inr f id i))
             = Pushout.inr f id i
      simp [Pushout.comm f id i]
  right_inv := by intro a; simp

end Unit

/-! ## Conservation composes

Each transition of a compartmental game net conserves total mass exactly when it
has equally many input and output arcs (mass-action balance, cf. `SIRDynamics`).
These counts are invariant under the compartment renaming used by the pushout, so
conservation is a *compositional* invariant: composition concatenates transition
lists, and a concatenation of conservative transitions is conservative. -/

/-- A transition, recorded by its input/output arc counts (renaming-invariant). -/
structure Trans where
  nIn : ℕ
  nOut : ℕ

/-- Mass-action conservation: equally many inputs and outputs. -/
def Trans.conserves (t : Trans) : Prop := t.nIn = t.nOut

/-- **Conservation composes.** If every transition of two open nets conserves
mass, so does every transition of their composite (whose transition list is the
concatenation, with compartments renamed by the pushout). -/
theorem conservation_compose (l₁ l₂ : List Trans)
    (h₁ : ∀ t ∈ l₁, t.conserves) (h₂ : ∀ t ∈ l₂, t.conserves) :
    ∀ t ∈ l₁ ++ l₂, t.conserves := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact h₁ t h
  · exact h₂ t h

/-- **Total stoichiometric change of a conservative net is zero.** With per-arc
mass `1`, each transition contributes `rate · (nOut − nIn) = 0`, so the composite
net's total change vanishes — the conserved quantity is preserved by the glued
dynamics. -/
theorem total_change_zero (l : List Trans) (rate : Trans → ℝ)
    (h : ∀ t ∈ l, t.conserves) :
    (l.map (fun t => rate t * ((t.nOut : ℝ) - t.nIn))).sum = 0 := by
  induction l with
  | nil => simp
  | cons t rest ih =>
    have ht : (t.nOut : ℝ) - t.nIn = 0 := by
      have := h t List.mem_cons_self
      rw [Trans.conserves] at this
      rw [this]; ring
    have hrest : ∀ s ∈ rest, s.conserves := fun s hs => h s (List.mem_cons_of_mem t hs)
    simp only [List.map_cons, List.sum_cons, ht, mul_zero, ih hrest, add_zero]

end AlgebraicGamesProofs
