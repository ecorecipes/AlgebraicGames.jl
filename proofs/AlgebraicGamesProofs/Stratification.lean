import Mathlib.Logic.Equiv.Defs
import AlgebraicGamesProofs.OpenGameCospan

set_option autoImplicit false

/-!
# Stratification by typed pullback (Item 2)

`stratify` in `src/Stratification.jl` builds a heterogeneous game net as the
**pullback** of a base disease model against a demographic object over a shared
type system. Here we construct that pullback (the fibered product of compartment
sets) and prove:

* its **universal property** (existence + uniqueness of the mediating map), so the
  stratified compartment set is genuinely a limit, not a blind product;
* **pulling back along an identity leg** recovers the other object up to canonical
  isomorphism (so stratifying over the trivial/terminal type *is* the product);
* **stratified conservation** — replicating mass-conserving transitions across
  strata preserves conservation.
-/

namespace AlgebraicGamesProofs

universe u v

/-! ## The pullback of compartment sets over a type system -/

section Pullback
variable {A B T : Type u}

/-- The pullback `A ×_T B` of a cospan `A —f→ T ←g— B`: the type-compatible pairs
`{(a, b) : f a = g b}`. This is the stratified compartment set. -/
def Pullback (f : A → T) (g : B → T) : Type u := { p : A × B // f p.1 = g p.2 }

/-- First projection of the pullback. -/
def Pullback.fst {f : A → T} {g : B → T} (x : Pullback f g) : A := x.1.1

/-- Second projection of the pullback. -/
def Pullback.snd {f : A → T} {g : B → T} (x : Pullback f g) : B := x.1.2

/-- **The pullback square commutes**: `f ∘ fst = g ∘ snd`. -/
theorem Pullback.comm (f : A → T) (g : B → T) (x : Pullback f g) :
    f (Pullback.fst x) = g (Pullback.snd x) := x.2

/-- **Universal property, existence.** Any cone `(C, p, q)` with `f ∘ p = g ∘ q`
factors through the pullback. -/
def Pullback.lift {C : Type v} (f : A → T) (g : B → T)
    (p : C → A) (q : C → B) (h : ∀ c, f (p c) = g (q c)) : C → Pullback f g :=
  fun c => ⟨(p c, q c), h c⟩

@[simp] theorem Pullback.lift_fst {C : Type v} (f : A → T) (g : B → T)
    (p : C → A) (q : C → B) (h) (c : C) :
    Pullback.fst (Pullback.lift f g p q h c) = p c := rfl

@[simp] theorem Pullback.lift_snd {C : Type v} (f : A → T) (g : B → T)
    (p : C → A) (q : C → B) (h) (c : C) :
    Pullback.snd (Pullback.lift f g p q h c) = q c := rfl

/-- **Universal property, uniqueness.** A map into the pullback is determined by
its two projections. -/
theorem Pullback.hom_ext {C : Type v} (f : A → T) (g : B → T) (m₁ m₂ : C → Pullback f g)
    (hf : ∀ c, Pullback.fst (m₁ c) = Pullback.fst (m₂ c))
    (hs : ∀ c, Pullback.snd (m₁ c) = Pullback.snd (m₂ c)) :
    ∀ c, m₁ c = m₂ c := by
  intro c
  exact Subtype.ext (Prod.ext (hf c) (hs c))

end Pullback

/-! ## Pulling back along an identity leg is the identity

Stratifying over the trivial type system (one type) collapses the pullback to a
product; more generally, the pullback along an identity leg recovers the other
object up to canonical isomorphism. -/

/-- Gluing-by-types along the identity `T —id→ T ←g— B` recovers `B`. -/
def Pullback.unitId {B T : Type u} (g : B → T) : Pullback (id : T → T) g ≃ B where
  toFun := Pullback.snd
  invFun := fun b => ⟨(g b, b), rfl⟩
  left_inv := by
    intro x
    exact Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv := by intro b; rfl

/-! ## Stratified conservation

`Trans` and `Trans.conserves` are reused from `OpenGameCospan`. Stratification
replicates each base transition within every group; the compartment renaming does
not change a transition's input/output arc counts, so a stratified net is
conservative whenever the base is. -/

/-- **Stratified conservation.** If every base transition conserves mass, then so
does every transition of the stratified net, whose transition list is the base
list replicated across the groups. -/
theorem stratified_conserves {Grp : Type u} (base : List Trans) (groups : List Grp)
    (h : ∀ t ∈ base, t.conserves) :
    ∀ t ∈ groups.flatMap (fun _ => base), t.conserves := by
  intro t ht
  rw [List.mem_flatMap] at ht
  obtain ⟨_, _, hb⟩ := ht
  exact h t hb

end AlgebraicGamesProofs
