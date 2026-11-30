import Mathlib.Logic.Equiv.Defs
import AlgebraicGamesProofs.LensCategory
import AlgebraicGamesProofs.MonoidalLens
import AlgebraicGamesProofs.OpenGameCospan

set_option autoImplicit false

/-!
# Double Category of Lens-Decorated Open Game Morphisms

Formalises `src/MixedGames.jl` (`OpenGameMorphism`, `identity_morphism`, `hcompose`/`⊚`,
`semantics`):

A **`DecoratedOpenMorphism Lf Lb Rf Rb`** genuinely carries BOTH layers of an open game
morphism:
1. Its **structural open cospan**: internal compartment set `State`, boundary legs
   `leftLeg : Lf → State`, `rightLeg : Rf → State`, and transition list `trans : List Trans`.
2. Its **executable bidirectional lens decoration**: `sem : Lens Lf Lb Rf Rb` threading
   forward states `Lf → Rf` and backward costates/payoffs `Rb → Lb`.

Horizontal composition (`hcomp`) glues the underlying state spaces by the genuine pushout
`Pushout g.rightLeg h.leftLeg`, concatenates transition lists, and composes lenses:

* **`semantics_hcomp` & `semantics_idm`**: `semantics` is a functor into `Lens`.
* **`hcomp_conserves`**: mass-action conservation is preserved under horizontal composition.
* **`hcomp_id_right_state_iso`** & **`hcomp_id_left_state_iso`**: horizontal composition
  with `idm` recovers the internal state space up to canonical pushout isomorphism.
* **`hcomp_assoc_state_iso`**: canonical associativity isomorphism of iterated pushout
  state spaces `(A +_B C) +_D E ≃ A +_B (C +_D E)`.
* **`interchange_sem`**: double-category interchange law for parallel tensor and
  horizontal composition on executable lens semantics.
-/

namespace AlgebraicGamesProofs

universe u

/-- A genuine lens-decorated open game morphism carrying its internal state space,
left/right forward boundary cospan legs, transition list, and executable lens decoration. -/
structure DecoratedOpenMorphism (Lf Lb Rf Rb : Type u) where
  State : Type u
  leftLeg : Lf → State
  rightLeg : Rf → State
  trans : List Trans
  sem : Lens Lf Lb Rf Rb

/-- Mass conservation predicate on a decorated open game morphism. -/
def DecoratedOpenMorphism.conserves {Lf Lb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Rf Rb) : Prop :=
  ∀ t ∈ g.trans, t.conserves

/-- The identity decorated open game morphism on forward/backward boundary `(F, B)`:
empty transition list, identity cospan legs on `F`, and identity lens decoration. -/
def DecoratedOpenMorphism.idm (F B : Type u) : DecoratedOpenMorphism F B F B where
  State := F
  leftLeg := _root_.id
  rightLeg := _root_.id
  trans := []
  sem := Lens.id F B

/-- Horizontal composition (`⊚` / `hcompose`): glues the internal state spaces along the
shared middle forward boundary `Mf` via `Pushout`, concatenates transitions, and composes
the lens decorations. -/
def DecoratedOpenMorphism.hcomp {Lf Lb Mf Mb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Mf Mb)
    (h : DecoratedOpenMorphism Mf Mb Rf Rb) :
    DecoratedOpenMorphism Lf Lb Rf Rb where
  State := Pushout g.rightLeg h.leftLeg
  leftLeg := fun x => Pushout.inl g.rightLeg h.leftLeg (g.leftLeg x)
  rightLeg := fun z => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg z)
  trans := g.trans ++ h.trans
  sem := Lens.comp g.sem h.sem

/-- Parallel (monoidal) product of decorated open game morphisms: disjoint union of internal
state spaces (`g.State ⊕ h.State`), concatenated transitions, and parallel tensor of lenses. -/
def DecoratedOpenMorphism.tensor {Lf Lb Rf Rb Lf' Lb' Rf' Rb' : Type u}
    (g : DecoratedOpenMorphism Lf Lb Rf Rb)
    (h : DecoratedOpenMorphism Lf' Lb' Rf' Rb') :
    DecoratedOpenMorphism (Lf × Lf') (Lb × Lb') (Rf × Rf') (Rb × Rb') where
  State := g.State × h.State
  leftLeg := fun p => (g.leftLeg p.1, h.leftLeg p.2)
  rightLeg := fun p => (g.rightLeg p.1, h.rightLeg p.2)
  trans := g.trans ++ h.trans
  sem := Lens.par g.sem h.sem

/-- **Semantics functor preserves horizontal composition.** -/
@[simp] theorem decorated_semantics_hcomp {Lf Lb Mf Mb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Mf Mb)
    (h : DecoratedOpenMorphism Mf Mb Rf Rb) :
    (DecoratedOpenMorphism.hcomp g h).sem = Lens.comp g.sem h.sem := rfl

/-- **Semantics functor preserves identities.** -/
@[simp] theorem decorated_semantics_idm (F B : Type u) :
    (DecoratedOpenMorphism.idm F B).sem = Lens.id F B := rfl

/-- **Mass conservation is preserved under horizontal composition.** -/
theorem decorated_hcomp_conserves {Lf Lb Mf Mb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Mf Mb)
    (h : DecoratedOpenMorphism Mf Mb Rf Rb)
    (hg : g.conserves) (hh : h.conserves) :
    (DecoratedOpenMorphism.hcomp g h).conserves :=
  conservation_compose g.trans h.trans hg hh

/-- **Identity morphism is trivially mass-conserving.** -/
theorem decorated_idm_conserves (F B : Type u) :
    (DecoratedOpenMorphism.idm F B).conserves := by
  intro t ht
  cases ht

/-- **Right unit state-space isomorphism**: composing `g` on the right with `idm Rf Rb`
glues along `id : Rf → Rf`, recovering `g.State` up to canonical pushout equivalence. -/
def decorated_hcomp_id_right_state_iso {Lf Lb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Rf Rb) :
    (DecoratedOpenMorphism.hcomp g (DecoratedOpenMorphism.idm Rf Rb)).State ≃ g.State :=
  Pushout.unitId g.rightLeg

/-- **Left unit state-space isomorphism**: composing `idm Lf Lb` on the left with `g`
glues along `id : Lf → Lf`, recovering `g.State` up to canonical pushout equivalence. -/
def decorated_hcomp_id_left_state_iso {Lf Lb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Rf Rb) :
    (DecoratedOpenMorphism.hcomp (DecoratedOpenMorphism.idm Lf Lb) g).State ≃ g.State where
  toFun := Pushout.lift _root_.id g.leftLeg g.leftLeg (fun b => b) (fun _ => rfl)
  invFun := Pushout.inr _root_.id g.leftLeg
  left_inv := by
    refine Pushout.hom_ext _root_.id g.leftLeg _ _ (fun i => ?_) (fun b => ?_)
    · show Pushout.inr _root_.id g.leftLeg (g.leftLeg i) = Pushout.inl _root_.id g.leftLeg i
      exact (Pushout.comm _root_.id g.leftLeg i).symm
    · rfl
  right_inv := fun _ => rfl

/-- **Associativity of horizontal composition on state spaces**:
`((g ⊚ h) ⊚ k).State ≃ (g ⊚ (h ⊚ k)).State` via the universal property of iterated pushouts. -/
def decorated_hcomp_assoc_state_iso {Lf Lb Mf Mb Nf Nb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Mf Mb)
    (h : DecoratedOpenMorphism Mf Mb Nf Nb)
    (k : DecoratedOpenMorphism Nf Nb Rf Rb) :
    (DecoratedOpenMorphism.hcomp (DecoratedOpenMorphism.hcomp g h) k).State ≃
      (DecoratedOpenMorphism.hcomp g (DecoratedOpenMorphism.hcomp h k)).State where
  toFun :=
    Pushout.lift
      (fun x => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg x))
      k.leftLeg
      (Pushout.lift g.rightLeg h.leftLeg
        (Pushout.inl g.rightLeg (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m)))
        (fun b => Pushout.inr g.rightLeg (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m))
          (Pushout.inl h.rightLeg k.leftLeg b))
        (fun m => Pushout.comm g.rightLeg
          (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m)) m))
      (fun c => Pushout.inr g.rightLeg (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m))
        (Pushout.inr h.rightLeg k.leftLeg c))
      (fun n => by
        show Pushout.inr g.rightLeg (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m))
            (Pushout.inl h.rightLeg k.leftLeg (h.rightLeg n)) =
          Pushout.inr g.rightLeg (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m))
            (Pushout.inr h.rightLeg k.leftLeg (k.leftLeg n))
        exact congrArg (Pushout.inr _ _) (Pushout.comm h.rightLeg k.leftLeg n))
  invFun :=
    Pushout.lift
      g.rightLeg
      (fun m => Pushout.inl h.rightLeg k.leftLeg (h.leftLeg m))
      (fun a => Pushout.inl (fun n => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg n)) k.leftLeg
        (Pushout.inl g.rightLeg h.leftLeg a))
      (Pushout.lift h.rightLeg k.leftLeg
        (fun b => Pushout.inl (fun n => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg n)) k.leftLeg
          (Pushout.inr g.rightLeg h.leftLeg b))
        (Pushout.inr (fun n => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg n)) k.leftLeg)
        (fun n => Pushout.comm (fun n => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg n))
          k.leftLeg n))
      (fun m => by
        show Pushout.inl (fun n => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg n)) k.leftLeg
            (Pushout.inl g.rightLeg h.leftLeg (g.rightLeg m)) =
          Pushout.inl (fun n => Pushout.inr g.rightLeg h.leftLeg (h.rightLeg n)) k.leftLeg
            (Pushout.inr g.rightLeg h.leftLeg (h.leftLeg m))
        exact congrArg (Pushout.inl _ _) (Pushout.comm g.rightLeg h.leftLeg m))
  left_inv := by
    intro x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl ab =>
        induction ab using Quot.ind with
        | _ t => cases t <;> rfl
      | inr c => rfl
  right_inv := by
    intro x
    induction x using Quot.ind with
    | _ s =>
      cases s with
      | inl a => rfl
      | inr bc =>
        induction bc using Quot.ind with
        | _ t => cases t <;> rfl

/-- **Semantics left unit law.** -/
theorem decorated_hcomp_id_left_sem {Lf Lb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Rf Rb) :
    (DecoratedOpenMorphism.hcomp (DecoratedOpenMorphism.idm Lf Lb) g).sem = g.sem :=
  Lens.id_comp g.sem

/-- **Semantics right unit law.** -/
theorem decorated_hcomp_id_right_sem {Lf Lb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Rf Rb) :
    (DecoratedOpenMorphism.hcomp g (DecoratedOpenMorphism.idm Rf Rb)).sem = g.sem :=
  Lens.comp_id g.sem

/-- **Semantics associativity.** -/
theorem decorated_hcomp_assoc_sem {Lf Lb Mf Mb Nf Nb Rf Rb : Type u}
    (g : DecoratedOpenMorphism Lf Lb Mf Mb)
    (h : DecoratedOpenMorphism Mf Mb Nf Nb)
    (k : DecoratedOpenMorphism Nf Nb Rf Rb) :
    (DecoratedOpenMorphism.hcomp (DecoratedOpenMorphism.hcomp g h) k).sem =
      (DecoratedOpenMorphism.hcomp g (DecoratedOpenMorphism.hcomp h k)).sem :=
  Lens.comp_assoc g.sem h.sem k.sem

/-- **Double-category interchange law on executable lens semantics**:
tensoring two horizontal composites has the exact same lens semantics as horizontally
composing the two tensors. -/
theorem decorated_interchange_sem {Lf Lb Mf Mb Rf Rb Lf' Lb' Mf' Mb' Rf' Rb' : Type u}
    (g₁ : DecoratedOpenMorphism Lf Lb Mf Mb) (g₂ : DecoratedOpenMorphism Mf Mb Rf Rb)
    (h₁ : DecoratedOpenMorphism Lf' Lb' Mf' Mb') (h₂ : DecoratedOpenMorphism Mf' Mb' Rf' Rb') :
    (DecoratedOpenMorphism.tensor
        (DecoratedOpenMorphism.hcomp g₁ g₂)
        (DecoratedOpenMorphism.hcomp h₁ h₂)).sem =
      (DecoratedOpenMorphism.hcomp
        (DecoratedOpenMorphism.tensor g₁ h₁)
        (DecoratedOpenMorphism.tensor g₂ h₂)).sem :=
  Lens.interchange g₁.sem g₂.sem h₁.sem h₂.sem

/-- Lightweight semantics-only view (backward-compatible alias). -/
structure OpenMorphism (Lf Lb Rf Rb : Type u) where
  sem : Lens Lf Lb Rf Rb

def OpenMorphism.idm (F B : Type u) : OpenMorphism F B F B := ⟨Lens.id F B⟩

def OpenMorphism.hcomp {Lf Lb Mf Mb Rf Rb : Type u}
    (g : OpenMorphism Lf Lb Mf Mb) (h : OpenMorphism Mf Mb Rf Rb) :
    OpenMorphism Lf Lb Rf Rb := ⟨Lens.comp g.sem h.sem⟩

def OpenMorphism.tensor {Lf Lb Rf Rb Lf' Lb' Rf' Rb' : Type u}
    (g : OpenMorphism Lf Lb Rf Rb) (h : OpenMorphism Lf' Lb' Rf' Rb') :
    OpenMorphism (Lf × Lf') (Lb × Lb') (Rf × Rf') (Rb × Rb') :=
  ⟨Lens.par g.sem h.sem⟩

@[simp] theorem semantics_hcomp {Lf Lb Mf Mb Rf Rb : Type u}
    (g : OpenMorphism Lf Lb Mf Mb) (h : OpenMorphism Mf Mb Rf Rb) :
    (OpenMorphism.hcomp g h).sem = Lens.comp g.sem h.sem := rfl

@[simp] theorem semantics_idm (F B : Type u) :
    (OpenMorphism.idm F B).sem = Lens.id F B := rfl

theorem hcomp_id_left {Lf Lb Rf Rb : Type u} (g : OpenMorphism Lf Lb Rf Rb) :
    OpenMorphism.hcomp (OpenMorphism.idm Lf Lb) g = g := by
  cases g; simp [OpenMorphism.hcomp, OpenMorphism.idm, Lens.id_comp]

theorem hcomp_id_right {Lf Lb Rf Rb : Type u} (g : OpenMorphism Lf Lb Rf Rb) :
    OpenMorphism.hcomp g (OpenMorphism.idm Rf Rb) = g := by
  cases g; simp [OpenMorphism.hcomp, OpenMorphism.idm, Lens.comp_id]

theorem hcomp_assoc {Lf Lb Mf Mb Nf Nb Rf Rb : Type u}
    (g : OpenMorphism Lf Lb Mf Mb) (h : OpenMorphism Mf Mb Nf Nb)
    (k : OpenMorphism Nf Nb Rf Rb) :
    OpenMorphism.hcomp (OpenMorphism.hcomp g h) k
      = OpenMorphism.hcomp g (OpenMorphism.hcomp h k) := by
  simp only [OpenMorphism.hcomp, Lens.comp_assoc]

theorem interchange {Lf Lb Mf Mb Rf Rb Lf' Lb' Mf' Mb' Rf' Rb' : Type u}
    (g₁ : OpenMorphism Lf Lb Mf Mb) (g₂ : OpenMorphism Mf Mb Rf Rb)
    (h₁ : OpenMorphism Lf' Lb' Mf' Mb') (h₂ : OpenMorphism Mf' Mb' Rf' Rb') :
    OpenMorphism.tensor (OpenMorphism.hcomp g₁ g₂) (OpenMorphism.hcomp h₁ h₂)
      = OpenMorphism.hcomp (OpenMorphism.tensor g₁ h₁) (OpenMorphism.tensor g₂ h₂) := by
  simp only [OpenMorphism.tensor, OpenMorphism.hcomp, Lens.interchange]

end AlgebraicGamesProofs
