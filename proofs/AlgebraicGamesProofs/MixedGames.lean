import AlgebraicGamesProofs.LensCategory
import AlgebraicGamesProofs.MonoidalLens

/-!
# The mixed ACSet/open-game category (README note)

`src/MixedGames.jl` realises open game morphisms as **lens-decorated cospans**: a
game net over a boundary of forward (state/observation) and backward
(payoff/costate) ports, decorated by its executable `Lens`. Here we formalise the
categorical content of that decoration:

* the **semantics functor** to the lens category preserves identities and
  composition (by construction);
* horizontal composition is **associative and unital** (from the lens category
  laws); and
* the monoidal product satisfies the **double-category interchange law** (from the
  lens interchange law).

The structural ACSet/boundary gluing is the pushout proved in `OpenGameCospan.lean`;
this file covers the open-game *decoration* — the part with backward/payoff wires.
-/

namespace AlgebraicGamesProofs

universe u

/-- An open game morphism's executable semantics: a lens over its forward boundary
`(Lf → Rf)` and backward boundary `(Rb → Lb)`. -/
structure OpenMorphism (Lf Lb Rf Rb : Type u) where
  sem : Lens Lf Lb Rf Rb

/-- The identity morphism on a boundary. -/
def OpenMorphism.idm (F B : Type u) : OpenMorphism F B F B := ⟨Lens.id F B⟩

/-- Horizontal composition: compose the lens decorations (threading both the
forward states and the backward payoff/continuation channel). -/
def OpenMorphism.hcomp {Lf Lb Mf Mb Rf Rb : Type u}
    (g : OpenMorphism Lf Lb Mf Mb) (h : OpenMorphism Mf Mb Rf Rb) :
    OpenMorphism Lf Lb Rf Rb := ⟨Lens.comp g.sem h.sem⟩

/-- **The semantics functor preserves composition.** -/
@[simp] theorem semantics_hcomp {Lf Lb Mf Mb Rf Rb : Type u}
    (g : OpenMorphism Lf Lb Mf Mb) (h : OpenMorphism Mf Mb Rf Rb) :
    (OpenMorphism.hcomp g h).sem = Lens.comp g.sem h.sem := rfl

/-- **The semantics functor preserves identities.** -/
@[simp] theorem semantics_idm (F B : Type u) :
    (OpenMorphism.idm F B).sem = Lens.id F B := rfl

/-- **Left unit law.** -/
theorem hcomp_id_left {Lf Lb Rf Rb : Type u} (g : OpenMorphism Lf Lb Rf Rb) :
    OpenMorphism.hcomp (OpenMorphism.idm Lf Lb) g = g := by
  cases g; simp [OpenMorphism.hcomp, OpenMorphism.idm, Lens.id_comp]

/-- **Right unit law.** -/
theorem hcomp_id_right {Lf Lb Rf Rb : Type u} (g : OpenMorphism Lf Lb Rf Rb) :
    OpenMorphism.hcomp g (OpenMorphism.idm Rf Rb) = g := by
  cases g; simp [OpenMorphism.hcomp, OpenMorphism.idm, Lens.comp_id]

/-- **Associativity of horizontal composition.** -/
theorem hcomp_assoc {Lf Lb Mf Mb Nf Nb Rf Rb : Type u}
    (g : OpenMorphism Lf Lb Mf Mb) (h : OpenMorphism Mf Mb Nf Nb)
    (k : OpenMorphism Nf Nb Rf Rb) :
    OpenMorphism.hcomp (OpenMorphism.hcomp g h) k
      = OpenMorphism.hcomp g (OpenMorphism.hcomp h k) := by
  simp only [OpenMorphism.hcomp, Lens.comp_assoc]

/-- Monoidal product of morphisms (the tensor of their decorations). -/
def OpenMorphism.tensor {Lf Lb Rf Rb Lf' Lb' Rf' Rb' : Type u}
    (g : OpenMorphism Lf Lb Rf Rb) (h : OpenMorphism Lf' Lb' Rf' Rb') :
    OpenMorphism (Lf × Lf') (Lb × Lb') (Rf × Rf') (Rb × Rb') :=
  ⟨Lens.par g.sem h.sem⟩

/-- **Double-category interchange law**: tensoring two horizontal composites equals
horizontally composing the two tensors. -/
theorem interchange {Lf Lb Mf Mb Rf Rb Lf' Lb' Mf' Mb' Rf' Rb' : Type u}
    (g₁ : OpenMorphism Lf Lb Mf Mb) (g₂ : OpenMorphism Mf Mb Rf Rb)
    (h₁ : OpenMorphism Lf' Lb' Mf' Mb') (h₂ : OpenMorphism Mf' Mb' Rf' Rb') :
    OpenMorphism.tensor (OpenMorphism.hcomp g₁ g₂) (OpenMorphism.hcomp h₁ h₂)
      = OpenMorphism.hcomp (OpenMorphism.tensor g₁ h₁) (OpenMorphism.tensor g₂ h₂) := by
  simp only [OpenMorphism.tensor, OpenMorphism.hcomp, Lens.interchange]

end AlgebraicGamesProofs
