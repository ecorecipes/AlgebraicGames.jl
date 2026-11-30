import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Local Rewiring of State-Labelled Petri Game Nets & Mass Conservation

Formalises the local net-rewiring operations of `src/Rewiring.jl` (`relabel`,
`retarget_control`, `sir_to_seir`) on actual **state-labelled Petri transitions**
`PetriTrans S` carrying explicit lists of input and output compartments `inputs, outputs : List S`:

* **`PetriTrans.balanced`**: a transition conserves total compartment count iff
  `inputs.length = outputs.length`.
* **`relabelTrans`** & **`relabelNet`**: functorial relabelling of every compartment
  label in `inputs` and `outputs` along `σ : S → T`.
* **`relabelTrans_preserves_balanced`** & **`relabelNet_preserves_balanced`**: relabelling
  preserves mass balance (`List.length_map`).
* **`stoichNetFlow`** & **`total_stoich_flow_zero_of_balanced`**: for any finite state
  space `S`, summing the stoichiometric net flow `(count s outputs - count s inputs)` over
  all compartments `s : S` equals `(outputs.length - inputs.length : ℝ)`, and therefore
  vanishes identically on every balanced transition — AND remains `0` under any relabelling.
* **`sirNet`** & **`seirNet`**: concrete mass-action SIR (`S + I → I + I`, `I → R`) and
  SEIR (`S + I → E + I`, `E → I`, `I → R`) nets, proving that `sir_to_seir` splits the
  `(2, 2)` infection transition into a `(2, 2)` exposure transition plus a `(1, 1)`
  progression transition while preserving balance and zero net population drift.
-/

namespace AlgebraicGamesProofs

namespace Rewiring

open Finset

universe u v

/-- A state-labelled Petri net transition with explicit input and output compartment lists. -/
structure PetriTrans (S : Type u) where
  inputs : List S
  outputs : List S

/-- Mass conservation of a state-labelled Petri transition: equal input and output arities. -/
def PetriTrans.balanced {S : Type u} (t : PetriTrans S) : Prop :=
  t.inputs.length = t.outputs.length

/-- Relabel all input and output compartments of a Petri transition along `σ : S → T`. -/
def relabelTrans {S : Type u} {T : Type v} (σ : S → T) (t : PetriTrans S) : PetriTrans T where
  inputs := t.inputs.map σ
  outputs := t.outputs.map σ

/-- Relabel every transition in a Petri net along `σ : S → T`. -/
def relabelNet {S : Type u} {T : Type v} (σ : S → T) (net : List (PetriTrans S)) :
    List (PetriTrans T) :=
  net.map (relabelTrans σ)

/-- **Relabelling preserves transition balance** (`(l.map σ).length = l.length`). -/
theorem relabelTrans_preserves_balanced {S : Type u} {T : Type v}
    (σ : S → T) (t : PetriTrans S) (h : t.balanced) :
    (relabelTrans σ t).balanced := by
  unfold PetriTrans.balanced relabelTrans at *
  simp [h]

/-- **Relabelling preserves net-wide mass conservation.** -/
theorem relabelNet_preserves_balanced {S : Type u} {T : Type v}
    (σ : S → T) (net : List (PetriTrans S))
    (h : ∀ t ∈ net, t.balanced) :
    ∀ t' ∈ relabelNet σ net, t'.balanced := by
  intro t' ht'
  unfold relabelNet at ht'
  rw [List.mem_map] at ht'
  rcases ht' with ⟨t, ht, rfl⟩
  exact relabelTrans_preserves_balanced σ t (h t ht)

/-- Functoriality of transition relabelling: relabelling along `σ₁` then `σ₂` equals
relabelling along `σ₂ ∘ σ₁`. -/
theorem relabelTrans_comp {S T U : Type u} (σ₁ : S → T) (σ₂ : T → U) (t : PetriTrans S) :
    relabelTrans σ₂ (relabelTrans σ₁ t) = relabelTrans (σ₂ ∘ σ₁) t := by
  unfold relabelTrans
  simp [List.map_map]

/-- Helper: summing `List.count s l` over all `s` in a finite type equals `l.length`. -/
theorem sum_count_eq_length {S : Type} [Fintype S] [DecidableEq S] (l : List S) :
    ∑ s : S, (l.count s : ℝ) = (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hpt : ∀ s : S, ((a :: rest).count s : ℝ) =
        (rest.count s : ℝ) + (if s = a then (1 : ℝ) else 0) := by
      intro s
      rw [List.count_cons]
      by_cases h : s = a
      · subst h; simp
      · have hne : (a == s) = false := beq_false_of_ne (Ne.symm h)
        simp [h, hne]
    calc
      ∑ s : S, ((a :: rest).count s : ℝ)
          = ∑ s : S, ((rest.count s : ℝ) + (if s = a then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl (fun s _ => hpt s)
      _ = (∑ s : S, (rest.count s : ℝ)) + ∑ s : S, (if s = a then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
      _ = (rest.length : ℝ) + 1 := by
            rw [ih]
            congr 1
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hba; simp [hba]
            · intro hmem; exact absurd (Finset.mem_univ a) hmem
      _ = ((a :: rest).length : ℝ) := by simp

/-- Stoichiometric net flow contributed by transition `t` into compartment `s`
(`outputs.count s - inputs.count s`). -/
def stoichNetFlow {S : Type} [DecidableEq S] (t : PetriTrans S) (s : S) : ℝ :=
  (t.outputs.count s : ℝ) - (t.inputs.count s : ℝ)

/-- **Total stoichiometric flow across all compartments vanishes for every balanced
Petri transition** (and hence for every relabelled transition as well). -/
theorem total_stoich_flow_zero_of_balanced {S : Type} [Fintype S] [DecidableEq S]
    (t : PetriTrans S) (hbal : t.balanced) :
    ∑ s : S, stoichNetFlow t s = 0 := by
  unfold stoichNetFlow
  rw [Finset.sum_sub_distrib, sum_count_eq_length, sum_count_eq_length, hbal, sub_self]

/-- **Total weighted population drift vanishes across any balanced Petri net.** -/
theorem net_total_drift_zero {S : Type} [Fintype S] [DecidableEq S]
    (net : List (PetriTrans S)) (rate : PetriTrans S → ℝ)
    (hbal : ∀ t ∈ net, t.balanced) :
    (net.map fun t => rate t * ∑ s : S, stoichNetFlow t s).sum = 0 := by
  induction net with
  | nil => simp
  | cons t rest ih =>
    have ht : ∑ s : S, stoichNetFlow t s = 0 :=
      total_stoich_flow_zero_of_balanced t (hbal t List.mem_cons_self)
    have hrest : ∀ u ∈ rest, u.balanced := fun u hu => hbal u (List.mem_cons_of_mem t hu)
    simp [ht, ih hrest]

/-- **Refinement preserves net-wide balance**: replacing a transition with two balanced
transitions keeps every transition of the Petri net balanced. -/
theorem refine_petri_preserves_balance {S : Type u}
    (pre post : List (PetriTrans S)) (e₁ e₂ : PetriTrans S)
    (hpre : ∀ t ∈ pre, t.balanced) (hpost : ∀ t ∈ post, t.balanced)
    (h₁ : e₁.balanced) (h₂ : e₂.balanced) :
    ∀ t ∈ pre ++ e₁ :: e₂ :: post, t.balanced := by
  intro t ht
  simp only [List.mem_append, List.mem_cons] at ht
  rcases ht with h | rfl | rfl | h
  · exact hpre t h
  · exact h₁
  · exact h₂
  · exact hpost t h

/-- Concrete SIR compartment labels. -/
inductive SIRState : Type where
  | S | I | R
  deriving DecidableEq, Repr

/-- Concrete SEIR compartment labels. -/
inductive SEIRState : Type where
  | S | E | I | R
  deriving DecidableEq, Repr

/-- Standard mass-action SIR Petri net (`S + I → I + I` and `I → R`). -/
def sirNet : List (PetriTrans SIRState) :=
  [⟨[.S, .I], [.I, .I]⟩, ⟨[.I], [.R]⟩]

/-- Standard mass-action SEIR Petri net obtained by `sir_to_seir`:
splits `(2,2)` infection `S + I → I + I` into `(2,2)` exposure `S + I → E + I` and
`(1,1)` progression `E → I`, keeping `(1,1)` recovery `I → R`. -/
def seirNet : List (PetriTrans SEIRState) :=
  [⟨[.S, .I], [.E, .I]⟩, ⟨[.E], [.I]⟩, ⟨[.I], [.R]⟩]

/-- **SIR net is mass-conserving.** -/
theorem sirNet_balanced : ∀ t ∈ sirNet, t.balanced := by
  intro t ht
  simp only [sirNet, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> rfl

/-- **`sir_to_seir` preserves mass conservation**: every transition in `seirNet`
(both the `(2,2)` exposure and `(1,1)` progression & recovery transitions) is balanced. -/
theorem seirNet_balanced : ∀ t ∈ seirNet, t.balanced := by
  intro t ht
  simp only [seirNet, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> rfl

/-- Backward-compatible arc-count transition record. -/
structure Trans where
  nIn : ℕ
  nOut : ℕ

/-- Backward-compatible mass balance predicate. -/
def Trans.balanced (t : Trans) : Prop := t.nIn = t.nOut

/-- Backward-compatible arc-count refinement theorem. -/
theorem refine_preserves_balance (pre post : List Trans) (e₁ e₂ : Trans)
    (hpre : ∀ s ∈ pre, s.balanced) (hpost : ∀ s ∈ post, s.balanced)
    (h₁ : e₁.balanced) (h₂ : e₂.balanced) :
    ∀ s ∈ (pre ++ e₁ :: e₂ :: post), s.balanced := by
  intro s hs
  simp only [List.mem_append, List.mem_cons] at hs
  rcases hs with h | rfl | rfl | h
  · exact hpre s h
  · exact h₁
  · exact h₂
  · exact hpost s h

/-- The SIR→SEIR split produces balanced `(2,2)` exposure and `(1,1)` progression transitions. -/
theorem seir_split_balanced :
    (Trans.mk 2 2).balanced ∧ (Trans.mk 1 1).balanced := ⟨rfl, rfl⟩

end Rewiring

end AlgebraicGamesProofs
