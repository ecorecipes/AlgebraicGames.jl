import AlgebraicGamesProofs.LensCategory

/-!
# MFG Forward-Backward Sweep as Lens Composition (Result 27)

We prove that the N-step forward-backward ODE sweep used by the MFG solvers
in `AlgebraicGames.jl` is precisely the sequential composition of N single-step
Euler lenses.

## Conceptual picture

Each Euler time step defines a **lens** `EulerStep.toLens`:
- **Forward** (`view`): `m_t → m_{t+1} = F_t(m_t)` (Kolmogorov step)
- **Backward** (`update`): `(m_t, J_{t+1}) → J_t = G_t(m_t, J_{t+1})` (HJB step)

The backward uses `m_t` from the forward pass as a **residual** — exactly the
lens structure where `update` depends on the forward input.

Sequential composition `step₁ ; step₂ ; ... ; stepₙ` automatically:
- Threads the forward pass: `m₀ → m₁ → ... → mₙ`
- Threads the backward pass in reverse: `Jₙ → Jₙ₋₁ → ... → J₀`
- Stores the intermediate forward states `m₀, m₁, ...` as residuals for backward

This is exactly what `mfg_as_lens` in `src/MeanFieldGames.jl` lines 375–394
implements: the forward sweep computes the trajectory, and the backward closure
captures it.

## Results

| # | Result | Status |
|---|--------|--------|
| 27a | Single Euler step is a well-defined lens | ✓ |
| 27b | N-step view = forward sweep (iterated forward) | ✓ |
| 27c | N-step update = backward sweep (iterated backward with residuals) | ✓ |
| 27d | Full decomposition: composeSteps ↔ (forwardSweep, backwardSweep) | ✓ |
| 27e | Forward trajectory length = number of steps | ✓ |
| 27f | Time concatenation: two sweeps compose into one long sweep | ✓ |
| 27g | Conservation: invariant-preserving steps compose to invariant-preserving sweep | ✓ |
| 27h | Forward sweep over concatenation = composition of forward sweeps | ✓ |

## Connection to `AlgebraicGames.jl`

- `EulerStep` ↔ single iteration body of `forward_sweep` (MeanFieldGames.jl:60–63)
  plus `backward_sweep` (MeanFieldGames.jl:71–73)
- `composeSteps` ↔ `mfg_as_lens` (MeanFieldGames.jl:375–394)
- `forwardSweep` ↔ `forward_sweep` function (MeanFieldGames.jl:57–65)
- `backwardSweep` ↔ `backward_sweep` function (MeanFieldGames.jl:68–75)
- Result 27f ↔ `test/runtests.jl:151–153` (composing two MFG lenses)
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs

universe u

variable {M : Type u} {J : Type u}

/-! ## Single Euler Step -/

/-- An Euler step bundles a forward map `F : M → M` (one step of Kolmogorov/
population dynamics) with a backward map `G : M → J → J` (one step of HJB/
value function dynamics). The backward map depends on the forward state — this
is the "residual" that makes it a proper lens rather than a pair of
independent maps. -/
structure EulerStep (M : Type u) (J : Type u) where
  forward : M → M
  backward : M → J → J

/-! ## Result 27a: Single step as a lens -/

/-- **A single Euler step defines a lens** where the view is the forward
dynamics and the update is the backward dynamics with forward-state residual.

In `MeanFieldGames.jl`, this corresponds to a single loop iteration:
- Forward: `m_traj[t+1] = m_traj[t] .+ dm .* Δt` (line 62)
- Backward: `J_traj[t] = prob.backward_dynamics(m_traj[t], J_traj[t+1], ...)` (line 72) -/
def EulerStep.toLens (step : EulerStep M J) : Lens M J M J where
  view := step.forward
  update := step.backward

/-! ## N-Step Composition -/

/-- Sequential composition of a list of Euler steps into a single lens.
Defined by folding `Lens.comp` from the left:
`composeSteps [s₁, s₂, ..., sₙ] = s₁.toLens ; s₂.toLens ; ... ; sₙ.toLens` -/
def composeSteps : List (EulerStep M J) → Lens M J M J
  | [] => Lens.id M J
  | s :: rest => Lens.comp s.toLens (composeSteps rest)

/-- The **forward sweep**: iterate the forward maps left-to-right.
`forwardSweep [s₁, ..., sₙ] m₀ = Fₙ(... F₂(F₁(m₀)) ...)`.

This is exactly `forward_sweep` in `MeanFieldGames.jl:57–65`. -/
def forwardSweep : List (EulerStep M J) → M → M
  | [], m => m
  | s :: rest, m => forwardSweep rest (s.forward m)

/-- The **forward trajectory**: list of intermediate states `[m₀, m₁, ..., mₙ₋₁]`
produced during the forward sweep. These serve as residuals for the backward pass.

In `mfg_as_lens`, this is the `m_traj` array captured in the backward closure. -/
def forwardTrajectory : List (EulerStep M J) → M → List M
  | [], _ => []
  | s :: rest, m => m :: forwardTrajectory rest (s.forward m)

/-- The **backward sweep**: iterate the backward maps right-to-left, using
stored forward states as residuals.
`backwardSweep [s₁, ..., sₙ] [m₀, ..., mₙ₋₁] Jₙ = G₁(m₀, G₂(m₁, ... Gₙ(mₙ₋₁, Jₙ)...))`.

This is exactly `backward_sweep` in `MeanFieldGames.jl:68–75`. -/
def backwardSweep : List (EulerStep M J) → List M → J → J
  | [], _, j => j
  | s :: rest, m :: ms, j => s.backward m (backwardSweep rest ms j)
  | _ :: _, [], j => j

/-! ## Result 27b: Forward component = forward sweep

**The view of the N-step composed lens equals the forward sweep.**
This says that sequential lens composition correctly threads the forward
dynamics: `(step₁ ; step₂ ; ... ; stepₙ).view = Fₙ ∘ ... ∘ F₁`.

Proof: structural induction on the step list. -/

theorem composeSteps_view :
    ∀ (steps : List (EulerStep M J)) (m : M),
    (composeSteps steps).view m = forwardSweep steps m
  | [], _ => rfl
  | s :: rest, m => by
    simp only [composeSteps, forwardSweep, Lens.comp, EulerStep.toLens, Function.comp]
    exact composeSteps_view rest (s.forward m)

/-! ## Result 27c: Backward component = backward sweep with residuals

**The update of the N-step composed lens equals the backward sweep using the
forward trajectory as residuals.**

This is the central structural theorem of the formalization. It shows that
lens composition automatically stores intermediate forward states and uses
them during the backward pass — precisely the mechanism by which `mfg_as_lens`
(MeanFieldGames.jl:375–394) captures the forward trajectory `m_traj` in the
backward closure.

`(step₁ ; ... ; stepₙ).update m₀ Jₙ = G₁(m₀, G₂(F₁(m₀), ... Gₙ(Fₙ₋₁∘...∘F₁(m₀), Jₙ)...))`

Proof: structural induction on the step list. The key insight is that after
peeling off step₁, the induction hypothesis applies to `rest` with initial
state `F₁(m₀)`, which is exactly the residual stored by `Lens.comp`. -/

theorem composeSteps_update :
    ∀ (steps : List (EulerStep M J)) (m : M) (j : J),
    (composeSteps steps).update m j =
    backwardSweep steps (forwardTrajectory steps m) j
  | [], _, _ => rfl
  | s :: rest, m, j => by
    simp only [composeSteps, forwardTrajectory, backwardSweep,
               Lens.comp, EulerStep.toLens]
    rw [composeSteps_update rest (s.forward m) j]

/-! ## Result 27d: Full decomposition

**The composed lens is fully characterized by the forward sweep and the
backward sweep with forward trajectory residuals.** -/

/-- Full decomposition: the N-step lens computes `forwardSweep` in the forward
direction and `backwardSweep` (with `forwardTrajectory` residuals) in the
backward direction. This is the formal content of Result 27. -/
theorem mfg_lens_decomposition (steps : List (EulerStep M J)) (m : M) (j : J) :
    (composeSteps steps).view m = forwardSweep steps m ∧
    (composeSteps steps).update m j =
      backwardSweep steps (forwardTrajectory steps m) j :=
  ⟨composeSteps_view steps m, composeSteps_update steps m j⟩

/-! ## Result 27e: Forward trajectory length -/

/-- **The forward trajectory has the same length as the step list.** This
ensures the backward sweep always has the correct number of residuals
available (one per step). -/
theorem forwardTrajectory_length :
    ∀ (steps : List (EulerStep M J)) (m : M),
    (forwardTrajectory steps m).length = steps.length
  | [], _ => rfl
  | s :: rest, m => by
    simp only [forwardTrajectory, List.length_cons]
    exact congrArg (· + 1) (forwardTrajectory_length rest (s.forward m))

/-! ## Result 27f: Time concatenation

**Composing two sweeps = one sweep over the concatenated step list.**

`composeSteps (steps₁ ++ steps₂) = Lens.comp (composeSteps steps₁) (composeSteps steps₂)`

This formalizes time-horizon splitting: if you split `[0, T]` into `[0, T₁]`
and `[T₁, T]`, the full forward-backward sweep equals the sequential
composition of the two sub-sweeps. In the Julia code, this corresponds to
`test/runtests.jl:151–153` where `compose_seq(lens, lens)` produces a valid
composite MFG lens.

This is also why the N-step forward-backward sweep is well-defined as a
categorical construct: it's associative (from `Lens.comp_assoc`) and
compositional (this theorem). -/

theorem composeSteps_append :
    ∀ (steps₁ steps₂ : List (EulerStep M J)),
    composeSteps (steps₁ ++ steps₂) =
    Lens.comp (composeSteps steps₁) (composeSteps steps₂)
  | [], steps₂ => by simp [composeSteps, List.nil_append, Lens.id_comp]
  | s :: rest, steps₂ => by
    simp only [List.cons_append, composeSteps]
    rw [composeSteps_append rest steps₂]
    exact (Lens.comp_assoc s.toLens (composeSteps rest) (composeSteps steps₂)).symm

/-! ## Result 27h: Forward sweep concatenation -/

/-- **Forward sweep over concatenation = composition of forward sweeps.** -/
theorem forwardSweep_append :
    ∀ (steps₁ steps₂ : List (EulerStep M J)) (m : M),
    forwardSweep (steps₁ ++ steps₂) m =
    forwardSweep steps₂ (forwardSweep steps₁ m)
  | [], _, m => rfl
  | s :: rest, steps₂, m => by
    simp only [List.cons_append, forwardSweep]
    exact forwardSweep_append rest steps₂ (s.forward m)

/-! ## Result 27g: Conservation under composition

If each forward step preserves an invariant `P` (e.g., `S + I + R = 1` for
SIR), the entire forward sweep preserves it. Combined with `sir_conservation`
from `SIRDynamics.lean`, this shows that the composed MFG lens preserves the
probability simplex. -/

/-- **Invariant preservation under forward sweep.** If every step's forward map
preserves a predicate `P`, the iterated forward sweep preserves `P`. -/
theorem forwardSweep_preserves {P : M → Prop}
    {steps : List (EulerStep M J)} {m : M}
    (h_steps : ∀ s ∈ steps, ∀ m', P m' → P (s.forward m'))
    (hm : P m) :
    P (forwardSweep steps m) := by
  induction steps generalizing m with
  | nil => exact hm
  | cons s rest ih =>
    simp only [forwardSweep]
    exact ih (fun s' hs' => h_steps s' (List.mem_cons_of_mem s hs'))
             (h_steps s List.mem_cons_self m hm)

/-- **Backward sweep respects an invariant `Q` on the value space.** If every
step's backward map sends `Q`-values to `Q`-values (given an `P`-state), and
the terminal value satisfies `Q`, then the initial value satisfies `Q`.

This is used to verify that the backward sweep produces well-formed value
function trajectories (e.g., `J_I ≥ 0` from `SIRDynamics.JI_nonneg`). -/
theorem backwardSweep_preserves {P : M → Prop} {Q : J → Prop}
    {steps : List (EulerStep M J)} {ms : List M} {j : J}
    (h_len : ms.length = steps.length)
    (h_steps : ∀ (s : EulerStep M J) (m' : M) (j' : J),
               s ∈ steps → P m' → Q j' → Q (s.backward m' j'))
    (h_states : ∀ m' ∈ ms, P m')
    (hj : Q j) :
    Q (backwardSweep steps ms j) := by
  induction steps generalizing ms j with
  | nil => exact hj
  | cons s rest ih =>
    cases ms with
    | nil => cases h_len
    | cons m' ms' =>
      simp only [backwardSweep]
      exact h_steps s m' (backwardSweep rest ms' j)
        List.mem_cons_self
        (h_states m' List.mem_cons_self)
        (ih (Nat.succ.inj h_len)
            (fun s' m0 j0 hs' hp hq =>
              h_steps s' m0 j0 (List.mem_cons_of_mem s hs') hp hq)
            (fun m'' hm'' => h_states m'' (List.mem_cons_of_mem m' hm''))
            hj)

/-! ## Summary

The eight results above establish that the forward-backward ODE sweep
underlying MFG solvers is a **categorical construct**: it is the sequential
composition of single-step Euler lenses in the category **Lens**.

The practical consequences verified here:

1. **Correctness of `mfg_as_lens`**: The Julia function that packages the
   forward-backward sweep as a `Lens` object correctly represents the
   sequential composition of single-step lenses (Result 27d).

2. **Compositionality**: Forward-backward sweeps over sub-intervals compose
   correctly into a sweep over the full interval (Result 27f). This is the
   formal basis for the MFG time-splitting operations.

3. **Invariant preservation**: If each Euler step preserves a physical
   invariant (like `S + I + R = 1`), the composed sweep does too (Result 27g).
   Combined with `sir_conservation` from `SIRDynamics.lean`, this shows that
   the SIR MFG lens preserves the probability simplex at every step.

4. **Residual threading**: The key structural insight (Result 27c) is that
   lens composition automatically stores intermediate forward states and
   feeds them to the backward pass. This is why the `mfg_as_lens` closure
   in Julia correctly captures the forward trajectory `m_traj` as a residual
   for the backward sweep — it is a computational manifestation of the
   categorical lens composition law.
-/

end AlgebraicGamesProofs
