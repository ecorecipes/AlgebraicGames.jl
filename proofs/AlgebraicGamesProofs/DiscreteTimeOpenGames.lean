import Mathlib.Order.Basic
import AlgebraicGamesProofs.LensCategory

/-!
# Discrete-Time Deterministic Open Games

This module formalizes the lightweight theory used by
`theory/discrete_time_open_games/README.md`.

A deterministic time step becomes a lens once a policy is fixed. The forward
map rolls the state ahead, while the backward map combines the one-step reward
with downstream continuation value. Treating policies as strategies gives an
open-game equilibrium predicate: Bellman greediness against the continuation.

The finite-horizon theory is just sequential lens composition closed by a
terminal payoff lens.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs

universe u

/-! ## Deterministic stages -/

/-- A deterministic stage with homogeneous state type.

`next` advances the state under an action, `reward` evaluates the transition,
and `combine` combines stage value with downstream continuation value. -/
structure DeterministicStage (State Action Value : Type u) where
  next : State -> Action -> State
  reward : State -> Action -> State -> Value
  combine : Value -> Value -> Value

namespace DeterministicStage

variable {State Action Value : Type u}

/-- Value of taking action `a` in state `s` against continuation `k`. -/
def stepValue (stage : DeterministicStage State Action Value)
    (k : State -> Value) (s : State) (a : Action) : Value :=
  let sNext := stage.next s a
  stage.combine (stage.reward s a sNext) (k sNext)

/-- A fixed policy turns a deterministic stage into a lens `(State, Value) ->
`(State, Value)`. -/
def toLens (stage : DeterministicStage State Action Value)
    (policy : State -> Action) : Lens State Value State Value where
  view := fun s => stage.next s (policy s)
  update := fun s vNext =>
    let a := policy s
    let sNext := stage.next s a
    stage.combine (stage.reward s a sNext) vNext

@[simp]
theorem toLens_view (stage : DeterministicStage State Action Value)
    (policy : State -> Action) (s : State) :
    (stage.toLens policy).view s = stage.next s (policy s) := by
  rfl

@[simp]
theorem toLens_update (stage : DeterministicStage State Action Value)
    (policy : State -> Action) (s : State) (vNext : Value) :
    (stage.toLens policy).update s vNext =
      stage.combine
        (stage.reward s (policy s) (stage.next s (policy s)))
        vNext := by
  rfl

/-- Running the lens backward against the continuation value at the next state
is the one-step Bellman `Q` value for the policy action. -/
theorem toLens_update_continuation
    (stage : DeterministicStage State Action Value)
    (policy : State -> Action) (k : State -> Value) (s : State) :
    (stage.toLens policy).update s (k ((stage.toLens policy).view s)) =
      stage.stepValue k s (policy s) := by
  rfl

/-! ## Bellman best responses -/

/-- A stage combiner is monotone in downstream continuation value. This is the
extra order-theoretic assumption needed for standard dynamic-programming
interpretations, but not for defining lens composition itself. -/
def MonotoneContinuation [Preorder Value]
    (stage : DeterministicStage State Action Value) : Prop :=
  forall rewardValue v1 v2 : Value,
    v1 <= v2 -> stage.combine rewardValue v1 <= stage.combine rewardValue v2

/-- If the continuation improves at the successor state, a monotone combiner
does not decrease the one-step value. -/
theorem stepValue_mono_continuation [Preorder Value]
    (stage : DeterministicStage State Action Value)
    (hMono : stage.MonotoneContinuation)
    (k1 k2 : State -> Value) (s : State) (a : Action)
    (h : k1 (stage.next s a) <= k2 (stage.next s a)) :
    stage.stepValue k1 s a <= stage.stepValue k2 s a := by
  exact hMono (stage.reward s a (stage.next s a))
    (k1 (stage.next s a)) (k2 (stage.next s a)) h

/-- Action `a` is a best response in state `s` against continuation `k`. -/
def IsBestResponse [Preorder Value]
    (stage : DeterministicStage State Action Value)
    (k : State -> Value) (s : State) (a : Action) : Prop :=
  forall alt : Action, stage.stepValue k s alt <= stage.stepValue k s a

/-- A policy is pointwise Bellman-greedy against continuation `k`. -/
def PolicyBestResponse [Preorder Value]
    (stage : DeterministicStage State Action Value)
    (policy : State -> Action) (k : State -> Value) : Prop :=
  forall s : State, stage.IsBestResponse k s (policy s)

theorem policyBestResponse_iff [Preorder Value]
    (stage : DeterministicStage State Action Value)
    (policy : State -> Action) (k : State -> Value) :
    stage.PolicyBestResponse policy k <->
      forall s alt : _, stage.stepValue k s alt <= stage.stepValue k s (policy s) := by
  rfl

end DeterministicStage

/-! ## Deterministic open games -/

/-- A minimal deterministic open game: strategies instantiate a lens, and an
equilibrium predicate checks strategies against a continuation. -/
structure DeterministicOpenGame (State Strategy Value : Type u) where
  play : Strategy -> Lens State Value State Value
  isEquilibrium : Strategy -> (State -> Value) -> Prop

variable {State Action Value : Type u}

/-- The open game generated by a deterministic stage. Strategies are policies. -/
def stageOpenGame [Preorder Value]
    (stage : DeterministicStage State Action Value) :
    DeterministicOpenGame State (State -> Action) Value where
  play := fun policy => stage.toLens policy
  isEquilibrium := fun policy k => stage.PolicyBestResponse policy k

/-- The stage-open-game equilibrium predicate is exactly Bellman greediness. -/
theorem stageOpenGame_equilibrium_iff [Preorder Value]
    (stage : DeterministicStage State Action Value)
    (policy : State -> Action) (k : State -> Value) :
    (stageOpenGame stage).isEquilibrium policy k <->
      stage.PolicyBestResponse policy k := by
  rfl

/-! ## Closed stages and finite horizons -/

/-- A closed stage bundles a deterministic stage with a fixed policy. -/
structure ClosedStage (State Action Value : Type u) where
  stage : DeterministicStage State Action Value
  policy : State -> Action

namespace ClosedStage

variable {State Action Value : Type u}

/-- The lens induced by a closed deterministic stage. -/
def toLens (closed : ClosedStage State Action Value) : Lens State Value State Value :=
  closed.stage.toLens closed.policy

@[simp]
theorem toLens_view (closed : ClosedStage State Action Value) (s : State) :
    closed.toLens.view s = closed.stage.next s (closed.policy s) := by
  rfl

@[simp]
theorem toLens_update (closed : ClosedStage State Action Value)
    (s : State) (vNext : Value) :
    closed.toLens.update s vNext =
      closed.stage.combine
        (closed.stage.reward s (closed.policy s)
          (closed.stage.next s (closed.policy s)))
        vNext := by
  rfl

end ClosedStage

/-! ## Sequential horizon composition -/

variable {State Action Value : Type u}

/-- Compose a list of closed stages into a single lens. -/
def composeClosed : List (ClosedStage State Action Value) -> Lens State Value State Value
  | [] => Lens.id State Value
  | stage :: rest => Lens.comp stage.toLens (composeClosed rest)

/-- Deterministic rollout through a list of closed stages. -/
def rollout : List (ClosedStage State Action Value) -> State -> State
  | [], s => s
  | stage :: rest, s =>
      rollout rest (stage.stage.next s (stage.policy s))

/-- Bellman value recursion through a list of closed stages. -/
def backwardValue : List (ClosedStage State Action Value) ->
    (State -> Value) -> State -> Value
  | [], terminal, s => terminal s
  | stage :: rest, terminal, s =>
      let sNext := stage.stage.next s (stage.policy s)
      stage.stage.combine
        (stage.stage.reward s (stage.policy s) sNext)
        (backwardValue rest terminal sNext)

/-- The view of the composed horizon lens is deterministic rollout. -/
theorem composeClosed_view :
    forall (stages : List (ClosedStage State Action Value)) (s : State),
      (composeClosed stages).view s = rollout stages s
  | [], _ => rfl
  | stage :: rest, s => by
      simp only [composeClosed, rollout, ClosedStage.toLens,
        DeterministicStage.toLens, Lens.comp, Function.comp]
      exact composeClosed_view rest (stage.stage.next s (stage.policy s))

/-- Closing the backward channel with a terminal value yields Bellman recursion. -/
theorem composeClosed_update_terminal :
    forall (stages : List (ClosedStage State Action Value))
      (terminal : State -> Value) (s : State),
      (composeClosed stages).update s (terminal ((composeClosed stages).view s)) =
        backwardValue stages terminal s
  | [], _, _ => rfl
  | stage :: rest, terminal, s => by
      have ih := composeClosed_update_terminal rest terminal
        (stage.stage.next s (stage.policy s))
      simpa [composeClosed, backwardValue, ClosedStage.toLens,
        DeterministicStage.toLens, Lens.comp, Function.comp_apply]
        using congrArg
          (fun v => stage.stage.combine
            (stage.stage.reward s (stage.policy s)
              (stage.stage.next s (stage.policy s))) v)
          ih

/-- Closed finite-horizon value via a terminal payoff lens. -/
def closedGameValue (stages : List (ClosedStage State Action Value))
    (terminal : State -> Value) (s : State) : Value :=
  (Lens.comp (composeClosed stages) (Lens.payoff terminal)).update s PUnit.unit

/-- Closing the horizon lens with `Lens.payoff` gives the Bellman value. -/
theorem closedGameValue_eq_backward
    (stages : List (ClosedStage State Action Value))
    (terminal : State -> Value) (s : State) :
    closedGameValue stages terminal s = backwardValue stages terminal s := by
  simp only [closedGameValue, Lens.comp, Lens.payoff]
  exact composeClosed_update_terminal stages terminal s

/-- Splitting a horizon and composing the pieces is the same as composing the
concatenated horizon. -/
theorem composeClosed_append :
    forall (stages1 stages2 : List (ClosedStage State Action Value)),
      composeClosed (stages1 ++ stages2) =
        Lens.comp (composeClosed stages1) (composeClosed stages2)
  | [], stages2 => by
      simp [composeClosed, Lens.id_comp]
  | stage :: rest, stages2 => by
      simp only [List.cons_append, composeClosed]
      rw [composeClosed_append rest stages2]
      exact (Lens.comp_assoc stage.toLens (composeClosed rest) (composeClosed stages2)).symm

/-- Rollout over a concatenated horizon factors through the rollout of the first
piece followed by the rollout of the second. -/
theorem rollout_append :
    forall (stages1 stages2 : List (ClosedStage State Action Value)) (s : State),
      rollout (stages1 ++ stages2) s = rollout stages2 (rollout stages1 s)
  | [], _, _ => rfl
  | stage :: rest, stages2, s => by
      simp only [List.cons_append, rollout]
      exact rollout_append rest stages2
        (stage.stage.next s (stage.policy s))

/-! ## Horizon equilibrium as downstream Bellman greediness -/

/-- A closed horizon is policy-best-response when each stage policy is greedy
against the downstream value generated by all later stages and the terminal
payoff. -/
def HorizonPolicyBestResponse [Preorder Value] :
    List (ClosedStage State Action Value) -> (State -> Value) -> Prop
  | [], _ => True
  | stage :: rest, terminal =>
      stage.stage.PolicyBestResponse stage.policy
        (backwardValue rest terminal) /\
      HorizonPolicyBestResponse rest terminal

/-- The head condition of horizon best response is exactly Bellman greediness
against the downstream value. -/
theorem horizonPolicyBestResponse_cons [Preorder Value]
    (stage : ClosedStage State Action Value)
    (rest : List (ClosedStage State Action Value))
    (terminal : State -> Value) :
    HorizonPolicyBestResponse (stage :: rest) terminal <->
      stage.stage.PolicyBestResponse stage.policy
        (backwardValue rest terminal) /\
      HorizonPolicyBestResponse rest terminal := by
  rfl

/-- A horizon-best-response proof yields the first-stage Bellman best response. -/
theorem firstStage_bestResponse [Preorder Value]
    (stage : ClosedStage State Action Value)
    (rest : List (ClosedStage State Action Value))
    (terminal : State -> Value)
    (h : HorizonPolicyBestResponse (stage :: rest) terminal) :
    stage.stage.PolicyBestResponse stage.policy
      (backwardValue rest terminal) :=
  h.left

/-- A horizon-best-response proof yields best response for the remaining tail. -/
theorem tail_bestResponse [Preorder Value]
    (stage : ClosedStage State Action Value)
    (rest : List (ClosedStage State Action Value))
    (terminal : State -> Value)
    (h : HorizonPolicyBestResponse (stage :: rest) terminal) :
    HorizonPolicyBestResponse rest terminal :=
  h.right

end AlgebraicGamesProofs
