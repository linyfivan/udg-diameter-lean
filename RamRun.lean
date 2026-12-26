module

public import Mathlib

namespace UDG.Ram

public abbrev BitTape := ℕ → Bool

public inductive Action (State Output : Type)
  | next (state : State)
  | readBit (resume : Bool → State)
  | ret (result : Output)
  | fault

public inductive RunPrefix (State Output : Type)
  | running (state : State) (cursor : ℕ)
  | returned (result : Output) (time : ℕ)
  | faulted

public def advance {S O : Type} (step : S → Action S O) (tape : BitTape)
    (elapsed : ℕ) : RunPrefix S O → RunPrefix S O
  | .running state cursor => match step state with
    | .next state' => .running state' cursor
    | .readBit resume => .running (resume (tape cursor)) (cursor + 1)
    | .ret result => .returned result (elapsed + 1)
    | .fault => .faulted
  | .returned result time => .returned result time
  | .faulted => .faulted

public def runFor {S O : Type} (step : S → Action S O) (initial : S) (tape : BitTape) :
    ℕ → RunPrefix S O
  | 0 => .running initial 0
  | n + 1 => advance step tape n (runFor step initial tape n)

private def CursorAtMost {S O : Type} (n : ℕ) : RunPrefix S O → Prop
  | .running _ cursor => cursor ≤ n
  | .returned .. | .faulted => True

private theorem cursor_le_steps {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) (n : ℕ) : CursorAtMost n (runFor step initial tape n) := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [runFor]
    cases h : runFor step initial tape n with
    | running state cursor =>
      rw [h] at ih
      change cursor ≤ n at ih
      simp only [advance]
      cases step state with
      | next => exact ih.trans (Nat.le_succ n)
      | readBit => exact Nat.succ_le_succ ih
      | ret | fault => trivial
    | returned | faulted => trivial

public theorem runFor_eq_of_tape_prefix {S O : Type} (step : S → Action S O) (initial : S)
    (left right : BitTape) (n : ℕ) (same : ∀ i < n, left i = right i) :
    runFor step initial left n = runFor step initial right n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eqPrefix := ih fun i hi ↦ same i (hi.trans (Nat.lt_succ_self n))
    rw [runFor, runFor, ← eqPrefix]
    have bounded := cursor_le_steps step initial left n
    cases h : runFor step initial left n with
    | running state cursor =>
      rw [h] at bounded
      change cursor ≤ n at bounded
      simp only [advance, same cursor (Nat.lt_succ_of_le bounded)]
    | returned | faulted => rfl

@[expose] public def truncatedCost {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) (n : ℕ) : ℕ :=
  match runFor step initial tape n with
  | .returned _ time => time
  | .running .. | .faulted => n

@[expose] public noncomputable def runtime {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) : ENNReal :=
  ⨆ n : ℕ, (truncatedCost step initial tape n : ENNReal)

#print axioms runFor_eq_of_tape_prefix

end UDG.Ram
