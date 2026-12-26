module

public import RamRun

namespace UDG.Ram

open MeasureTheory

public theorem measurable_of_bit_prefix {B : Type} [MeasurableSpace B]
    (f : BitTape → B) (n : ℕ) (dependsOn : ∀ left right : BitTape,
      (∀ i < n, left i = right i) → f left = f right) : Measurable f := by
  let restrictBits (tape : BitTape) (i : Fin n) := tape i
  let extendBits (bits : Fin n → Bool) (i : ℕ) := if hi : i < n then bits ⟨i, hi⟩ else false
  have restrictMeasurable : Measurable restrictBits :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have factor : (fun bits ↦ f (extendBits bits)) ∘ restrictBits = f := by
    funext tape
    apply dependsOn
    intro i hi
    simp [restrictBits, extendBits, hi]
  rw [← factor]
  exact (measurable_of_countable _).comp restrictMeasurable

public theorem runtime_measurable {S O : Type} (step : S → Action S O) (initial : S) :
    Measurable (runtime step initial) := by
  unfold runtime
  apply Measurable.iSup
  intro n
  apply measurable_of_bit_prefix _ n
  intro left right same
  unfold truncatedCost
  rw [runFor_eq_of_tape_prefix step initial left right n same]

public theorem runtime_eq_top_of_no_return {S O : Type} (step : S → Action S O)
    (initial : S) (tape : BitTape)
    (noReturn : ∀ n t result, runFor step initial tape n ≠ .returned result t) :
    runtime step initial tape = ⊤ := by
  have allSteps (n : ℕ) : truncatedCost step initial tape n = n := by
    unfold truncatedCost
    cases h : runFor step initial tape n with
    | running | faulted => rfl
    | returned result time => exact (noReturn n time result h).elim
  simp only [runtime, allSteps, ENNReal.iSup_natCast]

private def didReturn {S O : Type} : RunPrefix S O → Bool
  | .returned .. => true
  | _ => false

public theorem measurableSet_returning {S O : Type} (step : S → Action S O) (initial : S) :
    MeasurableSet {tape : BitTape | ∃ steps time result,
      runFor step initial tape steps = .returned result time} := by
  have h : ∀ n, MeasurableSet {tape : BitTape | didReturn (runFor step initial tape n) = true} := by
    intro n
    apply (measurableSet_singleton true).preimage
    apply measurable_of_bit_prefix _ n
    intro left right same
    rw [runFor_eq_of_tape_prefix step initial left right n same]
  have eqEvent : {tape : BitTape | ∃ steps time result,
      runFor step initial tape steps = .returned result time} =
      ⋃ n : ℕ, {tape : BitTape | didReturn (runFor step initial tape n) = true} := by
    ext tape
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, time, result, hn⟩
      exact ⟨n, by rw [hn]; rfl⟩
    · rintro ⟨n, hn⟩
      cases heq : runFor step initial tape n with
      | running | faulted => simp [heq, didReturn] at hn
      | returned result time => exact ⟨n, time, result, heq⟩
  rw [eqEvent]
  exact MeasurableSet.iUnion h

#print axioms runtime_measurable
#print axioms runtime_eq_top_of_no_return
#print axioms measurableSet_returning

end UDG.Ram
