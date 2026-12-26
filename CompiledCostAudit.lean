module

public import StructuredRandomAudit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import all BaselineTarget
import all RealRam

namespace UDG.Ram

open MeasureTheory
open scoped ENNReal

public theorem Exec.runtime_toProgram {w : ℕ} {tape : BitTape} {st : Stmt} {initial : Store w}
    {k : ℕ} {result : ℕ∞} (run : Exec tape st initial 0 k (.returned result)) :
    runtime (machineStep st.toProgram) (initial.at 0) tape = (k : ENNReal) := by
  obtain ⟨s, cursor, steps, seg, ret, rfl⟩ :=
    run.compile_correct st.toProgram 0 st.contains_toProgram
  exact runtime_eq_return_time _ _ _ (runFor_returned_of_steps seg ret)

end UDG.Ram

namespace UDG.Spec

open UDG.Ram MeasureTheory
open scoped ENNReal

public theorem lintegral_runtime_staged_returning {w : ℕ} (initial : Store w)
    (target first next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape first initial 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial 0 (initialSteps + overhead + nextSteps) (.returned result))
    (terminates : ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape first initial 0 k (.normal final cursor))
    (steps : (Σ t : ℕ, Fin t → Bool) → ℕ)
    (store : (Σ t : ℕ, Fin t → Bool) → Store w)
    (selected : ∀ word, (Exec.normalPrefixCell first initial word).Nonempty →
      Exec (extendTapePrefix word.2) first initial 0 (steps word)
        (.normal (store word) word.1))
    (continues : ∀ word, (Exec.normalPrefixCell first initial word).Nonempty →
      ∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next (store word) 0 k (.returned result)) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (initial.at 0) tape ∂fairTape) =
      ∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) *
          (((steps word + overhead : ℕ) : ENNReal) +
            ∫⁻ suffix, runtime (machineStep next.toProgram) ((store word).at 0) suffix ∂fairTape) := by
  let cell (word : Σ t : ℕ, Fin t → Bool) := Exec.normalPrefixCell first initial word
  let event (word : Σ t : ℕ, Fin t → Bool) := tapePrefix word.1 ⁻¹' cell word
  let cost (word : Σ t : ℕ, Fin t → Bool) := runtime (machineStep next.toProgram) ((store word).at 0)
  have hm (word : Σ t : ℕ, Fin t → Bool) : MeasurableSet (event word) :=
    (measurable_pi_iff.mpr fun i : Fin word.1 ↦ measurable_pi_apply i.val)
      (Exec.measurableSet_normalPrefixCell first initial word)
  have hc (word : Σ t : ℕ, Fin t → Bool) : Measurable (cost word) :=
    runtime_measurable _ _
  have hcover : fairTape.restrict (⋃ word, event word) = fairTape :=
    Measure.restrict_eq_self_of_ae_mem
      (Exec.ae_mem_normalPrefixCells first initial terminates)
  conv_lhs =>
    rw [← hcover, lintegral_iUnion hm (Exec.pairwiseDisjoint_normalPrefixCells first initial)]
  apply tsum_congr
  intro word
  by_cases hword : (cell word).Nonempty
  · have hnext : ∀ᵐ tape ∂fairTape.restrict (event word), ∃ k result,
        Exec (shiftTape word.1 tape) next (store word) 0 k (.returned result) := by
      have hs := measurePreserving_shiftTape word.1
      apply ae_restrict_of_ae
      apply ae_of_ae_map (μ := fairTape)
        (p := fun suffix ↦ ∃ k result, Exec suffix next (store word) 0 k (.returned result))
        hs.measurable.aemeasurable
      rw [hs.map_eq]
      exact continues word hword
    calc
      _ = ∫⁻ tape in event word, ((steps word + overhead : ℕ) : ENNReal) +
            cost word (shiftTape word.1 tape)
            ∂fairTape := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (hm word), hnext] with tape hmem ⟨k, result, rnext⟩
        have heq := (Exec.mem_normalPrefixCell_iff word).mp hmem |>.1
        have rfirst := (selected word hword).normal_congr_read_prefix (other := tape)
          (fun i _ hi ↦ by
            simpa [extendTapePrefix, tapePrefix, hi] using (congrFun heq ⟨i, hi⟩).symm)
        have rfull := compose rfirst (by simpa [Outcome.shiftCursor] using rnext.shift (t := word.1))
        rw [rfull.runtime_toProgram]
        change _ = _ + runtime (machineStep next.toProgram) ((store word).at 0)
          (shiftTape word.1 tape)
        rw [rnext.runtime_toProgram, Nat.cast_add]
      _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ,
          lintegral_shiftTape_on_prefix word.1 (Exec.measurableSet_normalPrefixCell _ _ word) (hc word),
          mul_add, mul_comm ((steps word + overhead : ℕ) : ENNReal) (fairTape (event word))]
  · have empty : event word = ∅ := by
      change tapePrefix word.1 ⁻¹' cell word = ∅
      rw [Set.not_nonempty_iff_eq_empty.mp hword, Set.preimage_empty]
    change _ = fairTape (event word) * _
    rw [empty, measure_empty, zero_mul, setLIntegral_empty]

public theorem expectedSteps_seq_returning {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial) (first next : Stmt)
    (terminates : ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape first initial.store 0 k (.normal final cursor))
    (steps : (Σ t : ℕ, Fin t → Bool) → ℕ)
    (store : (Σ t : ℕ, Fin t → Bool) → Store (wordWidth K n))
    (selected : ∀ word, (Exec.normalPrefixCell first initial.store word).Nonempty →
      Exec (extendTapePrefix word.2) first initial.store 0 (steps word)
        (.normal (store word) word.1))
    (continues : ∀ word, (Exec.normalPrefixCell first initial.store word).Nonempty →
      ∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next (store word) 0 k (.returned result)) :
    expectedSteps (Stmt.seq first next).toProgram K n point =
      ∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial.store word) *
          ((steps word : ENNReal) +
            ∫⁻ suffix, runtime (machineStep next.toProgram) ((store word).at 0) suffix ∂fairTape) := by
  have pc0 : initial.pc = 0 := by
    unfold initialState at init
    split_ifs at init
    cases init
    rfl
  have atZero : initial.store.at 0 = initial := by
    cases initial
    simp_all [MachineState.store, Store.at]
  simpa only [expectedSteps, machineRuntime, init, atZero, Nat.add_zero] using
    lintegral_runtime_staged_returning initial.store (.seq first next) first next 0
      (fun rfirst rnext ↦ by simpa only [Nat.add_zero] using Exec.seqNormal rfirst rnext)
      terminates steps store selected continues

#print axioms UDG.Ram.Exec.runtime_toProgram
#print axioms lintegral_runtime_staged_returning
#print axioms expectedSteps_seq_returning

end UDG.Spec
