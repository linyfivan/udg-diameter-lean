module

public import BaselineModelAudit
public import TapeAudit
import RamCostAudit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import all BaselineTarget

namespace UDG.Spec

open UDG.Ram MeasureTheory
open scoped ENNReal BigOperators

private theorem tsum_tail_indicator (x : ENNReal) (hx : x = ⊤ ∨ ∃ k : ℕ, x = k) :
    (∑' t : ℕ, if (t : ENNReal) < x then (1 : ENNReal) else 0) = x := by
  rcases hx with rfl | ⟨k, rfl⟩
  · simp
  · rw [tsum_eq_sum (s := Finset.range k)]
    · rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ENNReal))]
      · simp
      · intro t ht
        simp [Finset.mem_range.mp ht]
    · intro t ht
      simp [show ¬ t < k from fun h ↦ ht (Finset.mem_range.mpr h)]

public theorem expectedSteps_eq_tsum_tail (code : Program) (K : ℕ) (n : ℕ) (point : Input n) :
    expectedSteps code K n point =
      ∑' t : ℕ, fairTape {tape | (t : ENNReal) < machineRuntime code K point tape} := by
  let tail (t : ℕ) : Set BitTape := {tape | (t : ENNReal) < machineRuntime code K point tape}
  have measurableTail (t : ℕ) : MeasurableSet (tail t) :=
    measurableSet_lt measurable_const (machineRuntime_measurable code K point)
  unfold expectedSteps
  calc
    _ = ∫⁻ tape, ∑' t : ℕ, (tail t).indicator (1 : BitTape → ENNReal) tape ∂fairTape := by
      apply lintegral_congr
      intro tape
      simp only [Set.indicator, Pi.one_apply, tail, Set.mem_ofPred_eq]
      symm
      apply tsum_tail_indicator
      by_cases ret : Returns code K point tape
      · obtain ⟨steps, time, result, observed⟩ := ret
        cases init : initialState (wordWidth K n) point with
        | none => simp [observe, init] at observed
        | some initial =>
          right
          refine ⟨time, ?_⟩
          simp only [machineRuntime, init]
          exact runtime_eq_return_time (machineStep code) initial tape
            (by simpa only [observe, init] using observed)
      · exact Or.inl (machineRuntime_eq_top_of_not_returns code K point tape ret)
    _ = _ := by
      rw [lintegral_tsum (μ := fairTape) (f := fun t ↦ (tail t).indicator 1)
        (fun t ↦ (measurable_const.indicator (measurableTail t)).aemeasurable)]
      exact tsum_congr fun t ↦ lintegral_indicator_one (measurableTail t)

@[expose] public def extendTapePrefix {t : ℕ} (bits : Fin t → Bool) : BitTape :=
  fun i ↦ if hi : i < t then bits ⟨i, hi⟩ else false

private theorem observe_congr_prefix (code : Program) (K : ℕ) {n : ℕ} (point : Input n)
    {t : ℕ} {tape other : BitTape} (heq : tapePrefix t tape = tapePrefix t other) :
    observe code K point tape t = observe code K point other t := by
  cases init : initialState (wordWidth K n) point with
  | none => simp [observe, init]
  | some initial =>
    simp only [observe, init]
    exact runFor_eq_of_tape_prefix (machineStep code) initial tape other t
      (fun i hi ↦ congrFun heq ⟨i, hi⟩)

public theorem runtime_gt_iff_not_returned_at (code : Program) (K : ℕ) {n : ℕ}
    (point : Input n) (tape : BitTape) (t : ℕ) :
    (t : ENNReal) < machineRuntime code K point tape ↔
      ¬ ∃ time result, observe code K point tape t = .returned result time := by
  cases init : initialState (wordWidth K n) point with
  | none => simp [observe, machineRuntime, init]
  | some initial =>
    simp only [observe, machineRuntime, init]
    constructor
    · rintro ht ⟨time, result, ret⟩
      rw [runtime_eq_return_time _ _ _ ret] at ht
      exact (not_le_of_gt ht) (by exact_mod_cast (returned_at_recorded_time _ _ _ ret).1)
    · intro noRet
      by_cases returns : Returns code K point tape
      · obtain ⟨steps, time, result, observed⟩ := returns
        simp only [observe, init] at observed
        rw [runtime_eq_return_time _ _ _ observed]
        exact_mod_cast (lt_of_not_ge (fun h ↦ noRet ⟨time, result,
          returned_at_later_horizon _ _ _ h (returned_at_recorded_time _ _ _ observed).2⟩))
      · have h := machineRuntime_eq_top_of_not_returns code K point tape returns
        simp only [machineRuntime, init] at h
        rw [h]
        exact ENNReal.natCast_lt_top t

public theorem tail_eq_prefix_count (code : Program) (K : ℕ) {n : ℕ}
    (point : Input n) (t : ℕ) : by
    classical
    exact fairTape {tape | (t : ENNReal) < machineRuntime code K point tape} =
      ((Finset.univ.filter fun bits : Fin t → Bool ↦
        ¬ ∃ time result, observe code K point (extendTapePrefix bits) t =
          .returned result time).card : ENNReal) * ((2 : ENNReal)⁻¹) ^ t := by
  classical
  let bad := Finset.univ.filter fun bits : Fin t → Bool ↦
    ¬ ∃ time result, observe code K point (extendTapePrefix bits) t = .returned result time
  let event (bits : Fin t → Bool) := tapePrefix t ⁻¹' {bits}
  have obs (tape : BitTape) (bits : Fin t → Bool) (heq : tapePrefix t tape = bits) :
      observe code K point tape t = observe code K point (extendTapePrefix bits) t := by
    apply observe_congr_prefix
    rw [heq]
    funext i
    simp [tapePrefix, extendTapePrefix, i.isLt]
  have unionEq : {tape | (t : ENNReal) < machineRuntime code K point tape} =
      ⋃ bits ∈ bad, event bits := by
    ext tape
    rw [Set.mem_ofPred_eq, runtime_gt_iff_not_returned_at]
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage,
      Set.mem_singleton_iff, bad, event]
    constructor
    · intro h
      exact ⟨tapePrefix t tape, by rwa [← obs tape _ rfl], rfl⟩
    · rintro ⟨bits, h, heq⟩
      rwa [obs tape bits heq]
  have measPrefix : Measurable (tapePrefix t) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have pairwise : Set.PairwiseDisjoint (↑bad : Set (Fin t → Bool)) event := by
    intro a _ b _ hne
    exact (Set.disjoint_singleton.mpr hne).preimage (tapePrefix t)
  have mass (bits : Fin t → Bool) : fairTape (event bits) = ((2 : ENNReal)⁻¹) ^ t := by
    have eq : event bits = prefixCylinder (extendTapePrefix bits) t := by
      ext tape
      change tapePrefix t tape = bits ↔ _
      constructor
      · intro eq i hi
        simpa [tapePrefix, extendTapePrefix, hi] using congrFun eq ⟨i, hi⟩
      · intro eq
        funext i
        simpa [tapePrefix, extendTapePrefix, i.isLt] using eq i i.isLt
    rw [eq, fairTape_prefixCylinder]
  change _ = (bad.card : ENNReal) * _
  rw [unionEq, measure_biUnion_finset pairwise
    (fun bits _ ↦ measPrefix (measurableSet_singleton bits))]
  simp only [mass, Finset.sum_const, nsmul_eq_mul]

#print axioms expectedSteps_eq_tsum_tail
#print axioms runtime_gt_iff_not_returned_at
#print axioms tail_eq_prefix_count

end UDG.Spec
