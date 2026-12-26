module

public import BernoulliStageAudit
public import SampleTableLawAudit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

public theorem lintegral_runtime_staged_returning_ae {w : ℕ} (initial : Store w)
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
    (continues : ∀ word,
      fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) ≠ 0 →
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
  by_cases zero : fairTape (event word) = 0
  · change _ = fairTape (event word) * _
    rw [zero, zero_mul]
    exact setLIntegral_measure_zero _ _ zero
  · have hword : (cell word).Nonempty := by
      by_contra h
      apply zero
      change fairTape (tapePrefix word.1 ⁻¹' cell word) = 0
      rw [Set.not_nonempty_iff_eq_empty.mp h, Set.preimage_empty, measure_empty]
    have hnext : ∀ᵐ tape ∂fairTape.restrict (event word), ∃ k result,
        Exec (shiftTape word.1 tape) next (store word) 0 k (.returned result) := by
      have hs := measurePreserving_shiftTape word.1
      apply ae_restrict_of_ae
      apply ae_of_ae_map (μ := fairTape)
        (p := fun suffix ↦ ∃ k result, Exec suffix next (store word) 0 k (.returned result))
        hs.measurable.aemeasurable
      rw [hs.map_eq]
      exact continues word zero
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

public theorem exists_mem_cell_of_ne_zero {w : ℕ} {first : Stmt} {initial : Store w}
    {word : Σ t : ℕ, Fin t → Bool} {Q : BitTape → Prop} (good : ∀ᵐ tape ∂fairTape, Q tape)
    (pos : fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) ≠ 0) :
    ∃ tape ∈ tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word, Q tape := by
  have hm : MeasurableSet (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) :=
    (measurable_pi_iff.mpr fun i : Fin word.1 ↦ measurable_pi_apply i.val)
      (Exec.measurableSet_normalPrefixCell first initial word)
  have ne : (ae (fairTape.restrict
      (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word))).NeBot :=
    ae_neBot.mpr (by rwa [Ne, Measure.restrict_eq_zero])
  have both : ∀ᵐ tape ∂fairTape.restrict
      (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word),
      tape ∈ tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word ∧ Q tape := by
    filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae good] with tape h1 h2 using ⟨h1, h2⟩
  obtain ⟨tape, mem, q⟩ := both.exists
  exact ⟨tape, mem, q⟩

public theorem tsum_cell_mul_eq_lintegral {w : ℕ} (first : Stmt) (initial : Store w)
    (terminates : ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape first initial 0 k (.normal final cursor))
    (V : (Σ t : ℕ, Fin t → Bool) → ℝ≥0∞) (F : BitTape → ℝ≥0∞)
    (agree : ∀ word, ∀ᵐ tape ∂fairTape,
      tape ∈ tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word → V word = F tape) :
    ∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) * V word =
      ∫⁻ tape, F tape ∂fairTape := by
  let event (word : Σ t : ℕ, Fin t → Bool) :=
    tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word
  have hm (word : Σ t : ℕ, Fin t → Bool) : MeasurableSet (event word) :=
    (measurable_pi_iff.mpr fun i : Fin word.1 ↦ measurable_pi_apply i.val)
      (Exec.measurableSet_normalPrefixCell first initial word)
  calc
    _ = ∑' word, ∫⁻ _tape in event word, V word ∂fairTape := by
      apply tsum_congr
      intro word
      rw [setLIntegral_const, mul_comm]
    _ = ∑' word, ∫⁻ tape in event word, F tape ∂fairTape :=
      tsum_congr fun word ↦ lintegral_congr_ae ((ae_restrict_iff' (hm word)).mpr (agree word))
    _ = ∫⁻ tape in ⋃ word, event word, F tape ∂fairTape :=
      (lintegral_iUnion hm (Exec.pairwiseDisjoint_normalPrefixCells first initial) _).symm
    _ = _ := by
      rw [Measure.restrict_eq_self_of_ae_mem
        (Exec.ae_mem_normalPrefixCells first initial terminates)]

public theorem tsum_cell_mul_le_lintegral {w : ℕ} (first : Stmt) (initial : Store w)
    (V : (Σ t : ℕ, Fin t → Bool) → ℝ≥0∞) (F : BitTape → ℝ≥0∞)
    (dominated : ∀ word, ∀ᵐ tape ∂fairTape,
      tape ∈ tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word → V word ≤ F tape) :
    ∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) * V word ≤
      ∫⁻ tape, F tape ∂fairTape := by
  let event (word : Σ t : ℕ, Fin t → Bool) :=
    tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word
  have hm (word : Σ t : ℕ, Fin t → Bool) : MeasurableSet (event word) :=
    (measurable_pi_iff.mpr fun i : Fin word.1 ↦ measurable_pi_apply i.val)
      (Exec.measurableSet_normalPrefixCell first initial word)
  calc
    _ = ∑' word, ∫⁻ _tape in event word, V word ∂fairTape := by
      apply tsum_congr
      intro word
      rw [setLIntegral_const, mul_comm]
    _ ≤ ∑' word, ∫⁻ tape in event word, F tape ∂fairTape :=
      ENNReal.tsum_le_tsum fun word ↦
        lintegral_mono_ae ((ae_restrict_iff' (hm word)).mpr (dominated word))
    _ = ∫⁻ tape in ⋃ word, event word, F tape ∂fairTape :=
      (lintegral_iUnion hm (Exec.pairwiseDisjoint_normalPrefixCells first initial) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

public theorem tsum_cell_eq_one {w : ℕ} (first : Stmt) (initial : Store w)
    (terminates : ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape first initial 0 k (.normal final cursor)) :
    ∑' word : (Σ t : ℕ, Fin t → Bool),
      fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) = 1 := by
  have := tsum_cell_mul_eq_lintegral first initial terminates (fun _ ↦ 1) (fun _ ↦ 1)
    (fun _ ↦ ae_of_all _ fun _ _ ↦ rfl)
  simpa [lintegral_const, fairTape_univ] using this

public theorem lintegral_runtime_staged_eq_tsum {w : ℕ} (initial : Store w)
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
    (G : BitTape → ℝ≥0∞)
    (exact : ∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape first initial 0 k (.normal final cursor) →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape = G tape) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (initial.at 0) tape ∂fairTape) =
      (∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) *
          (steps word : ℝ≥0∞)) + ((overhead : ℝ≥0∞) + ∫⁻ tape, G tape ∂fairTape) := by
  let P (word : Σ t : ℕ, Fin t → Bool) :=
    fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word)
  let E (word : Σ t : ℕ, Fin t → Bool) :=
    ∫⁻ suffix, runtime (machineStep next.toProgram) ((store word).at 0) suffix ∂fairTape
  have continues (word : Σ t : ℕ, Fin t → Bool) (pos : P word ≠ 0) :
      ∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next (store word) 0 k (.returned result) := by
    obtain ⟨tape, mem, h⟩ := exists_mem_cell_of_ne_zero exact pos
    exact (h _ _ _ (selected_exec_of_mem (selected word ⟨_, mem⟩) mem)).1
  have tail : ∑' word, P word * E word = ∫⁻ tape, G tape ∂fairTape := by
    refine tsum_cell_mul_eq_lintegral first initial terminates E G fun word ↦ ?_
    filter_upwards [exact] with tape h mem
    exact (h _ _ _ (selected_exec_of_mem (selected word ⟨_, mem⟩) mem)).2
  rw [lintegral_runtime_staged_returning_ae initial target first next overhead compose terminates
    steps store selected continues]
  calc
    _ = ∑' word, (P word * (steps word : ℝ≥0∞) + P word * (overhead : ℝ≥0∞) + P word * E word) := by
      refine tsum_congr fun word ↦ ?_
      change P word * _ = _
      rw [Nat.cast_add, mul_add, mul_add]
    _ = (∑' word, P word * (steps word : ℝ≥0∞)) + (∑' word, P word) * (overhead : ℝ≥0∞) +
          ∑' word, P word * E word := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ = _ := by
      rw [tsum_cell_eq_one first initial terminates, one_mul, tail, add_assoc]

public theorem lintegral_runtime_staged_le_ae {w : ℕ} (initial : Store w)
    (target first next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape first initial 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial 0 (initialSteps + overhead + nextSteps) (.returned result))
    (terminates : ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape first initial 0 k (.normal final cursor))
    (cost : BitTape → ℝ≥0∞) (costMeasurable : Measurable cost)
    (G : BitTape → ℝ≥0∞)
    (bound : ∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape first initial 0 k (.normal final cursor) →
        (k : ℝ≥0∞) ≤ cost tape ∧
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ G tape) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (initial.at 0) tape ∂fairTape) ≤
      (∫⁻ tape, cost tape ∂fairTape) + ((overhead : ℝ≥0∞) + ∫⁻ tape, G tape ∂fairTape) := by
  obtain ⟨steps, store, selected⟩ := exists_selected first initial
  let P (word : Σ t : ℕ, Fin t → Bool) :=
    fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word)
  let E (word : Σ t : ℕ, Fin t → Bool) :=
    ∫⁻ suffix, runtime (machineStep next.toProgram) ((store word).at 0) suffix ∂fairTape
  have continues (word : Σ t : ℕ, Fin t → Bool) (pos : P word ≠ 0) :
      ∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next (store word) 0 k (.returned result) := by
    obtain ⟨tape, mem, h⟩ := exists_mem_cell_of_ne_zero bound pos
    exact (h _ _ _ (selected_exec_of_mem (selected word ⟨_, mem⟩) mem)).2.1
  have dom : ∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape first initial 0 k (.normal final cursor) → (k : ℝ≥0∞) ≤ cost tape := by
    filter_upwards [bound] with tape h k final cursor run
    exact (h k final cursor run).1
  have head := tsum_cell_mul_steps_le first initial steps store selected cost costMeasurable dom
  have tail : ∑' word, P word * E word ≤ ∫⁻ tape, G tape ∂fairTape := by
    refine tsum_cell_mul_le_lintegral first initial E G fun word ↦ ?_
    filter_upwards [bound] with tape h mem
    exact (h _ _ _ (selected_exec_of_mem (selected word ⟨_, mem⟩) mem)).2.2
  rw [lintegral_runtime_staged_returning_ae initial target first next overhead compose terminates
    steps store selected continues]
  calc
    _ = ∑' word, (P word * (steps word : ℝ≥0∞) + P word * (overhead : ℝ≥0∞) + P word * E word) := by
      refine tsum_congr fun word ↦ ?_
      change P word * _ = _
      rw [Nat.cast_add, mul_add, mul_add]
    _ = (∑' word, P word * (steps word : ℝ≥0∞)) + (∑' word, P word) * (overhead : ℝ≥0∞) +
          ∑' word, P word * E word := by
      rw [ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ (∫⁻ tape, cost tape ∂fairTape) + 1 * (overhead : ℝ≥0∞) + ∫⁻ tape, G tape ∂fairTape := by
      rw [tsum_cell_eq_one first initial terminates]
      gcongr
    _ = _ := by rw [one_mul, add_assoc]

@[expose] public def StoresTable {w : ℕ} (final : Store w) (p : ℕ) {N : ℕ} (t : Fin N → Bool) :
    Prop :=
  ∀ j : Fin N, final.memory (BitVec.ofNat w (p + j)) = some (.word (bitWord w (t j)))

public theorem lintegral_comp_bernOutcomeVec (m r N : ℕ) (C : (Fin N → Bool) → ℝ≥0∞) :
    ∫⁻ tape, C (bernOutcomeVec m r N tape) ∂fairTape =
      ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  have := isProbabilityMeasure_bernLaw m r
  rw [← lintegral_map (measurable_of_finite C) (measurable_bernOutcomeVec m r N),
    map_bernOutcomeVec, lintegral_fintype]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Measure.pi_singleton, mul_comm]
  simp_rw [bernLaw_singleton]

public theorem bernFamily_lintegral_runtime_table_le {w m r work p N : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ w) (st : BernFamilyState σ m r work p N)
    (target next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target σ 0 (initialSteps + overhead + nextSteps) (.returned result))
    (C : (Fin N → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) → StoresTable final p t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (σ.at 0) tape ∂fairTape) ≤
      33 * N + 1 + overhead + ∫⁻ tape, C (bernOutcomeVec m r N tape) ∂fairTape := by
  obtain ⟨cost, meas, integral, dom⟩ :=
    bernFamilyProgram_expected_steps σ pos le fits apart room st
  rw [add_assoc, ← integral]
  refine lintegral_runtime_staged_le_ae σ target _ next overhead compose
    (bernFamilyProgram_ae_terminates σ pos le fits apart room st) cost meas
    (fun tape ↦ C (bernOutcomeVec m r N tape)) ?_
  filter_upwards [dom, bernFamilyProgram_output_eq_bernOutcome σ pos le fits apart room st]
    with tape hdom hout k final cursor run
  have h := continues (bernOutcomeVec m r N tape) tape k final cursor run
    (fun j ↦ hout k final cursor run j j.isLt)
  exact ⟨hdom k final cursor run, h.1, h.2⟩

public theorem bernFamily_lintegral_runtime_table_eq {w m r work p N : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ w) (st : BernFamilyState σ m r work p N)
    (target next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target σ 0 (initialSteps + overhead + nextSteps) (.returned result))
    (steps : (Σ t : ℕ, Fin t → Bool) → ℕ) (store : (Σ t : ℕ, Fin t → Bool) → Store w)
    (selected : ∀ word, (Exec.normalPrefixCell (bernFamilyProgram work) σ word).Nonempty →
      Exec (extendTapePrefix word.2) (bernFamilyProgram work) σ 0 (steps word)
        (.normal (store word) word.1))
    (C : (Fin N → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) → StoresTable final p t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape = C t) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (σ.at 0) tape ∂fairTape) =
      (∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell (bernFamilyProgram work) σ word) *
          (steps word : ℝ≥0∞)) + overhead +
        ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  rw [add_assoc, ← lintegral_comp_bernOutcomeVec m r N C]
  refine lintegral_runtime_staged_eq_tsum σ target _ next overhead compose
    (bernFamilyProgram_ae_terminates σ pos le fits apart room st) steps store selected
    (fun tape ↦ C (bernOutcomeVec m r N tape)) ?_
  filter_upwards [bernFamilyProgram_output_eq_bernOutcome σ pos le fits apart room st]
    with tape hout k final cursor run
  exact continues (bernOutcomeVec m r N tape) tape k final cursor run
    (fun j ↦ hout k final cursor run j j.isLt)

@[expose] public def RunsTapeFree (next : Stmt) {w : ℕ} (final : Store w) (k : ℕ) : Prop :=
  ∃ result, ∀ tape : BitTape, Exec tape next final 0 k (.returned result)

public theorem RunsTapeFree.lintegral_runtime {next : Stmt} {w : ℕ} {final : Store w} {k : ℕ}
    (free : RunsTapeFree next final k) :
    (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
      ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape = k := by
  obtain ⟨result, run⟩ := free
  refine ⟨ae_of_all _ fun suffix ↦ ⟨k, result, run suffix⟩, ?_⟩
  rw [lintegral_congr fun suffix ↦ (run suffix).runtime_toProgram, lintegral_const, fairTape_univ,
    mul_one]

public theorem bernFamily_lintegral_runtime_tapeFree_le {w m r work p N : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ w) (st : BernFamilyState σ m r work p N)
    (target next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target σ 0 (initialSteps + overhead + nextSteps) (.returned result))
    (C : (Fin N → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) → StoresTable final p t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧ RunsTapeFree next final steps) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (σ.at 0) tape ∂fairTape) ≤
      33 * N + 1 + overhead + ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  rw [← lintegral_comp_bernOutcomeVec m r N C]
  refine bernFamily_lintegral_runtime_table_le σ pos le fits apart room st target next overhead
    compose C fun t tape k final cursor run table ↦ ?_
  obtain ⟨steps, hle, hfree⟩ := free t tape k final cursor run table
  obtain ⟨returns, eq⟩ := hfree.lintegral_runtime
  exact ⟨returns, eq ▸ hle⟩

public theorem bernFamily_lintegral_runtime_tapeFree_eq {w m r work p N : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ w) (st : BernFamilyState σ m r work p N)
    (target next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target σ 0 (initialSteps + overhead + nextSteps) (.returned result))
    (steps : (Σ t : ℕ, Fin t → Bool) → ℕ) (store : (Σ t : ℕ, Fin t → Bool) → Store w)
    (selected : ∀ word, (Exec.normalPrefixCell (bernFamilyProgram work) σ word).Nonempty →
      Exec (extendTapePrefix word.2) (bernFamilyProgram work) σ 0 (steps word)
        (.normal (store word) word.1))
    (D : (Fin N → Bool) → ℕ)
    (free : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) → StoresTable final p t →
        RunsTapeFree next final (D t)) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (σ.at 0) tape ∂fairTape) =
      (∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell (bernFamilyProgram work) σ word) *
          (steps word : ℝ≥0∞)) + overhead +
        ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * (D t : ℝ≥0∞) :=
  bernFamily_lintegral_runtime_table_eq σ pos le fits apart room st target next overhead compose
    steps store selected (fun t ↦ (D t : ℝ≥0∞))
    fun t tape k final cursor run table ↦ (free t tape k final cursor run table).lintegral_runtime

public theorem bernFamily_seq_lintegral_runtime_table_le {w m r work p N : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ w) (st : BernFamilyState σ m r work p N) (next : Stmt)
    (C : (Fin N → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) → StoresTable final p t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    (∫⁻ tape, runtime (machineStep (Stmt.seq (bernFamilyProgram work) next).toProgram) (σ.at 0) tape
        ∂fairTape) ≤
      33 * N + 1 + ∫⁻ tape, C (bernOutcomeVec m r N tape) ∂fairTape := by
  have := bernFamily_lintegral_runtime_table_le σ pos le fits apart room st
    (.seq (bernFamilyProgram work) next) next 0
    (fun rfirst rnext ↦ by simpa only [Nat.add_zero] using Exec.seqNormal rfirst rnext) C continues
  simpa using this

#print axioms lintegral_runtime_staged_returning_ae
#print axioms exists_mem_cell_of_ne_zero
#print axioms tsum_cell_mul_eq_lintegral
#print axioms tsum_cell_mul_le_lintegral
#print axioms tsum_cell_eq_one
#print axioms lintegral_runtime_staged_eq_tsum
#print axioms lintegral_runtime_staged_le_ae
#print axioms lintegral_comp_bernOutcomeVec
#print axioms bernFamily_lintegral_runtime_table_le
#print axioms bernFamily_lintegral_runtime_table_eq
#print axioms RunsTapeFree.lintegral_runtime
#print axioms bernFamily_lintegral_runtime_tapeFree_le
#print axioms bernFamily_lintegral_runtime_tapeFree_eq
#print axioms bernFamily_seq_lintegral_runtime_table_le

end BaselineAudit
