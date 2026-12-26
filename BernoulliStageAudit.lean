module

public import BernoulliFamilyRamAudit
public import CompiledCostAudit
import all RealRam

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

public theorem sq_le_two_pow_wordWidth {K N : ℕ} (hK : 2 ≤ K) :
    (N + 2) ^ 2 ≤ 2 ^ wordWidth K N := by
  have hc : N + 2 ≤ 2 ^ Nat.clog 2 (N + 2) := Nat.le_pow_clog (by norm_num) _
  calc (N + 2) ^ 2 ≤ (2 ^ Nat.clog 2 (N + 2)) ^ 2 := Nat.pow_le_pow_left hc 2
    _ = 2 ^ (2 * Nat.clog 2 (N + 2)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ wordWidth K N :=
      Nat.pow_le_pow_right (by norm_num) (by unfold wordWidth; exact Nat.mul_le_mul_right _ hK)

public theorem two_mul_lt_two_pow_wordWidth_of_lt_sq {K N m : ℕ} (hK : 2 ≤ K)
    (hm : 2 * m < (N + 2) ^ 2) : 2 * m < 2 ^ wordWidth K N :=
  lt_of_lt_of_le hm (sq_le_two_pow_wordWidth hK)

public theorem two_mul_lt_two_pow_wordWidth {K N m : ℕ} (hK : 2 ≤ K) (hm : m ≤ N) :
    2 * m < 2 ^ wordWidth K N :=
  two_mul_lt_two_pow_wordWidth_of_lt_sq hK (by nlinarith)

public theorem not_two_mul_lt_two_pow_wordWidth_one : ¬ (2 * 2 < 2 ^ wordWidth 1 2) := by
  have h : Nat.clog 2 (2 + 2) = 2 := by
    rw [show 2 + 2 = 2 ^ 2 by norm_num, Nat.clog_pow 2 2 (by norm_num)]
  simp [wordWidth, h]

public theorem exists_selected {w : ℕ} (first : Stmt) (initial : Store w) :
    ∃ (steps : (Σ t : ℕ, Fin t → Bool) → ℕ) (store : (Σ t : ℕ, Fin t → Bool) → Store w),
      ∀ word, (Exec.normalPrefixCell first initial word).Nonempty →
        Exec (extendTapePrefix word.2) first initial 0 (steps word) (.normal (store word) word.1) := by
  classical
  have h (word : Σ t : ℕ, Fin t → Bool) (ne : (Exec.normalPrefixCell first initial word).Nonempty) :
      ∃ k final, Exec (extendTapePrefix word.2) first initial 0 k (.normal final word.1) := by
    obtain ⟨bits, _, k, final, run⟩ := ne
    exact ⟨k, final, run⟩
  refine ⟨fun word ↦ if ne : (Exec.normalPrefixCell first initial word).Nonempty
      then (h word ne).choose else 0,
    fun word ↦ if ne : (Exec.normalPrefixCell first initial word).Nonempty
      then (h word ne).choose_spec.choose else initial, ?_⟩
  intro word ne
  simp only [ne, dite_true]
  exact (h word ne).choose_spec.choose_spec

public theorem selected_exec_of_mem {w : ℕ} {first : Stmt} {initial : Store w}
    {word : Σ t : ℕ, Fin t → Bool} {k : ℕ} {final : Store w}
    (run : Exec (extendTapePrefix word.2) first initial 0 k (.normal final word.1))
    {tape : BitTape} (mem : tape ∈ tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) :
    Exec tape first initial 0 k (.normal final word.1) := by
  have eq := ((Exec.mem_normalPrefixCell_iff word).mp mem).1
  refine run.normal_congr_read_prefix fun i _ hi ↦ ?_
  have := congrFun eq ⟨i, hi⟩
  simp only [tapePrefix] at this
  simp [extendTapePrefix, hi, this]

public theorem tsum_cell_mul_steps_le {w : ℕ} (first : Stmt) (initial : Store w)
    (steps : (Σ t : ℕ, Fin t → Bool) → ℕ) (store : (Σ t : ℕ, Fin t → Bool) → Store w)
    (selected : ∀ word, (Exec.normalPrefixCell first initial word).Nonempty →
      Exec (extendTapePrefix word.2) first initial 0 (steps word) (.normal (store word) word.1))
    (cost : BitTape → ℝ≥0∞) (costMeasurable : Measurable cost)
    (dominates : ∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape first initial 0 k (.normal final cursor) → (k : ℝ≥0∞) ≤ cost tape) :
    ∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) *
          (steps word : ℝ≥0∞) ≤ ∫⁻ tape, cost tape ∂fairTape := by
  let event (word : Σ t : ℕ, Fin t → Bool) :=
    tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word
  have hm (word : Σ t : ℕ, Fin t → Bool) : MeasurableSet (event word) :=
    (measurable_pi_iff.mpr fun i : Fin word.1 ↦ measurable_pi_apply i.val)
      (Exec.measurableSet_normalPrefixCell first initial word)
  calc
    _ = ∑' word, ∫⁻ _tape in event word, (steps word : ℝ≥0∞) ∂fairTape := by
      apply tsum_congr
      intro word
      rw [setLIntegral_const, mul_comm]
    _ ≤ ∑' word, ∫⁻ tape in event word, cost tape ∂fairTape := by
      refine ENNReal.tsum_le_tsum fun word ↦ ?_
      refine setLIntegral_mono_ae costMeasurable.aemeasurable ?_
      filter_upwards [dominates] with tape dom mem
      have ne : (Exec.normalPrefixCell first initial word).Nonempty := ⟨_, mem⟩
      exact dom _ _ _ (selected_exec_of_mem (selected word ne) mem)
    _ = ∫⁻ tape in ⋃ word, event word, cost tape ∂fairTape :=
      (lintegral_iUnion hm (Exec.pairwiseDisjoint_normalPrefixCells first initial) _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

public theorem tsum_cell_le_one {w : ℕ} (first : Stmt) (initial : Store w) :
    ∑' word : (Σ t : ℕ, Fin t → Bool),
      fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) ≤ 1 := by
  have hm (word : Σ t : ℕ, Fin t → Bool) :
      MeasurableSet (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word) :=
    (measurable_pi_iff.mpr fun i : Fin word.1 ↦ measurable_pi_apply i.val)
      (Exec.measurableSet_normalPrefixCell first initial word)
  rw [← measure_iUnion (Exec.pairwiseDisjoint_normalPrefixCells first initial) hm,
    ← fairTape_univ]
  exact measure_mono (Set.subset_univ _)

public theorem lintegral_runtime_staged_le {w : ℕ} (initial : Store w)
    (target first next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape first initial 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial 0 (initialSteps + overhead + nextSteps) (.returned result))
    (terminates : ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape first initial 0 k (.normal final cursor))
    (cost : BitTape → ℝ≥0∞) (costMeasurable : Measurable cost)
    (dominates : ∀ᵐ tape ∂fairTape, ∀ k final cursor,
      Exec tape first initial 0 k (.normal final cursor) → (k : ℝ≥0∞) ≤ cost tape)
    (D : ℝ≥0∞)
    (continues : ∀ (word : Σ t : ℕ, Fin t → Bool) k final,
      Exec (extendTapePrefix word.2) first initial 0 k (.normal final word.1) →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ D) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (initial.at 0) tape ∂fairTape) ≤
      (∫⁻ tape, cost tape ∂fairTape) + (overhead + D) := by
  obtain ⟨steps, store, selected⟩ := exists_selected first initial
  let P (word : Σ t : ℕ, Fin t → Bool) :=
    fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell first initial word)
  rw [lintegral_runtime_staged_returning initial target first next overhead compose terminates
    steps store selected (fun word ne ↦ (continues word _ _ (selected word ne)).1)]
  calc
    _ ≤ ∑' word, (P word * (steps word : ℝ≥0∞) + P word * ((overhead : ℝ≥0∞) + D)) := by
      refine ENNReal.tsum_le_tsum fun word ↦ ?_
      by_cases ne : (Exec.normalPrefixCell first initial word).Nonempty
      · rw [← mul_add, Nat.cast_add, add_assoc]
        have := (continues word _ _ (selected word ne)).2
        gcongr
      · have empty : Exec.normalPrefixCell first initial word = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp ne
        simp [P, empty]
    _ = (∑' word, P word * (steps word : ℝ≥0∞)) + (∑' word, P word) * ((overhead : ℝ≥0∞) + D) := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
    _ ≤ (∫⁻ tape, cost tape ∂fairTape) + 1 * ((overhead : ℝ≥0∞) + D) :=
      add_le_add (tsum_cell_mul_steps_le first initial steps store selected cost costMeasurable
        dominates) (by have := tsum_cell_le_one first initial; gcongr)
    _ = _ := by rw [one_mul]

public theorem bernFamily_tsum_cell_mul_steps_le {w m r work p n : ℕ} (σ : Store w) (pos : 0 < m)
    (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p) (room : p + n < 2 ^ w)
    (st : BernFamilyState σ m r work p n)
    (steps : (Σ t : ℕ, Fin t → Bool) → ℕ) (store : (Σ t : ℕ, Fin t → Bool) → Store w)
    (selected : ∀ word, (Exec.normalPrefixCell (bernFamilyProgram work) σ word).Nonempty →
      Exec (extendTapePrefix word.2) (bernFamilyProgram work) σ 0 (steps word)
        (.normal (store word) word.1)) :
    ∑' word : (Σ t : ℕ, Fin t → Bool),
        fairTape (tapePrefix word.1 ⁻¹' Exec.normalPrefixCell (bernFamilyProgram work) σ word) *
          (steps word : ℝ≥0∞) ≤ 33 * n + 1 := by
  obtain ⟨cost, meas, integral, dom⟩ :=
    bernFamilyProgram_expected_steps σ pos le fits apart room st
  rw [← integral]
  exact tsum_cell_mul_steps_le _ σ steps store selected cost meas dom

public theorem bernFamily_lintegral_runtime_staged_le {w m r work p n : ℕ} (σ : Store w)
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + n < 2 ^ w) (st : BernFamilyState σ m r work p n)
    (target next : Stmt) (overhead : ℕ)
    (compose : ∀ {tape initialSteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ 0 initialSteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target σ 0 (initialSteps + overhead + nextSteps) (.returned result))
    (D : ℝ≥0∞)
    (continues : ∀ (word : Σ t : ℕ, Fin t → Bool) k final,
      Exec (extendTapePrefix word.2) (bernFamilyProgram work) σ 0 k (.normal final word.1) →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ D) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (σ.at 0) tape ∂fairTape) ≤
      (33 * n + 1) + (overhead + D) := by
  obtain ⟨cost, meas, integral, dom⟩ :=
    bernFamilyProgram_expected_steps σ pos le fits apart room st
  rw [← integral]
  exact lintegral_runtime_staged_le σ target _ next overhead compose
    (bernFamilyProgram_ae_terminates σ pos le fits apart room st) cost meas dom D continues

#print axioms sq_le_two_pow_wordWidth
#print axioms two_mul_lt_two_pow_wordWidth_of_lt_sq
#print axioms two_mul_lt_two_pow_wordWidth
#print axioms not_two_mul_lt_two_pow_wordWidth_one
#print axioms exists_selected
#print axioms selected_exec_of_mem
#print axioms tsum_cell_mul_steps_le
#print axioms tsum_cell_le_one
#print axioms lintegral_runtime_staged_le
#print axioms bernFamily_tsum_cell_mul_steps_le
#print axioms bernFamily_lintegral_runtime_staged_le

end BaselineAudit
