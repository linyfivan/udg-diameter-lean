module

public import Mathlib.Probability.Independence.Integration

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable def eventCount {ι Ω : Type*} (s : Finset ι) (A : ι → Set Ω)
    (ω : Ω) : ℕ :=
  ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℕ)) ω

public theorem eventCount_eq_erase_add_one {ι Ω : Type*} {s : Finset ι} {A : ι → Set Ω} {i : ι}
    [DecidableEq ι] (hi : i ∈ s) {ω : Ω} (hω : ω ∈ A i) :
    eventCount s A ω = eventCount (s.erase i) A ω + 1 := by
  unfold eventCount
  rw [← Finset.add_sum_erase s _ hi, Set.indicator_of_mem hω, Nat.add_comm]

public theorem eventCount_mono {ι Ω : Type*} {s t : Finset ι} (hst : s ⊆ t) (A : ι → Set Ω)
    (ω : Ω) : eventCount s A ω ≤ eventCount t A ω := by
  unfold eventCount
  exact Finset.sum_le_sum_of_subset hst

public theorem coe_eventCount {ι Ω : Type*} (s : Finset ι) (A : ι → Set Ω) (ω : Ω) :
    (eventCount s A ω : ℝ≥0∞) = ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ≥0∞) ω := by
  unfold eventCount
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : ω ∈ A i <;> simp [h]

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

public theorem measurable_eventCount (s : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) : Measurable (eventCount s A) := by
  unfold eventCount
  exact Finset.measurable_fun_sum s fun i _ ↦ measurable_const.indicator (hA i)

public theorem lintegral_eventCount (s : Finset ι) {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    ∫⁻ ω, (eventCount s A ω : ℝ≥0∞) ∂P = ∑ i ∈ s, P (A i) := by
  simp_rw [coe_eventCount]
  rw [lintegral_finsetSum (f := fun i ω ↦ (A i).indicator (1 : Ω → ℝ≥0∞) ω) s
    fun i _ ↦ measurable_one.indicator (hA i)]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_indicator_one (hA i)

theorem indepFun_indicator_eventCount_erase [DecidableEq ι] {s : Finset ι} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) {i : ι} (h : ℕ → ℝ≥0∞) :
    IndepFun (fun ω ↦ (A i).indicator (1 : Ω → ℝ≥0∞) ω)
      (fun ω ↦ h (eventCount (s.erase i) A ω)) P := by
  let f : ι → Ω → ℕ := fun j ↦ (A j).indicator fun _ ↦ (1 : ℕ)
  have hf : iIndepFun f P := hind.iIndepFun_indicator
  have hfm : ∀ j, Measurable (f j) := fun j ↦ measurable_const.indicator (hA j)
  have hdisj : Disjoint ({i} : Finset ι) (s.erase i) := by simp
  have hpair := hf.indepFun_finset {i} (s.erase i) hdisj hfm
  let φ : (({i} : Finset ι) → ℕ) → ℝ≥0∞ :=
    fun v ↦ (v ⟨i, Finset.mem_singleton_self i⟩ : ℝ≥0∞)
  let ψ : ((s.erase i) → ℕ) → ℝ≥0∞ := fun v ↦ h (∑ j, v j)
  have hcomp := hpair.comp (φ := φ) (ψ := ψ) (measurable_of_countable _)
    (measurable_of_countable _)
  convert hcomp using 1
  · funext ω
    by_cases hω : ω ∈ A i <;> simp [φ, f, hω]
  · funext ω
    simp only [Function.comp_apply, ψ, eventCount, f]
    congr 1
    exact (Finset.sum_coe_sort (s.erase i) fun j ↦ (A j).indicator (fun _ ↦ (1 : ℕ)) ω).symm

public theorem lintegral_eventCount_mul_le {s : Finset ι} {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) {g : ℕ → ℝ≥0∞} (hg : Monotone g) :
    ∫⁻ ω, (eventCount s A ω : ℝ≥0∞) * g (eventCount s A ω) ∂P
      ≤ (∑ i ∈ s, P (A i)) * ∫⁻ ω, g (eventCount s A ω + 1) ∂P := by
  classical
  have hX := measurable_eventCount s hA
  have hgm : Measurable g := measurable_from_nat

  have hpt : ∀ ω, (eventCount s A ω : ℝ≥0∞) * g (eventCount s A ω)
      = ∑ i ∈ s, (A i).indicator 1 ω * g (eventCount s A ω) := by
    intro ω
    rw [coe_eventCount, Finset.sum_mul]
  simp_rw [hpt]
  rw [lintegral_finsetSum
    (f := fun i ω ↦ (A i).indicator (1 : Ω → ℝ≥0∞) ω * g (eventCount s A ω)) s
    fun i _ ↦ ((measurable_one.indicator (hA i)).mul (hgm.comp hX))]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_

  have hcongr : ∀ ω, (A i).indicator 1 ω * g (eventCount s A ω)
      = (A i).indicator 1 ω * g (eventCount (s.erase i) A ω + 1) := by
    intro ω
    by_cases h : ω ∈ A i
    · rw [eventCount_eq_erase_add_one hi h]
    · simp [h]
  simp_rw [hcongr]
  have hXi := measurable_eventCount (s.erase i) hA (A := A)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (f := fun ω ↦ (A i).indicator (1 : Ω → ℝ≥0∞) ω)
    (g := fun ω ↦ g (eventCount (s.erase i) A ω + 1))
    (measurable_one.indicator (hA i)).aemeasurable
    ((hgm.comp (hXi.add_const 1)).aemeasurable)
    (indepFun_indicator_eventCount_erase hA hind (fun n ↦ g (n + 1))),
    lintegral_indicator_one (hA i)]
  gcongr with ω
  exact hg (Nat.add_le_add_right (eventCount_mono (Finset.erase_subset i s) A ω) 1)

public theorem lintegral_eventCount_add_pow_le [IsProbabilityMeasure P] {s : Finset ι}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) (k : ℕ) (c : ℝ≥0∞) :
    ∫⁻ ω, ((eventCount s A ω : ℝ≥0∞) + c) ^ k ∂P
      ≤ ∏ a ∈ Finset.range k, ((∑ i ∈ s, P (A i)) + c + a) := by
  set μ := ∑ i ∈ s, P (A i)
  have hX := measurable_eventCount s hA
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    have hXc : Measurable fun ω ↦ (eventCount s A ω : ℝ≥0∞) := measurable_from_nat.comp hX
    have hpt : ∀ ω, ((eventCount s A ω : ℝ≥0∞) + c) ^ (k + 1)
        = (eventCount s A ω : ℝ≥0∞) * ((eventCount s A ω : ℝ≥0∞) + c) ^ k
          + c * ((eventCount s A ω : ℝ≥0∞) + c) ^ k := by
      intro ω
      rw [pow_succ', add_mul]
    simp_rw [hpt]
    rw [lintegral_add_left
      (f := fun ω ↦ (eventCount s A ω : ℝ≥0∞) * ((eventCount s A ω : ℝ≥0∞) + c) ^ k)
      (hXc.mul ((hXc.add_const c).pow_const k)),
      lintegral_const_mul c ((hXc.add_const c).pow_const k)]
    have hmono : Monotone fun n : ℕ ↦ ((n : ℝ≥0∞) + c) ^ k := by
      intro m n hmn
      have : (m : ℝ≥0∞) ≤ n := by exact_mod_cast hmn
      show ((m : ℝ≥0∞) + c) ^ k ≤ ((n : ℝ≥0∞) + c) ^ k
      gcongr
    have hsb := lintegral_eventCount_mul_le (s := s) hA hind hmono
    have hshift : ∀ ω, (((eventCount s A ω + 1 : ℕ) : ℝ≥0∞) + c) ^ k
        = ((eventCount s A ω : ℝ≥0∞) + (c + 1)) ^ k := by
      intro ω
      push_cast
      ring
    simp_rw [hshift] at hsb
    have hprod_mono : ∏ a ∈ Finset.range k, (μ + c + a)
        ≤ ∏ a ∈ Finset.range k, (μ + (c + 1) + a) := by
      refine Finset.prod_le_prod fun a _ ↦ ?_
      gcongr
      exact le_self_add
    have hsplit : ∏ a ∈ Finset.range (k + 1), (μ + c + a)
        = (μ + c) * ∏ a ∈ Finset.range k, (μ + (c + 1) + a) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun a _ ↦ ?_
        push_cast
        ring
    calc ∫⁻ ω, (eventCount s A ω : ℝ≥0∞) * ((eventCount s A ω : ℝ≥0∞) + c) ^ k ∂P
          + c * ∫⁻ ω, ((eventCount s A ω : ℝ≥0∞) + c) ^ k ∂P
        ≤ μ * ∏ a ∈ Finset.range k, (μ + (c + 1) + a)
          + c * ∏ a ∈ Finset.range k, (μ + (c + 1) + a) := by
          gcongr
          · exact hsb.trans (by gcongr; exact ih (c + 1))
          · exact (ih c).trans hprod_mono
      _ = ∏ a ∈ Finset.range (k + 1), (μ + c + a) := by
          rw [hsplit, add_mul]

public theorem lintegral_eventCount_succ_pow_eight_le [IsProbabilityMeasure P] {s : Finset ι}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) :
    ∫⁻ ω, ((eventCount s A ω : ℝ≥0∞) + 1) ^ 8 ∂P
      ≤ ∏ a ∈ Finset.Icc (1 : ℕ) 8, ((∑ i ∈ s, P (A i)) + (a : ℝ≥0∞)) := by
  refine (lintegral_eventCount_add_pow_le hA hind 8 1).trans_eq ?_
  have hIcc : Finset.Icc (1 : ℕ) 8 = (Finset.range 8).map ⟨(· + 1), add_left_injective 1⟩ := by
    decide
  rw [hIcc, Finset.prod_map]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk]
  push_cast
  ring

public theorem lintegral_eventCount_succ_pow_eight_le_pow [IsProbabilityMeasure P] {s : Finset ι}
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) (hind : iIndepSet A P) :
    ∫⁻ ω, ((eventCount s A ω : ℝ≥0∞) + 1) ^ 8 ∂P ≤ ((∑ i ∈ s, P (A i)) + 8) ^ 8 := by
  refine (lintegral_eventCount_succ_pow_eight_le hA hind).trans ?_
  have h := Finset.prod_le_pow_card (Finset.Icc (1 : ℕ) 8)
    (fun a : ℕ ↦ (∑ i ∈ s, P (A i)) + (a : ℝ≥0∞)) ((∑ i ∈ s, P (A i)) + 8) ?_
  · simpa using h
  · intro a ha
    have : (a : ℝ≥0∞) ≤ 8 := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    gcongr

end BaselineAudit

#print axioms BaselineAudit.lintegral_eventCount
#print axioms BaselineAudit.lintegral_eventCount_mul_le
#print axioms BaselineAudit.lintegral_eventCount_add_pow_le
#print axioms BaselineAudit.lintegral_eventCount_succ_pow_eight_le
#print axioms BaselineAudit.lintegral_eventCount_succ_pow_eight_le_pow
