module

public import Section74RunAudit
public import Mathlib.Analysis.SpecificLimits.Basic

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public def maxClassCrossing {I X : Type*} (draw : I → Bool) (rows : Finset I)
    (vertices : Finset X) (membership : I → X → Bool) : ℕ :=
  ((vertices ×ˢ vertices).filter (fun pair ↦
      ∀ i ∈ separatingRows rows membership pair.1 pair.2, draw i = false)).sup
    (fun pair ↦ (separatingRows rows membership pair.1 pair.2).card)

public theorem mem_sampleHittingFailure_iff {I X Ω : Type*} (sample : I → Ω → Bool)
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (limit : ℕ) (ω : Ω) :
    ω ∈ sampleHittingFailure sample rows vertices membership limit ↔
      ∃ pair ∈ vertices ×ˢ vertices,
        limit < (separatingRows rows membership pair.1 pair.2).card ∧
        ∀ i ∈ separatingRows rows membership pair.1 pair.2, sample i ω = false := by
  unfold sampleHittingFailure
  simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun pair ↦ and_congr_right fun _ ↦ ?_
  by_cases large : limit < (separatingRows rows membership pair.1 pair.2).card
  · rw [ite_eq_left large]
    simp only [missRows, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨large, h⟩, fun h ↦ h.2⟩
  · rw [ite_eq_right large]
    simp [large]

public theorem not_mem_sampleHittingFailure_iff {I X Ω : Type*} (sample : I → Ω → Bool)
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (limit : ℕ) (ω : Ω) :
    ω ∉ sampleHittingFailure sample rows vertices membership limit ↔
      maxClassCrossing (fun i ↦ sample i ω) rows vertices membership ≤ limit := by
  rw [mem_sampleHittingFailure_iff, maxClassCrossing, Finset.sup_le_iff]
  simp only [Finset.mem_filter, not_exists, not_and, and_imp]
  constructor
  · intro h pair mem missed
    by_contra large
    exact large (h pair mem (not_le.mp large) missed |>.elim)
  · intro h pair mem large missed
    exact absurd (h pair mem missed) (not_le.mpr large)

public theorem not_mem_sampleHittingFailure_of_maxClassCrossing_le {I X Ω : Type*}
    (sample : I → Ω → Bool) (rows : Finset I) (vertices : Finset X)
    (membership : I → X → Bool) (limit : ℕ) (ω : Ω)
    (large : maxClassCrossing (fun i ↦ sample i ω) rows vertices membership ≤ limit) :
    ω ∉ sampleHittingFailure sample rows vertices membership limit :=
  (not_mem_sampleHittingFailure_iff sample rows vertices membership limit ω).mpr large

public theorem unit_not_mem_sampleHittingFailure_maxClassCrossing {I X : Type*}
    (draw : I → Bool) (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) :
    () ∉ sampleHittingFailure (fun i (_ : Unit) ↦ draw i) rows vertices membership
      (maxClassCrossing draw rows vertices membership) :=
  not_mem_sampleHittingFailure_of_maxClassCrossing_le _ rows vertices membership _ () le_rfl

@[expose] public def roundMaxCrossing {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ) : ℕ :=
  (roundViews last).sup fun view ↦ maxClassCrossing draw (viewRows tag view) Finset.univ row

public theorem unitThreshold_roundConversionOrdersFit_maxCrossing {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last : ℕ) :
    RoundConversionOrdersFit tag draw
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) last
      (roundMaxCrossing tag draw
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) last) := by
  let row := fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x
  apply unitThreshold_roundConversionOrdersFit_of_good point kind r tag center
    (fun i (_ : Unit) ↦ draw i) last _ ()
  intro failure
  obtain ⟨view, mem, failed⟩ := Set.mem_iUnion₂.mp failure
  exact not_mem_sampleHittingFailure_of_maxClassCrossing_le (fun i (_ : Unit) ↦ draw i)
    (viewRows tag view) Finset.univ row _ ()
    (Finset.le_sup (f := fun view ↦ maxClassCrossing draw (viewRows tag view) Finset.univ row) mem)
    failed

@[expose] public def RoundConversionOrdersFitPerView {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ)
    (limit : RoundPathView → ℕ) : Prop :=
  ∀ step : RoundConversion, step.inRound last → ∃ order : Fin n ≃ Fin n,
    ∀ view : RoundPathView, view = step.views.1 ∨ view = step.views.2 →
      Respects (viewSample tag draw view) (fun i x ↦ row i (order x)) ∧
      ∀ fragments : Fin m → List (ℕ × ℕ),
        (∀ i ∈ viewRows tag view, ∀ run ∈ fragments i, run.1 < run.2 ∧ run.2 ≤ n) →
        (∀ i ∈ viewRows tag view, (fragments i).Pairwise (fun a b ↦ a.2 ≤ b.1)) →
        (∀ i ∈ viewRows tag view, ∀ x : Fin n, row i (order x) = true ↔
          ∃ run ∈ fragments i, run.1 ≤ x.val ∧ x.val < run.2) →
        (∑ i ∈ viewRows tag view, (coalesceRuns (fragments i)).length) ≤
          roundViewRunBudget tag draw view n (limit view)

public theorem unitThreshold_roundConversionOrdersFitPerView_maxCrossing {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last : ℕ) :
    RoundConversionOrdersFitPerView tag draw
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) last
      (fun view ↦ maxClassCrossing draw (viewRows tag view) Finset.univ
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)) := by
  let row := fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x
  intro step _
  obtain ⟨order, left, right⟩ := roundConversion_sharedOrder tag draw row step
  refine ⟨order, fun view endpoint ↦ ?_⟩
  have grouped : Respects (viewSample tag draw view) (fun i x ↦ row i (order x)) := by
    rcases endpoint with rfl | rfl
    · exact left
    · exact right
  exact ⟨grouped, fun fragments bounds ordered denotes ↦
    unitThreshold_view_coalescedLength_le point kind r tag center draw view order _ fragments
      grouped (unit_not_mem_sampleHittingFailure_maxClassCrossing draw (viewRows tag view)
        Finset.univ row) bounds ordered denotes⟩

#print axioms mem_sampleHittingFailure_iff
#print axioms not_mem_sampleHittingFailure_iff
#print axioms not_mem_sampleHittingFailure_of_maxClassCrossing_le
#print axioms unit_not_mem_sampleHittingFailure_maxClassCrossing
#print axioms unitThreshold_roundConversionOrdersFit_maxCrossing
#print axioms unitThreshold_roundConversionOrdersFitPerView_maxCrossing

public theorem mem_sampleHittingFailure_iff_lt_maxClassCrossing {I X Ω : Type*}
    (sample : I → Ω → Bool) (rows : Finset I) (vertices : Finset X)
    (membership : I → X → Bool) (k : ℕ) (ω : Ω) :
    ω ∈ sampleHittingFailure sample rows vertices membership k ↔
      k < maxClassCrossing (fun i ↦ sample i ω) rows vertices membership := by
  rw [← not_le, ← not_mem_sampleHittingFailure_iff, not_not]

public theorem measure_maxClassCrossing_gt_le {I X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {sample : I → Ω → Bool} (independent : iIndepFun sample μ)
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (k : ℕ)
    (q : ℝ≥0∞) (qBound : q ≤ 1) (miss : ∀ i ∈ rows, μ (sample i ⁻¹' {false}) ≤ q) :
    μ {ω | k < maxClassCrossing (fun i ↦ sample i ω) rows vertices membership} ≤
      (vertices.card : ℝ≥0∞) ^ 2 * q ^ (k + 1) := by
  have same : {ω | k < maxClassCrossing (fun i ↦ sample i ω) rows vertices membership} =
      sampleHittingFailure sample rows vertices membership k := by
    ext ω
    exact (mem_sampleHittingFailure_iff_lt_maxClassCrossing sample rows vertices membership k ω).symm
  rw [same]
  exact measure_sampleHittingFailure_le independent rows vertices membership k q qBound miss

private theorem natCast_le_add_tsum (w k0 : ℕ) :
    (w : ℝ≥0∞) ≤ k0 + ∑' j : ℕ, if k0 + j < w then (1 : ℝ≥0∞) else 0 := by
  by_cases small : w ≤ k0
  · exact (Nat.cast_le.mpr small).trans le_self_add
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge small)
    have count : (d : ℝ≥0∞) ≤ ∑' j : ℕ, if k0 + j < k0 + d then (1 : ℝ≥0∞) else 0 := by
      calc
        (d : ℝ≥0∞) = ∑ j ∈ Finset.range d, if k0 + j < k0 + d then (1 : ℝ≥0∞) else 0 := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞)) (fun j hj ↦ by
            simp [Finset.mem_range.mp hj])]
          simp
        _ ≤ _ := ENNReal.sum_le_tsum _
    rw [Nat.cast_add]
    exact add_le_add le_rfl count

private theorem card_sq_mul_pow_le_one {c n : ℕ} (size : c ≤ n) {p : ℝ} (pPos : 0 < p)
    (pLe : p ≤ 1) :
    (c : ℝ) ^ 2 * (1 - p) ^ ⌈2 * Real.log n / p⌉₊ ≤ 1 := by
  rcases Nat.eq_zero_or_pos c with rfl | cPos
  · simp
  have nPos : (0 : ℝ) < n := by exact_mod_cast cPos.trans_le size
  have ceil : 2 * Real.log n ≤ ⌈2 * Real.log n / p⌉₊ * p := by
    have := Nat.le_ceil (2 * Real.log n / p)
    rwa [div_le_iff₀ pPos] at this
  have powLe : (1 - p) ^ ⌈2 * Real.log n / p⌉₊ ≤ Real.exp (-(⌈2 * Real.log n / p⌉₊ * p)) := by
    rw [neg_mul_eq_mul_neg, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith)
      (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)) _
  have expLe : Real.exp (-(⌈2 * Real.log n / p⌉₊ * p)) ≤ ((n : ℝ) ^ 2)⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((n : ℝ) ^ 2)⁻¹), Real.log_inv, Real.log_pow]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have cLe : (c : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have : (c : ℝ) ≤ n := by exact_mod_cast size
    gcongr
  calc
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
      gcongr
      exact powLe.trans expLe
    _ = 1 := mul_inv_cancel₀ (by positivity)

public theorem lintegral_maxClassCrossing_le {I X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {sample : I → Ω → Bool}
    (independent : iIndepFun sample μ) (meas : ∀ i, Measurable (sample i))
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool)
    (n : ℕ) (size : vertices.card ≤ n) (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i ∈ rows, μ (sample i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (maxClassCrossing (fun i ↦ sample i ω) rows vertices membership : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) := by
  set W := fun ω ↦ maxClassCrossing (fun i ↦ sample i ω) rows vertices membership with hW
  set k0 := ⌈2 * Real.log n / p⌉₊
  set q := ENNReal.ofReal (1 - p)
  set S := fun j : ℕ ↦ sampleHittingFailure sample rows vertices membership (k0 + j)
  have qLe : q ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have measS (j : ℕ) : MeasurableSet (S j) :=
    measurableSet_sampleHittingFailure meas rows vertices membership (k0 + j)
  have pointwise (ω : Ω) :
      (W ω : ℝ≥0∞) ≤ k0 + ∑' j : ℕ, (S j).indicator 1 ω := by
    refine (natCast_le_add_tsum (W ω) k0).trans (le_of_eq ?_)
    congr 1
    refine tsum_congr fun j ↦ ?_
    by_cases inside : ω ∈ S j
    · have lt := (mem_sampleHittingFailure_iff_lt_maxClassCrossing sample rows vertices membership
        (k0 + j) ω).mp inside
      simp [Set.indicator_of_mem inside, W, lt]
    · have notLt : ¬ k0 + j < W ω := fun lt ↦ inside
        ((mem_sampleHittingFailure_iff_lt_maxClassCrossing sample rows vertices membership
          (k0 + j) ω).mpr lt)
      simp [Set.indicator_of_notMem inside, notLt]
  have tail (j : ℕ) : μ (S j) ≤ (vertices.card : ℝ≥0∞) ^ 2 * q ^ k0 * q ^ j := by
    calc
      μ (S j) ≤ (vertices.card : ℝ≥0∞) ^ 2 * q ^ (k0 + j + 1) :=
        measure_sampleHittingFailure_le independent rows vertices membership (k0 + j) q qLe miss
      _ ≤ (vertices.card : ℝ≥0∞) ^ 2 * q ^ (k0 + j) :=
        mul_le_mul_right (pow_le_pow_right_of_le_one' qLe (Nat.le_succ _)) _
      _ = _ := by rw [pow_add, mul_assoc]
  have head : (vertices.card : ℝ≥0∞) ^ 2 * q ^ k0 ≤ 1 := by
    have real := card_sq_mul_pow_le_one size pPos pLe
    calc
      (vertices.card : ℝ≥0∞) ^ 2 * q ^ k0 =
          ENNReal.ofReal ((vertices.card : ℝ) ^ 2 * (1 - p) ^ k0) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by linarith),
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal real
      _ = 1 := ENNReal.ofReal_one
  have geometric : (1 - q)⁻¹ = ENNReal.ofReal (1 / p) := by
    have sub : 1 - q = ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - p)]
      congr 1
      ring
    rw [sub, one_div, ENNReal.ofReal_inv_of_pos pPos]
  have k0Le : (k0 : ℝ) ≤ 2 * Real.log n / p + 1 := by
    have nonneg : 0 ≤ 2 * Real.log n / p := by
      have := Real.log_natCast_nonneg n
      positivity
    exact (Nat.ceil_lt_add_one nonneg).le
  calc
    ∫⁻ ω, (W ω : ℝ≥0∞) ∂μ ≤ ∫⁻ ω, ((k0 : ℝ≥0∞) + ∑' j : ℕ, (S j).indicator 1 ω) ∂μ :=
      lintegral_mono pointwise
    _ = (k0 : ℝ≥0∞) + ∑' j : ℕ, μ (S j) := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum (fun j ↦ (measurable_one.indicator (measS j)).aemeasurable)]
      simp only [lintegral_indicator_one (measS _)]
    _ ≤ (k0 : ℝ≥0∞) + ∑' j : ℕ, (vertices.card : ℝ≥0∞) ^ 2 * q ^ k0 * q ^ j := by
      gcongr with j
      exact tail j
    _ = (k0 : ℝ≥0∞) + (vertices.card : ℝ≥0∞) ^ 2 * q ^ k0 * (1 - q)⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ (k0 : ℝ≥0∞) + 1 * ENNReal.ofReal (1 / p) := by
      rw [geometric]
      gcongr
    _ = ENNReal.ofReal ((k0 : ℝ) + 1 / p) := by
      rw [one_mul, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) := by
      apply ENNReal.ofReal_le_ofReal
      rw [add_div]
      linarith

public theorem lintegral_viewMaxCrossing_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (raw : Fin m → Ω → Bool) (row : Fin m → Fin n → Bool) (view : RoundPathView)
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i ∈ viewRows tag view, μ (raw i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (maxClassCrossing (fun i ↦ raw i ω) (viewRows tag view) Finset.univ row : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) :=
  lintegral_maxClassCrossing_le independent meas (viewRows tag view) Finset.univ row n
    (by simp) p pPos pLe miss

#print axioms mem_sampleHittingFailure_iff_lt_maxClassCrossing
#print axioms measure_maxClassCrossing_gt_le
#print axioms lintegral_maxClassCrossing_le
#print axioms lintegral_viewMaxCrossing_le

end BaselineAudit
