module

public import SampleHittingAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public def scheduledHittingFailure {F I X Ω : Type*}
    (schedule : Finset F) (sample : F → I → Ω → Bool)
    (rows : F → Finset I) (vertices : F → Finset X) (membership : F → I → X → Bool)
    (limit : F → ℕ) : Set Ω :=
  ⋃ family ∈ schedule,
    sampleHittingFailure (sample family) (rows family) (vertices family) (membership family) (limit family)

public theorem measurableSet_scheduledHittingFailure {F I X Ω : Type*} [MeasurableSpace Ω]
    (schedule : Finset F) (sample : F → I → Ω → Bool)
    (rows : F → Finset I) (vertices : F → Finset X) (membership : F → I → X → Bool)
    (limit : F → ℕ) (meas : ∀ f ∈ schedule, ∀ i, Measurable (sample f i)) :
    MeasurableSet (scheduledHittingFailure schedule sample rows vertices membership limit) := by
  unfold scheduledHittingFailure
  exact schedule.measurableSet_biUnion fun f hf ↦
    measurableSet_sampleHittingFailure (meas f hf) _ _ _ _

public theorem hitting_of_not_scheduledFailure {F I X Ω : Type*}
    {schedule : Finset F} {sample : F → I → Ω → Bool}
    {rows : F → Finset I} {vertices : F → Finset X} {membership : F → I → X → Bool}
    {limit : F → ℕ} {ω : Ω}
    (good : ω ∉ scheduledHittingFailure schedule sample rows vertices membership limit)
    {f : F} (hf : f ∈ schedule) :
    ω ∉ sampleHittingFailure (sample f) (rows f) (vertices f) (membership f) (limit f) :=
  fun failed ↦ good (Set.mem_iUnion₂.mpr ⟨f, hf, failed⟩)

public theorem measure_scheduledHittingFailure_le {F I X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (schedule : Finset F) (sample : F → I → Ω → Bool)
    (rows : F → Finset I) (vertices : F → Finset X) (membership : F → I → X → Bool)
    (limit : F → ℕ) (p : F → ℝ)
    (independent : ∀ f ∈ schedule, iIndepFun (sample f) μ)
    (nonneg : ∀ f ∈ schedule, 0 ≤ p f)
    (miss : ∀ f ∈ schedule, ∀ i ∈ rows f, μ (sample f i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p f)) :
    μ (scheduledHittingFailure schedule sample rows vertices membership limit) ≤
      ∑ f ∈ schedule, ((vertices f).card : ℝ≥0∞) ^ 2 *
        ENNReal.ofReal (Real.exp ((limit f + 1 : ℕ) * -(p f))) := by
  unfold scheduledHittingFailure
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun f hf ↦ ?_)
  exact measure_sampleHittingFailure_exp (independent f hf) (rows f) (vertices f)
    (membership f) (limit f) (p f) (nonneg f hf) (miss f hf)

private theorem schedule_exponential_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {loss exponent : ℝ} (threshold : Real.log m + 2 * Real.log n + loss ≤ exponent) :
    (m : ℝ≥0∞) * (n : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.exp (-exponent)) ≤
      ENNReal.ofReal (Real.exp (-loss)) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have factor : (m : ℝ) * (n : ℝ) ^ 2 = Real.exp (Real.log m + 2 * Real.log n) := by
    rw [Real.exp_add, Real.exp_log hmR, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hnR]
  calc
    _ = ENNReal.ofReal ((m : ℝ) * (n : ℝ) ^ 2 * Real.exp (-exponent)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ) * (n : ℝ) ^ 2),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (m : ℝ)), ENNReal.ofReal_pow (by positivity : 0 ≤ (n : ℝ))]
      simp
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [factor, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

public theorem measure_scheduledHittingFailure_exp {F I X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (schedule : Finset F) (sample : F → I → Ω → Bool)
    (rows : F → Finset I) (vertices : F → Finset X) (membership : F → I → X → Bool)
    (limit n : ℕ) (p loss : ℝ) (hn : 0 < n)
    (size : ∀ f ∈ schedule, (vertices f).card ≤ n)
    (independent : ∀ f ∈ schedule, iIndepFun (sample f) μ) (nonneg : 0 ≤ p)
    (miss : ∀ f ∈ schedule, ∀ i ∈ rows f, μ (sample f i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p))
    (threshold : Real.log schedule.card + 2 * Real.log n + loss ≤ (limit + 1 : ℕ) * p) :
    μ (scheduledHittingFailure schedule sample rows vertices membership (fun _ ↦ limit)) ≤
      ENNReal.ofReal (Real.exp (-loss)) := by
  by_cases empty : schedule = ∅
  · simp [empty, scheduledHittingFailure]
  · have hm : 0 < schedule.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    calc
      _ ≤ ∑ f ∈ schedule, ((vertices f).card : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (Real.exp ((limit + 1 : ℕ) * -p)) :=
        measure_scheduledHittingFailure_le schedule sample rows vertices membership
          (fun _ ↦ limit) (fun _ ↦ p) independent (fun _ _ ↦ nonneg) miss
      _ ≤ ∑ _f ∈ schedule, (n : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (Real.exp ((limit + 1 : ℕ) * -p)) := by
        apply Finset.sum_le_sum
        intro f hf
        gcongr
        exact_mod_cast size f hf
      _ = (schedule.card : ℝ≥0∞) * (n : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (Real.exp (-(((limit + 1 : ℕ) : ℝ) * p))) := by
        simp [nsmul_eq_mul, mul_assoc]
      _ ≤ _ := schedule_exponential_le hm hn threshold

public theorem scheduledHittingLimit_sufficient (families n : ℕ) (p loss : ℝ) (positive : 0 < p) :
    let target := Real.log families + 2 * Real.log n + loss
    let limit := ⌈target / p⌉₊
    target ≤ ((limit + 1 : ℕ) : ℝ) * p := by
  dsimp only
  apply (div_le_iff₀ positive).mp
  exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)

@[expose] public def scheduledRatioLimit (families n numerator denominator loss : ℕ) : ℕ :=
  denominator * (Nat.clog 2 families + 2 * Nat.clog 2 n + loss) / numerator

private theorem log_le_clog_two (k : ℕ) (positive : 0 < k) :
    Real.log k ≤ (Nat.clog 2 k : ℝ) := by
  have bound : (k : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 k := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) k
  have before := Real.log_le_log (by exact_mod_cast positive) bound
  rw [Real.log_pow] at before
  have two : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  exact before.trans (by simpa using mul_le_mul_of_nonneg_left two (by positivity : 0 ≤ (Nat.clog 2 k : ℝ)))

public theorem scheduledRatioLimit_sufficient {families n numerator denominator : ℕ}
    (loss : ℕ) (familiesPos : 0 < families) (nPos : 0 < n)
    (numPos : 0 < numerator) (denPos : 0 < denominator) :
    Real.log families + 2 * Real.log n + loss ≤
      ((scheduledRatioLimit families n numerator denominator loss + 1 : ℕ) : ℝ) *
        ((numerator : ℝ) / denominator) := by
  let charge := Nat.clog 2 families + 2 * Nat.clog 2 n + loss
  have logarithms : Real.log families + 2 * Real.log n + loss ≤ (charge : ℝ) := by
    simp only [charge, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [log_le_clog_two families familiesPos, log_le_clog_two n nPos]
  have rem := Nat.mod_add_div (denominator * charge) numerator
  have modLt := Nat.mod_lt (denominator * charge) numPos
  have arithmetic : denominator * charge ≤
      (scheduledRatioLimit families n numerator denominator loss + 1) * numerator := by
    unfold scheduledRatioLimit
    change denominator * charge ≤ (denominator * charge / numerator + 1) * numerator
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (_ / numerator) numerator]
    omega
  have denR : 0 < (denominator : ℝ) := by exact_mod_cast denPos
  have arithR : (denominator : ℝ) * charge ≤
      ((scheduledRatioLimit families n numerator denominator loss + 1 : ℕ) : ℝ) * numerator := by
    exact_mod_cast arithmetic
  have div : (charge : ℝ) ≤
      ((scheduledRatioLimit families n numerator denominator loss + 1 : ℕ) : ℝ) * numerator /
        denominator :=
    (le_div_iff₀ denR).mpr (by simpa only [mul_comm (charge : ℝ)] using arithR)
  exact logarithms.trans (by simpa only [mul_div_assoc] using div)

#print axioms measurableSet_scheduledHittingFailure
#print axioms hitting_of_not_scheduledFailure
#print axioms measure_scheduledHittingFailure_le
#print axioms measure_scheduledHittingFailure_exp
#print axioms scheduledHittingLimit_sufficient
#print axioms scheduledRatioLimit_sufficient

end BaselineAudit
