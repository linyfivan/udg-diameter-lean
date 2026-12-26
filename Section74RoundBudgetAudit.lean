module

public import Section74RoundProjAudit
public import SampleMomentAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public def roundBudgetSum {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ) : ℕ :=
  ∑ view ∈ roundViews last,
    roundViewRunBudget tag draw view n (maxClassCrossing draw (viewRows tag view) Finset.univ row)

public theorem viewSample_card_eq_eventCount {m : ℕ} {Ω : Type*} (tag : Fin m → RoundRowFamily)
    (raw : Fin m → Ω → Bool) (view : RoundPathView) (ω : Ω) :
    (Finset.univ.filter (fun i ↦ viewSample tag (fun i ↦ raw i ω) view i = true)).card =
      eventCount (viewRows tag view) (fun i ↦ raw i ⁻¹' {true}) ω := by
  have same : Finset.univ.filter (fun i ↦ viewSample tag (fun i ↦ raw i ω) view i = true) =
      (viewRows tag view).filter (fun i ↦ raw i ω = true) := by
    ext i
    simp [viewSample, viewRows]
  rw [same, Finset.card_filter]
  unfold eventCount
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : raw i ω = true <;> simp [h]

private theorem measurable_ofDraw {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {raw : Fin m → Ω → Bool} (meas : ∀ i, Measurable (raw i)) (F : (Fin m → Bool) → ℝ≥0∞) :
    Measurable fun ω ↦ F (fun i ↦ raw i ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

private theorem measure_hit_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {b : Ω → Bool} (meas : Measurable b) {p : ℝ} (pLe : p ≤ 1)
    (miss : μ (b ⁻¹' {false}) = ENNReal.ofReal (1 - p)) :
    μ (b ⁻¹' {true}) = ENNReal.ofReal p := by
  have compl : b ⁻¹' {true} = (b ⁻¹' {false})ᶜ := by
    ext ω
    simp
  rw [compl, prob_compl_eq_one_sub (meas (measurableSet_singleton false)), miss,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - p)]
  congr 1
  ring

private theorem iIndepSet_hit {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {raw : Fin m → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ i, Measurable (raw i)) :
    iIndepSet (fun i ↦ raw i ⁻¹' {true}) μ := by
  rw [iIndepSet_iff_meas_biInter fun i ↦ meas i (measurableSet_singleton true)]
  intro S
  exact independent.measure_inter_preimage_eq_mul S
    (sets := fun _ ↦ {true}) fun _ _ ↦ measurableSet_singleton true

public theorem lintegral_roundViewRunBudget_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (bounded : ∀ f, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n)
    (row : Fin m → Fin n → Bool) (view : RoundPathView) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (roundViewRunBudget tag (fun i ↦ raw i ω) view n
        (maxClassCrossing (fun i ↦ raw i ω) (viewRows tag view) Finset.univ row) : ℝ≥0∞) ∂μ ≤
      75 * n * (ENNReal.ofReal (3 * n * p) + 8) ^ 8 +
        n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) := by
  set rows := viewRows tag view
  set A : Fin m → Set Ω := fun i ↦ raw i ⁻¹' {true}
  have measA (i : Fin m) : MeasurableSet (A i) := meas i (measurableSet_singleton true)
  set S : Ω → ℕ := eventCount rows A
  set W : Ω → ℕ := fun ω ↦ maxClassCrossing (fun i ↦ raw i ω) rows Finset.univ row
  have rowsLe : rows.card ≤ 3 * n := viewRows_card_le tag view n (fun f _ ↦ bounded f)
  have pointwise (ω : Ω) :
      (roundViewRunBudget tag (fun i ↦ raw i ω) view n (W ω) : ℝ≥0∞) =
        (25 * rows.card : ℝ≥0∞) * ((S ω : ℝ≥0∞) + 1) ^ 8 + n * (W ω : ℝ≥0∞) := by
    unfold roundViewRunBudget
    rw [viewSample_card_eq_eventCount tag raw view ω]
    push_cast
    ring
  have measS : Measurable fun ω ↦ ((S ω : ℝ≥0∞) + 1) ^ 8 :=
    ((measurable_from_nat.comp (measurable_eventCount rows measA)).add_const 1).pow_const 8
  have measW : Measurable fun ω ↦ (W ω : ℝ≥0∞) :=
    measurable_ofDraw meas fun d ↦ (maxClassCrossing d rows Finset.univ row : ℝ≥0∞)
  have mean : ∑ i ∈ rows, μ (A i) ≤ ENNReal.ofReal (3 * n * p) := by
    calc
      ∑ i ∈ rows, μ (A i) = rows.card * ENNReal.ofReal p := by
        rw [Finset.sum_congr rfl fun i _ ↦ measure_hit_eq (meas i) pLe (miss i)]
        simp
      _ ≤ ((3 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal p := by
        gcongr
      _ = ENNReal.ofReal (3 * n * p) := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← ENNReal.ofReal_natCast]
        push_cast
        rfl
  have moment : ∫⁻ ω, ((S ω : ℝ≥0∞) + 1) ^ 8 ∂μ ≤ (ENNReal.ofReal (3 * n * p) + 8) ^ 8 :=
    (lintegral_eventCount_succ_pow_eight_le_pow measA (iIndepSet_hit independent meas)).trans
      (by gcongr)
  have crossing : ∫⁻ ω, (W ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) :=
    lintegral_viewMaxCrossing_le tag raw row view independent meas p pPos pLe
      (fun i _ ↦ (miss i).le)
  have coeff : (25 * rows.card : ℝ≥0∞) ≤ 75 * n := by
    have : ((25 * rows.card : ℕ) : ℝ≥0∞) ≤ ((75 * n : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega : 25 * rows.card ≤ 75 * n)
    simpa using this
  calc
    _ = ∫⁻ ω, ((25 * rows.card : ℝ≥0∞) * ((S ω : ℝ≥0∞) + 1) ^ 8 + n * (W ω : ℝ≥0∞)) ∂μ :=
      lintegral_congr fun ω ↦ pointwise ω
    _ = (25 * rows.card : ℝ≥0∞) * ∫⁻ ω, ((S ω : ℝ≥0∞) + 1) ^ 8 ∂μ +
          n * ∫⁻ ω, (W ω : ℝ≥0∞) ∂μ := by
      rw [lintegral_add_left (measS.const_mul _), lintegral_const_mul _ measS,
        lintegral_const_mul _ measW]
    _ ≤ _ := by
      gcongr

public theorem lintegral_roundBudgetSum_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (bounded : ∀ f, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n)
    (row : Fin m → Fin n → Bool) (last : ℕ) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (roundBudgetSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) ∂μ ≤
      ((4 * last + 3 : ℕ) : ℝ≥0∞) * (75 * n * (ENNReal.ofReal (3 * n * p) + 8) ^ 8 +
        n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1)) := by
  set B := 75 * n * (ENNReal.ofReal (3 * n * p) + 8) ^ 8 +
    n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1)
  unfold roundBudgetSum
  simp_rw [Nat.cast_sum]
  rw [lintegral_finsetSum _ fun view _ ↦ measurable_ofDraw meas fun d ↦
    (roundViewRunBudget tag d view n (maxClassCrossing d (viewRows tag view) Finset.univ row) :
      ℝ≥0∞)]
  calc
    _ ≤ ∑ _view ∈ roundViews last, B := Finset.sum_le_sum fun view _ ↦
          lintegral_roundViewRunBudget_le tag bounded row view independent meas p pPos pLe miss
    _ = ((roundViews last).card : ℝ≥0∞) * B := by simp
    _ ≤ _ := by
      gcongr
      exact_mod_cast roundViews_card_le last

public theorem lintegral_roundBudgetSum_le_rho {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (bounded : ∀ f, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n)
    (row : Fin m → Fin n → Bool) (last : ℕ) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) :
    ∫⁻ ω, (roundBudgetSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((4 * last + 3) *
        (75 * n * (3 * ρ + 8) ^ 8 + n * ((n / ρ) * (2 * Real.log n + 1) + 1))) := by
  have nPos : (0 : ℝ) < n := ρPos.trans_le ρLe
  have pPos : 0 < ρ / n := div_pos ρPos nPos
  have pLe : ρ / n ≤ 1 := (div_le_one nPos).mpr ρLe
  refine (lintegral_roundBudgetSum_le tag bounded row last independent meas (ρ / n) pPos pLe
    miss).trans (le_of_eq ?_)
  have sizeEq : 3 * (n : ℝ) * (ρ / n) = 3 * ρ := by field_simp
  have crossEq : (2 * Real.log n + 1) / (ρ / n) + 1 = (n / ρ) * (2 * Real.log n + 1) + 1 := by
    field_simp
  have logNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have crossNonneg : 0 ≤ (n / ρ) * (2 * Real.log n + 1) + 1 := by positivity
  rw [sizeEq, crossEq,
    ENNReal.ofReal_mul (p := 4 * (last : ℝ) + 3) (by positivity),
    ENNReal.ofReal_add (p := 75 * (n : ℝ) * (3 * ρ + 8) ^ 8) (by positivity) (by positivity)]
  have e1 : ENNReal.ofReal (3 * ρ) + 8 = ENNReal.ofReal (3 * ρ + 8) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_ofNat]
  have e2 : (75 : ℝ≥0∞) * n * ENNReal.ofReal (3 * ρ + 8) ^ 8 =
      ENNReal.ofReal (75 * n * (3 * ρ + 8) ^ 8) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have e3 : (n : ℝ≥0∞) * ENNReal.ofReal ((n / ρ) * (2 * Real.log n + 1) + 1) =
      ENNReal.ofReal (n * ((n / ρ) * (2 * Real.log n + 1) + 1)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have e4 : ((4 * last + 3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (4 * (last : ℝ) + 3) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3, e4]

public theorem lintegral_roundTableBudget_le {rounds σ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool) (last : ℕ) :
    ∫⁻ ω, (roundBudgetSum (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω) row last :
        ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((4 * last + 3) *
        (75 * n * (3 * ρ + 8) ^ 8 + n * ((n / ρ) * (2 * Real.log n + 1) + 1))) :=
  lintegral_roundBudgetSum_le_rho (roundTag σ n) (roundTag_card_le σ n) row last
    (iIndepFun_reindex independent (roundTableIndex_injective j))
    (fun i ↦ meas (roundTableIndex j i)) ρ ρPos ρLe (fun i ↦ miss (roundTableIndex j i))

public theorem unitThreshold_roundTableBudget {rounds σ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (last : ℕ) :
    (∀ ω, RoundConversionOrdersFitPerView (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
        (roundCenter σ n i) x) last
      (fun view ↦ maxClassCrossing (fun i ↦ raw (roundTableIndex j i) ω)
        (viewRows (roundTag σ n) view) Finset.univ
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
          (roundCenter σ n i) x))) ∧
    ∫⁻ ω, (roundBudgetSum (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω)
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
          (roundCenter σ n i) x) last : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((4 * last + 3) *
        (75 * n * (3 * ρ + 8) ^ 8 + n * ((n / ρ) * (2 * Real.log n + 1) + 1))) :=
  ⟨fun ω ↦ unitThreshold_roundConversionOrdersFitPerView_maxCrossing point kind r (roundTag σ n)
      (roundCenter σ n) (fun i ↦ raw (roundTableIndex j i) ω) last,
    lintegral_roundTableBudget_le independent meas ρ ρPos ρLe miss j _ last⟩

#print axioms viewSample_card_eq_eventCount
#print axioms lintegral_roundViewRunBudget_le
#print axioms lintegral_roundBudgetSum_le
#print axioms lintegral_roundBudgetSum_le_rho
#print axioms lintegral_roundTableBudget_le
#print axioms unitThreshold_roundTableBudget

end BaselineAudit
