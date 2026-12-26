module

public import Section74RoundBudgetAudit
public import Section74CentersAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public def viewCrossing {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (view : RoundPathView) : ℕ :=
  maxClassCrossing draw (viewRows tag view) Finset.univ row

@[expose] public def roundLegBudget {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (step : RoundConversion)
    (view : RoundPathView) : ℕ :=
  roundViewRunBudget tag draw view n (viewCrossing tag draw row view) +
    n * viewCrossing tag draw row step.coarseView

@[expose] public def roundLegBudgetSum {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ) : ℕ :=
  ((roundConversionList last).map fun step ↦
    roundLegBudget tag draw row step step.views.1 +
      roundLegBudget tag draw row step step.views.2).sum

@[expose] public def roundLegChargeSum {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ) : ℕ :=
  ((roundConversionList last).map fun step ↦
    2 * (n * viewCrossing tag draw row step.coarseView)).sum

public theorem legCosts_le_roundLegBudgetSum {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ)
    (records charge : RoundConversion → Bool → ℕ)
    (recordsFirst : ∀ step ∈ roundConversionList last,
      records step false ≤ roundViewRunBudget tag draw step.views.1 n
        (viewCrossing tag draw row step.views.1))
    (recordsSecond : ∀ step ∈ roundConversionList last,
      records step true ≤ roundViewRunBudget tag draw step.views.2 n
        (viewCrossing tag draw row step.views.2))
    (chargeLe : ∀ step ∈ roundConversionList last, ∀ b,
      charge step b ≤ n * viewCrossing tag draw row step.coarseView) :
    ((roundConversionList last).map fun step ↦
        (records step false + charge step false) + (records step true + charge step true)).sum ≤
      roundLegBudgetSum tag draw row last := by
  unfold roundLegBudgetSum roundLegBudget
  apply List.sum_le_sum
  intro step listed
  have := recordsFirst step listed
  have := recordsSecond step listed
  have := chargeLe step listed false
  have := chargeLe step listed true
  omega

public theorem legCharges_le_roundLegChargeSum {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last : ℕ)
    (charge : RoundConversion → Bool → ℕ)
    (chargeLe : ∀ step ∈ roundConversionList last, ∀ b,
      charge step b ≤ n * viewCrossing tag draw row step.coarseView) :
    ((roundConversionList last).map fun step ↦ charge step false + charge step true).sum ≤
      roundLegChargeSum tag draw row last := by
  unfold roundLegChargeSum
  apply List.sum_le_sum
  intro step listed
  have := chargeLe step listed false
  have := chargeLe step listed true
  omega

public theorem roundConversionList_legs (last : ℕ) :
    2 * (roundConversionList last).length = 10 * last + 4 := by
  rw [roundConversionList_length]
  ring

#print axioms legCosts_le_roundLegBudgetSum
#print axioms legCharges_le_roundLegChargeSum
#print axioms roundConversionList_legs

private theorem measurable_ofDraw' {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {raw : Fin m → Ω → Bool} (meas : ∀ i, Measurable (raw i)) (F : (Fin m → Bool) → ℝ≥0∞) :
    Measurable fun ω ↦ F (fun i ↦ raw i ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

private theorem lintegral_list_sum_le {α Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L : List α) (G : α → Ω → ℝ≥0∞) (meas : ∀ a ∈ L, Measurable (G a)) (B : ℝ≥0∞)
    (bound : ∀ a ∈ L, ∫⁻ ω, G a ω ∂μ ≤ B) :
    ∫⁻ ω, (L.map fun a ↦ G a ω).sum ∂μ ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    rw [lintegral_add_left (meas a (by simp))]
    have h1 := bound a (by simp)
    have h2 := ih (fun b hb ↦ meas b (by simp [hb])) (fun b hb ↦ bound b (by simp [hb]))
    calc
      _ ≤ B + L.length * B := add_le_add h1 h2
      _ = (L.length + 1) * B := by ring

public theorem lintegral_roundLegBudget_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (bounded : ∀ f, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n)
    (row : Fin m → Fin n → Bool) (step : RoundConversion) (view : RoundPathView)
    {raw : Fin m → Ω → Bool} (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (roundLegBudget tag (fun i ↦ raw i ω) row step view : ℝ≥0∞) ∂μ ≤
      75 * n * (ENNReal.ofReal (3 * n * p) + 8) ^ 8 +
        n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) +
        n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) := by
  have measRun := measurable_ofDraw' meas fun d ↦
    (roundViewRunBudget tag d view n (viewCrossing tag d row view) : ℝ≥0∞)
  have measW := measurable_ofDraw' meas fun d ↦ (viewCrossing tag d row step.coarseView : ℝ≥0∞)
  have run := lintegral_roundViewRunBudget_le tag bounded row view independent meas p pPos pLe miss
  have cross := lintegral_viewMaxCrossing_le tag raw row step.coarseView independent meas p pPos
    pLe (fun i _ ↦ (miss i).le)
  unfold roundLegBudget
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [lintegral_add_left measRun, lintegral_const_mul _ measW]
  exact add_le_add run (by gcongr; exact cross)

public theorem lintegral_roundLegBudgetSum_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (bounded : ∀ f, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n)
    (row : Fin m → Fin n → Bool) (last : ℕ) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (roundLegBudgetSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) ∂μ ≤
      ((10 * last + 4 : ℕ) : ℝ≥0∞) * (75 * n * (ENNReal.ofReal (3 * n * p) + 8) ^ 8 +
        n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) +
        n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1)) := by
  set B := 75 * n * (ENNReal.ofReal (3 * n * p) + 8) ^ 8 +
    n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) +
    n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1)
  have leg (step : RoundConversion) (view : RoundPathView) :=
    lintegral_roundLegBudget_le tag bounded row step view independent meas p pPos pLe miss
  have measLeg (step : RoundConversion) (view : RoundPathView) := measurable_ofDraw' meas
    fun d ↦ (roundLegBudget tag d row step view : ℝ≥0∞)
  have cast (ω : Ω) : (roundLegBudgetSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) =
      ((roundConversionList last).map fun step ↦
        (roundLegBudget tag (fun i ↦ raw i ω) row step step.views.1 : ℝ≥0∞) +
          roundLegBudget tag (fun i ↦ raw i ω) row step step.views.2).sum := by
    unfold roundLegBudgetSum
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro step _
    simp
  simp_rw [cast]
  refine (lintegral_list_sum_le (roundConversionList last) _
    (fun step _ ↦ (measLeg step step.views.1).add (measLeg step step.views.2)) (B + B)
    (fun step _ ↦ ?_)).trans (le_of_eq ?_)
  · simp only [Pi.add_apply]
    rw [lintegral_add_left (measLeg step step.views.1)]
    exact add_le_add (leg step step.views.1) (leg step step.views.2)
  · rw [roundConversionList_length]
    push_cast
    ring

public theorem lintegral_roundLegChargeSum_le {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (row : Fin m → Fin n → Bool) (last : ℕ) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p)) :
    ∫⁻ ω, (roundLegChargeSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) ∂μ ≤
      ((10 * last + 4 : ℕ) : ℝ≥0∞) * (n * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1)) := by
  have measW (view : RoundPathView) := measurable_ofDraw' meas
    fun d ↦ (viewCrossing tag d row view : ℝ≥0∞)
  have cast (ω : Ω) : (roundLegChargeSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) =
      ((roundConversionList last).map fun step ↦
        (2 * n : ℝ≥0∞) * viewCrossing tag (fun i ↦ raw i ω) row step.coarseView).sum := by
    unfold roundLegChargeSum
    rw [Nat.cast_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro step _
    simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
    ring
  simp_rw [cast]
  refine (lintegral_list_sum_le (roundConversionList last) _
    (fun step _ ↦ (measW step.coarseView).const_mul _)
    ((2 * n : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.log n + 1) / p + 1))
    (fun step _ ↦ ?_)).trans (le_of_eq ?_)
  · rw [lintegral_const_mul _ (measW step.coarseView)]
    exact mul_le_mul_right (lintegral_viewMaxCrossing_le tag raw row step.coarseView independent
      meas p pPos pLe (fun i _ ↦ miss i)) _
  · rw [roundConversionList_length]
    push_cast
    ring

#print axioms lintegral_roundLegBudget_le
#print axioms lintegral_roundLegBudgetSum_le
#print axioms lintegral_roundLegChargeSum_le

private theorem cross_rho_eq {n : ℕ} {ρ : ℝ} (ρPos : 0 < ρ) (ρLe : ρ ≤ n) :
    (n : ℝ≥0∞) * ENNReal.ofReal ((2 * Real.log n + 1) / (ρ / n) + 1) =
      ENNReal.ofReal (n * ((n / ρ) * (2 * Real.log n + 1) + 1)) := by
  have nPos : (0 : ℝ) < n := ρPos.trans_le ρLe
  have crossEq : (2 * Real.log n + 1) / (ρ / n) + 1 = (n / ρ) * (2 * Real.log n + 1) + 1 := by
    field_simp
  have logNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [crossEq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

private theorem run_rho_eq {n : ℕ} {ρ : ℝ} (ρPos : 0 < ρ) (ρLe : ρ ≤ n) :
    75 * (n : ℝ≥0∞) * (ENNReal.ofReal (3 * n * (ρ / n)) + 8) ^ 8 =
      ENNReal.ofReal (75 * n * (3 * ρ + 8) ^ 8) := by
  have nPos : (0 : ℝ) < n := ρPos.trans_le ρLe
  have sizeEq : 3 * (n : ℝ) * (ρ / n) = 3 * ρ := by field_simp
  rw [sizeEq, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_add (by positivity) (by norm_num),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]

public theorem lintegral_roundLegBudgetSum_le_rho {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (bounded : ∀ f, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n)
    (row : Fin m → Fin n → Bool) (last : ℕ) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) :
    ∫⁻ ω, (roundLegBudgetSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * last + 4) *
        (75 * n * (3 * ρ + 8) ^ 8 + 2 * (n * ((n / ρ) * (2 * Real.log n + 1) + 1)))) := by
  have nPos : (0 : ℝ) < n := ρPos.trans_le ρLe
  have pPos : 0 < ρ / n := div_pos ρPos nPos
  have pLe : ρ / n ≤ 1 := (div_le_one nPos).mpr ρLe
  refine (lintegral_roundLegBudgetSum_le tag bounded row last independent meas (ρ / n) pPos pLe
    miss).trans (le_of_eq ?_)
  have logNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [run_rho_eq ρPos ρLe, cross_rho_eq ρPos ρLe,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

public theorem lintegral_roundLegChargeSum_le_rho {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (tag : Fin m → RoundRowFamily)
    (row : Fin m → Fin n → Bool) (last : ℕ) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - ρ / n)) :
    ∫⁻ ω, (roundLegChargeSum tag (fun i ↦ raw i ω) row last : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * last + 4) * (n * ((n / ρ) * (2 * Real.log n + 1) + 1))) := by
  have nPos : (0 : ℝ) < n := ρPos.trans_le ρLe
  have pPos : 0 < ρ / n := div_pos ρPos nPos
  have pLe : ρ / n ≤ 1 := (div_le_one nPos).mpr ρLe
  refine (lintegral_roundLegChargeSum_le tag row last independent meas (ρ / n) pPos pLe
    miss).trans (le_of_eq ?_)
  have logNonneg : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  rw [cross_rho_eq ρPos ρLe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  ring

#print axioms lintegral_roundLegBudgetSum_le_rho
#print axioms lintegral_roundLegChargeSum_le_rho

public theorem lintegral_roundTableLegBudget_le {rounds σ n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool) :
    ∫⁻ ω, (roundLegBudgetSum (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω) row σ :
        ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * σ + 4) *
        (75 * n * (3 * ρ + 8) ^ 8 + 2 * (n * ((n / ρ) * (2 * Real.log n + 1) + 1)))) :=
  lintegral_roundLegBudgetSum_le_rho (roundTag σ n) (roundTag_card_le σ n) row σ
    (iIndepFun_reindex independent (roundTableIndex_injective j))
    (fun i ↦ meas (roundTableIndex j i)) ρ ρPos ρLe (fun i ↦ miss (roundTableIndex j i))

public theorem lintegral_roundTableLegCharge_le {rounds σ n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) ≤ ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool) :
    ∫⁻ ω, (roundLegChargeSum (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω) row σ :
        ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * σ + 4) * (n * ((n / ρ) * (2 * Real.log n + 1) + 1))) :=
  lintegral_roundLegChargeSum_le_rho (roundTag σ n) row σ
    (iIndepFun_reindex independent (roundTableIndex_injective j))
    (fun i ↦ meas (roundTableIndex j i)) ρ ρPos ρLe (fun i ↦ miss (roundTableIndex j i))

public theorem unitThreshold_roundTableLegBudget {rounds σ n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) :
    (∀ ω, RoundConversionOrdersFitPerView (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
        (roundCenter σ n i) x) σ
      (fun view ↦ viewCrossing (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω)
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
          (roundCenter σ n i) x) view)) ∧
    ∫⁻ ω, (roundLegBudgetSum (roundTag σ n) (fun i ↦ raw (roundTableIndex j i) ω)
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
          (roundCenter σ n i) x) σ : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * σ + 4) *
        (75 * n * (3 * ρ + 8) ^ 8 + 2 * (n * ((n / ρ) * (2 * Real.log n + 1) + 1)))) :=
  ⟨fun ω ↦ unitThreshold_roundConversionOrdersFitPerView_maxCrossing point kind r (roundTag σ n)
      (roundCenter σ n) (fun i ↦ raw (roundTableIndex j i) ω) σ,
    lintegral_roundTableLegBudget_le independent meas ρ ρPos ρLe miss j _⟩

#print axioms lintegral_roundTableLegBudget_le
#print axioms lintegral_roundTableLegCharge_le
#print axioms unitThreshold_roundTableLegBudget

end BaselineAudit
