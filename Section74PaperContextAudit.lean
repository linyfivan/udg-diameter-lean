module

public import Section74ContextAudit
public import Section74LegBudgetAudit
public import TypeIndexAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Section74Context

variable {n : ℕ}

@[expose] public noncomputable def ofPoints (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    Section74Context n where
  point := point
  kind := pointKind point
  σ := 36
  sigmaPos := by norm_num
  cover := pointKind_lt point
  E := E
  Δ := Δ

public theorem ofPoints_eq_paper (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    ofPoints point E Δ = paper point (pointKind point) (pointKind_lt point) E Δ :=
  rfl

public theorem ofPoints_sigma (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    (ofPoints point E Δ).σ = 36 :=
  rfl

public theorem ofPoints_last (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    (ofPoints point E Δ).last = 36 :=
  rfl

public theorem ofPoints_kind (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    (ofPoints point E Δ).kind = pointKind point :=
  rfl

public theorem ofPoints_graph (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    (ofPoints point E Δ).graph = thresholdGraph point 1 :=
  rfl

public theorem ofPoints_fields (point : Fin n → ℝ × ℝ) (E Δ : ℕ) :
    (ofPoints point E Δ).point = point ∧ (ofPoints point E Δ).E = E ∧
      (ofPoints point E Δ).Δ = Δ ∧ (ofPoints point E Δ).rounds = 5 * Δ + 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

#print axioms ofPoints_eq_paper
#print axioms ofPoints_sigma
#print axioms ofPoints_last
#print axioms ofPoints_kind
#print axioms ofPoints_graph
#print axioms ofPoints_fields

public theorem ofPoints_typedClass (point : Fin n → ℝ × ℝ) (E Δ : ℕ) (k : Fin 36) :
    {v | (ofPoints point E Δ).kind v + 1 = k.val + 1} =
      {v | halfUnitPointType (point v) = typeOfIndex k} :=
  pointKind_typedClass point k

public theorem ofPoints_typedClass_out (point : Fin n → ℝ × ℝ) (E Δ : ℕ) {t : ℕ}
    (out : t = 0 ∨ (ofPoints point E Δ).σ < t) :
    {v | (ofPoints point E Δ).kind v + 1 = t} = ∅ :=
  pointKind_typedClass_out point out

public theorem ofPoints_roundBallRow_typed (point : Fin n → ℝ × ℝ) (E Δ : ℕ) (k : Fin 36)
    (r : ℤ) (s : Fin n) :
    roundBallRow (ofPoints point E Δ).graph (ofPoints point E Δ).kind r (.typed (k.val + 1)) s =
      signedTypedBall (thresholdGraph point 1)
        {v | halfUnitPointType (point v) = typeOfIndex k} r s := by
  simp only [roundBallRow]
  rw [ofPoints_typedClass]
  rfl

#print axioms ofPoints_typedClass
#print axioms ofPoints_typedClass_out
#print axioms ofPoints_roundBallRow_typed

public theorem ofPoints_pieceRows_roundRows (point : Fin n → ℝ × ℝ) (E Δ : ℕ)
    (connected : (thresholdGraph point 1).Connected)
    (P bd : Set (Fin n)) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, (thresholdGraph point 1).Adj s w → w ∈ P)
    {sP : Fin n} {eP : ℕ} (close : ∀ s ∈ P, (thresholdGraph point 1).dist sP s ≤ Δ)
    (retained : E < eP + Δ) (j : ℕ) :
    let R := relevantRegion (thresholdGraph point 1) sP eP Δ
    let init : Fin n → Set (Fin n) := fun s ↦
      (startTable ((thresholdGraph point 1).dist sP) eP E Δ s : Set (Fin n))
    ∀ s ∈ P,
      pieceRows (thresholdGraph point 1) (pointKind point) 36 R bd (ofPoints point E Δ).r0 init
          j s =
          roundBallRow (thresholdGraph point 1) (pointKind point)
            ((ofPoints point E Δ).radius j) .previousFull s ∩ R ∧
        pieceRows (thresholdGraph point 1) (pointKind point) 36 R bd (ofPoints point E Δ).r0 init
          (j + 1) s =
          roundBallRow (thresholdGraph point 1) (pointKind point)
            ((ofPoints point E Δ).radius j) (.cumulative 36) s ∩ R :=
  (ofPoints point E Δ).pieceRows_roundRows connected P bd closed close retained j

public theorem ofPoints_pieceRows_eq (point : Fin n → ℝ × ℝ) (E Δ : ℕ)
    (P region bd : Set (Fin n))
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, (thresholdGraph point 1).Adj s w → w ∈ P)
    {init : Fin n → Set (Fin n)}
    (initial : ∀ s ∈ P,
      init s = signedBall (thresholdGraph point 1) (ofPoints point E Δ).r0 s ∩ region)
    (j : ℕ) :
    (∀ s ∈ P, pieceRows (thresholdGraph point 1) (pointKind point) 36 region bd
        (ofPoints point E Δ).r0 init j s =
        signedBall (thresholdGraph point 1) ((ofPoints point E Δ).r0 + j) s ∩ region) ∧
      (∀ s ∈ P, s ∉ bd → ∀ k : Fin 36,
        pieceTyped (thresholdGraph point 1) (pointKind point)
            (pieceRows (thresholdGraph point 1) (pointKind point) 36 region bd
              (ofPoints point E Δ).r0 init j)
            (k.val + 1) s =
          ⋃ w ∈ {v | halfUnitPointType (point v) = typeOfIndex k} ∩
              {w | w = s ∨ (thresholdGraph point 1).Adj s w},
            pieceRows (thresholdGraph point 1) (pointKind point) 36 region bd
              (ofPoints point E Δ).r0 init j w) ∧
      (∀ s ∈ P, pieceRows (thresholdGraph point 1) (pointKind point) 36 region bd
          (ofPoints point E Δ).r0 init (j + 1) s =
        signedBall (thresholdGraph point 1) ((ofPoints point E Δ).r0 + j + 1) s ∩ region) :=
  pointKind_pieceRows_eq (thresholdGraph point 1) point P region bd closed
    (ofPoints point E Δ).r0_spec.2.1 initial j

#print axioms ofPoints_pieceRows_roundRows
#print axioms ofPoints_pieceRows_eq

public theorem roundTableLegBudget_ctx (ctx : Section74Context n) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (j : Fin ctx.rounds) :
    (∀ ω, RoundConversionOrdersFitPerView ctx.tag (fun i ↦ ctx.roundDraw raw j i ω)
      (ctx.rowMatrix j) ctx.last
      (fun view ↦ viewCrossing ctx.tag (fun i ↦ ctx.roundDraw raw j i ω) (ctx.rowMatrix j)
        view)) ∧
    ∫⁻ ω, (roundLegBudgetSum ctx.tag (fun i ↦ ctx.roundDraw raw j i ω) (ctx.rowMatrix j)
        ctx.last : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * ctx.σ + 4) *
        (75 * n * (3 * ρ + 8) ^ 8 + 2 * (n * ((n / ρ) * (2 * Real.log n + 1) + 1)))) :=
  unitThreshold_roundTableLegBudget independent meas ρ ρPos ρLe miss j ctx.point ctx.kind
    (ctx.radius j)

public theorem ofPoints_roundTableLegBudget (point : Fin n → ℝ × ℝ) (E Δ : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin ((5 * Δ + 1) * ((2 * 36 + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (j : Fin (5 * Δ + 1)) :
    (∀ ω, RoundConversionOrdersFitPerView (ofPoints point E Δ).tag
      (fun i ↦ (ofPoints point E Δ).roundDraw raw j i ω) ((ofPoints point E Δ).rowMatrix j) 36
      (fun view ↦ viewCrossing (ofPoints point E Δ).tag
        (fun i ↦ (ofPoints point E Δ).roundDraw raw j i ω) ((ofPoints point E Δ).rowMatrix j)
        view)) ∧
    ∫⁻ ω, (roundLegBudgetSum (ofPoints point E Δ).tag
        (fun i ↦ (ofPoints point E Δ).roundDraw raw j i ω) ((ofPoints point E Δ).rowMatrix j)
        36 : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * 36 + 4) *
        (75 * n * (3 * ρ + 8) ^ 8 + 2 * (n * ((n / ρ) * (2 * Real.log n + 1) + 1)))) := by
  obtain ⟨fit, budget⟩ :=
    (ofPoints point E Δ).roundTableLegBudget_ctx independent meas ρ ρPos ρLe miss j
  refine ⟨fit, budget.trans_eq ?_⟩
  rw [ofPoints_sigma]
  norm_num

public theorem ofPoints_lintegral_roundTableLegBudget_le (point : Fin n → ℝ × ℝ) (E Δ : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin ((5 * Δ + 1) * ((2 * 36 + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (j : Fin (5 * Δ + 1)) :
    ∫⁻ ω, (roundLegBudgetSum (roundTag 36 n) (fun i ↦ raw (roundTableIndex j i) ω)
        ((ofPoints point E Δ).rowMatrix j) 36 : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((10 * 36 + 4) *
        (75 * n * (3 * ρ + 8) ^ 8 + 2 * (n * ((n / ρ) * (2 * Real.log n + 1) + 1)))) := by
  have := lintegral_roundTableLegBudget_le (σ := 36) independent meas ρ ρPos ρLe miss j
    ((ofPoints point E Δ).rowMatrix j)
  exact_mod_cast this

public theorem ofPoints_roundTableBudget (point : Fin n → ℝ × ℝ) (E Δ : ℕ) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin ((5 * Δ + 1) * ((2 * 36 + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (j : Fin (5 * Δ + 1)) :
    (∀ ω, RoundConversionOrdersFitPerView (ofPoints point E Δ).tag
      (fun i ↦ (ofPoints point E Δ).roundDraw raw j i ω) ((ofPoints point E Δ).rowMatrix j) 36
      (fun view ↦ maxClassCrossing (fun i ↦ (ofPoints point E Δ).roundDraw raw j i ω)
        (viewRows (ofPoints point E Δ).tag view) Finset.univ
        ((ofPoints point E Δ).rowMatrix j))) ∧
    ∫⁻ ω, (roundBudgetSum (ofPoints point E Δ).tag
        (fun i ↦ (ofPoints point E Δ).roundDraw raw j i ω) ((ofPoints point E Δ).rowMatrix j)
        36 : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((4 * 36 + 3) *
        (75 * n * (3 * ρ + 8) ^ 8 + n * ((n / ρ) * (2 * Real.log n + 1) + 1))) := by
  obtain ⟨fit, budget⟩ :=
    (ofPoints point E Δ).roundTableBudget_ctx independent meas ρ ρPos ρLe miss j
  refine ⟨fit, budget.trans_eq ?_⟩
  rw [ofPoints_sigma]
  norm_num

#print axioms roundTableLegBudget_ctx
#print axioms ofPoints_roundTableLegBudget
#print axioms ofPoints_lintegral_roundTableLegBudget_le
#print axioms ofPoints_roundTableBudget

end Section74Context

end BaselineAudit
