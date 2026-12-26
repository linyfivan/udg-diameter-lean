module

public import IntervalConversionBoundAudit
public import Mathlib.Probability.Independence.Basic
import all GlobalRestrictionAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public def separatingRows {I X : Type*} (rows : Finset I)
    (membership : I → X → Bool) (x y : X) : Finset I :=
  rows.filter (fun i ↦ membership i x ≠ membership i y)

public theorem crossingCount_eq_card {I X : Type*} (rows : Finset I)
    (membership : I → X → Bool) (x y : X) :
    crossingCount rows membership x y = ((separatingRows rows membership x y).card : ℝ) := by
  unfold crossingCount separatingRows
  rw [← Finset.sum_boole (R := ℝ) (fun i ↦ membership i x ≠ membership i y) rows]
  apply Finset.sum_congr rfl
  intro i _
  by_cases same : membership i x = membership i y <;> simp [same]

@[expose] public def missRows {I Ω : Type*} (sample : I → Ω → Bool) (rows : Finset I) : Set Ω :=
  ⋂ i ∈ rows, sample i ⁻¹' {false}

public theorem mem_missSeparators_iff {I X Ω : Type*} (sample : I → Ω → Bool)
    (rows : Finset I) (membership : I → X → Bool) (x y : X) (ω : Ω) :
    ω ∈ missRows sample (separatingRows rows membership x y) ↔
      ∀ i ∈ rows, sample i ω = true → membership i x = membership i y := by
  simp only [missRows, Set.mem_iInter, separatingRows, Finset.mem_filter, Set.mem_preimage,
    Set.mem_singleton_iff]
  constructor
  · intro h i hi picked
    by_contra ne
    have excluded := h i ⟨hi, ne⟩
    simp [picked] at excluded
  · intro h i hi
    cases picked : sample i ω with
    | false => rfl
    | true => exact (hi.2 (h i hi.1 picked)).elim

public theorem measure_missRows_le {I Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {sample : I → Ω → Bool} (independent : iIndepFun sample μ)
    (rows : Finset I) (q : ℝ≥0∞) (miss : ∀ i ∈ rows, μ (sample i ⁻¹' {false}) ≤ q) :
    μ (missRows sample rows) ≤ q ^ rows.card := by
  unfold missRows
  rw [independent.measure_inter_preimage_eq_mul rows
    (sets := fun _ ↦ {false}) (fun _ _ ↦ MeasurableSet.singleton _)]
  calc
    _ ≤ ∏ i ∈ rows, q := Finset.prod_le_prod miss
    _ = _ := Finset.prod_const _

@[expose] public def sampleHittingFailure {I X Ω : Type*} (sample : I → Ω → Bool)
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (limit : ℕ) : Set Ω :=
  ⋃ pair ∈ vertices ×ˢ vertices,
    if limit < (separatingRows rows membership pair.1 pair.2).card then
      missRows sample (separatingRows rows membership pair.1 pair.2)
    else ∅

public theorem measure_sampleHittingFailure_le {I X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {sample : I → Ω → Bool} (independent : iIndepFun sample μ)
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (limit : ℕ)
    (q : ℝ≥0∞) (qBound : q ≤ 1) (miss : ∀ i ∈ rows, μ (sample i ⁻¹' {false}) ≤ q) :
    μ (sampleHittingFailure sample rows vertices membership limit) ≤
      (vertices.card : ℝ≥0∞) ^ 2 * q ^ (limit + 1) := by
  unfold sampleHittingFailure
  refine (measure_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _pair ∈ vertices ×ˢ vertices, q ^ (limit + 1) := by
      apply Finset.sum_le_sum
      intro pair _
      by_cases large : limit < (separatingRows rows membership pair.1 pair.2).card
      · rw [ite_eq_left large]
        exact (measure_missRows_le independent _ q
          (fun i hi ↦ miss i (Finset.mem_filter.mp hi).1)).trans
          (pow_le_pow_right_of_le_one' qBound large)
      · simp [large]
    _ = _ := by simp [Finset.card_product, pow_two, nsmul_eq_mul]

public theorem measurableSet_sampleHittingFailure {I X Ω : Type*} [MeasurableSpace Ω]
    {sample : I → Ω → Bool} (meas : ∀ i, Measurable (sample i))
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (limit : ℕ) :
    MeasurableSet (sampleHittingFailure sample rows vertices membership limit) := by
  unfold sampleHittingFailure
  apply (vertices.product vertices).measurableSet_biUnion
  intro pair _
  split
  · unfold missRows
    exact Finset.measurableSet_biInter _ (fun i _ ↦ meas i (MeasurableSet.singleton _))
  · exact MeasurableSet.empty

public theorem measure_sampleHittingFailure_exp {I X Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {sample : I → Ω → Bool} (independent : iIndepFun sample μ)
    (rows : Finset I) (vertices : Finset X) (membership : I → X → Bool) (limit : ℕ)
    (p : ℝ) (nonneg : 0 ≤ p)
    (miss : ∀ i ∈ rows, μ (sample i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p)) :
    μ (sampleHittingFailure sample rows vertices membership limit) ≤
      (vertices.card : ℝ≥0∞) ^ 2 * ENNReal.ofReal (Real.exp ((limit + 1 : ℕ) * -p)) := by
  have leOne : ENNReal.ofReal (1 - p) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have step : ENNReal.ofReal (1 - p) ≤ ENNReal.ofReal (Real.exp (-p)) := by
    apply ENNReal.ofReal_le_ofReal
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-p)
  calc
    _ ≤ (vertices.card : ℝ≥0∞) ^ 2 * ENNReal.ofReal (1 - p) ^ (limit + 1) :=
      measure_sampleHittingFailure_le independent rows vertices membership limit _ leOne miss
    _ ≤ _ := by
      rw [Real.exp_nat_mul, ENNReal.ofReal_pow (Real.exp_nonneg _)]
      gcongr

public theorem anchor_crossings_le_of_not_failure {I X Ω : Type*} {sample : I → Ω → Bool}
    {rows : Finset I} {vertices : Finset X} {membership : I → X → Bool} {limit : ℕ} {ω : Ω}
    (good : ω ∉ sampleHittingFailure sample rows vertices membership limit)
    {x anchor : X} (hx : x ∈ vertices) (ha : anchor ∈ vertices)
    (same : ∀ i ∈ rows, sample i ω = true → membership i x = membership i anchor) :
    crossingCount rows membership x anchor ≤ (limit : ℝ) := by
  rw [crossingCount_eq_card]
  have bound : (separatingRows rows membership x anchor).card ≤ limit := by
    by_contra! large
    apply good
    apply Set.mem_iUnion₂.mpr
    refine ⟨(x, anchor), Finset.mem_product.mpr ⟨hx, ha⟩, ?_⟩
    rw [ite_eq_left large]
    exact (mem_missSeparators_iff sample rows membership x anchor ω).mpr same
  exact_mod_cast bound

#print axioms measure_missRows_le
#print axioms measure_sampleHittingFailure_le
#print axioms measurableSet_sampleHittingFailure
#print axioms measure_sampleHittingFailure_exp
#print axioms anchor_crossings_le_of_not_failure

public theorem minority_charge_of_hitting {B P I X Ω : Type*} [DecidableEq I] [DecidableEq X]
    (sample : I → Ω → Bool) (ω : Ω)
    (blocks : Finset B) (vertices : B → Finset X) (pieces : Finset P)
    (region : B → P → Finset X) (rows : P → Finset I)
    (membership : I → X → Bool) (anchor : B → X) (limit : ℕ)
    (partition : Set.PairwiseDisjoint (↑blocks : Set B) vertices)
    (contained : ∀ b ∈ blocks, ∀ p ∈ pieces, region b p ⊆ vertices b)
    (rowsDisjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (anchorInside : ∀ b ∈ blocks, anchor b ∈ vertices b)
    (signatures : ∀ b ∈ blocks, ∀ x ∈ vertices b, ∀ i ∈ pieces.biUnion rows,
       sample i ω = true → membership i x = membership i (anchor b))
    (good : ω ∉ sampleHittingFailure sample (pieces.biUnion rows)
      (blocks.biUnion vertices) membership limit) :
    (∑ b ∈ blocks, ∑ p ∈ pieces, ∑ i ∈ rows p,
      ((blockExceptions (region b p) (membership i)
        (blockMajority (region b p) (membership i))).card : ℝ))
      ≤ ((blocks.biUnion vertices).card : ℝ) * (limit : ℝ) := by
  apply aggregate_blockMinority_le_partition blocks vertices pieces region rows membership anchor
    (limit : ℝ) partition contained rowsDisjoint
  intro b hb x hx
  exact anchor_crossings_le_of_not_failure good (Finset.mem_biUnion.mpr ⟨b, hb, hx⟩)
    (Finset.mem_biUnion.mpr ⟨b, hb, anchorInside b hb⟩) (signatures b hb x hx)

#print axioms minority_charge_of_hitting

end BaselineAudit
