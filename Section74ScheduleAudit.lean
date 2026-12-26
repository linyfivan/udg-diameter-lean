module

public import NestedSampleOrderAudit
public import SampleScheduleAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory

public inductive RoundRowFamily where
  | previousFull
  | typed (t : ℕ)
  | cumulative (t : ℕ)
  deriving DecidableEq

public inductive RoundPathView where
  | previousFull
  | typed (t : ℕ)
  | cumulative (t : ℕ)
  | search (t : ℕ)
  | auxiliary (t : ℕ)
  | boundaryBridge (last : ℕ)
  deriving DecidableEq

@[expose] public def RoundPathView.families : RoundPathView → Finset RoundRowFamily
  | .previousFull => {.previousFull}
  | .typed t => {.typed t}
  | .cumulative t => {.cumulative t}
  | .search t => {.previousFull, .typed t}
  | .auxiliary t => {.cumulative (t - 1), .typed t, .cumulative t}
  | .boundaryBridge last => {.previousFull, .cumulative last}

public inductive RoundConversion where
  | oldToSearch (t : ℕ)
  | searchToTyped (t : ℕ)
  | previousToAuxiliary (t : ℕ)
  | typedToAuxiliary (t : ℕ)
  | auxiliaryToCumulative (t : ℕ)
  | oldToBoundary (last : ℕ)
  | boundaryToCumulative (last : ℕ)

@[expose] public def RoundConversion.views : RoundConversion → RoundPathView × RoundPathView
  | .oldToSearch t => (.previousFull, .search t)
  | .searchToTyped t => (.search t, .typed t)
  | .previousToAuxiliary t => (.cumulative (t - 1), .auxiliary t)
  | .typedToAuxiliary t => (.typed t, .auxiliary t)
  | .auxiliaryToCumulative t => (.auxiliary t, .cumulative t)
  | .oldToBoundary last => (.previousFull, .boundaryBridge last)
  | .boundaryToCumulative last => (.boundaryBridge last, .cumulative last)

public theorem roundConversion_nested (transition : RoundConversion) :
    transition.views.1.families ⊆ transition.views.2.families ∨
      transition.views.2.families ⊆ transition.views.1.families := by
  cases transition with
  | oldToSearch t => exact Or.inl (by simp [RoundConversion.views, RoundPathView.families])
  | searchToTyped t => exact Or.inr (by simp [RoundConversion.views, RoundPathView.families])
  | previousToAuxiliary t => exact Or.inl (by simp [RoundConversion.views, RoundPathView.families])
  | typedToAuxiliary t => exact Or.inl (by simp [RoundConversion.views, RoundPathView.families])
  | auxiliaryToCumulative t => exact Or.inr (by simp [RoundConversion.views, RoundPathView.families])
  | oldToBoundary last => exact Or.inl (by simp [RoundConversion.views, RoundPathView.families])
  | boundaryToCumulative last => exact Or.inr (by simp [RoundConversion.views, RoundPathView.families])

@[expose] public def viewRows {m : ℕ} (tag : Fin m → RoundRowFamily) (view : RoundPathView) :
    Finset (Fin m) := Finset.univ.filter (fun i ↦ tag i ∈ view.families)

@[expose] public def viewSample {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (i : Fin m) : Bool :=
  decide (i ∈ viewRows tag view) && draw i

public theorem viewSample_eq_on_rows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) {i : Fin m} (member : i ∈ viewRows tag view) :
    viewSample tag draw view i = draw i := by simp [viewSample, member]

private theorem viewSample_mono {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) {u v : RoundPathView} (h : u.families ⊆ v.families)
    (i : Fin m) (picked : viewSample tag draw u i = true) :
    viewSample tag draw v i = true := by
  have conditions : tag i ∈ u.families ∧ draw i = true := by
    simpa [viewSample, viewRows] using picked
  simp [viewSample, viewRows, h conditions.1, conditions.2]

public theorem roundConversion_sharedOrder {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (transition : RoundConversion) :
    ∃ order : Fin n ≃ Fin n,
      Respects (viewSample tag draw transition.views.1) (fun i x ↦ row i (order x)) ∧
      Respects (viewSample tag draw transition.views.2) (fun i x ↦ row i (order x)) := by
  let s := viewSample tag draw transition.views.1
  let t := viewSample tag draw transition.views.2
  rcases roundConversion_nested transition with expands | contracts
  · obtain ⟨order, sorted⟩ := exists_nestedSampleOrder s t row
    exact ⟨order, nestedSampleOrder_respects s t row order (viewSample_mono tag draw expands) sorted⟩
  · obtain ⟨order, sorted⟩ := exists_nestedSampleOrder t s row
    have both := nestedSampleOrder_respects t s row order (viewSample_mono tag draw contracts) sorted
    exact ⟨order, both.2, both.1⟩

public theorem viewRows_card_le {m : ℕ} (tag : Fin m → RoundRowFamily) (view : RoundPathView)
    (n : ℕ) (bounded : ∀ f ∈ view.families,
      (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n) :
    (viewRows tag view).card ≤ 3 * n := by
  let tagged := fun f ↦ Finset.univ.filter (fun i ↦ tag i = f)
  have exactRows : viewRows tag view = view.families.biUnion tagged := by
    ext i
    simp [viewRows, tagged, Finset.mem_biUnion]
  have disjoint : Set.PairwiseDisjoint (↑view.families : Set RoundRowFamily) tagged := by
    intro a ha b hb different
    apply Finset.disjoint_left.mpr
    intro i hia hib
    exact different ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  have atMost : view.families.card ≤ 3 := by
    cases view <;> simp [RoundPathView.families]
    case auxiliary t =>
      exact (Finset.card_insert_le _ _).trans (by simp)
  rw [exactRows, Finset.card_biUnion disjoint]
  calc
    _ ≤ ∑ _f ∈ view.families, n := Finset.sum_le_sum bounded
    _ ≤ 3 * n := by simpa [nsmul_eq_mul] using Nat.mul_le_mul_right n atMost

#print axioms roundConversion_nested
#print axioms roundConversion_sharedOrder
#print axioms viewRows_card_le

@[expose] public def roundViewList (last : ℕ) : List RoundPathView :=
  [.previousFull, .cumulative 0, .boundaryBridge last] ++
    (List.range last).flatMap (fun i ↦
      [.typed (i + 1), .cumulative (i + 1), .search (i + 1), .auxiliary (i + 1)])

@[expose] public def roundViews (last : ℕ) : Finset RoundPathView :=
  (roundViewList last).toFinset

public theorem roundViews_card_le (last : ℕ) : (roundViews last).card ≤ 4 * last + 3 := by
  have bound : (roundViews last).card ≤ (roundViewList last).length :=
    List.toFinset_card_le (roundViewList last)
  apply bound.trans
  simp [roundViewList, List.length_flatMap, List.sum_replicate, Nat.mul_comm, Nat.add_comm]
  omega

private theorem roundViews_closed (last : ℕ) :
    RoundPathView.previousFull ∈ roundViews last ∧
    RoundPathView.boundaryBridge last ∈ roundViews last ∧
    (∀ t ≤ last, RoundPathView.cumulative t ∈ roundViews last) ∧
    (∀ t, 0 < t → t ≤ last →
      RoundPathView.typed t ∈ roundViews last ∧ RoundPathView.search t ∈ roundViews last ∧
      RoundPathView.auxiliary t ∈ roundViews last) := by
  have listed (t : ℕ) (positive : 0 < t) (h : t ≤ last) :
      ∀ v ∈ [RoundPathView.typed t, .cumulative t, .search t, .auxiliary t], v ∈ roundViews last := by
    intro v mem
    simp only [roundViews, List.mem_toFinset, roundViewList, List.mem_append]
    apply Or.inr
    apply List.mem_flatMap.mpr
    refine ⟨t - 1, List.mem_range.mpr (by omega), ?_⟩
    simpa only [show t - 1 + 1 = t by omega] using mem
  refine ⟨by simp [roundViews, roundViewList], by simp [roundViews, roundViewList], ?_, ?_⟩
  · intro t h
    cases t with
    | zero => simp [roundViews, roundViewList]
    | succ t => exact listed (t + 1) (by omega) h _ (by simp)
  · intro t positive h
    exact ⟨listed t positive h _ (by simp), listed t positive h _ (by simp),
      listed t positive h _ (by simp)⟩

@[expose] public def RoundConversion.inRound (last : ℕ) : RoundConversion → Prop
  | .oldToSearch t | .searchToTyped t | .previousToAuxiliary t
  | .typedToAuxiliary t | .auxiliaryToCumulative t => 0 < t ∧ t ≤ last
  | .oldToBoundary t | .boundaryToCumulative t => t = last

public theorem roundConversion_views_mem {last : ℕ} (step : RoundConversion)
    (valid : step.inRound last) :
    step.views.1 ∈ roundViews last ∧ step.views.2 ∈ roundViews last := by
  obtain ⟨full, boundary, cumulative, levels⟩ := roundViews_closed last
  cases step with
  | oldToSearch t => exact ⟨full, (levels t valid.1 valid.2).2.1⟩
  | searchToTyped t => exact ⟨(levels t valid.1 valid.2).2.1, (levels t valid.1 valid.2).1⟩
  | previousToAuxiliary t =>
    exact ⟨cumulative (t - 1) ((Nat.sub_le _ _).trans valid.2), (levels t valid.1 valid.2).2.2⟩
  | typedToAuxiliary t => exact ⟨(levels t valid.1 valid.2).1, (levels t valid.1 valid.2).2.2⟩
  | auxiliaryToCumulative t => exact ⟨(levels t valid.1 valid.2).2.2, cumulative t valid.2⟩
  | oldToBoundary t =>
    have h : t = last := valid
    subst t
    exact ⟨full, boundary⟩
  | boundaryToCumulative t =>
    have h : t = last := valid
    subst t
    exact ⟨boundary, cumulative last le_rfl⟩

#print axioms roundViews_card_le
#print axioms roundConversion_views_mem

public theorem measure_roundHittingFailure_exp {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (tag : Fin m → RoundRowFamily) (raw : Fin m → Ω → Bool)
    (row : Fin m → Fin n → Bool) (last limit : ℕ) (p loss : ℝ)
    (nPos : 0 < n) (pNonneg : 0 ≤ p) (independent : iIndepFun raw μ)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p))
    (threshold : Real.log (4 * last + 3 : ℕ) + 2 * Real.log n + loss ≤ (limit + 1 : ℕ) * p) :
    μ (scheduledHittingFailure (roundViews last) (fun _ ↦ raw) (viewRows tag)
        (fun _ ↦ Finset.univ) (fun _ ↦ row) (fun _ ↦ limit)) ≤ ENNReal.ofReal (Real.exp (-loss)) := by
  have positive : 0 < (roundViews last).card := Finset.card_pos.mpr
    ⟨.previousFull, (roundViews_closed last).1⟩
  have logBound : Real.log (roundViews last).card ≤ Real.log (4 * last + 3 : ℕ) :=
    Real.log_le_log (by exact_mod_cast positive) (by exact_mod_cast roundViews_card_le last)
  apply measure_scheduledHittingFailure_exp (n := n) (p := p) (loss := loss)
    (roundViews last) (fun _ ↦ raw) (viewRows tag) (fun _ ↦ Finset.univ) (fun _ ↦ row) limit nPos
    (fun _ _ ↦ by simp) (fun _ _ ↦ independent) pNonneg (fun _ _ i _ ↦ miss i)
  linarith

#print axioms measure_roundHittingFailure_exp

end BaselineAudit
