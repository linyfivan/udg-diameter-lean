module

public import Section74RoundProjAudit
public import Section74WindowRoundsAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

@[expose] public def handoffRow (σ n : ℕ) (i : Fin ((2 * σ + 1) * n)) :
    Fin ((2 * σ + 1) * n) :=
  finProdFinEquiv (Fin.last (2 * σ), roundCenter σ n i)

public theorem roundTag_handoffRow {σ n : ℕ} (positiveTypes : 0 < σ)
    (i : Fin ((2 * σ + 1) * n)) : roundTag σ n (handoffRow σ n i) = .cumulative σ := by
  simp [handoffRow, slotFamily_last positiveTypes]

public theorem roundCenter_handoffRow {σ n : ℕ} (i : Fin ((2 * σ + 1) * n)) :
    roundCenter σ n (handoffRow σ n i) = roundCenter σ n i := by
  simp [handoffRow]

public theorem mem_viewRows_previousFull_iff {σ n : ℕ} {i : Fin ((2 * σ + 1) * n)} :
    i ∈ viewRows (roundTag σ n) .previousFull ↔ (finProdFinEquiv.symm i).1.val = 0 := by
  simp only [viewRows, RoundPathView.families, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, roundTag, slotFamily]
  split_ifs with h0 h1
  · exact iff_of_true rfl h0
  · exact iff_of_false (fun h ↦ by cases h) h0
  · exact iff_of_false (fun h ↦ by cases h) h0

public theorem mem_viewRows_cumulative_iff {σ n : ℕ} (positiveTypes : 0 < σ)
    {i : Fin ((2 * σ + 1) * n)} :
    i ∈ viewRows (roundTag σ n) (.cumulative σ) ↔ (finProdFinEquiv.symm i).1 = Fin.last (2 * σ) := by
  have key : ∀ s : Fin (2 * σ + 1), slotFamily σ s = .cumulative σ ↔ s = Fin.last (2 * σ) := by
    intro s
    constructor
    · intro h
      have hs := s.isLt
      unfold slotFamily at h
      split_ifs at h with h0 h1
      simp only [RoundRowFamily.cumulative.injEq] at h
      exact Fin.ext (by simp only [Fin.val_last]; omega)
    · rintro rfl
      exact slotFamily_last positiveTypes
  simp only [viewRows, RoundPathView.families, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, roundTag]
  exact key _

private theorem eq_local_of_slot_zero {σ n : ℕ} {i : Fin ((2 * σ + 1) * n)}
    (slot : (finProdFinEquiv.symm i).1.val = 0) :
    i = finProdFinEquiv (⟨0, by omega⟩, roundCenter σ n i) := by
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply i]
  congr 1
  exact Prod.ext (Fin.ext slot) rfl

private theorem eq_local_of_slot_last {σ n : ℕ} {i : Fin ((2 * σ + 1) * n)}
    (slot : (finProdFinEquiv.symm i).1 = Fin.last (2 * σ)) :
    i = finProdFinEquiv (Fin.last (2 * σ), roundCenter σ n i) := by
  conv_lhs => rw [← finProdFinEquiv.apply_symm_apply i]
  congr 1
  exact Prod.ext slot rfl

public theorem handoffRow_val {σ n : ℕ} {i : Fin ((2 * σ + 1) * n)}
    (mem : i ∈ viewRows (roundTag σ n) .previousFull) :
    (handoffRow σ n i).val = i.val + n * (2 * σ) := by
  have slot := mem_viewRows_previousFull_iff.mp mem
  have e := congrArg Fin.val (eq_local_of_slot_zero slot)
  simp only [finProdFinEquiv_apply_val] at e
  simp only [handoffRow, finProdFinEquiv_apply_val, Fin.val_last]
  omega

public theorem handoffRow_mem {σ n : ℕ} (positiveTypes : 0 < σ) (i : Fin ((2 * σ + 1) * n)) :
    handoffRow σ n i ∈ viewRows (roundTag σ n) (.cumulative σ) := by
  simp [viewRows, RoundPathView.families, roundTag_handoffRow positiveTypes]

public theorem handoffRow_injOn {σ n : ℕ} :
    Set.InjOn (handoffRow σ n) ↑(viewRows (roundTag σ n) .previousFull) := by
  intro a ha b hb same
  have ta : roundTag σ n a = .previousFull := by
    simpa [viewRows, RoundPathView.families] using ha
  have tb : roundTag σ n b = .previousFull := by
    simpa [viewRows, RoundPathView.families] using hb
  have centers := congrArg (roundCenter σ n) same
  rw [roundCenter_handoffRow, roundCenter_handoffRow] at centers
  exact roundTag_center_injective (ta.trans tb.symm) centers

public theorem exists_handoffRow_preimage {σ n : ℕ} (positiveTypes : 0 < σ)
    {k : Fin ((2 * σ + 1) * n)} (mem : k ∈ viewRows (roundTag σ n) (.cumulative σ)) :
    ∃ i ∈ viewRows (roundTag σ n) .previousFull, handoffRow σ n i = k := by
  refine ⟨finProdFinEquiv (⟨0, by omega⟩, roundCenter σ n k), ?_, ?_⟩
  · simp [viewRows, RoundPathView.families, slotFamily]
  · rw [eq_local_of_slot_last ((mem_viewRows_cumulative_iff positiveTypes).mp mem)]
    simp [handoffRow]

public theorem viewRows_handoff_image {σ n : ℕ} (positiveTypes : 0 < σ) :
    (viewRows (roundTag σ n) .previousFull).image (handoffRow σ n) =
      viewRows (roundTag σ n) (.cumulative σ) := by
  ext k
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact handoffRow_mem positiveTypes i
  · exact exists_handoffRow_preimage positiveTypes

public theorem viewRows_handoff_card {σ n : ℕ} (positiveTypes : 0 < σ) :
    (viewRows (roundTag σ n) .previousFull).card = (viewRows (roundTag σ n) (.cumulative σ)).card := by
  rw [← viewRows_handoff_image positiveTypes, Finset.card_image_of_injOn handoffRow_injOn]

#print axioms roundTag_handoffRow
#print axioms roundCenter_handoffRow
#print axioms mem_viewRows_previousFull_iff
#print axioms mem_viewRows_cumulative_iff
#print axioms handoffRow_val
#print axioms handoffRow_mem
#print axioms handoffRow_injOn
#print axioms exists_handoffRow_preimage
#print axioms viewRows_handoff_image
#print axioms viewRows_handoff_card

public theorem roundTableIndex_handoff {rounds σ n : ℕ} (positiveTypes : 0 < σ) (j : ℕ)
    (lt : j + 1 < rounds) {i : Fin ((2 * σ + 1) * n)}
    (mem : i ∈ viewRows (roundTag σ n) .previousFull) :
    roundTableIndex (rounds := rounds) ⟨j + 1, lt⟩ i =
      roundTableIndex ⟨j, by omega⟩ (handoffRow σ n i) := by
  conv_lhs => rw [eq_local_of_slot_zero (mem_viewRows_previousFull_iff.mp mem)]
  exact roundTableIndex_shared positiveTypes j lt (roundCenter σ n i)

public theorem roundBallBit_handoff {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) {σ n : ℕ}
    (positiveTypes : 0 < σ) (cover : ∀ v, kind v < σ) {r : ℤ} (positive : 0 < r)
    (ctr : Fin n → V) {i : Fin ((2 * σ + 1) * n)}
    (mem : i ∈ viewRows (roundTag σ n) .previousFull) (v : V) :
    roundBallBit G kind (r + 1) (roundTag σ n i) (ctr (roundCenter σ n i)) v =
      roundBallBit G kind r (roundTag σ n (handoffRow σ n i))
        (ctr (roundCenter σ n (handoffRow σ n i))) v := by
  have tag : roundTag σ n i = .previousFull := by
    simpa [viewRows, RoundPathView.families] using mem
  rw [tag, roundTag_handoffRow positiveTypes, roundCenter_handoffRow]
  exact roundBallBit_previousFull_succ G kind cover positive _ _

#print axioms roundTableIndex_handoff
#print axioms roundBallBit_handoff

section Abstract

variable {σ n : ℕ} {X : Type*}

private theorem mem_of_viewSample {m : ℕ} {tag : Fin m → RoundRowFamily} {draw : Fin m → Bool}
    {view : RoundPathView} {i : Fin m} (picked : viewSample tag draw view i = true) :
    i ∈ viewRows tag view := by
  simp only [viewSample, Bool.and_eq_true, decide_eq_true_eq] at picked
  exact picked.1

public theorem viewSample_handoff (positiveTypes : 0 < σ) (next prev : Fin ((2 * σ + 1) * n) → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i))
    {i : Fin ((2 * σ + 1) * n)} (mem : i ∈ viewRows (roundTag σ n) .previousFull) :
    viewSample (roundTag σ n) next .previousFull i =
      viewSample (roundTag σ n) prev (.cumulative σ) (handoffRow σ n i) := by
  rw [viewSample_eq_on_rows _ _ _ mem, viewSample_eq_on_rows _ _ _ (handoffRow_mem positiveTypes i),
    draws i mem]

public theorem sampledRows_handoff_image (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i)) :
    (Finset.univ.filter (fun i ↦ viewSample (roundTag σ n) next .previousFull i = true)).image
        (handoffRow σ n) =
      Finset.univ.filter (fun i ↦ viewSample (roundTag σ n) prev (.cumulative σ) i = true) := by
  ext k
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, picked, rfl⟩
    rw [← viewSample_handoff positiveTypes next prev draws (mem_of_viewSample picked)]
    exact picked
  · intro picked
    obtain ⟨i, mem, rfl⟩ := exists_handoffRow_preimage positiveTypes (mem_of_viewSample picked)
    exact ⟨i, by rw [viewSample_handoff positiveTypes next prev draws mem]; exact picked, rfl⟩

public theorem sampledRows_handoff_card (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i)) :
    (Finset.univ.filter (fun i ↦ viewSample (roundTag σ n) next .previousFull i = true)).card =
      (Finset.univ.filter (fun i ↦ viewSample (roundTag σ n) prev (.cumulative σ) i = true)).card := by
  rw [← sampledRows_handoff_image positiveTypes next prev draws, Finset.card_image_of_injOn]
  intro a ha b hb same
  exact handoffRow_injOn (mem_of_viewSample (Finset.mem_filter.mp ha).2)
    (mem_of_viewSample (Finset.mem_filter.mp hb).2) same

public theorem sampledList_handoff (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i)) :
    ((List.finRange _).filter (viewSample (roundTag σ n) next .previousFull)).map (handoffRow σ n) =
      (List.finRange _).filter (viewSample (roundTag σ n) prev (.cumulative σ)) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · rw [List.pairwise_map]
    refine ((List.sortedLT_finRange _).pairwise.filter _).imp_of_mem ?_
    intro a b ha hb lt
    have ma := mem_of_viewSample (List.mem_filter.mp ha).2
    have mb := mem_of_viewSample (List.mem_filter.mp hb).2
    rw [Fin.lt_def, handoffRow_val ma, handoffRow_val mb]
    have := Fin.lt_def.mp lt
    omega
  · exact (List.sortedLT_finRange _).pairwise.filter _
  · intro k
    have same := Finset.ext_iff.mp (sampledRows_handoff_image positiveTypes next prev draws) k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at same
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
    exact same

public theorem sampleSignature_handoff (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool) (nextRow prevRow : Fin ((2 * σ + 1) * n) → X → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i))
    (rows : ∀ i ∈ viewRows (roundTag σ n) .previousFull, nextRow i = prevRow (handoffRow σ n i))
    {k : ℕ} (col : Fin k → X) (x : Fin k) :
    sampleSignature (viewSample (roundTag σ n) next .previousFull) (fun i y ↦ nextRow i (col y)) x =
      sampleSignature (viewSample (roundTag σ n) prev (.cumulative σ))
        (fun i y ↦ prevRow i (col y)) x := by
  unfold sampleSignature
  rw [← sampledList_handoff positiveTypes next prev draws, List.map_map]
  apply List.map_congr_left
  intro i hi
  simp [rows i (mem_of_viewSample (List.mem_filter.mp hi).2)]

public theorem sameSignature_handoff_iff (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool) (nextRow prevRow : Fin ((2 * σ + 1) * n) → X → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i))
    (rows : ∀ i ∈ viewRows (roundTag σ n) .previousFull, nextRow i = prevRow (handoffRow σ n i))
    {k : ℕ} (col : Fin k → X) (a b : Fin k) :
    SameSignature (viewSample (roundTag σ n) next .previousFull) (fun i y ↦ nextRow i (col y)) a b ↔
      SameSignature (viewSample (roundTag σ n) prev (.cumulative σ))
        (fun i y ↦ prevRow i (col y)) a b := by
  rw [← sampleSignature_eq_iff, ← sampleSignature_eq_iff,
    sampleSignature_handoff positiveTypes next prev nextRow prevRow draws rows col a,
    sampleSignature_handoff positiveTypes next prev nextRow prevRow draws rows col b]

public theorem respects_handoff_iff (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool) (nextRow prevRow : Fin ((2 * σ + 1) * n) → X → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i))
    (rows : ∀ i ∈ viewRows (roundTag σ n) .previousFull, nextRow i = prevRow (handoffRow σ n i))
    {k : ℕ} (col : Fin k → X) :
    Respects (viewSample (roundTag σ n) next .previousFull) (fun i y ↦ nextRow i (col y)) ↔
      Respects (viewSample (roundTag σ n) prev (.cumulative σ)) (fun i y ↦ prevRow i (col y)) := by
  unfold Respects
  simp only [sameSignature_handoff_iff positiveTypes next prev nextRow prevRow draws rows col]

public theorem maxClassCrossing_image_eq {I I' Y : Type*} [DecidableEq I'] (h : I → I')
    (rows : Finset I) (injective : Set.InjOn h ↑rows) (draw : I → Bool) (draw' : I' → Bool)
    (vertices : Finset Y) (membership : I → Y → Bool) (membership' : I' → Y → Bool)
    (draws : ∀ i ∈ rows, draw' (h i) = draw i)
    (memberships : ∀ i ∈ rows, membership' (h i) = membership i) :
    maxClassCrossing draw' (rows.image h) vertices membership' =
      maxClassCrossing draw rows vertices membership := by
  have sep : ∀ a b, separatingRows (rows.image h) membership' a b =
      (separatingRows rows membership a b).image h := by
    intro a b
    ext k
    simp only [separatingRows, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, ne⟩
      exact ⟨i, ⟨hi, by rwa [memberships i hi] at ne⟩, rfl⟩
    · rintro ⟨i, ⟨hi, ne⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, by rwa [memberships i hi]⟩
  have card : ∀ a b, (separatingRows (rows.image h) membership' a b).card =
      (separatingRows rows membership a b).card := by
    intro a b
    rw [sep, Finset.card_image_of_injOn]
    exact injective.mono (fun i hi ↦ (Finset.mem_filter.mp hi).1)
  have miss : ∀ a b, (∀ i ∈ separatingRows (rows.image h) membership' a b, draw' i = false) ↔
      ∀ i ∈ separatingRows rows membership a b, draw i = false := by
    intro a b
    rw [sep, Finset.forall_mem_image]
    exact forall₂_congr fun i hi ↦ by rw [draws i (Finset.mem_filter.mp hi).1]
  unfold maxClassCrossing
  rw [Finset.filter_congr (fun pair _ ↦ miss pair.1 pair.2)]
  exact Finset.sup_congr rfl (fun pair _ ↦ card pair.1 pair.2)

public theorem maxClassCrossing_handoff (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool) (nextRow prevRow : Fin ((2 * σ + 1) * n) → X → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i))
    (rows : ∀ i ∈ viewRows (roundTag σ n) .previousFull, nextRow i = prevRow (handoffRow σ n i))
    (vertices : Finset X) :
    maxClassCrossing next (viewRows (roundTag σ n) .previousFull) vertices nextRow =
      maxClassCrossing prev (viewRows (roundTag σ n) (.cumulative σ)) vertices prevRow := by
  rw [← viewRows_handoff_image positiveTypes]
  exact (maxClassCrossing_image_eq (handoffRow σ n) _ handoffRow_injOn next prev vertices nextRow
    prevRow (fun i hi ↦ (draws i hi).symm) (fun i hi ↦ (rows i hi).symm)).symm

public theorem roundViewRunBudget_handoff (positiveTypes : 0 < σ)
    (next prev : Fin ((2 * σ + 1) * n) → Bool)
    (draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i))
    (width limit : ℕ) :
    roundViewRunBudget (roundTag σ n) next .previousFull width limit =
      roundViewRunBudget (roundTag σ n) prev (.cumulative σ) width limit := by
  unfold roundViewRunBudget
  rw [sampledRows_handoff_card positiveTypes next prev draws, viewRows_handoff_card positiveTypes]

end Abstract

#print axioms viewSample_handoff
#print axioms sampledRows_handoff_image
#print axioms sampledRows_handoff_card
#print axioms sampledList_handoff
#print axioms sampleSignature_handoff
#print axioms sameSignature_handoff_iff
#print axioms respects_handoff_iff
#print axioms maxClassCrossing_image_eq
#print axioms maxClassCrossing_handoff
#print axioms roundViewRunBudget_handoff

public theorem roundHandoff_view {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {rounds σ n : ℕ} (positiveTypes : 0 < σ) (cover : ∀ v, kind v < σ)
    {rPrev rNext : ℤ} (positive : 0 < rPrev) (step : rNext = rPrev + 1) (ctr : Fin n → V)
    (raw : Fin (rounds * ((2 * σ + 1) * n)) → Bool) (j : ℕ) (lt : j + 1 < rounds) :
    let next : Fin ((2 * σ + 1) * n) → Bool := fun i ↦ raw (roundTableIndex ⟨j + 1, lt⟩ i)
    let prev : Fin ((2 * σ + 1) * n) → Bool := fun i ↦ raw (roundTableIndex ⟨j, by omega⟩ i)
    let nextRow : Fin ((2 * σ + 1) * n) → V → Bool :=
      fun i v ↦ roundBallBit G kind rNext (roundTag σ n i) (ctr (roundCenter σ n i)) v
    let prevRow : Fin ((2 * σ + 1) * n) → V → Bool :=
      fun i v ↦ roundBallBit G kind rPrev (roundTag σ n i) (ctr (roundCenter σ n i)) v
    (∀ i ∈ viewRows (roundTag σ n) .previousFull,
      next i = prev (handoffRow σ n i) ∧ nextRow i = prevRow (handoffRow σ n i)) ∧
    (viewRows (roundTag σ n) .previousFull).image (handoffRow σ n) =
      viewRows (roundTag σ n) (.cumulative σ) ∧
    (Finset.univ.filter (fun i ↦ viewSample (roundTag σ n) next .previousFull i = true)).image
        (handoffRow σ n) =
      Finset.univ.filter (fun i ↦ viewSample (roundTag σ n) prev (.cumulative σ) i = true) ∧
    (∀ {k : ℕ} (col : Fin k → V) (x : Fin k),
      sampleSignature (viewSample (roundTag σ n) next .previousFull) (fun i y ↦ nextRow i (col y)) x =
        sampleSignature (viewSample (roundTag σ n) prev (.cumulative σ))
          (fun i y ↦ prevRow i (col y)) x) ∧
    (∀ {k : ℕ} (col : Fin k → V),
      Respects (viewSample (roundTag σ n) next .previousFull) (fun i y ↦ nextRow i (col y)) ↔
        Respects (viewSample (roundTag σ n) prev (.cumulative σ)) (fun i y ↦ prevRow i (col y))) ∧
    (∀ vertices : Finset V,
      maxClassCrossing next (viewRows (roundTag σ n) .previousFull) vertices nextRow =
        maxClassCrossing prev (viewRows (roundTag σ n) (.cumulative σ)) vertices prevRow) ∧
    (∀ width limit : ℕ,
      roundViewRunBudget (roundTag σ n) next .previousFull width limit =
        roundViewRunBudget (roundTag σ n) prev (.cumulative σ) width limit) ∧
    (∀ (width : ℕ) (vertices : Finset V),
      roundViewRunBudget (roundTag σ n) next .previousFull width
          (maxClassCrossing next (viewRows (roundTag σ n) .previousFull) vertices nextRow) =
        roundViewRunBudget (roundTag σ n) prev (.cumulative σ) width
          (maxClassCrossing prev (viewRows (roundTag σ n) (.cumulative σ)) vertices prevRow)) := by
  intro next prev nextRow prevRow
  subst step
  have draws : ∀ i ∈ viewRows (roundTag σ n) .previousFull, next i = prev (handoffRow σ n i) :=
    fun i mem ↦ congrArg raw (roundTableIndex_handoff positiveTypes j lt mem)
  have rows : ∀ i ∈ viewRows (roundTag σ n) .previousFull, nextRow i = prevRow (handoffRow σ n i) :=
    fun i mem ↦ funext fun v ↦ roundBallBit_handoff G kind positiveTypes cover positive ctr mem v
  have crossing := maxClassCrossing_handoff positiveTypes next prev nextRow prevRow draws rows
  have budget := roundViewRunBudget_handoff positiveTypes next prev draws
  refine ⟨fun i mem ↦ ⟨draws i mem, rows i mem⟩, viewRows_handoff_image positiveTypes,
    sampledRows_handoff_image positiveTypes next prev draws,
    fun col x ↦ sampleSignature_handoff positiveTypes next prev nextRow prevRow draws rows col x,
    fun col ↦ respects_handoff_iff positiveTypes next prev nextRow prevRow draws rows col,
    crossing, budget, fun width vertices ↦ ?_⟩
  rw [crossing vertices, budget]

#print axioms roundHandoff_view

public theorem windowRadius_handoff (E Δ j : ℕ) :
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    0 < r0 + (j : ℤ) + 1 ∧ r0 + ((j + 1 : ℕ) : ℤ) + 1 = (r0 + (j : ℤ) + 1) + 1 := by
  intro r0
  have nonneg : 0 ≤ r0 := (windowRounds_spec E Δ).1
  constructor
  · omega
  · push_cast
    ring

#print axioms windowRadius_handoff

public theorem roundHandoff_window {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {rounds σ n : ℕ} (positiveTypes : 0 < σ) (cover : ∀ v, kind v < σ) (E Δ : ℕ)
    (ctr : Fin n → V) (raw : Fin (rounds * ((2 * σ + 1) * n)) → Bool) (j : ℕ)
    (lt : j + 1 < rounds) (vertices : Finset V) (width : ℕ) :
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    let next : Fin ((2 * σ + 1) * n) → Bool := fun i ↦ raw (roundTableIndex ⟨j + 1, lt⟩ i)
    let prev : Fin ((2 * σ + 1) * n) → Bool := fun i ↦ raw (roundTableIndex ⟨j, by omega⟩ i)
    let nextRow : Fin ((2 * σ + 1) * n) → V → Bool := fun i v ↦
      roundBallBit G kind (r0 + ((j + 1 : ℕ) : ℤ) + 1) (roundTag σ n i) (ctr (roundCenter σ n i)) v
    let prevRow : Fin ((2 * σ + 1) * n) → V → Bool := fun i v ↦
      roundBallBit G kind (r0 + (j : ℤ) + 1) (roundTag σ n i) (ctr (roundCenter σ n i)) v
    maxClassCrossing next (viewRows (roundTag σ n) .previousFull) vertices nextRow =
        maxClassCrossing prev (viewRows (roundTag σ n) (.cumulative σ)) vertices prevRow ∧
      roundViewRunBudget (roundTag σ n) next .previousFull width
          (maxClassCrossing next (viewRows (roundTag σ n) .previousFull) vertices nextRow) =
        roundViewRunBudget (roundTag σ n) prev (.cumulative σ) width
          (maxClassCrossing prev (viewRows (roundTag σ n) (.cumulative σ)) vertices prevRow) := by
  intro r0 next prev nextRow prevRow
  obtain ⟨positive, step⟩ := windowRadius_handoff E Δ j
  have view := roundHandoff_view G kind positiveTypes cover positive step ctr raw j lt
  exact ⟨view.2.2.2.2.2.1 vertices, view.2.2.2.2.2.2.2 width vertices⟩

#print axioms roundHandoff_window

end BaselineAudit
