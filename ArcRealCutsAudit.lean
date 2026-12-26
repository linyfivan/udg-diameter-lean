module

public import ArcInputChainsAudit
public import CanonicalRankLayoutAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcInputCutSet {A : Type*} (records : Finset A)
    (start stop : A → ℝ) (lo hi : ℝ) : Finset ℝ :=
  {lo, hi} ∪ records.image start ∪ records.image stop

public theorem arcInputCutSet_card_le {A : Type*} (records : Finset A)
    (start stop : A → ℝ) (lo hi : ℝ) :
    (arcInputCutSet records start stop lo hi).card ≤ 2 * records.card + 2 := by
  have guards : ({lo, hi} : Finset ℝ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have starts : (records.image start).card ≤ records.card := Finset.card_image_le
  have stops : (records.image stop).card ≤ records.card := Finset.card_image_le
  calc
    _ ≤ ({lo, hi} : Finset ℝ).card + (records.image start).card + (records.image stop).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 2 * records.card + 2 := by omega

@[expose] public noncomputable def arcRealCutIndex (cuts : Finset ℝ) (x : ℝ) : ℕ :=
  cuts.sort.idxOf x

@[expose] public noncomputable def arcRealCut (cuts : Finset ℝ) (hi : ℝ) (i : ℕ) : ℝ :=
  if h : i < cuts.card then (cuts.orderIsoOfFin rfl ⟨i, h⟩).val else hi

public theorem arcRealCutIndex_fit {cuts : Finset ℝ} {x : ℝ} (mem : x ∈ cuts) :
    arcRealCutIndex cuts x < cuts.card := by
  rw [arcRealCutIndex, ← Finset.orderIsoOfFin_symm_apply cuts rfl ⟨x, mem⟩]
  exact ((cuts.orderIsoOfFin rfl).symm ⟨x, mem⟩).isLt

public theorem arcRealCut_at_index {cuts : Finset ℝ} {x : ℝ} (mem : x ∈ cuts) (hi : ℝ) :
    arcRealCut cuts hi (arcRealCutIndex cuts x) = x := by
  rw [arcRealCut, dite_eq_left (arcRealCutIndex_fit mem)]
  let iso := cuts.orderIsoOfFin rfl
  have idx : (⟨arcRealCutIndex cuts x, arcRealCutIndex_fit mem⟩ : Fin cuts.card) =
      iso.symm ⟨x, mem⟩ :=
    Fin.ext (Finset.orderIsoOfFin_symm_apply cuts rfl ⟨x, mem⟩).symm
  change (iso _).val = x
  rw [idx, iso.apply_symm_apply]

public theorem arcRealCutIndex_le_iff {cuts : Finset ℝ} {x y : ℝ} (xm : x ∈ cuts) (ym : y ∈ cuts) :
    arcRealCutIndex cuts x ≤ arcRealCutIndex cuts y ↔ x ≤ y := by
  let iso := cuts.orderIsoOfFin rfl
  have left : (iso.symm ⟨x, xm⟩).val = arcRealCutIndex cuts x :=
    Finset.orderIsoOfFin_symm_apply cuts rfl ⟨x, xm⟩
  have right : (iso.symm ⟨y, ym⟩).val = arcRealCutIndex cuts y :=
    Finset.orderIsoOfFin_symm_apply cuts rfl ⟨y, ym⟩
  rw [← left, ← right]
  exact iso.symm.le_iff_le

public theorem arcRealCutIndex_lt_iff {cuts : Finset ℝ} {x y : ℝ} (xm : x ∈ cuts) (ym : y ∈ cuts) :
    arcRealCutIndex cuts x < arcRealCutIndex cuts y ↔ x < y := by
  simpa only [not_le] using not_congr (arcRealCutIndex_le_iff ym xm)

public theorem arcRealCut_mono {cuts : Finset ℝ} {hi : ℝ} (upper : ∀ x ∈ cuts, x ≤ hi) :
    Monotone (arcRealCut cuts hi) := by
  intro i j le
  by_cases fitJ : j < cuts.card
  · have fitI := le.trans_lt fitJ
    rw [arcRealCut, dite_eq_left fitI, arcRealCut, dite_eq_left fitJ]
    exact (cuts.orderIsoOfFin rfl).monotone (show (⟨i, fitI⟩ : Fin cuts.card) ≤ ⟨j, fitJ⟩ from le)
  · have last : arcRealCut cuts hi j = hi := by simp [arcRealCut, fitJ]
    rw [last]
    by_cases fitI : i < cuts.card
    · rw [arcRealCut, dite_eq_left fitI]
      exact upper _ (cuts.orderIsoOfFin rfl ⟨i, fitI⟩).property
    · rw [arcRealCut, dite_eq_right fitI]

public theorem arcRealCut_mem {cuts : Finset ℝ} (hi : ℝ) {i : ℕ} (fit : i < cuts.card) :
    arcRealCut cuts hi i ∈ cuts := by
  rw [arcRealCut, dite_eq_left fit]
  exact (cuts.orderIsoOfFin rfl ⟨i, fit⟩).property

public theorem arcRealCut_strict {cuts : Finset ℝ} (hi : ℝ) {i j : ℕ}
    (strict : i < j) (fit : j < cuts.card) : arcRealCut cuts hi i < arcRealCut cuts hi j := by
  have fitI := strict.trans fit
  rw [arcRealCut, dite_eq_left fitI, arcRealCut, dite_eq_left fit]
  exact (cuts.orderIsoOfFin rfl).strictMono (show (⟨i, fitI⟩ : Fin cuts.card) < ⟨j, fit⟩ from strict)

public theorem arcInputCutSet_encoding {A : Type*} (records : Finset A)
    (start stop : A → ℝ) {lo hi : ℝ} (positive : lo < hi)
    (bounds : ∀ r ∈ records, lo ≤ start r ∧ start r < stop r ∧ stop r ≤ hi) :
    let cuts := arcInputCutSet records start stop lo hi
    let index := arcRealCutIndex cuts
    let cut := arcRealCut cuts hi
    Monotone cut ∧ index lo < index hi ∧ index hi < cuts.card ∧
      cut (index lo) = lo ∧ cut (index hi) = hi ∧
      (∀ i ≤ index hi, cut i ∈ cuts) ∧
      ∀ r ∈ records, index lo ≤ index (start r) ∧ index (start r) < index (stop r) ∧
        index (stop r) ≤ index hi ∧ cut (index (start r)) = start r ∧ cut (index (stop r)) = stop r := by
  let cuts := arcInputCutSet records start stop lo hi
  have loMem : lo ∈ cuts :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))))
  have hiMem : hi ∈ cuts := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (by simp))))
  have upper : ∀ x ∈ cuts, x ≤ hi := by
    intro x mem
    rcases Finset.mem_union.mp mem with original | stopMem
    · rcases Finset.mem_union.mp original with boundary | startMem
      · simp only [Finset.mem_insert, Finset.mem_singleton] at boundary
        rcases boundary with rfl | rfl
        · exact positive.le
        · exact le_rfl
      · obtain ⟨r, present, rfl⟩ := Finset.mem_image.mp startMem
        exact (bounds r present).2.1.le.trans (bounds r present).2.2
    · obtain ⟨r, present, rfl⟩ := Finset.mem_image.mp stopMem
      exact (bounds r present).2.2
  refine ⟨arcRealCut_mono upper, (arcRealCutIndex_lt_iff loMem hiMem).mpr positive, arcRealCutIndex_fit hiMem,
    arcRealCut_at_index loMem _, arcRealCut_at_index hiMem _,
    fun _ b ↦ arcRealCut_mem _ (b.trans_lt (arcRealCutIndex_fit hiMem)), ?_⟩
  intro r present
  have startMem : start r ∈ cuts :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ present))))
  have stopMem : stop r ∈ cuts := Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ present))
  obtain ⟨loR, width, hiR⟩ := bounds r present
  exact ⟨(arcRealCutIndex_le_iff loMem startMem).mpr loR, (arcRealCutIndex_lt_iff startMem stopMem).mpr width,
    (arcRealCutIndex_le_iff stopMem hiMem).mpr hiR, arcRealCut_at_index startMem _, arcRealCut_at_index stopMem _⟩

#print axioms arcInputCutSet_card_le
#print axioms arcRealCut_at_index
#print axioms arcRealCut_strict
#print axioms arcInputCutSet_encoding

end BaselineAudit
