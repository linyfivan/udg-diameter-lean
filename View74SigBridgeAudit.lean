module

public import Order74SortAudit
public import Section74RefinementLoopAudit
public import Section74ScheduleAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

private theorem sigBridge_refinementKey_eq {a b : ℕ} {x y : Bool} :
    signatureRefinementKey a x = signatureRefinementKey b y ↔ a = b ∧ x = y := by
  cases x <;> cases y <;> simp [signatureRefinementKey] <;> omega

public theorem refineMembershipRows_eq_iff {n : ℕ} (rows : List (Fin n → Bool))
    (old : Fin n → ℕ) (x y : Fin n) :
    refineMembershipRows old rows x = refineMembershipRows old rows y ↔
      old x = old y ∧ ∀ r ∈ rows, r x = r y := by
  induction rows generalizing old with
  | nil => simp [refineMembershipRows]
  | cons bit rest ih =>
    change refineMembershipRows
        (numberRefinementKeys fun z ↦ signatureRefinementKey (old z) (bit z)) rest x =
      refineMembershipRows
        (numberRefinementKeys fun z ↦ signatureRefinementKey (old z) (bit z)) rest y ↔ _
    rw [ih, (numberRefinementKeys_spec _).2, sigBridge_refinementKey_eq]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

public theorem refineMembershipRows_zero_eq_iff {n : ℕ} (rows : List (Fin n → Bool))
    (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      ∀ r ∈ rows, r x = r y := by
  rw [refineMembershipRows_eq_iff]
  simp

public theorem refineMembershipRows_partition_congr {n : ℕ} {rows rows' : List (Fin n → Bool)}
    (same : ∀ r, r ∈ rows ↔ r ∈ rows') (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      refineMembershipRows (fun _ ↦ 0) rows' x = refineMembershipRows (fun _ ↦ 0) rows' y := by
  rw [refineMembershipRows_zero_eq_iff, refineMembershipRows_zero_eq_iff]
  exact forall_congr' fun r ↦ imp_congr_left (same r)

public structure SampleRowList {m n : ℕ} (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (idx : List (Fin m)) (rows : List (Fin n → Bool)) : Prop where
  rows_eq : rows = idx.map row
  nodup : idx.Nodup
  mem_iff : ∀ i, i ∈ idx ↔ sample i = true

public theorem SampleRowList.perm {m n : ℕ} {sample : Fin m → Bool}
    {row : Fin m → Fin n → Bool} {idx : List (Fin m)} {rows : List (Fin n → Bool)}
    (h : SampleRowList sample row idx rows) :
    idx.Perm ((List.finRange m).filter sample) := by
  refine (List.perm_ext_iff_of_nodup h.nodup ((List.nodup_finRange m).filter _)).mpr ?_
  intro i
  simp [h.mem_iff]

public theorem SampleRowList.of_perm {m n : ℕ} {sample : Fin m → Bool}
    {row : Fin m → Fin n → Bool} {idx : List (Fin m)}
    (perm : idx.Perm ((List.finRange m).filter sample)) :
    SampleRowList sample row idx (idx.map row) := by
  refine ⟨rfl, perm.nodup_iff.mpr ((List.nodup_finRange m).filter _), fun i ↦ ?_⟩
  rw [perm.mem_iff]
  simp

public theorem SampleRowList.labels_eq_iff_sameSignature {m n : ℕ} {sample : Fin m → Bool}
    {row : Fin m → Fin n → Bool} {idx : List (Fin m)} {rows : List (Fin n → Bool)}
    (h : SampleRowList sample row idx rows) (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      SameSignature sample row x y := by
  rw [refineMembershipRows_zero_eq_iff, h.rows_eq]
  unfold SameSignature
  constructor
  · intro all i hi
    exact all _ (List.mem_map.mpr ⟨i, (h.mem_iff i).mpr hi, rfl⟩)
  · intro same r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact same i ((h.mem_iff i).mp hi)

public theorem SampleRowList.labels_eq_iff {m n : ℕ} {sample : Fin m → Bool}
    {row : Fin m → Fin n → Bool} {idx : List (Fin m)} {rows : List (Fin n → Bool)}
    (h : SampleRowList sample row idx rows) (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) rows x = refineMembershipRows (fun _ ↦ 0) rows y ↔
      sampleSignature sample row x = sampleSignature sample row y :=
  (h.labels_eq_iff_sameSignature x y).trans (sampleSignature_eq_iff sample row x y).symm

public theorem view74Labels_eq_iff_sampleSignature {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (row : Fin m → Fin n → Bool)
    {blocks : List (List (Fin n → Bool))} {idx : List (Fin m)}
    (rowsOk : SampleRowList (viewSample tag draw view) row idx blocks.flatten) (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) blocks.flatten x =
        refineMembershipRows (fun _ ↦ 0) blocks.flatten y ↔
      sampleSignature (viewSample tag draw view) row x =
        sampleSignature (viewSample tag draw view) row y :=
  rowsOk.labels_eq_iff x y

public theorem view74Labels_eq_iff_sameSignature {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (row : Fin m → Fin n → Bool)
    {blocks : List (List (Fin n → Bool))} {idx : List (Fin m)}
    (rowsOk : SampleRowList (viewSample tag draw view) row idx blocks.flatten) (x y : Fin n) :
    refineMembershipRows (fun _ ↦ 0) blocks.flatten x =
        refineMembershipRows (fun _ ↦ 0) blocks.flatten y ↔
      SameSignature (viewSample tag draw view) row x y :=
  rowsOk.labels_eq_iff_sameSignature x y

public theorem IsStableOrder.lt_of_mem {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) {x : ℕ} (hx : x ∈ ord) : x < k :=
  List.mem_range.mp (h.1.subset hx)

public theorem IsStableOrder.nodup {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) : ord.Nodup :=
  h.1.nodup_iff.mpr List.nodup_range

@[expose] public def IsStableOrder.equiv {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) : Fin k ≃ Fin k where
  toFun r := ⟨ord[r.val]'(by rw [h.length]; exact r.isLt), h.lt_of_mem (List.getElem_mem _)⟩
  invFun x := ⟨ord.idxOf x.val, lt_of_lt_of_eq
    (List.idxOf_lt_length_of_mem (h.1.mem_iff.mpr (List.mem_range.mpr x.isLt))) h.length⟩
  left_inv r := Fin.ext (h.nodup.idxOf_getElem _ _)
  right_inv x := Fin.ext (List.getElem_idxOf _)

public theorem IsStableOrder.equiv_apply {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) (r : Fin k) :
    (h.equiv r).val = ord[r.val]'(by rw [h.length]; exact r.isLt) := by
  unfold IsStableOrder.equiv
  rfl

public theorem IsStableOrder.equiv_symm_apply {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) (x : Fin k) : (h.equiv.symm x).val = ord.idxOf x.val := by
  unfold IsStableOrder.equiv
  rfl

public theorem IsStableOrder.equiv_symm_getElem {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) (r : ℕ) (hr : r < ord.length) :
    (h.equiv.symm ⟨ord[r], h.lt_of_mem (List.getElem_mem hr)⟩).val = r := by
  rw [h.equiv_symm_apply]
  exact h.nodup.idxOf_getElem r hr

public theorem IsStableOrder.equiv_congr {key : ℕ → ℕ} {k : ℕ} {ord ord' : List ℕ}
    (h : IsStableOrder key k ord) (h' : IsStableOrder key k ord') : h.equiv = h'.equiv := by
  obtain rfl := h.unique h'
  rfl

public theorem IsStableOrder.equiv_before {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) {r r' : Fin k} (lt : r < r') :
    StableBefore key (h.equiv r).val (h.equiv r').val := by
  rw [h.equiv_apply, h.equiv_apply]
  exact List.pairwise_iff_getElem.mp h.2 r.val r'.val _ _ lt

public theorem IsStableOrder.monotone_key {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) : Monotone (fun r : Fin k ↦ key (h.equiv r).val) := by
  intro r r' le
  rcases le.lt_or_eq with lt | rfl
  · rcases h.equiv_before lt with c | ⟨c, _⟩
    · exact c.le
    · exact c.le
  · exact le_rfl

public theorem IsStableOrder.respects {m n : ℕ} {key : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder key n ord) (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (classes : ∀ x y : Fin n, key x.val = key y.val ↔ SameSignature sample row x y) :
    Respects sample (fun i r ↦ row i (h.equiv r)) := by
  intro a b c ab bc same
  have ac : key (h.equiv a).val = key (h.equiv c).val := (classes _ _).mpr same
  have hab : key (h.equiv a).val ≤ key (h.equiv b).val := h.monotone_key ab
  have hbc : key (h.equiv b).val ≤ key (h.equiv c).val := h.monotone_key bc
  exact (classes _ _).mp (by omega)

public theorem IsStableOrder.respects_symm {m n : ℕ} {key : ℕ → ℕ} {ord : List ℕ}
    (h : IsStableOrder key n ord) (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (classes : ∀ x y : Fin n, key x.val = key y.val ↔ SameSignature sample row x y) :
    Respects sample (fun i r ↦ row i (h.equiv.symm.symm r)) := by
  simpa only [Equiv.symm_symm] using h.respects sample row classes

public theorem view74Order_respects {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (row : Fin m → Fin n → Bool)
    {blocks : List (List (Fin n → Bool))} {idx : List (Fin m)}
    (rowsOk : SampleRowList (viewSample tag draw view) row idx blocks.flatten)
    {key : ℕ → ℕ} (keyEq : ∀ x : Fin n, key x.val = refineMembershipRows (fun _ ↦ 0) blocks.flatten x)
    {ord : List ℕ} (sorted : IsStableOrder key n ord) :
    Respects (viewSample tag draw view) (fun i r ↦ row i (sorted.equiv r)) ∧
      Respects (viewSample tag draw view) (fun i r ↦ row i (sorted.equiv.symm.symm r)) := by
  have classes : ∀ x y : Fin n, key x.val = key y.val ↔
      SameSignature (viewSample tag draw view) row x y := by
    intro x y
    rw [keyEq, keyEq]
    exact rowsOk.labels_eq_iff_sameSignature x y
  exact ⟨sorted.respects _ row classes, sorted.respects_symm _ row classes⟩

public theorem SampleRowList.length_eq {m n : ℕ} {sample : Fin m → Bool}
    {row : Fin m → Fin n → Bool} {idx : List (Fin m)} {rows : List (Fin n → Bool)}
    (h : SampleRowList sample row idx rows) :
    rows.length = (Finset.univ.filter (fun i ↦ sample i = true)).card := by
  rw [h.rows_eq, List.length_map, ← List.toFinset_card_of_nodup h.nodup]
  congr 1
  ext i
  simp [h.mem_iff]

public theorem viewSample_card_le_viewRows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) :
    (Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card ≤
      (viewRows tag view).card := by
  apply Finset.card_le_card
  intro i hi
  have hi' : viewSample tag draw view i = true := (Finset.mem_filter.mp hi).2
  simp only [viewSample, Bool.and_eq_true, decide_eq_true_eq] at hi'
  exact hi'.1

public theorem view74Rows_length_eq {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (row : Fin m → Fin n → Bool)
    {blocks : List (List (Fin n → Bool))} {idx : List (Fin m)}
    (rowsOk : SampleRowList (viewSample tag draw view) row idx blocks.flatten) :
    blocks.flatten.length =
      (Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card :=
  rowsOk.length_eq

public theorem view74Rows_length_le_viewRows {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (row : Fin m → Fin n → Bool)
    {blocks : List (List (Fin n → Bool))} {idx : List (Fin m)}
    (rowsOk : SampleRowList (viewSample tag draw view) row idx blocks.flatten) :
    blocks.flatten.length ≤ (viewRows tag view).card := by
  rw [rowsOk.length_eq]
  exact viewSample_card_le_viewRows tag draw view

#print axioms refineMembershipRows_eq_iff
#print axioms refineMembershipRows_zero_eq_iff
#print axioms refineMembershipRows_partition_congr
#print axioms SampleRowList.perm
#print axioms SampleRowList.of_perm
#print axioms SampleRowList.labels_eq_iff_sameSignature
#print axioms SampleRowList.labels_eq_iff
#print axioms view74Labels_eq_iff_sampleSignature
#print axioms view74Labels_eq_iff_sameSignature
#print axioms IsStableOrder.lt_of_mem
#print axioms IsStableOrder.nodup
#print axioms IsStableOrder.equiv
#print axioms IsStableOrder.equiv_apply
#print axioms IsStableOrder.equiv_symm_apply
#print axioms IsStableOrder.equiv_symm_getElem
#print axioms IsStableOrder.equiv_congr
#print axioms IsStableOrder.equiv_before
#print axioms IsStableOrder.monotone_key
#print axioms IsStableOrder.respects
#print axioms IsStableOrder.respects_symm
#print axioms view74Order_respects
#print axioms SampleRowList.length_eq
#print axioms viewSample_card_le_viewRows
#print axioms view74Rows_length_eq
#print axioms view74Rows_length_le_viewRows

end BaselineAudit
