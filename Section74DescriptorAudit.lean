module

public import IntervalRowSemanticsAudit
public import Section74ScheduleAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

public theorem exists_sampleRowBlockPartition {m n : ℕ}
    (sample : Fin m → Bool) (matrix : Fin m → Fin n → Bool)
    (source target : Fin n ≃ Fin n)
    (sourceRespects : Respects sample (fun i x ↦ matrix i (source.symm x)))
    (targetRespects : Respects sample (fun i x ↦ matrix i (target.symm x))) :
    ∃ blocks : List RowBlock, ∃ members : RowBlock → Finset (Fin n),
      RowBlockPartition source target blocks members ∧
      blocks.length = (Finset.univ.image (sampleSignature sample matrix)).card ∧
      (∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔ SameSignature sample matrix x a) := by
  classical
  let key := sampleSignature sample matrix
  let keys := Finset.univ.image key
  let Key := { k // k ∈ keys }
  have witnesses (k : Key) : ∃ a : Fin n, key a = k.val := by
    obtain ⟨a, _, eq⟩ := Finset.mem_image.mp k.property
    exact ⟨a, eq⟩
  let anchor (k : Key) := Classical.choose (witnesses k)
  have anchorKey (k : Key) : key (anchor k) = k.val := Classical.choose_spec (witnesses k)
  have extent (order : Fin n ≃ Fin n)
      (respects : Respects sample (fun i x ↦ matrix i (order.symm x))) (k : Key) :
      ∃ lo hi : ℕ, lo < hi ∧ hi ≤ n ∧
        ∀ x : Fin n, key x = k.val ↔ lo ≤ (order x).val ∧ (order x).val < hi := by
    obtain ⟨lo, hi, positive, fit, block⟩ :=
      exists_signatureBlock_endpoints sample (fun i x ↦ matrix i (order.symm x))
        respects (order (anchor k))
    refine ⟨lo, hi, positive, fit, fun x ↦ ?_⟩
    rw [← anchorKey k, sampleSignature_eq_iff sample matrix]
    simpa only [SameSignature, Equiv.symm_apply_apply] using block (order x)
  choose sl sh sp sf src using extent source sourceRespects
  choose tl th tp tf dst using extent target targetRespects
  let block (k : Key) : RowBlock := ⟨sl k, sh k, tl k, th k⟩
  let before (a b : Key) := decide (tl a ≤ tl b)
  let sorted := keys.attach.toList.mergeSort before
  let blocks := sorted.map block
  let members (b : RowBlock) := Finset.univ.filter (fun x : Fin n ↦
    b.destLo ≤ (target x).val ∧ (target x).val < b.destHi)
  have order : sorted.Pairwise (fun a b ↦ tl a ≤ tl b) := by
    have h := List.pairwise_mergeSort (le := before)
      (fun a b c ab bc ↦ decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
      (fun a b ↦ by simp [before]; exact le_total (tl a) (tl b)) keys.attach.toList
    simpa only [before, decide_eq_true_eq] using h
  have permutation : sorted.Perm keys.attach.toList := List.mergeSort_perm _ _
  have unique : sorted.Nodup := permutation.nodup_iff.mpr (Finset.nodup_toList _)
  have disjoint : blocks.Pairwise (fun a b ↦ a.destHi ≤ b.destLo) := by
    change (sorted.map block).Pairwise _
    apply List.pairwise_map.mpr
    refine (order.and unique).imp ?_
    intro a b h
    change th a ≤ tl b
    by_contra! overlap
    let y : Fin n := target.symm ⟨tl b, (tp b).trans_le (tf b)⟩
    have pos : (target y).val = tl b := by simp [y]
    have ya := (dst a y).mpr ⟨by rw [pos]; exact h.1, by rwa [pos]⟩
    have yb := (dst b y).mpr ⟨by rw [pos], by rw [pos]; exact tp b⟩
    exact h.2 (Subtype.ext (ya.symm.trans yb))
  have memClass (k : Key) (x : Fin n) : x ∈ members (block k) ↔ key x = k.val := by
    simpa [members, block] using (dst k x).symm
  refine ⟨blocks, members, ?_, ?_, ?_⟩
  · constructor
    · intro b hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact (sp k).le
    · intro b hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact sf k
    · intro b hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact (tp k).le
    · intro b hb
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact tf k
    · intro b hb x
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact (memClass k x).trans (src k x)
    · intro b _ x
      simp [members]
    · exact disjoint
    · intro x
      let k : Key := ⟨key x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
      have h : k ∈ sorted := permutation.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_attach _ _))
      exact ⟨block k, List.mem_map.mpr ⟨k, h, rfl⟩, (memClass k x).mpr rfl⟩
  · simp only [blocks, List.length_map, permutation.length_eq, Finset.length_toList, Finset.card_attach]
    rfl
  · intro b hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨anchor k, fun x ↦ (memClass k x).trans (by
      rw [← anchorKey k]
      exact sampleSignature_eq_iff sample matrix x (anchor k))⟩

public theorem roundConversion_rowBlockPartitions {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (transition : RoundConversion)
    (source target : Fin n ≃ Fin n)
    (sourceRespects : Respects (viewSample tag draw transition.views.1)
      (fun i x ↦ matrix i (source.symm x)))
    (targetRespects : Respects (viewSample tag draw transition.views.2)
      (fun i x ↦ matrix i (target.symm x))) :
    ∃ shared : Fin n ≃ Fin n, ∃ first last : List RowBlock,
      ∃ firstMembers lastMembers : RowBlock → Finset (Fin n),
        RowBlockPartition source shared first firstMembers ∧
        RowBlockPartition shared target last lastMembers ∧
        first.length = (Finset.univ.image (sampleSignature (viewSample tag draw transition.views.1) matrix)).card ∧
        last.length = (Finset.univ.image (sampleSignature (viewSample tag draw transition.views.2) matrix)).card ∧
        (∀ b ∈ first, ∃ a : Fin n, ∀ x : Fin n, x ∈ firstMembers b ↔
          SameSignature (viewSample tag draw transition.views.1) matrix x a) ∧
        (∀ b ∈ last, ∃ a : Fin n, ∀ x : Fin n, x ∈ lastMembers b ↔
          SameSignature (viewSample tag draw transition.views.2) matrix x a) := by
  obtain ⟨order, left, right⟩ := roundConversion_sharedOrder tag draw matrix transition
  obtain ⟨first, firstMembers, fp, fl, fc⟩ :=
    exists_sampleRowBlockPartition _ matrix source order.symm sourceRespects left
  obtain ⟨last, lastMembers, lp, ll, lc⟩ :=
    exists_sampleRowBlockPartition _ matrix order.symm target right targetRespects
  exact ⟨order.symm, first, last, firstMembers, lastMembers, fp, lp, fl, ll, fc, lc⟩

#print axioms exists_sampleRowBlockPartition
#print axioms roundConversion_rowBlockPartitions

end BaselineAudit
