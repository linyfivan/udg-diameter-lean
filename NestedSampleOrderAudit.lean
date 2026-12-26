module

public import GlobalRestrictionAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

@[expose] public def sampleSignature {m n : ℕ} (sample : Fin m → Bool)
    (row : Fin m → Fin n → Bool) (x : Fin n) : List Bool :=
  ((List.finRange m).filter sample).map (fun i ↦ row i x)

public theorem sampleSignature_eq_iff {m n : ℕ} (sample : Fin m → Bool)
    (row : Fin m → Fin n → Bool) (x y : Fin n) :
    sampleSignature sample row x = sampleSignature sample row y ↔ SameSignature sample row x y := by
  simp only [sampleSignature, List.map_eq_map_iff, List.mem_filter, List.mem_finRange, true_and]
  rfl

@[expose] public def nestedSampleKey {m n : ℕ} (coarse fine : Fin m → Bool)
    (row : Fin m → Fin n → Bool) (x : Fin n) : List Bool ×ₗ List Bool :=
  toLex (sampleSignature coarse row x, sampleSignature fine row x)

public theorem nestedSampleOrder_respects {m n : ℕ} (coarse fine : Fin m → Bool)
    (row : Fin m → Fin n → Bool) (order : Fin n → Fin n)
    (nested : ∀ i, coarse i = true → fine i = true)
    (sorted : Monotone (nestedSampleKey coarse fine row ∘ order)) :
    Respects coarse (fun i x ↦ row i (order x)) ∧
      Respects fine (fun i x ↦ row i (order x)) := by
  constructor
  · intro a b c ab bc agree
    have a_c := (sampleSignature_eq_iff coarse row (order a) (order c)).mpr agree
    have a_b := Prod.Lex.monotone_fst_ofLex (sorted ab)
    have b_c := Prod.Lex.monotone_fst_ofLex (sorted bc)
    change sampleSignature coarse row (order a) ≤ sampleSignature coarse row (order b) at a_b
    change sampleSignature coarse row (order b) ≤ sampleSignature coarse row (order c) at b_c
    exact (sampleSignature_eq_iff coarse row (order a) (order b)).mp
      (le_antisymm a_b (b_c.trans a_c.ge))
  · intro a b c ab bc agree
    have fineEq := (sampleSignature_eq_iff fine row (order a) (order c)).mpr agree
    have coarseEq := (sampleSignature_eq_iff coarse row (order a) (order c)).mpr
      (fun i hi ↦ agree i (nested i hi))
    have keyEq : nestedSampleKey coarse fine row (order a) = nestedSampleKey coarse fine row (order c) := by
      simp only [nestedSampleKey, coarseEq, fineEq]
    have h := le_antisymm (sorted ab) ((sorted bc).trans keyEq.ge)
    exact (sampleSignature_eq_iff fine row (order a) (order b)).mp
      (congrArg (fun k : List Bool ×ₗ List Bool ↦ (ofLex k).2) h)

public theorem respects_columnRestriction {m n k : ℕ} (sample : Fin m → Bool)
    (row : Fin m → Fin n → Bool) {restrict : Fin k → Fin n}
    (increasing : Monotone restrict) (respects : Respects sample row) :
    Respects sample (fun i x ↦ row i (restrict x)) :=
  fun _ _ _ ab bc agree ↦ respects _ _ _ (increasing ab) (increasing bc) agree

public theorem exists_nestedSampleOrder {m n : ℕ} (coarse fine : Fin m → Bool)
    (row : Fin m → Fin n → Bool) :
    ∃ order : Fin n ≃ Fin n, Monotone (nestedSampleKey coarse fine row ∘ order) := by
  let key := nestedSampleKey coarse fine row
  let input := List.finRange n
  let out := input.mergeSort (fun x y ↦ decide (key x ≤ key y))
  have perm : out.Perm input := List.mergeSort_perm _ _
  have len : out.length = n := perm.length_eq.trans List.length_finRange
  have sorted : out.Pairwise (fun x y ↦ key x ≤ key y) := by
    have order := List.pairwise_mergeSort (le := fun x y ↦ decide (key x ≤ key y))
      (fun a b c ab bc ↦ decide_eq_true ((of_decide_eq_true ab).trans (of_decide_eq_true bc)))
      (fun a b ↦ by simp; exact le_total (key a) (key b)) input
    simpa only [decide_eq_true_eq] using order
  have unique : out.Nodup := perm.nodup_iff.mpr (List.nodup_finRange n)
  let get (i : Fin n) : Fin n := out[i.val]'(len.symm ▸ i.isLt)
  have injective : Function.Injective get := by
    intro a b eq
    apply Fin.ext
    rcases lt_trichotomy a.val b.val with lt | eq | gt
    · exact False.elim ((List.pairwise_iff_getElem.mp unique a.val b.val
        (len.symm ▸ a.isLt) (len.symm ▸ b.isLt) lt) eq)
    · exact eq
    · exact False.elim ((List.pairwise_iff_getElem.mp unique b.val a.val
        (len.symm ▸ b.isLt) (len.symm ▸ a.isLt) gt) eq.symm)
  let order := Equiv.ofBijective get ⟨injective, Finite.surjective_of_injective injective⟩
  refine ⟨order, ?_⟩
  intro a b h
  rcases lt_or_eq_of_le h with lt | rfl
  · exact List.pairwise_iff_getElem.mp sorted a.val b.val
      (len.symm ▸ a.isLt) (len.symm ▸ b.isLt) lt
  · exact le_rfl

public theorem exists_signatureBlock_endpoints {m n : ℕ} (sample : Fin m → Bool)
    (row : Fin m → Fin n → Bool) (respects : Respects sample row) (anchor : Fin n) :
    ∃ lo hi : ℕ, lo < hi ∧ hi ≤ n ∧
      ∀ x : Fin n, SameSignature sample row x anchor ↔ lo ≤ x.val ∧ x.val < hi := by
  classical
  let block := Finset.univ.filter (fun x ↦ SameSignature sample row x anchor)
  have anchorMem : anchor ∈ block := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ ↦ rfl⟩
  let nonempty : block.Nonempty := ⟨anchor, anchorMem⟩
  let first := block.min' nonempty
  let last := block.max' nonempty
  have firstMem : first ∈ block := Finset.min'_mem _ _
  have lastMem : last ∈ block := Finset.max'_mem _ _
  have firstLast : first ≤ last := Finset.min'_le _ _ lastMem
  have firstAgree := (Finset.mem_filter.mp firstMem).2
  have lastAgree := (Finset.mem_filter.mp lastMem).2
  refine ⟨first.val, last.val + 1, Nat.lt_succ_of_le firstLast, last.isLt, ?_⟩
  intro x
  constructor
  · intro agree
    have member : x ∈ block := Finset.mem_filter.mpr ⟨Finset.mem_univ _, agree⟩
    exact ⟨Finset.min'_le _ _ member, Nat.lt_succ_of_le (Finset.le_max' _ _ member)⟩
  · rintro ⟨lower, upper⟩
    have agree := respects first x last lower (Nat.le_of_lt_succ upper)
      (fun i hi ↦ (firstAgree i hi).trans (lastAgree i hi).symm)
    exact fun i hi ↦ (agree i hi).symm.trans (firstAgree i hi)

#print axioms nestedSampleOrder_respects
#print axioms respects_columnRestriction
#print axioms exists_nestedSampleOrder
#print axioms exists_signatureBlock_endpoints

end BaselineAudit
