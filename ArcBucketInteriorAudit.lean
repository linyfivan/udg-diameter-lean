module

public import ArcBucketPathAudit

namespace BaselineAudit

open Set

public theorem cutAtom_mem_closedBlock_iff (cut : ℕ → ℝ) (ordered : Monotone cut)
    {x : ℝ} {k : ℕ} (inside : x ∈ Ioo (cut k) (cut (k + 1))) (p : ℕ × ℕ) :
    x ∈ Icc (cut p.1) (cut p.2) ↔ k ∈ Ico p.1 p.2 := by
  constructor
  · intro hit
    constructor
    · by_contra! outside
      exact (inside.2.trans_le (ordered (Nat.succ_le_of_lt outside))).not_ge hit.1
    · by_contra! outside
      exact ((ordered outside).trans_lt inside.1).not_ge hit.2
  · intro hit
    exact ⟨(ordered hit.1).trans inside.1.le, inside.2.le.trans (ordered hit.2)⟩

public theorem arcBucketAssignments_interiorAtom {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (cut : ℕ → ℝ) (ordered : Monotone cut)
    (r : A) (beginning : tree.block.1 ≤ start r) (ending : stop r ≤ tree.block.2)
    (positive : start r < stop r) {x : ℝ} {k : ℕ} (inside : x ∈ Ioo (cut k) (cut (k + 1))) :
    (∃ p, (p, r) ∈ arcBucketAssignments records start stop tree ∧ k ∈ Ico p.1 p.2) ↔
      r ∈ records ∧ x ∈ Icc (cut (start r)) (cut (stop r)) := by
  simpa only [cutAtom_mem_closedBlock_iff cut ordered inside] using
    (arcBucketAssignments_exact records start stop tree layout cut ordered r
      beginning ending positive x)

#print axioms cutAtom_mem_closedBlock_iff
#print axioms arcBucketAssignments_interiorAtom

end BaselineAudit
