module

public import CanonicalIntervalCoverAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcBucketAssignments {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) :
    Finset ((ℕ × ℕ) × A) := by
  classical
  exact records.biUnion fun r ↦ (rankIntervalBlocks (start r) (stop r) tree).image (fun p ↦ (p, r))

public theorem arcBucketAssignments_mem {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (p : ℕ × ℕ) (r : A) :
    (p, r) ∈ arcBucketAssignments records start stop tree ↔
      r ∈ records ∧ p ∈ rankIntervalBlocks (start r) (stop r) tree := by
  classical
  simp only [arcBucketAssignments, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨source, member, block, selected, blockEq, sourceEq⟩
    subst source
    subst block
    exact ⟨member, selected⟩
  · rintro ⟨member, selected⟩
    exact ⟨r, member, p, selected, rfl, rfl⟩

public theorem arcBucketAssignments_exact {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (cut : ℕ → ℝ) (order : Monotone cut)
    (r : A) (beginning : tree.block.1 ≤ start r) (ending : stop r ≤ tree.block.2)
    (positive : start r < stop r) (x : ℝ) :
    (∃ p, (p, r) ∈ arcBucketAssignments records start stop tree ∧ x ∈ Icc (cut p.1) (cut p.2)) ↔
      r ∈ records ∧ x ∈ Icc (cut (start r)) (cut (stop r)) := by
  have cover := rankIntervalBlocks_closedCoverage tree layout cut order beginning ending positive x
  constructor
  · rintro ⟨p, mem, inside⟩
    obtain ⟨source, block⟩ := (arcBucketAssignments_mem records start stop tree p r).mp mem
    exact ⟨source, cover.mp ⟨p, block, inside⟩⟩
  · rintro ⟨source, inside⟩
    obtain ⟨p, block, active⟩ := cover.mpr inside
    exact ⟨p, (arcBucketAssignments_mem records start stop tree p r).mpr ⟨source, block⟩, active⟩

public theorem arcBucketAssignments_card_le {A : Type*} (records : Finset A)
    (start stop : A → ℕ) (depth base len : ℕ)
    (nonempty : 0 < len) (capacity : len ≤ 2 ^ depth) :
    (arcBucketAssignments records start stop (canonicalRankLayout 2 depth base len)).card ≤
      records.card * (1 + 2 * depth * 2) := by
  classical
  unfold arcBucketAssignments
  calc
    _ ≤ ∑ r ∈ records, ((rankIntervalBlocks (start r) (stop r)
        (canonicalRankLayout 2 depth base len)).image (fun p ↦ (p, r))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ records, (1 + 2 * depth * 2) := Finset.sum_le_sum fun r _ ↦
      Finset.card_image_le.trans
        (canonicalRankIntervalBlocks_card_le (start r) (stop r) 2 depth base len
          (by decide) nonempty capacity)
    _ = _ := by simp

#print axioms arcBucketAssignments_mem
#print axioms arcBucketAssignments_exact
#print axioms arcBucketAssignments_card_le

end BaselineAudit
