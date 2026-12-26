module

public import ArcBucketAssignmentAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def rankPointBlocks (k : ℕ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Finset (ℕ × ℕ)
  | _, .leaf p => if k ∈ Ico p.1 p.2 then {p} else ∅
  | _, .branch p _ children =>
    if k ∈ Ico p.1 p.2 then insert p (Finset.univ.biUnion (fun i ↦ rankPointBlocks k (children i))) else ∅

private theorem rankPointBlocks_eq_empty {k depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (outside : k ∉ Ico tree.block.1 tree.block.2) : rankPointBlocks k tree = ∅ := by
  cases tree <;> simpa [RankThresholdTree.block, rankPointBlocks] using outside

public theorem rankPointBlocks_card_le {k fanout depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (disjoint : tree.disjointFanout fanout) : (rankPointBlocks k tree).card ≤ depth + 1 := by
  induction tree with
  | leaf p =>
    simp only [rankPointBlocks]
    split <;> simp
  | @branch depth p last children ih =>
    obtain ⟨valid, partition⟩ := layout
    obtain ⟨_, disjointChildren, unique⟩ := disjoint
    simp only [rankPointBlocks]
    split
    · rename_i contains
      obtain ⟨i, inside⟩ := (partition k).mp contains
      have eq : (Finset.univ.biUnion fun j ↦ rankPointBlocks k (children j)) =
          rankPointBlocks k (children i) := by
        ext block
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, mem⟩
          by_cases hit : k ∈ Ico (children j).block.1 (children j).block.2
          · rwa [unique k j i hit inside] at mem
          · rw [rankPointBlocks_eq_empty _ hit] at mem
            exact False.elim (Finset.notMem_empty _ mem)
        · exact fun mem ↦ ⟨i, mem⟩
      rw [eq]
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih i (valid i) (disjointChildren i)) _)
    · simp

private theorem rankIntervalBlocks_mem_pointBlocks {lo hi k depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    {p : ℕ × ℕ} (mem : p ∈ rankIntervalBlocks lo hi tree) (contains : k ∈ Ico p.1 p.2) :
    p ∈ rankPointBlocks k tree := by
  have parent := ((rankIntervalBlocks_mem_iff tree layout).mp ⟨p, mem, contains⟩).1
  induction tree with
  | leaf block =>
    simp only [rankIntervalBlocks] at mem
    split at mem
    · have hit : k ∈ Ico block.1 block.2 := parent
      rw [rankPointBlocks, ite_eq_left hit]
      exact mem
    · exact False.elim (Finset.notMem_empty _ mem)
  | branch block last children ih =>
    have hit : k ∈ Ico block.1 block.2 := parent
    simp only [rankIntervalBlocks] at mem
    simp only [rankPointBlocks, hit, ite_true]
    split at mem
    · exact False.elim (Finset.notMem_empty _ mem)
    · split at mem
      · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp mem))
      · obtain ⟨i, _, child⟩ := Finset.mem_biUnion.mp mem
        have valid := layout.1 i
        have inside := ((rankIntervalBlocks_mem_iff _ valid).mp ⟨p, child, contains⟩).1
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_univ _, ih i valid child inside⟩))

public theorem activeArcBuckets_card_le {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth fanout : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (disjoint : tree.disjointFanout fanout) (k : ℕ) :
    let active := ((arcBucketAssignments records start stop tree).image Prod.fst).filter
      (fun p ↦ k ∈ Ico p.1 p.2)
    active.card ≤ depth + 1 := by
  refine (Finset.card_le_card (t := rankPointBlocks k tree) ?_).trans
    (rankPointBlocks_card_le tree layout disjoint)
  intro block mem
  obtain ⟨assigned, atom⟩ := Finset.mem_filter.mp mem
  obtain ⟨⟨p, r⟩, assignment, heq⟩ := Finset.mem_image.mp assigned
  change p = block at heq
  subst p
  exact rankIntervalBlocks_mem_pointBlocks tree layout
    ((arcBucketAssignments_mem records start stop tree block r).mp assignment).2 atom

#print axioms rankPointBlocks_card_le
#print axioms activeArcBuckets_card_le

end BaselineAudit
