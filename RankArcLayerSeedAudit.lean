module

public import RankAttachmentBudgetAudit
public import RankArcCacheBudgetAudit
import all CanonicalIntervalCoverAudit

namespace BaselineAudit

open Set

private theorem rankChildLengths_sum {depth last : ℕ} {p : ℕ × ℕ}
    {children : Fin (last + 1) → RankThresholdTree (ℕ × ℕ) depth}
    (layout : (RankThresholdTree.branch p last children).isRankLayout)
    {fanout : ℕ} (disjoint : (RankThresholdTree.branch p last children).disjointFanout fanout) :
    (∑ i, ((children i).block.2 - (children i).block.1)) = p.2 - p.1 := by
  let ranks := fun i ↦ Finset.Ico (children i).block.1 (children i).block.2
  have eq : Finset.univ.biUnion ranks = Finset.Ico p.1 p.2 := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, ranks, Finset.mem_Ico]
    exact (layout.2 k).symm
  have separated : ((Finset.univ : Finset (Fin (last + 1))) : Set (Fin (last + 1))).PairwiseDisjoint ranks := by
    intro i _ j _ different
    apply Finset.disjoint_left.mpr
    intro k ik jk
    exact different (disjoint.2.2 k i j (Finset.mem_Ico.mp ik) (Finset.mem_Ico.mp jk))
  have card := (Finset.card_biUnion separated).symm
  rw [eq] at card
  simpa only [ranks, Nat.card_Ico] using card

public theorem buildRankArcCache_layerNodes_le {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ)
    {depth fanout : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (disjoint : tree.disjointFanout fanout)
    (records : Finset A) (level : ℕ) :
    rankArcLayerSum (fun _ ↦ 1) level (buildRankArcCache start stop center R lo hi tree records) ≤
      tree.block.2 - tree.block.1 := by
  induction level generalizing depth tree records with
  | zero =>
    have width := rankLayout_block_positive tree layout
    change 1 ≤ _
    omega
  | succ level ih =>
    cases tree with
    | leaf p => exact Nat.zero_le _
    | branch p last children =>
      let childSet := fun i ↦ childBlockRecords records start stop p (children i).block
      change (∑ i, rankArcLayerSum (fun _ ↦ 1) level
        (buildRankArcCache start stop center R lo hi (children i) (childSet i))) ≤ p.2 - p.1
      exact (Finset.sum_le_sum fun i _ ↦ ih (children i) (layout.1 i)
        (disjoint.2.1 i) (childSet i)).trans_eq (rankChildLengths_sum layout disjoint)

public theorem buildRankArcCache_ownedLayer_le {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) (level : ℕ) :
    rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) level (buildRankArcCache start stop center R lo hi tree records) ≤
      rankAttachedMass start stop tree records := by
  induction level generalizing depth tree records with
  | zero =>
    cases tree with
    | leaf p =>
      exact (buildOwnArcField_spec (wholeBlockRecords records start stop p) center R lo hi positive
        (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).2
    | branch p last children =>
      exact (buildOwnArcField_spec (wholeBlockRecords records start stop p) center R lo hi positive
        (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).2.trans (Nat.le_add_right _ _)
  | succ level ih =>
    cases tree with
    | leaf p => exact Nat.zero_le _
    | branch p last children =>
      let childSet := fun i ↦ childBlockRecords records start stop p (children i).block
      change (∑ i, rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) level
        (buildRankArcCache start stop center R lo hi (children i) (childSet i))) ≤
        (wholeBlockRecords records start stop p).card + ∑ i, rankAttachedMass start stop (children i) (childSet i)
      exact (Finset.sum_le_sum fun i _ ↦ ih (children i) (childSet i)
        (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).trans (Nat.le_add_left _ _)

public theorem buildRankArcCache_leafLayer_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A) :
    let cache := buildRankArcCache start stop center R lo hi tree records
    rankArcLayerSum RankArcCacheNode.pieceCount depth cache =
      3 * rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) depth cache := by
  induction tree generalizing records with
  | leaf p =>
    simp only [rankArcLayerSum, buildRankArcCache, RankThresholdTree.rootValue, RankArcCacheNode.pieceCount]
    ring
  | @branch depth p last children ih =>
    simp only [rankArcLayerSum, buildRankArcCache, Finset.mul_sum, ih]

#print axioms buildRankArcCache_layerNodes_le
#print axioms buildRankArcCache_ownedLayer_le
#print axioms buildRankArcCache_leafLayer_eq

end BaselineAudit
