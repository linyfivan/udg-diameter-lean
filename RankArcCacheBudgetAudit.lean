module

public import ArcChildAggregateBudgetAudit
public import RankArcCacheBuildAudit
import all RankArcCacheBuildAudit

namespace BaselineAudit

open Set

@[expose] public def RankArcCacheNode.pieceCount (p : RankArcCacheNode) : ℕ :=
  arcFieldPieceCount p.own + arcFieldPieceCount p.cover + arcFieldPieceCount p.hit

@[expose] public def rankArcChildPieces :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → ℕ
  | _, .leaf _ => 0
  | _, .branch _ _ children => ∑ i, (children i).rootValue.pieceCount

public theorem buildRankArcCache_rootSize {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    (digits : ℕ)
    (enough : Nat.clog 2 (2 * rankArcChildPieces (buildRankArcCache start stop center R lo hi tree records) + 1)
      ≤ digits) :
    let cache := buildRankArcCache start stop center R lo hi tree records
    cache.rootValue.pieceCount ≤ 5 * arcFieldPieceCount cache.rootValue.own +
      8 * (digits + 1)^2 * (rankArcChildPieces cache + 2) := by
  cases tree with
  | leaf interval =>
    let k := arcFieldPieceCount (buildOwnArcField (wholeBlockRecords records start stop interval) center R lo hi)
    change k + k + k ≤ 5 * k + _
    omega
  | branch interval last children =>
    let owned := wholeBlockRecords records start stop interval
    let childRecords := fun i ↦ childBlockRecords records start stop interval (children i).block
    let own := buildOwnArcField owned center R lo hi
    let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
    let refOwn := fun x ↦ attachedArcThreshold owned (fun r ↦ height r x)
    let cached := fun i ↦ buildRankArcCache start stop center R lo hi (children i) (childRecords i)
    let ref := fun i x ↦ (buildRankQueryCache start stop (fun r ↦ height r x) (children i) (childRecords i)).rootValue
    let cs := fun i ↦ (cached i).rootValue.cover
    let hs := fun i ↦ (cached i).rootValue.hit
    let cover := aggregateArcChildFields false R lo hi Finset.univ cs
    let hit := aggregateArcChildFields true R lo hi Finset.univ hs
    let kCover := ∑ i, arcFieldPieceCount (cs i)
    let kHit := ∑ i, arcFieldPieceCount (hs i)
    let mass := ∑ i, (cached i).rootValue.pieceCount
    let factor := 4 * (digits + 1)^2
    let ownSize := arcFieldPieceCount own
    have ownExact : arcFieldRepresents R lo hi own refOwn :=
      (buildOwnArcField_spec owned center R lo hi positive (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).1
    have childExact (i) := buildRankArcCache_root start stop center R lo hi positive (children i) (childRecords i)
      (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)
    have coverExact (i) (_ : i ∈ Finset.univ) :
        arcFieldRepresents R lo hi (cs i) (fun x ↦ (ref i x).cover) := (childExact i).2.2.1
    have hitExact (i) (_ : i ∈ Finset.univ) :
        arcFieldRepresents R lo hi (hs i) (fun x ↦ (ref i x).hit) := (childExact i).2.2.2
    have together : kCover + kHit ≤ mass := by
      dsimp only [kCover, kHit, mass, cs, hs]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        unfold RankArcCacheNode.pieceCount
        omega
    change Nat.clog 2 (2 * mass + 1) ≤ digits at enough
    have smaller {k : ℕ} (le : k ≤ mass) : Nat.clog 2 (2 * k + 1) ≤ digits :=
      (Nat.clog_mono_right 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 1)).trans enough
    have cEstimate : arcFieldPieceCount cover ≤ factor * (kCover + 1) :=
      (aggregateArcChildFields_size false R lo hi positive Finset.univ cs _ coverExact).trans
        (arcChainSizeBound_le (smaller (Nat.le_trans (Nat.le_add_right _ _) together)))
    have hEstimate : arcFieldPieceCount hit ≤ factor * (kHit + 1) :=
      (aggregateArcChildFields_size true R lo hi positive Finset.univ hs _ hitExact).trans
        (arcChainSizeBound_le (smaller (Nat.le_trans (Nat.le_add_left _ _) together)))
    have cRep := aggregateArcChildFields_spec false R lo hi positive Finset.univ Finset.univ_nonempty cs _ coverExact
    have hRep := aggregateArcChildFields_spec true R lo hi positive Finset.univ Finset.univ_nonempty hs _ hitExact
    have cv := (mergeArcFieldMin_spec R lo hi own cover _ _ ownExact cRep).2.trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_left cEstimate ownSize))
    have ht := (mergeArcFieldMin_spec R lo hi own hit _ _ ownExact hRep).2.trans
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_left hEstimate ownSize))
    change ownSize + arcFieldPieceCount (mergeArcFieldMin R lo own cover) +
      arcFieldPieceCount (mergeArcFieldMin R lo own hit) ≤ 5 * ownSize + 8 * (digits + 1)^2 * (mass + 2)
    calc
      _ ≤ ownSize + 2 * (ownSize + factor * (kCover + 1)) +
          2 * (ownSize + factor * (kHit + 1)) :=
        Nat.add_le_add (Nat.add_le_add_left cv _) ht
      _ = 5 * ownSize + (2 * factor) * (kCover + kHit + 2) := by ring
      _ ≤ _ := by
        have expand : 2 * factor = 8 * (digits + 1)^2 := by dsimp [factor]; ring
        rw [expand]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right together 2)) _

@[expose] public noncomputable def rankArcLayerSum (weight : RankArcCacheNode → ℕ) :
    ℕ → {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → ℕ
  | 0, _, cache => weight cache.rootValue
  | _ + 1, _, .leaf _ => 0
  | level + 1, _, .branch _ _ children => ∑ i, rankArcLayerSum weight level (children i)

private theorem rankArcLayerSum_one_eq {depth : ℕ} (cache : RankThresholdTree RankArcCacheNode depth) :
    rankArcLayerSum RankArcCacheNode.pieceCount 1 cache = rankArcChildPieces cache := by
  cases cache <;> rfl

public theorem buildRankArcCache_layerSize {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    (level digits : ℕ)
    (enough : Nat.clog 2 (2 * rankArcLayerSum RankArcCacheNode.pieceCount (level + 1)
      (buildRankArcCache start stop center R lo hi tree records) + 1) ≤ digits) :
    let cache := buildRankArcCache start stop center R lo hi tree records
    rankArcLayerSum RankArcCacheNode.pieceCount level cache ≤
      5 * rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) level cache +
      8 * (digits + 1)^2 * (rankArcLayerSum RankArcCacheNode.pieceCount (level + 1) cache +
        2 * rankArcLayerSum (fun _ ↦ 1) level cache) := by
  induction level generalizing depth tree records with
  | zero =>
    dsimp only
    rw [rankArcLayerSum_one_eq] at enough ⊢
    exact buildRankArcCache_rootSize start stop center R lo hi positive tree records full digits enough
  | succ level inductionHypothesis =>
    cases tree with
    | leaf p => simp only [buildRankArcCache, rankArcLayerSum, Nat.zero_le]
    | branch p last children =>
      let childRecords := fun i ↦ childBlockRecords records start stop p (children i).block
      let cached := fun i ↦ buildRankArcCache start stop center R lo hi (children i) (childRecords i)
      let next := fun i ↦ rankArcLayerSum RankArcCacheNode.pieceCount (level + 1) (cached i)
      let own := fun i ↦ rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) level (cached i)
      let nodes := fun i ↦ rankArcLayerSum (fun _ ↦ 1) level (cached i)
      let factor := 8 * (digits + 1)^2
      change Nat.clog 2 (2 * (∑ i, next i) + 1) ≤ digits at enough
      have localBound (i : Fin (last + 1)) : Nat.clog 2 (2 * next i + 1) ≤ digits := by
        have subtotal : next i ≤ ∑ j, next j := Finset.single_le_sum (f := next)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact (Nat.clog_mono_right 2
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 subtotal) 1)).trans enough
      have summed :
          (∑ i, rankArcLayerSum RankArcCacheNode.pieceCount level (cached i)) ≤
            ∑ i, (5 * own i + factor * (next i + 2 * nodes i)) :=
        Finset.sum_le_sum fun i _ ↦ inductionHypothesis (children i) (childRecords i)
          (fun r mem ↦ full r (Finset.mem_filter.mp mem).1) (localBound i)
      change (∑ i, rankArcLayerSum RankArcCacheNode.pieceCount level (cached i)) ≤
        5 * (∑ i, own i) + factor * ((∑ i, next i) + 2 * (∑ i, nodes i))
      simpa only [Nat.mul_add, Finset.sum_add_distrib, Finset.mul_sum] using summed

#print axioms buildRankArcCache_layerSize

#print axioms buildRankArcCache_rootSize

end BaselineAudit
