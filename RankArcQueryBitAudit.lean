module

public import RankArcRangeLazyAudit

namespace BaselineAudit

@[expose] public noncomputable def rankArcFieldHitBit (R x query : ℝ)
    (field : Option (List (ℝ × (ℝ × ℝ)))) : Bool :=
  decide (evaluateArcField R x field ≤ (query : WithTop ℝ))

@[expose] public def rankArcFinishCheck (avoid inheritedHit fieldHit : Bool) : Bool :=
  let hit := inheritedHit || fieldHit
  if avoid then !hit else hit

private theorem rankArcFinishCheck_eq (avoid : Bool) (query : ℝ) (inherited field : WithTop ℝ) :
    rankArcFinishCheck avoid (decide (inherited ≤ (query : WithTop ℝ)))
      (decide (field ≤ (query : WithTop ℝ))) =
    (by classical exact decide (rankQueryAccepts avoid (query : WithTop ℝ) (min inherited field))) := by
  cases avoid
  · simp [rankArcFinishCheck, rankQueryAccepts, min_le_iff]
  · simp only [rankArcFinishCheck, rankQueryAccepts, ite_true, lt_iff_not_ge,
      min_le_iff, decide_not, Bool.decide_or]

@[expose] public noncomputable def cachedRankArcBitRangeCheck (avoid : Bool) (R x : ℝ)
    (lo hi : ℕ) (query : ℝ) : {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → Bool → Bool
  | _, .leaf node, inheritedHit =>
    if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then true
    else rankArcFinishCheck avoid inheritedHit
      (rankArcFieldHitBit R x query (if avoid then node.hit else node.cover))
  | _, .branch node last children, inheritedHit =>
    if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then true
    else if lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi then
      rankArcFinishCheck avoid inheritedHit
        (rankArcFieldHitBit R x query (if avoid then node.hit else node.cover))
    else
      let next := inheritedHit || rankArcFieldHitBit R x query node.own
      (List.finRange (last + 1)).all
        (fun i ↦ cachedRankArcBitRangeCheck avoid R x lo hi query (children i) next)

public theorem cachedRankArcBitRangeCheck_eq (avoid : Bool) (R x : ℝ) (lo hi : ℕ) (query : ℝ)
    {depth : ℕ} (tree : RankThresholdTree RankArcCacheNode depth) (inherited : WithTop ℝ) :
    cachedRankArcBitRangeCheck avoid R x lo hi query tree
      (decide (inherited ≤ (query : WithTop ℝ))) =
    cachedRankArcRangeCheck avoid R x lo hi (query : WithTop ℝ) tree inherited := by
  induction tree generalizing inherited with
  | leaf node =>
    simp only [cachedRankArcBitRangeCheck, cachedRankArcRangeCheck, rankArcFieldHitBit,
      rankArcBlockCheck, rankArcFinishCheck_eq]
    congr
  | branch node last children ih =>
    simp only [cachedRankArcBitRangeCheck, cachedRankArcRangeCheck, rankArcFieldHitBit,
      rankArcBlockCheck, rankArcFinishCheck_eq, ← Bool.decide_or, ← min_le_iff, ih]
    congr

#print axioms cachedRankArcBitRangeCheck_eq

end BaselineAudit
