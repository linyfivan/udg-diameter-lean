module

public import RankArcCacheBuildAudit
public import RankRangeVisitAudit

namespace BaselineAudit

@[expose] public noncomputable def rankArcBlockCheck (avoid : Bool) (R x : ℝ)
    (query inherited : WithTop ℝ) (node : RankArcCacheNode) : Prop :=
  rankQueryAccepts avoid query
    (min inherited (evaluateArcField R x (if avoid then node.hit else node.cover)))

@[expose] public noncomputable def cachedRankArcRangeCheck (avoid : Bool) (R x : ℝ)
    (lo hi : ℕ) (query : WithTop ℝ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → WithTop ℝ → Bool
  | _, .leaf node, inherited => by
    classical
    exact if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then true
      else decide (rankArcBlockCheck avoid R x query inherited node)
  | _, .branch node last children, inherited => by
    classical
    exact if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then true
      else if lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi then
        decide (rankArcBlockCheck avoid R x query inherited node)
      else
        let next := min inherited (evaluateArcField R x node.own)
        (List.finRange (last + 1)).all
          (fun i ↦ cachedRankArcRangeCheck avoid R x lo hi query (children i) next)

public theorem cachedRankArcRangeCheck_eq (avoid : Bool) (R x : ℝ) (lo hi : ℕ) (query : WithTop ℝ)
    {depth : ℕ} (tree : RankThresholdTree RankArcCacheNode depth) (inherited : WithTop ℝ) :
    cachedRankArcRangeCheck avoid R x lo hi query tree inherited =
      cachedRankRangeCheck avoid lo hi query (evaluateRankArcCache R x tree) inherited := by
  induction tree generalizing inherited with
  | leaf node =>
    cases avoid <;> simp [cachedRankArcRangeCheck, cachedRankRangeCheck, evaluateRankArcCache,
      RankArcCacheNode.evaluate, rankArcBlockCheck, cachedBlockCheck] <;> congr
  | branch node last children ih =>
    cases avoid <;> simp [cachedRankArcRangeCheck, cachedRankRangeCheck, evaluateRankArcCache,
      RankArcCacheNode.evaluate, rankArcBlockCheck, cachedBlockCheck, ih] <;> congr

@[expose] public noncomputable def rankArcFieldReads (lo hi : ℕ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → ℕ
  | _, .leaf node => if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then 0 else 1
  | _, .branch node _ children =>
    if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then 0
    else if lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi then 1
    else 1 + ∑ i, rankArcFieldReads lo hi (children i)

public theorem rankArcFieldReads_le_probes (lo hi : ℕ) {depth : ℕ}
    (tree : RankThresholdTree RankArcCacheNode depth) :
    rankArcFieldReads lo hi tree ≤ rankRangeProbes RankArcCacheNode.interval lo hi tree := by
  induction tree with
  | leaf node =>
    simp only [rankArcFieldReads, rankRangeProbes]
    split <;> decide
  | branch node last children ih =>
    simp only [rankArcFieldReads, rankRangeProbes]
    split
    · exact Nat.zero_le _
    · rename_i a
      split
      · rename_i b
        simp [b]
      · rename_i b
        simp only [a, b, or_self, ite_false]
        exact Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ ih i) 1

public theorem rankArcCacheProbes_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (lo hi : ℕ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A) :
    rankRangeProbes RankArcCacheNode.interval lo hi (buildRankArcCache start stop center R left right tree records) =
      rankRangeProbes id lo hi tree := by
  induction tree generalizing records with
  | leaf _ => rfl
  | branch interval last children ih =>
    simp only [buildRankArcCache, rankRangeProbes, id_eq]
    split
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact ih i (childBlockRecords records start stop interval (children i).block)

public theorem canonicalRankArcFieldReads_le {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (lo hi fanout depth base len : ℕ)
    (records : Finset A) (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) :
    rankArcFieldReads lo hi
      (buildRankArcCache start stop center R left right (canonicalRankLayout fanout depth base len) records) ≤
        1 + 2 * fanout * depth := by
  apply (rankArcFieldReads_le_probes lo hi _).trans
  rw [rankArcCacheProbes_eq]
  have bound := (rankRangeProbes_le _ (canonicalRankLayout_valid fanout depth base len fanoutPos nonempty capacity)
    (canonicalRankLayout_disjointFanout fanout depth base len fanoutPos nonempty capacity)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two lo hi _)) _)
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using bound

@[expose] public noncomputable def cachedRankArcClassifier (R x query : ℝ) {depth : ℕ}
    (cache : RankThresholdTree RankArcCacheNode depth) (lo hi : ℕ) : Option Bool :=
  if cachedRankArcRangeCheck false R x lo hi query cache ⊤ then some true
  else if cachedRankArcRangeCheck true R x lo hi query cache ⊤ then some false
  else none

public theorem cachedRankArcClassifier_eq (R x query : ℝ) {depth : ℕ}
    (cache : RankThresholdTree RankArcCacheNode depth) (lo hi : ℕ) :
    cachedRankArcClassifier R x query cache lo hi =
      cachedRankClassifier query (evaluateRankArcCache R x cache) lo hi := by
  simp only [cachedRankArcClassifier, cachedRankClassifier, cachedRankArcRangeCheck_eq]

#print axioms cachedRankArcClassifier_eq

#print axioms cachedRankArcRangeCheck_eq
#print axioms rankArcFieldReads_le_probes
#print axioms canonicalRankArcFieldReads_le

end BaselineAudit
