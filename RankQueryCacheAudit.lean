module

public import RankPlacementAudit
import all RankPlacementAudit

namespace BaselineAudit

public structure RankQueryNode where
  interval : ℕ × ℕ
  own : WithTop ℝ
  cover : WithTop ℝ
  hit : WithTop ℝ

namespace RankThresholdTree

@[expose] public def rootValue {H : Type*} : {depth : ℕ} → RankThresholdTree H depth → H
  | _, .leaf value => value
  | _, .branch value _ _ => value

end RankThresholdTree

@[expose] public noncomputable def buildRankQueryCache {R : Type*} (start stop : R → ℕ) (height : R → ℝ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Finset R →
      RankThresholdTree RankQueryNode depth
  | _, .leaf interval, records =>
    let own := attachedArcThreshold (wholeBlockRecords records start stop interval) height
    .leaf ⟨interval, own, own, own⟩
  | _, .branch interval last children, records =>
    let own := attachedArcThreshold (wholeBlockRecords records start stop interval) height
    let cached := fun i : Fin (last + 1) ↦ buildRankQueryCache start stop height (children i)
      (childBlockRecords records start stop interval (children i).block)
    .branch ⟨interval, own,
      allRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ (cached i).rootValue.cover),
      anyRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ (cached i).rootValue.hit)⟩
      last cached

public theorem buildRankQueryCache_spec {R : Type*} (start stop : R → ℕ) (height : R → ℝ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset R) :
    let cached := (buildRankQueryCache start stop height tree records).rootValue
    let packed := attachRankThresholds start stop height tree records
    cached.interval = tree.block ∧
      cached.cover = packed.allThreshold ∧ cached.hit = packed.anyThreshold := by
  induction tree generalizing records with
  | leaf interval => exact ⟨rfl, rfl, rfl⟩
  | branch interval last children ih =>
    let own := attachedArcThreshold (wholeBlockRecords records start stop interval) height
    let rest (i : Fin (last + 1)) :=
      childBlockRecords records start stop interval (children i).block
    let cached (i : Fin (last + 1)) := (buildRankQueryCache start stop height (children i) (rest i)).rootValue
    let packed (i : Fin (last + 1)) := attachRankThresholds start stop height (children i) (rest i)
    have cover : (fun i ↦ (cached i).cover) = (fun i ↦ (packed i).allThreshold) :=
      funext (fun i ↦ (ih i (rest i)).2.1)
    have hit : (fun i ↦ (cached i).hit) = (fun i ↦ (packed i).anyThreshold) :=
      funext (fun i ↦ (ih i (rest i)).2.2)
    refine ⟨rfl, ?_, ?_⟩
    · change allRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ (cached i).cover) =
        allRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ (packed i).allThreshold)
      rw [cover]
    · change anyRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ (cached i).hit) =
        anyRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ (packed i).anyThreshold)
      rw [hit]

@[expose] public def rankQueryAccepts (avoid : Bool) (height threshold : WithTop ℝ) : Prop :=
  if avoid then height < threshold else threshold ≤ height

@[expose] public def cachedBlockCheck (avoid : Bool) (query inherited : WithTop ℝ)
    (node : RankQueryNode) : Prop :=
  rankQueryAccepts avoid query (min inherited (if avoid then node.hit else node.cover))

@[expose] public noncomputable def cachedRankRangeCheck (avoid : Bool)
    (lo hi : ℕ) (query : WithTop ℝ) :
    {depth : ℕ} → RankThresholdTree RankQueryNode depth → WithTop ℝ → Bool
  | _, .leaf node, inherited => by
    classical
    exact if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then true
      else decide (cachedBlockCheck avoid query inherited node)
  | _, .branch node last children, inherited => by
    classical
    exact if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then true
      else if lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi then decide (cachedBlockCheck avoid query inherited node)
      else (List.finRange (last + 1)).all
        (fun i ↦ cachedRankRangeCheck avoid lo hi query (children i) (min inherited node.own))

private theorem cachedBlockCheck_full {R : Type*} (start stop : R → ℕ) (height : R → ℝ)
    (avoid : Bool) (query inherited : WithTop ℝ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (records : Finset R) :
    cachedBlockCheck avoid query inherited (buildRankQueryCache start stop height tree records).rootValue ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2,
        rankQueryAccepts avoid query (min inherited
          (attachedArcThreshold (coveringRankRecords records start stop k) height)) := by
  let packed := attachRankThresholds start stop height tree records
  obtain ⟨_, cover, hit⟩ := buildRankQueryCache_spec start stop height tree records
  have paths := attachRankThresholds_paths records start stop height
    (rankQueryAccepts avoid query) tree layout inherited
  cases avoid
  · change min inherited (buildRankQueryCache start stop height tree records).rootValue.cover ≤ query ↔ _
    rw [cover]
    exact (packed.cover_iff inherited query).trans paths
  · change query < min inherited (buildRankQueryCache start stop height tree records).rootValue.hit ↔ _
    rw [hit]
    exact (packed.avoid_iff inherited query).trans paths

public theorem cachedRankRangeCheck_spec {R : Type*} (start stop : R → ℕ) (height : R → ℝ)
    (avoid : Bool) {lo hi : ℕ} (query : WithTop ℝ)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (records : Finset R) (inherited : WithTop ℝ) :
    cachedRankRangeCheck avoid lo hi query (buildRankQueryCache start stop height tree records)
      inherited = true ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2, lo ≤ k → k < hi →
        rankQueryAccepts avoid query (min inherited
          (attachedArcThreshold (coveringRankRecords records start stop k) height)) := by
  classical
  induction tree generalizing records inherited with
  | leaf interval =>
    have full := cachedBlockCheck_full start stop height avoid query inherited
      (.leaf interval) layout records
    change interval.2 = interval.1 + 1 at layout
    simp only [buildRankQueryCache, cachedRankRangeCheck, RankThresholdTree.block]
    by_cases gap : hi ≤ lo ∨ hi ≤ interval.1 ∨ interval.2 ≤ lo
    · rw [ite_eq_left gap]
      refine iff_of_true rfl ?_
      rintro k ⟨p, q⟩ a b
      omega
    · rw [ite_eq_right gap, decide_eq_true_eq]
      change cachedBlockCheck avoid query inherited
        (buildRankQueryCache start stop height (.leaf interval) records).rootValue ↔ _
      rw [full]
      change (∀ k ∈ Set.Ico interval.1 interval.2, _) ↔ _
      constructor
      · exact fun h k mem _ _ ↦ h k mem
      · rintro h k ⟨p, q⟩
        exact h k ⟨p, q⟩ (by omega) (by omega)
  | branch interval last children ih =>
    have full := cachedBlockCheck_full start stop height avoid query inherited
      (.branch interval last children) layout records
    change (∀ i, (children i).isRankLayout) ∧
      (∀ k, k ∈ Set.Ico interval.1 interval.2 ↔
        ∃ i, k ∈ Set.Ico (children i).block.1 (children i).block.2) at layout
    let own := attachedArcThreshold (wholeBlockRecords records start stop interval) height
    let rest (i : Fin (last + 1)) := childBlockRecords records start stop interval (children i).block
    let cached (i : Fin (last + 1)) := buildRankQueryCache start stop height (children i) (rest i)
    let node := (buildRankQueryCache start stop height (.branch interval last children) records).rootValue
    change (if hi ≤ lo ∨ hi ≤ interval.1 ∨ interval.2 ≤ lo then true
      else if lo ≤ interval.1 ∧ interval.2 ≤ hi then decide (cachedBlockCheck avoid query inherited node)
      else (List.finRange (last + 1)).all
        (fun i ↦ cachedRankRangeCheck avoid lo hi query (cached i) (min inherited own))) =
        true ↔ ∀ k ∈ Set.Ico interval.1 interval.2, lo ≤ k → k < hi → _
    by_cases gap : hi ≤ lo ∨ hi ≤ interval.1 ∨ interval.2 ≤ lo
    · rw [ite_eq_left gap]
      refine iff_of_true rfl ?_
      rintro k ⟨p, q⟩ a b
      omega
    · rw [ite_eq_right gap]
      by_cases contained : lo ≤ interval.1 ∧ interval.2 ≤ hi
      · rw [ite_eq_left contained, decide_eq_true_eq]
        change cachedBlockCheck avoid query inherited
          (buildRankQueryCache start stop height (.branch interval last children) records).rootValue ↔ _
        rw [full]
        change (∀ k ∈ Set.Ico interval.1 interval.2, _) ↔ _
        constructor
        · exact fun h k mem _ _ ↦ h k mem
        · rintro h k ⟨p, q⟩
          exact h k ⟨p, q⟩ (contained.1.trans p) (q.trans_le contained.2)
      · rw [ite_eq_right contained]
        simp only [List.all_eq_true, List.mem_finRange, true_implies]
        have combine (i : Fin (last + 1)) (k : ℕ)
            (inParent : k ∈ Set.Ico interval.1 interval.2)
            (inChild : k ∈ Set.Ico (children i).block.1 (children i).block.2) :
            min (min inherited own) (attachedArcThreshold (coveringRankRecords (rest i) start stop k) height) =
              min inherited (attachedArcThreshold (coveringRankRecords records start stop k) height) := by
          rw [childRecordSplit records start stop inParent inChild]
          simp only [own, attachedArcThreshold, Finset.inf_union]
          exact min_assoc _ _ _
        constructor
        · intro done k inParent lower upper
          obtain ⟨i, inChild⟩ := (layout.2 k).mp inParent
          have yes := (ih i (layout.1 i) (rest i) (min inherited own)).mp (done i)
            k inChild lower upper
          rwa [combine i k inParent inChild] at yes
        · intro yes i
          apply (ih i (layout.1 i) (rest i) (min inherited own)).mpr
          intro k inChild lower upper
          have inParent := (layout.2 k).mpr ⟨i, inChild⟩
          rw [combine i k inParent inChild]
          exact yes k inParent lower upper

public theorem cachedRankRangeTests_exact {R : Type*} (start stop : R → ℕ) (height : R → ℝ)
    {lo hi depth : ℕ} (query : ℝ) (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (records : Finset R) :
    let cache := buildRankQueryCache start stop height tree records
    let hits (k : ℕ) := ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query
    (cachedRankRangeCheck false lo hi query cache ⊤ = true ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2, lo ≤ k → k < hi → hits k) ∧
    (cachedRankRangeCheck true lo hi query cache ⊤ = true ↔
      ∀ k ∈ Set.Ico tree.block.1 tree.block.2, lo ≤ k → k < hi → ¬hits k) := by
  constructor
  · simpa only [rankQueryAccepts, Bool.false_eq_true, ite_false, min_eq_right le_top,
      attachedArcThreshold_hit, coveringRankRecords, Finset.mem_filter, exists_prop, and_assoc]
      using cachedRankRangeCheck_spec start stop height false (lo := lo) (hi := hi)
        query tree layout records ⊤
  · simpa only [rankQueryAccepts, ite_true, min_eq_right le_top, ← not_le,
      attachedArcThreshold_hit, coveringRankRecords, Finset.mem_filter, exists_prop, and_assoc]
      using cachedRankRangeCheck_spec start stop height true (lo := lo) (hi := hi)
        query tree layout records ⊤

#print axioms cachedRankRangeTests_exact

#print axioms cachedRankRangeCheck_spec

#print axioms buildRankQueryCache_spec

end BaselineAudit
