module

public import ArcChildFieldAggregateAudit
public import OwnArcFieldAudit
public import CompressedCachedReportAudit

namespace BaselineAudit

open Set

public structure RankArcCacheNode where
  interval : ℕ × ℕ
  own : Option (List (ℝ × (ℝ × ℝ)))
  cover : Option (List (ℝ × (ℝ × ℝ)))
  hit : Option (List (ℝ × (ℝ × ℝ)))

@[expose] public noncomputable def evaluateArcField (R x : ℝ)
    (field : Option (List (ℝ × (ℝ × ℝ)))) : WithTop ℝ :=
  ((field.bind (arcEndLookup x)).map fun p ↦ (lowerCircularArc R p.2.1 p.2.2 x : WithTop ℝ)).getD ⊤

public theorem evaluateArcField_eq {R lo hi x : ℝ}
    {field : Option (List (ℝ × (ℝ × ℝ)))} {value : ℝ → WithTop ℝ}
    (valid : arcFieldRepresents R lo hi field value) (positive : lo < hi) (point : x ∈ Icc lo hi) :
    evaluateArcField R x field = value x := by
  cases field with
  | none => exact (valid x).symm
  | some ps =>
    obtain ⟨height, _, signed, exactValue⟩ := valid
    obtain ⟨p, _, selected, represents⟩ := arcEndLookup_spec _ _ signed positive point
    simpa [evaluateArcField, selected, represents.2] using (exactValue x).symm

@[expose] public noncomputable def RankArcCacheNode.evaluate (R x : ℝ) (p : RankArcCacheNode) :
    RankQueryNode :=
  ⟨p.interval, evaluateArcField R x p.own, evaluateArcField R x p.cover, evaluateArcField R x p.hit⟩

@[expose] public noncomputable def buildRankArcCache {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Finset A → RankThresholdTree RankArcCacheNode depth
  | _, .leaf interval, records =>
    let own := buildOwnArcField (wholeBlockRecords records start stop interval) center R lo hi
    .leaf ⟨interval, own, own, own⟩
  | _, .branch interval last children, records =>
    let own := buildOwnArcField (wholeBlockRecords records start stop interval) center R lo hi
    let cached := fun i : Fin (last + 1) ↦ buildRankArcCache start stop center R lo hi (children i)
      (childBlockRecords records start stop interval (children i).block)
    let childCover := aggregateArcChildFields false R lo hi Finset.univ (fun i ↦ (cached i).rootValue.cover)
    let childHit := aggregateArcChildFields true R lo hi Finset.univ (fun i ↦ (cached i).rootValue.hit)
    .branch ⟨interval, own, mergeArcFieldMin R lo own childCover, mergeArcFieldMin R lo own childHit⟩ last cached

private theorem buildRankArcCache_root {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    let node := (buildRankArcCache start stop center R lo hi tree records).rootValue
    let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
    let ref := fun x ↦ (buildRankQueryCache start stop (fun r ↦ height r x) tree records).rootValue
    (∀ x, node.interval = (ref x).interval) ∧
    arcFieldRepresents R lo hi node.own (fun x ↦ (ref x).own) ∧
    arcFieldRepresents R lo hi node.cover (fun x ↦ (ref x).cover) ∧
    arcFieldRepresents R lo hi node.hit (fun x ↦ (ref x).hit) := by
  induction tree generalizing records with
  | leaf interval =>
    have own := (buildOwnArcField_spec (wholeBlockRecords records start stop interval)
      center R lo hi positive (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).1
    exact ⟨fun _ ↦ rfl, own, own, own⟩
  | branch interval last children ih =>
    let assigned := wholeBlockRecords records start stop interval
    let childRecords := fun i ↦ childBlockRecords records start stop interval (children i).block
    let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
    let own := buildOwnArcField assigned center R lo hi
    let refOwn := fun x ↦ attachedArcThreshold assigned (fun r ↦ height r x)
    let node := fun i ↦ (buildRankArcCache start stop center R lo hi (children i) (childRecords i)).rootValue
    let ref := fun i x ↦ (buildRankQueryCache start stop (fun r ↦ height r x) (children i) (childRecords i)).rootValue
    have validOwn : arcFieldRepresents R lo hi own refOwn :=
      (buildOwnArcField_spec _ center R lo hi positive (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)).1
    have validChild (i : Fin (last + 1)) := ih i (childRecords i)
      (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)
    have cover := aggregateArcChildFields_spec false R lo hi positive Finset.univ Finset.univ_nonempty
      (fun i ↦ (node i).cover) (fun i x ↦ (ref i x).cover) (fun i _ ↦ (validChild i).2.2.1)
    have hit := aggregateArcChildFields_spec true R lo hi positive Finset.univ Finset.univ_nonempty
      (fun i ↦ (node i).hit) (fun i x ↦ (ref i x).hit) (fun i _ ↦ (validChild i).2.2.2)
    exact ⟨fun _ ↦ rfl, validOwn, (mergeArcFieldMin_spec R lo hi _ _ _ _ validOwn cover).1,
      (mergeArcFieldMin_spec R lo hi _ _ _ _ validOwn hit).1⟩

@[expose] public noncomputable def evaluateRankArcCache (R x : ℝ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → RankThresholdTree RankQueryNode depth
  | _, .leaf p => .leaf (p.evaluate R x)
  | _, .branch p last children =>
    .branch (p.evaluate R x) last (fun i ↦ evaluateRankArcCache R x (children i))

public theorem evaluateRankArcCache_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {x : ℝ} (point : x ∈ Icc lo hi) :
    evaluateRankArcCache R x (buildRankArcCache start stop center R lo hi tree records) =
      buildRankQueryCache start stop (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x) tree records := by
  let height := fun r ↦ lowerCircularArc R (center r).1 (center r).2 x
  have root {d} (t : RankThresholdTree (ℕ × ℕ) d) (rs : Finset A)
      (guards : ∀ r ∈ rs, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
      (buildRankArcCache start stop center R lo hi t rs).rootValue.evaluate R x =
        (buildRankQueryCache start stop height t rs).rootValue := by
    obtain ⟨interval, own, cover, hit⟩ := buildRankArcCache_root start stop center R lo hi positive t rs guards
    unfold RankArcCacheNode.evaluate
    have hOwn := evaluateArcField_eq own positive point
    have hCover := evaluateArcField_eq cover positive point
    have hHit := evaluateArcField_eq hit positive point
    rw [interval x, hOwn, hCover, hHit]
  induction tree generalizing records with
  | leaf p =>
    exact congrArg RankThresholdTree.leaf (root (.leaf p) records full)
  | branch p last children ih =>
    let arc := buildRankArcCache start stop center R lo hi (.branch p last children) records
    let ref := buildRankQueryCache start stop height (.branch p last children) records
    change RankThresholdTree.branch (arc.rootValue.evaluate R x) last (fun i ↦ evaluateRankArcCache R x
      (buildRankArcCache start stop center R lo hi (children i)
        (childBlockRecords records start stop p (children i).block))) =
      RankThresholdTree.branch ref.rootValue last (fun i ↦ buildRankQueryCache start stop height
        (children i) (childBlockRecords records start stop p (children i).block))
    rw [root (.branch p last children) records full]
    congr 1
    funext i
    exact ih i _ (fun r mem ↦ full r (Finset.mem_filter.mp mem).1)

@[expose] public noncomputable def geometricCompressedRankReport {depth : ℕ}
    (cache : RankThresholdTree RankArcCacheNode depth) (R x query : ℝ)
    (cuts : Finset ℕ) (zero : 0 ∈ cuts) (lo hi : ℕ) : List (ℕ × ℕ) × ℕ :=
  let denseLo := compressedRank cuts zero lo
  let denseHi := compressedRank cuts zero (hi - 1) + 1
  let splitDepth := Nat.clog 2 (denseHi - denseLo)
  let report := binaryRankReport (cachedRankClassifier query (evaluateRankArcCache R x cache))
    splitDepth denseLo denseHi
  ((coalesceRuns report.1).map (expandRankRun cuts lo hi), report.2)

public theorem geometricCompressedRankReport_exact {A : Type*} (records : Finset A)
    (start stop : A → ℕ) (center : A → ℝ × ℝ) {R left right x query : ℝ}
    (span : left < right) (point : x ∈ Icc left right)
    (full : ∀ r ∈ records, ∀ y ∈ Icc left right, 0 ≤ R - (y - (center r).1)^2)
    {cuts : Finset ℕ} (zero : 0 ∈ cuts) {domain lo hi depth : ℕ}
    (terminal : domain ∈ cuts) (positive : lo < hi) (fit : hi ≤ domain)
    (allCuts : ∀ r ∈ records, start r ∈ cuts ∧ stop r ∈ cuts)
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (root : tree.block = (0, rankCutIndex cuts domain)) :
    let cache := buildRankArcCache (rankCutIndex cuts ∘ start) (rankCutIndex cuts ∘ stop)
      center R left right tree records
    let report := geometricCompressedRankReport cache R x query cuts zero lo hi
    let splitDepth := Nat.clog 2 (compressedRank cuts zero (hi - 1) + 1 - compressedRank cuts zero lo)
    (∀ r ∈ report.1, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧
    report.1.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ k, (∃ r ∈ report.1, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
      ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧
        lowerCircularArc R (center r).1 (center r).2 x ≤ query) ∧
    report.2 ≤ 1 + 4 * splitDepth * report.1.length := by
  dsimp only [geometricCompressedRankReport]
  rw [evaluateRankArcCache_eq _ _ _ _ _ _ span tree records full point]
  exact cachedCompressedRankReport_exact records start stop
    (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x) query
    zero terminal positive fit allCuts tree layout root

#print axioms geometricCompressedRankReport_exact

#print axioms evaluateArcField_eq
#print axioms evaluateRankArcCache_eq

end BaselineAudit
