module

public import RankArcQueryBitAudit

namespace BaselineAudit

public structure RankArcWork where
  depth : ℕ
  tree : RankThresholdTree RankArcCacheNode depth
  inheritedHit : Bool

@[expose] public noncomputable def rankArcWorkValue (avoid : Bool) (R x y : ℝ)
    (lo hi : ℕ) (item : RankArcWork) : Bool :=
  cachedRankArcBitRangeCheck avoid R x lo hi y item.tree item.inheritedHit

@[expose] public def rankArcWorkBudget (lo hi : ℕ) (pending : List RankArcWork) : ℕ :=
  (pending.map fun item ↦ rankRangeProbes RankArcCacheNode.interval lo hi item.tree).sum

@[expose] public noncomputable def stepRankArcWork (avoid : Bool) (R x y : ℝ) (lo hi : ℕ)
    (item : RankArcWork) (pending : List RankArcWork) : Option (List RankArcWork) :=
  match item with
  | ⟨_, .leaf node, inherited⟩ =>
    if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then some pending
    else if rankArcFinishCheck avoid inherited
      (rankArcFieldHitBit R x y (if avoid then node.hit else node.cover)) then some pending
    else none
  | ⟨_, .branch node last children, inherited⟩ =>
    if hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo then some pending
    else if lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi then
      if rankArcFinishCheck avoid inherited
        (rankArcFieldHitBit R x y (if avoid then node.hit else node.cover)) then some pending
      else none
    else
      let inherited := inherited || rankArcFieldHitBit R x y node.own
      some ((List.finRange (last + 1)).map (fun i ↦ ⟨_, children i, inherited⟩) ++ pending)

private theorem rankArc_list_sum_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, Fin.sum_univ_succ]
    simp [ih]

public theorem stepRankArcWork_value (avoid : Bool) (R x y : ℝ) (lo hi : ℕ)
    (item : RankArcWork) (pending : List RankArcWork) :
    let value := rankArcWorkValue avoid R x y lo hi
    ((stepRankArcWork avoid R x y lo hi item pending).map (fun next ↦ next.all value)).getD false =
      (item :: pending).all value := by
  rcases item with ⟨depth, tree, inherited⟩
  cases tree with
  | leaf node =>
    by_cases outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo
    · simp [stepRankArcWork, rankArcWorkValue, cachedRankArcBitRangeCheck, outside]
    · by_cases pass : rankArcFinishCheck avoid inherited
          (rankArcFieldHitBit R x y (if avoid then node.hit else node.cover)) = true <;>
        simp [stepRankArcWork, rankArcWorkValue, cachedRankArcBitRangeCheck, outside, pass]
  | branch node last children =>
    by_cases outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo
    · simp [stepRankArcWork, rankArcWorkValue, cachedRankArcBitRangeCheck, outside]
    · by_cases whole : lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi
      · by_cases pass : rankArcFinishCheck avoid inherited
            (rankArcFieldHitBit R x y (if avoid then node.hit else node.cover)) = true <;>
          simp [stepRankArcWork, rankArcWorkValue, cachedRankArcBitRangeCheck, outside, whole, pass]
      · simp [stepRankArcWork, rankArcWorkValue, cachedRankArcBitRangeCheck, outside, whole,
          List.all_append, List.all_map, Function.comp_def]

public theorem stepRankArcWork_budget (avoid : Bool) (R x y : ℝ) (lo hi : ℕ)
    (item : RankArcWork) (pending : List RankArcWork) :
    let budget := rankArcWorkBudget lo hi
    match stepRankArcWork avoid R x y lo hi item pending with
    | none => 1 ≤ budget (item :: pending)
    | some next => 1 + budget next = budget (item :: pending) := by
  rcases item with ⟨depth, tree, inherited⟩
  cases tree with
  | leaf node =>
    by_cases outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo
    · simp [stepRankArcWork, rankArcWorkBudget, rankRangeProbes, outside]
    · by_cases pass : rankArcFinishCheck avoid inherited
          (rankArcFieldHitBit R x y (if avoid then node.hit else node.cover)) = true <;>
        simp [stepRankArcWork, rankArcWorkBudget, rankRangeProbes, outside, pass]
  | branch node last children =>
    by_cases outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo
    · simp [stepRankArcWork, rankArcWorkBudget, rankRangeProbes, outside]
    · by_cases whole : lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi
      · by_cases pass : rankArcFinishCheck avoid inherited
            (rankArcFieldHitBit R x y (if avoid then node.hit else node.cover)) = true <;>
          simp [stepRankArcWork, rankArcWorkBudget, rankRangeProbes, outside, whole, pass]
      · simp [stepRankArcWork, rankArcWorkBudget, rankRangeProbes, outside, whole,
          List.map_append, List.sum_append, List.map_map, Function.comp_def,
          rankArc_list_sum_finRange, Nat.add_assoc]

@[expose] public noncomputable def runRankArcWork (avoid : Bool) (R x y : ℝ)
    (lo hi : ℕ) (pending : List RankArcWork) : Bool × ℕ :=
  match pending with
  | [] => (true, 0)
  | item :: tail =>
    match h : stepRankArcWork avoid R x y lo hi item tail with
    | none => (false, 1)
    | some next =>
      let result := runRankArcWork avoid R x y lo hi next
      (result.1, result.2 + 1)
termination_by rankArcWorkBudget lo hi pending
decreasing_by
  have paid := stepRankArcWork_budget avoid R x y lo hi item tail
  simp only [h] at paid
  omega

public theorem runRankArcWork_spec (avoid : Bool) (R x y : ℝ) (lo hi : ℕ)
    (pending : List RankArcWork) :
    let result := runRankArcWork avoid R x y lo hi pending
    result.1 = pending.all (rankArcWorkValue avoid R x y lo hi) ∧
      result.2 ≤ rankArcWorkBudget lo hi pending := by
  induction pending using runRankArcWork.induct avoid R x y lo hi with
  | case1 => simp [runRankArcWork, rankArcWorkBudget]
  | case2 item tail h =>
    have value := stepRankArcWork_value avoid R x y lo hi item tail
    have paid := stepRankArcWork_budget avoid R x y lo hi item tail
    rw [runRankArcWork, h]
    exact ⟨by simpa [h] using value, by simpa [h] using paid⟩
  | case3 item tail next h ih =>
    have value := stepRankArcWork_value avoid R x y lo hi item tail
    have paid := stepRankArcWork_budget avoid R x y lo hi item tail
    simp only [h, Option.map_some, Option.getD_some] at value
    simp only [h] at paid
    rw [runRankArcWork, h]
    refine ⟨ih.1.trans value, ?_⟩
    change (runRankArcWork avoid R x y lo hi next).2 + 1 ≤ _
    have bound := ih.2
    omega

public theorem rankArcWork_length_le_budget (lo hi : ℕ) (pending : List RankArcWork) :
    pending.length ≤ rankArcWorkBudget lo hi pending := by
  induction pending with
  | nil => simp [rankArcWorkBudget]
  | cons item rest ih =>
    have positive : 1 ≤ rankRangeProbes RankArcCacheNode.interval lo hi item.tree := by
      cases item with
      | mk depth tree inherited =>
        cases tree with
        | leaf => simp [rankRangeProbes]
        | branch =>
          simp only [rankRangeProbes]
          split <;> omega
    change rest.length + 1 ≤
      rankRangeProbes RankArcCacheNode.interval lo hi item.tree + rankArcWorkBudget lo hi rest
    omega

public theorem canonicalRankArcWork_spec {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right x y : ℝ) (lo hi fanout depth base len : ℕ)
    (records : Finset A) (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth)
    (avoid inheritedHit : Bool) :
    let cache := buildRankArcCache start stop center R left right
      (canonicalRankLayout fanout depth base len) records
    let result := runRankArcWork avoid R x y lo hi [⟨depth, cache, inheritedHit⟩]
    result.1 = cachedRankArcBitRangeCheck avoid R x lo hi y cache inheritedHit ∧
      result.2 ≤ 1 + 2 * fanout * depth := by
  intro cache result
  have computed := runRankArcWork_spec avoid R x y lo hi [⟨depth, cache, inheritedHit⟩]
  refine ⟨by simpa [rankArcWorkValue, result] using computed.1, computed.2.trans ?_⟩
  change rankRangeProbes RankArcCacheNode.interval lo hi cache ≤ _
  dsimp only [cache]
  rw [rankArcCacheProbes_eq]
  have bound :=
    (rankRangeProbes_le _ (canonicalRankLayout_valid fanout depth base len fanoutPos nonempty capacity)
      (canonicalRankLayout_disjointFanout fanout depth base len fanoutPos nonempty capacity)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two lo hi _)) _)
  simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using bound

#print axioms canonicalRankArcWork_spec
#print axioms rankArcWork_length_le_budget
#print axioms stepRankArcWork_value
#print axioms stepRankArcWork_budget
#print axioms runRankArcWork_spec

end BaselineAudit
