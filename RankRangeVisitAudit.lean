module

public import RankQueryCacheAudit
public import CanonicalRankLayoutAudit

namespace BaselineAudit

@[expose] public def RankThresholdTree.disjointFanout (fanout : ℕ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Prop
  | _, .leaf _ => True
  | _, .branch _ last children =>
    last + 1 ≤ fanout ∧ (∀ i, (children i).disjointFanout fanout) ∧
      ∀ (k : ℕ) (i j : Fin (last + 1)),
        k ∈ Set.Ico (children i).block.1 (children i).block.2 →
        k ∈ Set.Ico (children j).block.1 (children j).block.2 → i = j

public theorem canonicalRankLayout_disjointFanout (fanout depth base len : ℕ)
    (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) :
    (canonicalRankLayout fanout depth base len).disjointFanout fanout := by
  induction depth generalizing base len with
  | zero => trivial
  | succ depth ih =>
    let width := fanout ^ depth
    have positive : 0 < width := pow_pos fanoutPos _
    have fit (i : Fin ((len - 1) / width + 1)) : i.val * width < len := by
      have le := (Nat.le_div_iff_mul_le positive).mp (Nat.le_of_lt_succ i.isLt)
      omega
    let child (i : Fin ((len - 1) / width + 1)) :=
      canonicalRankLayout fanout depth (base + i.val * width) (min width (len - i.val * width))
    change (len - 1) / width + 1 ≤ fanout ∧
      (∀ i, (child i).disjointFanout fanout) ∧
      ∀ k i j, k ∈ Set.Ico (child i).block.1 (child i).block.2 →
        k ∈ Set.Ico (child j).block.1 (child j).block.2 → i = j
    refine ⟨canonicalRankLayout_children_le fanoutPos nonempty capacity, ?_, ?_⟩
    · intro i
      have inLen := fit i
      exact ih _ _ (by omega) (min_le_left _ _)
    · intro k i j inI inJ
      simp only [child, canonicalRankLayout_block] at inI inJ
      apply Fin.ext
      exact ((rankChildBlock_iff positive (fit i)).mp inI).2.trans
        ((rankChildBlock_iff positive (fit j)).mp inJ).2.symm

@[expose] public def rankRangeProbes {H : Type*} (interval : H → ℕ × ℕ) (lo hi : ℕ) :
    {depth : ℕ} → RankThresholdTree H depth → ℕ
  | _, .leaf _ => 1
  | _, .branch node last children =>
    let block := interval node
    if (hi ≤ lo ∨ hi ≤ block.1 ∨ block.2 ≤ lo) ∨ (lo ≤ block.1 ∧ block.2 ≤ hi) then 1
    else 1 + ∑ i : Fin (last + 1), rankRangeProbes interval lo hi (children i)

@[expose] public def rankEndpointCount (block : ℕ × ℕ) (k : ℕ) : ℕ :=
  if k ∈ Set.Ico block.1 block.2 then 1 else 0

@[expose] public def rankBoundaryCount (lo hi : ℕ) (block : ℕ × ℕ) : ℕ :=
  rankEndpointCount block lo + rankEndpointCount block (hi - 1)

private theorem sum_rankEndpointCount_le {m : ℕ} (parent : ℕ × ℕ)
    (child : Fin m → ℕ × ℕ) (k : ℕ)
    (inside : ∀ i, k ∈ Set.Ico (child i).1 (child i).2 → k ∈ Set.Ico parent.1 parent.2)
    (unique : ∀ i j, k ∈ Set.Ico (child i).1 (child i).2 →
      k ∈ Set.Ico (child j).1 (child j).2 → i = j) :
    (∑ i, rankEndpointCount (child i) k) ≤ rankEndpointCount parent k := by
  by_cases present : ∃ i, k ∈ Set.Ico (child i).1 (child i).2
  · obtain ⟨i, mem⟩ := present
    have localEq (j : Fin m) : rankEndpointCount (child j) k = if j = i then 1 else 0 := by
      by_cases eq : j = i
      · subst j
        simp [rankEndpointCount, mem]
      · have no : k ∉ Set.Ico (child j).1 (child j).2 := fun h ↦ eq (unique j i h mem)
        simp [rankEndpointCount, no, eq]
    simp only [localEq]
    simp [rankEndpointCount, inside i mem]
  · have none (i : Fin m) : k ∉ Set.Ico (child i).1 (child i).2 := fun mem ↦ present ⟨i, mem⟩
    simp [rankEndpointCount, none]

private theorem rankBoundaryCount_pos {lo hi : ℕ} {block : ℕ × ℕ}
    (partialOverlap : ¬((hi ≤ lo ∨ hi ≤ block.1 ∨ block.2 ≤ lo) ∨
      (lo ≤ block.1 ∧ block.2 ≤ hi))) :
    0 < rankBoundaryCount lo hi block := by
  by_cases left : block.1 ≤ lo
  · have mem : lo ∈ Set.Ico block.1 block.2 := ⟨left, by omega⟩
    simp [rankBoundaryCount, rankEndpointCount, mem]
  · have mem : hi - 1 ∈ Set.Ico block.1 block.2 := by
      constructor <;> omega
    simp [rankBoundaryCount, rankEndpointCount, mem]

public theorem rankRangeProbes_le {fanout depth lo hi : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (branching : tree.disjointFanout fanout) :
    rankRangeProbes id lo hi tree ≤ 1 + fanout * depth * rankBoundaryCount lo hi tree.block := by
  induction tree with
  | leaf interval => simp [rankRangeProbes]
  | @branch depth interval last children ih =>
    obtain ⟨valid, partition⟩ := layout
    obtain ⟨fanoutLe, childFanout, unique⟩ := branching
    simp only [rankRangeProbes, id_eq, RankThresholdTree.block]
    split
    · omega
    · rename_i partialOverlap
      let mass := rankBoundaryCount lo hi interval
      have positive : 0 < mass := rankBoundaryCount_pos partialOverlap
      have resources : (∑ i, rankBoundaryCount lo hi (children i).block) ≤ mass := by
        have each (k : ℕ) : (∑ i, rankEndpointCount (children i).block k) ≤ rankEndpointCount interval k :=
          sum_rankEndpointCount_le interval (fun i ↦ (children i).block) k
            (fun i mem ↦ (partition k).mpr ⟨i, mem⟩) (unique k)
        simpa only [rankBoundaryCount, Finset.sum_add_distrib, mass] using add_le_add (each lo) (each (hi - 1))
      have counts := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (last + 1))))
        (fun i _ ↦ ih i (valid i) (childFanout i))
      have scaled := Nat.mul_le_mul_left (fanout * depth) resources
      have paid : fanout ≤ fanout * mass := by
        simpa using Nat.mul_le_mul_left fanout positive
      calc
        _ ≤ 1 + ∑ i : Fin (last + 1), (1 + fanout * depth * rankBoundaryCount lo hi (children i).block) :=
          Nat.add_le_add_left counts 1
        _ = 1 + (last + 1) + fanout * depth * (∑ i, rankBoundaryCount lo hi (children i).block) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.add_assoc]
        _ ≤ 1 + fanout * (depth + 1) * mass := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
          omega

public theorem rankBoundaryCount_le_two (lo hi : ℕ) (interval : ℕ × ℕ) :
    rankBoundaryCount lo hi interval ≤ 2 := by
  unfold rankBoundaryCount rankEndpointCount
  split <;> split <;> omega

public theorem cachedRankRangeProbes_eq {R : Type*} (start stop : R → ℕ) (height : R → ℝ)
    (lo hi : ℕ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset R) :
    rankRangeProbes RankQueryNode.interval lo hi (buildRankQueryCache start stop height tree records) =
      rankRangeProbes id lo hi tree := by
  induction tree generalizing records with
  | leaf _ => rfl
  | branch interval last children ih =>
    simp only [buildRankQueryCache, rankRangeProbes, id_eq]
    split
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact ih i (childBlockRecords records start stop interval (children i).block)

public theorem canonicalCachedRankRangeProbes_le {R : Type*} (start stop : R → ℕ) (height : R → ℝ)
    (lo hi fanout depth base len : ℕ) (records : Finset R)
    (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) :
    rankRangeProbes RankQueryNode.interval lo hi
      (buildRankQueryCache start stop height (canonicalRankLayout fanout depth base len) records) ≤
        1 + fanout * depth * 2 := by
  rw [cachedRankRangeProbes_eq]
  exact (rankRangeProbes_le _ (canonicalRankLayout_valid fanout depth base len fanoutPos nonempty capacity)
    (canonicalRankLayout_disjointFanout fanout depth base len fanoutPos nonempty capacity)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two _ _ _)) _)

#print axioms canonicalRankLayout_disjointFanout
#print axioms rankRangeProbes_le
#print axioms cachedRankRangeProbes_eq
#print axioms canonicalCachedRankRangeProbes_le

end BaselineAudit
