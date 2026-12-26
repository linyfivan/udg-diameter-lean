module

public import RankRangeVisitAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def rankIntervalBlocks (lo hi : ℕ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Finset (ℕ × ℕ)
  | _, .leaf p => if lo ≤ p.1 ∧ p.2 ≤ hi then {p} else ∅
  | _, .branch p _ children =>
    if hi ≤ lo ∨ hi ≤ p.1 ∨ p.2 ≤ lo then ∅
    else if lo ≤ p.1 ∧ p.2 ≤ hi then {p}
    else Finset.univ.biUnion (fun i ↦ rankIntervalBlocks lo hi (children i))

public theorem rankIntervalBlocks_mem_iff {lo hi k depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout) :
    (∃ p ∈ rankIntervalBlocks lo hi tree, k ∈ Ico p.1 p.2) ↔
      k ∈ Ico tree.block.1 tree.block.2 ∧ k ∈ Ico lo hi := by
  induction tree with
  | leaf p =>
    have unit : p.2 = p.1 + 1 := layout
    simp only [rankIntervalBlocks, RankThresholdTree.block]
    split
    · rename_i whole
      simp only [Finset.mem_singleton, exists_eq_left]
      exact ⟨fun mem ↦ ⟨mem, whole.1.trans mem.1, mem.2.trans_le whole.2⟩, And.left⟩
    · rename_i notWhole
      simp only [Finset.notMem_empty, false_and, exists_false, false_iff]
      rintro ⟨⟨a, b⟩, c, d⟩
      exact notWhole ⟨by omega, by omega⟩
  | branch p last children ih =>
    obtain ⟨valid, partition⟩ := layout
    simp only [rankIntervalBlocks, RankThresholdTree.block]
    split
    · rename_i outside
      simp only [Finset.notMem_empty, false_and, exists_false, false_iff]
      rintro ⟨⟨a, b⟩, c, d⟩
      omega
    · split
      · rename_i whole
        simp only [Finset.mem_singleton, exists_eq_left]
        exact ⟨fun mem ↦ ⟨mem, whole.1.trans mem.1, mem.2.trans_le whole.2⟩, And.left⟩
      · constructor
        · rintro ⟨block, mem, rank⟩
          obtain ⟨i, _, placed⟩ := Finset.mem_biUnion.mp mem
          obtain ⟨inChild, inQuery⟩ := (ih i (valid i)).mp ⟨block, placed, rank⟩
          exact ⟨(partition k).mpr ⟨i, inChild⟩, inQuery⟩
        · rintro ⟨inParent, inQuery⟩
          obtain ⟨i, inChild⟩ := (partition k).mp inParent
          obtain ⟨block, placed, rank⟩ := (ih i (valid i)).mpr ⟨inChild, inQuery⟩
          exact ⟨block, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, placed⟩, rank⟩

private theorem rankIntervalBlocks_card_le_probes {lo hi depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) :
    (rankIntervalBlocks lo hi tree).card ≤ rankRangeProbes id lo hi tree := by
  induction tree with
  | leaf p =>
    simp only [rankIntervalBlocks, rankRangeProbes]
    split <;> simp
  | branch p last children ih =>
    simp only [rankIntervalBlocks, rankRangeProbes, id_eq]
    split
    · simp
    · rename_i outside
      split
      · rename_i whole
        simp [whole]
      · rename_i notWhole
        simp only [outside, notWhole, or_self, ite_false]
        exact (Finset.card_biUnion_le).trans
          ((Finset.sum_le_sum fun i _ ↦ ih i).trans (Nat.le_add_left _ _))

public theorem canonicalRankIntervalBlocks_card_le (lo hi fanout depth base len : ℕ)
    (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) :
    (rankIntervalBlocks lo hi (canonicalRankLayout fanout depth base len)).card ≤
      1 + fanout * depth * 2 := by
  let tree := canonicalRankLayout fanout depth base len
  have range := rankRangeProbes_le (lo := lo) (hi := hi) tree
    (canonicalRankLayout_valid fanout depth base len fanoutPos nonempty capacity)
    (canonicalRankLayout_disjointFanout fanout depth base len fanoutPos nonempty capacity)
  exact (rankIntervalBlocks_card_le_probes tree).trans
    (range.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (rankBoundaryCount_le_two _ _ _)) _))

private theorem rankLayout_block_positive {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout) :
    tree.block.1 < tree.block.2 := by
  induction tree with
  | leaf p =>
    have h : p.2 = p.1 + 1 := layout
    change p.1 < p.2
    omega
  | branch p last children ih =>
    obtain ⟨valid, partition⟩ := layout
    let i : Fin (last + 1) := ⟨0, Nat.zero_lt_succ _⟩
    have inside := (partition (children i).block.1).mpr ⟨i, le_rfl, ih i (valid i)⟩
    exact inside.1.trans_lt inside.2

private theorem rankIntervalBlocks_positive {lo hi depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    {p : ℕ × ℕ} (mem : p ∈ rankIntervalBlocks lo hi tree) : p.1 < p.2 := by
  induction tree with
  | leaf interval =>
    simp only [rankIntervalBlocks] at mem
    split at mem
    · rw [Finset.mem_singleton] at mem
      subst p
      exact rankLayout_block_positive (.leaf interval) layout
    · simp at mem
  | branch interval last children ih =>
    simp only [rankIntervalBlocks] at mem
    split at mem
    · simp at mem
    · split at mem
      · rw [Finset.mem_singleton] at mem
        subst p
        exact rankLayout_block_positive (.branch interval last children) layout
      · obtain ⟨i, _, contained⟩ := Finset.mem_biUnion.mp mem
        exact ih i (layout.1 i) contained

private theorem exists_rankClosedAtom (cut : ℕ → ℝ) {lo hi : ℕ} {x : ℝ}
    (positive : lo < hi) (inside : x ∈ Icc (cut lo) (cut hi)) :
    ∃ i, lo ≤ i ∧ i < hi ∧ x ∈ Icc (cut i) (cut (i + 1)) := by
  induction hi generalizing lo with
  | zero => omega
  | succ hi ih =>
    by_cases wide : lo < hi
    · by_cases early : x ≤ cut hi
      · obtain ⟨i, after, before, atom⟩ := ih wide ⟨inside.1, early⟩
        exact ⟨i, after, before.trans (Nat.lt_succ_self _), atom⟩
      · exact ⟨hi, wide.le, Nat.lt_succ_self _, (le_of_not_ge early), inside.2⟩
    · have eq : lo = hi := by omega
      subst lo
      exact ⟨hi, le_rfl, Nat.lt_succ_self _, inside⟩

public theorem rankIntervalBlocks_closedCoverage {lo hi depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (cut : ℕ → ℝ) (ordered : Monotone cut)
    (lower : tree.block.1 ≤ lo) (upper : hi ≤ tree.block.2)
    (positive : lo < hi) (x : ℝ) :
    (∃ p ∈ rankIntervalBlocks lo hi tree, x ∈ Icc (cut p.1) (cut p.2)) ↔
      x ∈ Icc (cut lo) (cut hi) := by
  constructor
  · rintro ⟨p, mem, inside⟩
    have width := rankIntervalBlocks_positive tree layout mem
    have start := ((rankIntervalBlocks_mem_iff (k := p.1) tree layout).mp
      ⟨p, mem, le_rfl, width⟩).2.1
    have ending := ((rankIntervalBlocks_mem_iff (k := p.2 - 1) tree layout).mp
      ⟨p, mem, by omega, by omega⟩).2.2
    have stop : p.2 ≤ hi := by omega
    exact ⟨(ordered start).trans inside.1, inside.2.trans (ordered stop)⟩
  · intro inside
    obtain ⟨i, start, stop, atom⟩ := exists_rankClosedAtom cut positive inside
    obtain ⟨p, member, rank⟩ := (rankIntervalBlocks_mem_iff (k := i) tree layout).mpr
      ⟨⟨lower.trans start, stop.trans_le upper⟩, start, stop⟩
    exact ⟨p, member, (ordered rank.1).trans atom.1, atom.2.trans (ordered rank.2)⟩

#print axioms rankIntervalBlocks_closedCoverage

#print axioms rankIntervalBlocks_mem_iff
#print axioms canonicalRankIntervalBlocks_card_le

end BaselineAudit
