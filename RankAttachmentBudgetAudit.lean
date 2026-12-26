module

public import RankRangeVisitAudit
public import CanonicalIntervalCoverAudit
import all CanonicalIntervalCoverAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def rankAttachedMass {A : Type*} (start stop : A → ℕ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → Finset A → ℕ
  | _, .leaf p, records => (wholeBlockRecords records start stop p).card
  | _, .branch p _ children, records =>
    (wholeBlockRecords records start stop p).card +
      ∑ i, rankAttachedMass start stop (children i)
        (childBlockRecords records start stop p (children i).block)

private noncomputable def rankSingleAttachment (lo hi : ℕ) :
    {depth : ℕ} → RankThresholdTree (ℕ × ℕ) depth → ℕ
  | _, .leaf p => if lo ≤ p.1 ∧ p.2 ≤ hi then 1 else 0
  | _, .branch p _ children =>
    if (hi ≤ lo ∨ hi ≤ p.1 ∨ p.2 ≤ lo) then 0
    else if lo ≤ p.1 ∧ p.2 ≤ hi then 1
    else ∑ i, rankSingleAttachment lo hi (children i)

private theorem rankSingleAttachment_le_probes (lo hi : ℕ) {depth : ℕ}
    (t : RankThresholdTree (ℕ × ℕ) depth) :
    rankSingleAttachment lo hi t ≤ rankRangeProbes id lo hi t := by
  induction t with
  | leaf => simp [rankSingleAttachment, rankRangeProbes]; split <;> decide
  | branch p last children ih =>
    simp only [rankSingleAttachment, rankRangeProbes, id_eq]
    split
    · exact Nat.zero_le _
    · rename_i notOutside
      split
      · rename_i whole
        simp [whole]
      · rename_i notWhole
        simp only [notOutside, notWhole, or_self, ite_false]
        exact (Finset.sum_le_sum fun i _ ↦ ih i).trans (Nat.le_add_left _ _)

private theorem absentRankAttachment {lo hi depth : ℕ}
    (t : RankThresholdTree (ℕ × ℕ) depth) (layout : t.isRankLayout)
    (outside : hi ≤ lo ∨ hi ≤ t.block.1 ∨ t.block.2 ≤ lo) : rankSingleAttachment lo hi t = 0 := by
  have width := rankLayout_block_positive t layout
  cases t with
  | leaf p =>
    have notWhole : ¬(lo ≤ p.1 ∧ p.2 ≤ hi) := by
      change p.1 < p.2 at width
      change hi ≤ lo ∨ hi ≤ p.1 ∨ p.2 ≤ lo at outside
      omega
    simp [rankSingleAttachment, notWhole]
  | branch p _ _ =>
    change hi ≤ lo ∨ hi ≤ p.1 ∨ p.2 ≤ lo at outside
    simp [rankSingleAttachment, outside]

private theorem childBlock_within {depth last : ℕ} {p : ℕ × ℕ}
    {children : Fin (last + 1) → RankThresholdTree (ℕ × ℕ) depth}
    (layout : (RankThresholdTree.branch p last children).isRankLayout) (i : Fin (last + 1)) :
    p.1 ≤ (children i).block.1 ∧ (children i).block.2 ≤ p.2 := by
  obtain ⟨valid, partition⟩ := layout
  have width := rankLayout_block_positive (children i) (valid i)
  have first := (partition (children i).block.1).mpr ⟨i, le_rfl, width⟩
  have lastRank := (partition ((children i).block.2 - 1)).mpr ⟨i, by omega, by omega⟩
  exact ⟨first.1, by have endIn := lastRank.2; omega⟩

private theorem wholeBlockRecords_card_sum {A : Type*} (start stop : A → ℕ) (records : Finset A) (p : ℕ × ℕ) :
    (wholeBlockRecords records start stop p).card =
      ∑ r ∈ records, if start r ≤ p.1 ∧ p.2 ≤ stop r then (1 : ℕ) else 0 := by
  simp only [wholeBlockRecords, Finset.card_eq_sum_ones, Finset.sum_filter]

private theorem rankAttachedMass_eq_sum {A : Type*} (start stop : A → ℕ) {depth : ℕ}
    (t : RankThresholdTree (ℕ × ℕ) depth) (layout : t.isRankLayout) (records : Finset A)
    (positive : ∀ r ∈ records, start r < stop r) :
    rankAttachedMass start stop t records = ∑ r ∈ records, rankSingleAttachment (start r) (stop r) t := by
  classical
  induction t generalizing records with
  | leaf p => exact wholeBlockRecords_card_sum start stop records p
  | branch p last children ih =>
    have layoutFamily := layout.1
    let childSet := fun i ↦ childBlockRecords records start stop p (children i).block
    have recurse (i) := ih i (layoutFamily i) (childSet i)
      (fun r mem ↦ positive r (Finset.mem_filter.mp mem).1)
    change (wholeBlockRecords records start stop p).card +
      (∑ i, rankAttachedMass start stop (children i) (childSet i)) =
        ∑ r ∈ records, rankSingleAttachment (start r) (stop r) (.branch p last children)
    have childSum : (∑ i, rankAttachedMass start stop (children i) (childSet i)) =
        ∑ i, ∑ r ∈ childSet i, rankSingleAttachment (start r) (stop r) (children i) :=
      Finset.sum_congr rfl (fun i _ ↦ recurse i)
    rw [wholeBlockRecords_card_sum, childSum]
    simp only [childSet, childBlockRecords, Finset.sum_filter]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r member
    let lo := start r
    let hi := stop r
    change (if lo ≤ p.1 ∧ p.2 ≤ hi then 1 else 0) +
      (∑ i, if ¬(lo ≤ p.1 ∧ p.2 ≤ hi) ∧ lo < (children i).block.2 ∧ (children i).block.1 < hi
        then rankSingleAttachment lo hi (children i) else 0) =
        rankSingleAttachment lo hi (.branch p last children)
    have interval : lo < hi := positive r member
    have pWidth := rankLayout_block_positive (.branch p last children) layout
    change p.1 < p.2 at pWidth
    by_cases outside : hi ≤ lo ∨ hi ≤ p.1 ∨ p.2 ≤ lo
    · have noCover : ¬(lo ≤ p.1 ∧ p.2 ≤ hi) := by omega
      have noChild (i : Fin (last + 1)) : ¬(lo < (children i).block.2 ∧ (children i).block.1 < hi) := by
        obtain ⟨first, last'⟩ := childBlock_within layout i
        omega
      simp [rankSingleAttachment, outside, noCover, noChild]
    · by_cases whole : lo ≤ p.1 ∧ p.2 ≤ hi
      · simp [rankSingleAttachment, whole, outside]
      · simp only [rankSingleAttachment, outside, whole, not_false_eq_true, true_and, ite_false, zero_add]
        apply Finset.sum_congr rfl
        intro i _
        split
        · rfl
        · rename_i absent
          exact (absentRankAttachment (children i) (layoutFamily i) (by
            rcases le_or_gt hi (children i).block.1 with h | h
            · exact Or.inr (Or.inl h)
            · have stopBefore : (children i).block.2 ≤ lo :=
                le_of_not_gt fun later ↦ absent ⟨later, h⟩
              exact Or.inr (Or.inr stopBefore))).symm

public theorem rankAttachedMass_le {A : Type*} (start stop : A → ℕ)
    {depth fanout : ℕ} (t : RankThresholdTree (ℕ × ℕ) depth) (layout : t.isRankLayout)
    (branching : t.disjointFanout fanout) (records : Finset A)
    (positive : ∀ r ∈ records, start r < stop r) :
    rankAttachedMass start stop t records ≤ records.card * (1 + 2 * fanout * depth) := by
  rw [rankAttachedMass_eq_sum start stop t layout records positive]
  calc
    _ ≤ ∑ _r ∈ records, (1 + 2 * fanout * depth) := by
      apply Finset.sum_le_sum
      intro r _
      apply (rankSingleAttachment_le_probes (start r) (stop r) t).trans
      have h := (rankRangeProbes_le (lo := start r) (hi := stop r) t layout branching).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two _ _ _)) _)
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h
    _ = _ := by simp

#print axioms rankAttachedMass_le

end BaselineAudit
