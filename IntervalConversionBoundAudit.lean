module

public import IntervalSelectAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

open scoped BigOperators

private theorem blockExceptions_card_real {X : Type*} (xs : Finset X) (row : X → Bool)
    (reference : Bool) :
    ((blockExceptions xs row reference).card : ℝ) =
      ∑ x ∈ xs, (if row x = reference then 0 else 1 : ℝ) := by
  rw [blockExceptions]
  rw [← Finset.sum_boole (R := ℝ) (fun x ↦ row x ≠ reference) xs]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq : row x = reference <;> simp [eq]

public theorem aggregate_blockMinority_le {P I X : Type*} [DecidableEq I]
    (pieces : Finset P) (region : P → Finset X) (rows : P → Finset I) (block : Finset X)
    (contained : ∀ p ∈ pieces, region p ⊆ block)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (membership : I → X → Bool) (anchor : X) :
    (∑ p ∈ pieces, ∑ i ∈ rows p,
      ((blockExceptions (region p) (membership i) (blockMajority (region p) (membership i))).card : ℝ))
      ≤ ∑ x ∈ block, crossingCount (pieces.biUnion rows) membership x anchor := by
  calc
    _ ≤ ∑ p ∈ pieces, ∑ i ∈ rows p,
        ((blockExceptions (region p) (membership i) (membership i anchor)).card : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      apply Finset.sum_le_sum
      intro i _
      exact_mod_cast blockMajority_minimizes_exceptions (region p) (membership i) (membership i anchor)
    _ = ∑ p ∈ pieces, ∑ x ∈ region p, crossingCount (rows p) membership x anchor := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [blockExceptions_card_real, crossingCount]
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ pieces, ∑ x ∈ block, crossingCount (rows p) membership x anchor := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum_of_subset_of_nonneg (contained p hp)
      intro x _ _
      unfold crossingCount
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [crossingCount, Finset.sum_biUnion disjoint]

#print axioms aggregate_blockMinority_le

public theorem enumerateRunMinority_charge (runs : Array RankedRun) (valid : RankedRunsValid runs)
    {lo hi : ℕ} (ordered : lo ≤ hi) :
    let block := Finset.Ico lo hi
    let row := fun x ↦ decide (x ∈ representedOnes runs)
    minorityRunBit runs lo hi = !(blockMajority block row) ∧
      (enumerateRunMinority runs lo hi).length = (blockExceptions block row (blockMajority block row)).card := by
  dsimp only
  let block := Finset.Ico lo hi
  let row := fun x ↦ decide (x ∈ representedOnes runs)
  have card (bit : Bool) :
      blockBitCount runs bit lo hi = (blockExceptions block row (!bit)).card := by
    rw [blockBitCount_eq_card runs valid bit ordered]
    congr 1
    ext x
    simp only [blockBitPositions, blockExceptions, Finset.mem_filter]
    change (x ∈ block ∧ row x = bit) ↔ (x ∈ block ∧ row x ≠ !bit)
    cases bit <;> cases row x <;> simp
  have ones : blockBitCount runs true lo hi = (blockExceptions block row false).card := card true
  have zeros : blockBitCount runs false lo hi = (blockExceptions block row true).card := card false
  have choice : minorityRunBit runs lo hi = !(blockMajority block row) := by
    unfold minorityRunBit blockMajority
    rw [ones, zeros]
    by_cases h : (blockExceptions block row false).card ≤ (blockExceptions block row true).card
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  refine ⟨choice, ?_⟩
  rw [enumerateRunMinority, enumerateBlockBit_length, card, choice, Bool.not_not]

#print axioms enumerateRunMinority_charge

public theorem aggregate_blockMinority_le_partition {B P I X : Type*} [DecidableEq I] [DecidableEq X]
    (blocks : Finset B) (vertices : B → Finset X) (pieces : Finset P)
    (region : B → P → Finset X) (rows : P → Finset I)
    (membership : I → X → Bool) (anchor : B → X) (limit : ℝ)
    (partition : Set.PairwiseDisjoint (↑blocks : Set B) vertices)
    (contained : ∀ b ∈ blocks, ∀ p ∈ pieces, region b p ⊆ vertices b)
    (rowsDisjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (crossings : ∀ b ∈ blocks, ∀ x ∈ vertices b,
      crossingCount (pieces.biUnion rows) membership x (anchor b) ≤ limit) :
    (∑ b ∈ blocks, ∑ p ∈ pieces, ∑ i ∈ rows p,
      ((blockExceptions (region b p) (membership i)
        (blockMajority (region b p) (membership i))).card : ℝ))
        ≤ ((blocks.biUnion vertices).card : ℝ) * limit := by
  calc
    _ ≤ ∑ b ∈ blocks, ∑ x ∈ vertices b, crossingCount (pieces.biUnion rows) membership x (anchor b) :=
      Finset.sum_le_sum fun b hb ↦
        aggregate_blockMinority_le pieces (region b) rows (vertices b)
          (contained b hb) rowsDisjoint membership (anchor b)
    _ ≤ ∑ b ∈ blocks, (vertices b).card * limit := by
      apply Finset.sum_le_sum
      intro b hb
      simpa using Finset.sum_le_sum (fun x hx ↦ crossings b hb x hx)
    _ = _ := by
      rw [Finset.card_biUnion partition, Nat.cast_sum, Finset.sum_mul]

#print axioms aggregate_blockMinority_le_partition

end BaselineAudit
