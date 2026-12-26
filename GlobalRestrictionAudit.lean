module

public import Mathlib

namespace BaselineAudit

public def SameSignature {n m : ℕ} (sample : Fin m → Bool)
    (row : Fin m → Fin n → Bool) (a b : Fin n) : Prop :=
  ∀ i, sample i = true → row i a = row i b

private instance {n m : ℕ} (sample : Fin m → Bool) (row : Fin m → Fin n → Bool)
    (a b : Fin n) : Decidable (SameSignature sample row a b) := by
  unfold SameSignature
  infer_instance

public def Respects {n m : ℕ} (sample : Fin m → Bool)
    (row : Fin m → Fin n → Bool) : Prop :=
  ∀ a b c, a ≤ b → b ≤ c → SameSignature sample row a c → SameSignature sample row a b

private instance {n m : ℕ} (sample : Fin m → Bool) (row : Fin m → Fin n → Bool) :
    Decidable (Respects sample row) := by
  unfold Respects
  infer_instance

public def singletonRow (i : Fin 2) (x : Fin 3) : Bool := decide (i.val = x.val)

public theorem singleton_sample_restriction :
    Respects (fun _ ↦ true) singletonRow ∧
      ¬ Respects (fun i ↦ decide (i = 1)) singletonRow := by
  decide

public def pathRow (i : Fin 2) (x : Fin 5) : Bool :=
  decide (((x.val : ℤ) - 2 * (i.val : ℤ)) ^ 2 ≤ 1)

public theorem path_ball_sample_restriction :
    Respects (fun _ ↦ true) pathRow ∧
      ¬ Respects (fun i ↦ decide (i = 1)) pathRow := by
  decide

open scoped BigOperators

@[expose] public def blockExceptions {X : Type*} (block : Finset X)
    (row : X → Bool) (baseline : Bool) : Finset X :=
  block.filter fun x ↦ row x ≠ baseline

@[expose] public def blockMajority {X : Type*} (block : Finset X) (row : X → Bool) : Bool :=
  decide ((blockExceptions block row true).card < (blockExceptions block row false).card)

public theorem blockMajority_minimizes_exceptions {X : Type*} (block : Finset X)
    (row : X → Bool) (reference : Bool) :
    (blockExceptions block row (blockMajority block row)).card ≤
      (blockExceptions block row reference).card := by
  by_cases h : (blockExceptions block row true).card < (blockExceptions block row false).card
  · cases reference <;> simp [blockMajority, h, h.le]
  · cases reference <;> simp [blockMajority, h, Nat.le_of_not_gt h]

public theorem reconstruct_permuted_block {X Y : Type*} [DecidableEq Y]
    (block : Finset X) (row : X → Bool) (baseline : Bool) (order : X ≃ Y)
    {x : X} (hx : x ∈ block) :
    (if order x ∈ (blockExceptions block row baseline).map order.toEmbedding
      then !baseline else baseline) = row x := by
  have h : order x ∈ (blockExceptions block row baseline).map order.toEmbedding ↔
      row x ≠ baseline := by
    simp [blockExceptions, hx]
  by_cases mem : order x ∈ (blockExceptions block row baseline).map order.toEmbedding
  · rw [if_pos mem]
    have different := h.mp mem
    cases baseline <;> cases hr : row x <;> simp_all
  · rw [if_neg mem]
    exact (not_not.mp (fun different ↦ mem (h.mpr different))).symm

public theorem nested_signature_blocks {P C F : Type*} [Preorder P]
    [LinearOrder C] [LinearOrder F] (fine : P → F) (coarse : F → C)
    (ordered : Monotone fun p ↦ (toLex (coarse (fine p), fine p) : C ×ₗ F))
    {a b c : P} (hab : a ≤ b) (hbc : b ≤ c) :
    (coarse (fine a) = coarse (fine c) → coarse (fine a) = coarse (fine b)) ∧
      (fine a = fine c → fine a = fine b) := by
  constructor
  · intro h
    have first := Prod.Lex.monotone_fst_ofLex (ordered hab)
    have second := Prod.Lex.monotone_fst_ofLex (ordered hbc)
    exact le_antisymm first (second.trans h.ge)
  · intro h
    have endpoints : (toLex (coarse (fine a), fine a) : C ×ₗ F) =
        toLex (coarse (fine c), fine c) := by rw [h]
    have equalKeys := le_antisymm (ordered hab) ((ordered hbc).trans endpoints.ge)
    exact congrArg (fun key : C ×ₗ F ↦ (ofLex key).2) equalKeys

public theorem local_representative_average_le {X : Type*} (block : Finset X)
    (nonempty : block.Nonempty) (cost : X → X → ℝ) (anchor : X)
    (triangle : ∀ x ∈ block, ∀ y ∈ block,
      cost x y ≤ cost x anchor + cost y anchor) :
    (∑ x ∈ block, ∑ y ∈ block, cost x y) / (block.card : ℝ) ≤
      2 * ∑ x ∈ block, cost x anchor := by
  have cardPos : 0 < (block.card : ℝ) := by exact_mod_cast nonempty.card_pos
  apply (div_le_iff₀ cardPos).2
  calc
    (∑ x ∈ block, ∑ y ∈ block, cost x y) ≤
        ∑ x ∈ block, ∑ y ∈ block, (cost x anchor + cost y anchor) :=
      Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ triangle x hx y hy
    _ = (2 * ∑ x ∈ block, cost x anchor) * (block.card : ℝ) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring

public noncomputable def crossingCount {I X : Type*} (rows : Finset I)
    (membership : I → X → Bool) (x y : X) : ℝ :=
  ∑ i ∈ rows, if membership i x = membership i y then 0 else 1

public theorem crossingCount_triangle {I X : Type*} (rows : Finset I)
    (membership : I → X → Bool) (x y anchor : X) :
    crossingCount rows membership x y ≤
      crossingCount rows membership x anchor + crossingCount rows membership y anchor := by
  unfold crossingCount
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : membership i x = membership i anchor
  · by_cases hy : membership i y = membership i anchor
    · simp [hx, hy]
    · have hy' : membership i anchor ≠ membership i y := Ne.symm hy
      norm_num [hx, hy, hy']
  · by_cases hy : membership i y = membership i anchor <;>
      by_cases hxy : membership i x = membership i y <;> norm_num [hx, hy, hxy]

public theorem local_crossing_average_le {I X : Type*} (block : Finset X)
    (nonempty : block.Nonempty) (rows : Finset I) (membership : I → X → Bool) (anchor : X) :
    (∑ x ∈ block, ∑ y ∈ block, crossingCount rows membership x y) / (block.card : ℝ) ≤
      2 * ∑ x ∈ block, crossingCount rows membership x anchor :=
  local_representative_average_le block nonempty (crossingCount rows membership) anchor
    fun x _ y _ ↦ crossingCount_triangle rows membership x y anchor

public theorem aggregate_crossing_average_le {P I X : Type*} [DecidableEq I]
    (pieces : Finset P) (region : P → Finset X) (rows : P → Finset I) (block : Finset X)
    (nonempty : ∀ p ∈ pieces, (region p).Nonempty)
    (contained : ∀ p ∈ pieces, region p ⊆ block)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (membership : I → X → Bool) (anchor : X) :
    (∑ p ∈ pieces, (∑ x ∈ region p, ∑ y ∈ region p, crossingCount (rows p) membership x y) /
      ((region p).card : ℝ)) ≤
      2 * ∑ x ∈ block, crossingCount (pieces.biUnion rows) membership x anchor := by
  calc
    _ ≤ ∑ p ∈ pieces, 2 * ∑ x ∈ region p, crossingCount (rows p) membership x anchor := by
      exact Finset.sum_le_sum fun p hp ↦
        local_crossing_average_le (region p) (nonempty p hp) (rows p) membership anchor
    _ ≤ ∑ p ∈ pieces, 2 * ∑ x ∈ block, crossingCount (rows p) membership x anchor := by
      apply Finset.sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum_of_subset_of_nonneg (contained p hp)
      intro x _ _
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [crossingCount, Finset.sum_biUnion disjoint]

#print axioms singleton_sample_restriction
#print axioms path_ball_sample_restriction
#print axioms local_representative_average_le
#print axioms crossingCount_triangle
#print axioms local_crossing_average_le
#print axioms aggregate_crossing_average_le
#print axioms nested_signature_blocks
#print axioms blockMajority_minimizes_exceptions
#print axioms reconstruct_permuted_block

public theorem card_clipped_runs {I : Type*} (runs : Finset I) (start stop : I → ℕ)
    (disjoint : Set.PairwiseDisjoint (↑runs : Set I) (fun i ↦ Finset.Ico (start i) (stop i)))
    (lo hi : ℕ) :
    ((runs.biUnion fun i ↦ Finset.Ico (start i) (stop i)) ∩ Finset.Ico lo hi).card =
      ∑ i ∈ runs, (min (stop i) hi - max (start i) lo) := by
  rw [Finset.biUnion_inter]
  have clippedDisjoint : Set.PairwiseDisjoint (↑runs : Set I)
      (fun i ↦ Finset.Ico (start i) (stop i) ∩ Finset.Ico lo hi) := by
    intro i hᵢ j hⱼ hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp (disjoint hᵢ hⱼ hij)
      (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  rw [Finset.card_biUnion clippedDisjoint]
  simp only [Finset.Ico_inter_Ico, Nat.card_Ico]

public theorem card_block_eq_prefix_difference (ones : Finset ℕ) {lo hi : ℕ} (ordered : lo ≤ hi) :
    (ones ∩ Finset.Ico lo hi).card =
      (ones ∩ Finset.range hi).card - (ones ∩ Finset.range lo).card := by
  have difference : (ones ∩ Finset.range hi) \ (ones ∩ Finset.range lo) =
      ones ∩ Finset.Ico lo hi := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
    by_cases member : x ∈ ones
    · simp only [member, true_and, not_lt]
      omega
    · simp only [member, false_and, not_false_eq_true, and_true]
  have subset : (ones ∩ Finset.range lo) ⊆ ones ∩ Finset.range hi :=
    Finset.inter_subset_inter (fun _ h ↦ h) (Finset.range_mono ordered)
  rw [← difference, Finset.card_sdiff, Finset.inter_eq_left.mpr subset]

#print axioms card_clipped_runs
#print axioms card_block_eq_prefix_difference

end BaselineAudit
