module

public import IntervalRankAudit

namespace BaselineAudit

@[expose] public def representedOnes (runs : Array RankedRun) : Finset ℕ :=
  (Finset.range runs.size).biUnion (fun i ↦
    Finset.Ico (rankedRunAt runs i).start (rankedRunAt runs i).stop)

@[expose] public def blockBitPositions (runs : Array RankedRun) (bit : Bool) (lo hi : ℕ) :
    Finset ℕ :=
  (Finset.Ico lo hi).filter (fun p ↦ decide (p ∈ representedOnes runs) = bit)

@[expose] public def blockBitCount (runs : Array RankedRun) (bit : Bool) (lo hi : ℕ) : ℕ :=
  let ones := runPrefixRank runs hi - runPrefixRank runs lo
  if bit then ones else hi - lo - ones

public theorem blockBitCount_eq_card (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (bit : Bool) {lo hi : ℕ} (ordered : lo ≤ hi) :
    blockBitCount runs bit lo hi = (blockBitPositions runs bit lo hi).card := by
  have ones : runPrefixRank runs hi - runPrefixRank runs lo =
      (representedOnes runs ∩ Finset.Ico lo hi).card :=
    runPrefixRank_sub_eq_card runs valid ordered
  cases bit with
  | false =>
    have eq : blockBitPositions runs false lo hi = Finset.Ico lo hi \ representedOnes runs := by
      ext p
      simp [blockBitPositions]
    simp only [blockBitCount, Bool.false_eq_true, ite_false]
    rw [ones, eq, Finset.card_sdiff, Nat.card_Ico]
  | true =>
    have eq : blockBitPositions runs true lo hi = representedOnes runs ∩ Finset.Ico lo hi := by
      ext p
      simp [blockBitPositions, and_comm]
    simp only [blockBitCount, ite_true]
    rw [ones, eq]

@[expose] public def selectBlockBit (runs : Array RankedRun) (bit : Bool) (lo hi ordinal : ℕ) :
    ℕ × ℕ :=
  let cut := prefixCut (fun x ↦ decide (blockBitCount runs bit lo x ≤ ordinal)) (lo + 1) (hi - lo)
  (cut.1 - 1, cut.2)

public theorem selectBlockBit_probes_le (runs : Array RankedRun) (bit : Bool)
    (lo hi ordinal power : ℕ) (size : hi - lo < 2 ^ power) :
    (selectBlockBit runs bit lo hi ordinal).2 ≤ power :=
  prefixCut_probes_le _ _ _ _ size

private theorem positions_mono (runs : Array RankedRun) (bit : Bool) (lo : ℕ) :
    Monotone (blockBitPositions runs bit lo) := by
  intro a b hab p hp
  simp only [blockBitPositions, Finset.mem_filter, Finset.mem_Ico] at hp ⊢
  exact ⟨⟨hp.1.1, hp.1.2.trans_le hab⟩, hp.2⟩

public theorem selectBlockBit_eq (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (bit : Bool) {lo hi p : ℕ} (hp : p ∈ blockBitPositions runs bit lo hi) :
    (selectBlockBit runs bit lo hi (blockBitCount runs bit lo p)).1 = p := by
  obtain ⟨⟨lower, upper⟩, hbit⟩ := Finset.mem_filter.mp hp |>.imp Finset.mem_Ico.mp id
  have grows (x : ℕ) (hx : lo ≤ x) :
      blockBitCount runs bit lo x ≤ blockBitCount runs bit lo p ↔ x ≤ p := by
    rw [blockBitCount_eq_card runs valid bit hx, blockBitCount_eq_card runs valid bit lower]
    refine ⟨?_, fun h ↦ Finset.card_le_card (positions_mono runs bit lo h)⟩
    intro hc
    by_contra! hpx
    have strictly : blockBitPositions runs bit lo p ⊂ blockBitPositions runs bit lo x :=
      (Finset.ssubset_iff_of_subset (positions_mono runs bit lo hpx.le)).mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨lower, hpx⟩, hbit⟩,
          fun h ↦ (Nat.lt_irrefl p) (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2⟩
    exact (not_lt_of_ge hc) (Finset.card_lt_card strictly)
  have cut : (prefixCut
    (fun x ↦ decide (blockBitCount runs bit lo x ≤ blockBitCount runs bit lo p))
      (lo + 1) (hi - lo)).1 = p + 1 := by
    apply prefixCut_eq _ _ _ _ (by omega) (by omega)
    intro x hlow _
    have h := grows x (by omega)
    by_cases le : x ≤ p
    · simp only [h.mpr le, decide_true, show x < p + 1 by omega]
    · simp only [show ¬ blockBitCount runs bit lo x ≤ blockBitCount runs bit lo p from
        fun hc ↦ le (h.mp hc), show ¬ x < p + 1 by omega, decide_false]
  simp only [selectBlockBit, cut, Nat.add_sub_cancel]

private theorem exists_position_of_ordinal (runs : Array RankedRun) (bit : Bool)
    (lo hi ordinal : ℕ) (inside : ordinal < (blockBitPositions runs bit lo hi).card) :
    ∃ p ∈ blockBitPositions runs bit lo hi,
      (blockBitPositions runs bit lo p).card = ordinal := by
  induction hi with
  | zero => simp [blockBitPositions] at inside
  | succ hi ih =>
    by_cases within : ordinal < (blockBitPositions runs bit lo hi).card
    · obtain ⟨p, hp, eq⟩ := ih within
      exact ⟨p, positions_mono runs bit lo (Nat.le_succ _) hp, eq⟩
    · have low : lo ≤ hi := by
        by_contra! h
        have empty : Finset.Ico lo (hi + 1) = ∅ := Finset.Ico_eq_empty (by omega)
        simp [blockBitPositions, empty] at inside
      let accepts := fun p ↦ decide (p ∈ representedOnes runs) = bit
      have step : blockBitPositions runs bit lo (hi + 1) =
          (insert hi (Finset.Ico lo hi)).filter accepts := by
        unfold blockBitPositions
        rw [Nat.Ico_succ_right_eq_insert_Ico low]
      by_cases h : accepts hi
      · have eq : blockBitPositions runs bit lo (hi + 1) =
            insert hi (blockBitPositions runs bit lo hi) := by
          rw [step, Finset.filter_insert, ite_eq_left h]
          rfl
        have notMem : hi ∉ blockBitPositions runs bit lo hi := by
          simp [blockBitPositions]
        rw [eq, Finset.card_insert_of_notMem notMem] at inside
        exact ⟨hi, by rw [eq]; exact Finset.mem_insert_self _ _, by omega⟩
      · have eq : blockBitPositions runs bit lo (hi + 1) = blockBitPositions runs bit lo hi := by
          rw [step, Finset.filter_insert, ite_eq_right h]
          rfl
        exact (within (eq ▸ inside)).elim

@[expose] public def enumerateBlockBit (runs : Array RankedRun) (bit : Bool) (lo hi : ℕ) : List ℕ :=
  (List.range (blockBitCount runs bit lo hi)).map (fun ordinal ↦
    (selectBlockBit runs bit lo hi ordinal).1)

public theorem enumerateBlockBit_length (runs : Array RankedRun) (bit : Bool) (lo hi : ℕ) :
    (enumerateBlockBit runs bit lo hi).length = blockBitCount runs bit lo hi := by
  simp [enumerateBlockBit]

public theorem mem_enumerateBlockBit_iff (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (bit : Bool) {lo hi : ℕ} (ordered : lo ≤ hi) (p : ℕ) :
    p ∈ enumerateBlockBit runs bit lo hi ↔ p ∈ blockBitPositions runs bit lo hi := by
  simp only [enumerateBlockBit, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨ordinal, ho, rfl⟩
    rw [blockBitCount_eq_card runs valid bit ordered] at ho
    obtain ⟨p, hp, eq⟩ := exists_position_of_ordinal runs bit lo hi ordinal ho
    have lower := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
    rw [← eq, ← blockBitCount_eq_card runs valid bit lower, selectBlockBit_eq runs valid bit hp]
    exact hp
  · intro hp
    refine ⟨blockBitCount runs bit lo p, ?_, selectBlockBit_eq runs valid bit hp⟩
    obtain ⟨⟨lower, upper⟩, _⟩ := (Finset.mem_filter.mp hp).imp Finset.mem_Ico.mp id
    rw [blockBitCount_eq_card runs valid bit lower, blockBitCount_eq_card runs valid bit ordered]
    apply Finset.card_lt_card
    apply (Finset.ssubset_iff_of_subset (positions_mono runs bit lo upper.le)).mpr
    exact ⟨p, hp, fun hp' ↦ (Nat.lt_irrefl p) (Finset.mem_Ico.mp (Finset.mem_filter.mp hp').1).2⟩

public theorem enumerateBlockBit_nodup (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (bit : Bool) {lo hi : ℕ} (ordered : lo ≤ hi) :
    (enumerateBlockBit runs bit lo hi).Nodup := by
  apply List.nodup_iff_length_dedup_eq.mpr
  rw [← List.card_toFinset, enumerateBlockBit_length, blockBitCount_eq_card runs valid bit ordered]
  congr 1
  ext p
  rw [List.mem_toFinset, mem_enumerateBlockBit_iff runs valid bit ordered]

@[expose] public def minorityRunBit (runs : Array RankedRun) (lo hi : ℕ) : Bool :=
  decide (blockBitCount runs true lo hi ≤ blockBitCount runs false lo hi)

@[expose] public def enumerateRunMinority (runs : Array RankedRun) (lo hi : ℕ) : List ℕ :=
  enumerateBlockBit runs (minorityRunBit runs lo hi) lo hi

public theorem enumerateRunMinority_length (runs : Array RankedRun) (lo hi : ℕ) :
    (enumerateRunMinority runs lo hi).length =
      min (blockBitCount runs true lo hi) (blockBitCount runs false lo hi) := by
  rw [enumerateRunMinority, enumerateBlockBit_length, minorityRunBit]
  by_cases h : blockBitCount runs true lo hi ≤ blockBitCount runs false lo hi
  · rw [decide_eq_true h, min_eq_left h]
  · rw [decide_eq_false h, min_eq_right (le_of_not_ge h)]

#print axioms blockBitCount_eq_card
#print axioms selectBlockBit_probes_le
#print axioms selectBlockBit_eq
#print axioms enumerateBlockBit_length
#print axioms mem_enumerateBlockBit_iff
#print axioms enumerateBlockBit_nodup
#print axioms enumerateRunMinority_length

end BaselineAudit
