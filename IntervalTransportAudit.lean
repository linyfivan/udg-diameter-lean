module

public import IntervalConversionBoundAudit
public import IntervalReconstructAudit
public import IntervalRadixAudit
public import IntervalMapRamAudit

namespace BaselineAudit

@[expose] public def translateRunPosition {X : Type*} {n : ℕ}
    (source target : X ≃ Fin n) (p : ℕ) : ℕ :=
  if hp : p < n then (target (source.symm ⟨p, hp⟩)).val else 0

@[simp] public theorem translateRunPosition_source {X : Type*} {n : ℕ}
    (source target : X ≃ Fin n) (x : X) :
    translateRunPosition source target (source x).val = (target x).val := by
  simp [translateRunPosition, (source x).isLt]

private def rankEmbedding {X : Type*} {n : ℕ} (order : X ≃ Fin n) : X ↪ ℕ :=
  ⟨fun x ↦ (order x).val, fun _ _ h ↦ order.injective (Fin.ext h)⟩

private theorem sourceBlockBit {X : Type*} {n lo hi : ℕ} (source : X ≃ Fin n)
    (block : Finset X) (row : X → Bool) (runs : Array RankedRun)
    (sourceBlock : ∀ x, x ∈ block ↔ lo ≤ (source x).val ∧ (source x).val < hi)
    (represented : ∀ x ∈ block, decide ((source x).val ∈ representedOnes runs) = row x)
    (bit : Bool) (x : X) :
    (source x).val ∈ blockBitPositions runs bit lo hi ↔ x ∈ block ∧ row x ≠ !bit := by
  simp only [blockBitPositions, Finset.mem_filter, Finset.mem_Ico, ← sourceBlock]
  by_cases hx : x ∈ block
  · rw [represented x hx]
    cases bit <;> cases row x <;> simp [hx]
  · simp [hx]

public theorem sourceBlockBitCount {X : Type*} {n lo hi : ℕ} (source : X ≃ Fin n)
    (block : Finset X) (row : X → Bool) (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (ordered : lo ≤ hi) (hiFit : hi ≤ n)
    (sourceBlock : ∀ x, x ∈ block ↔ lo ≤ (source x).val ∧ (source x).val < hi)
    (represented : ∀ x ∈ block, decide ((source x).val ∈ representedOnes runs) = row x)
    (bit : Bool) :
    blockBitCount runs bit lo hi = (blockExceptions block row (!bit)).card := by
  rw [blockBitCount_eq_card runs valid bit ordered, ← Finset.card_map (f := rankEmbedding source)]
  congr 1
  ext p
  constructor
  · intro hp
    have fit : p < n := ((Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2).trans_le hiFit
    let x := source.symm ⟨p, fit⟩
    have eq : (source x).val = p := by simp [x]
    refine Finset.mem_map.mpr ⟨x, ?_, eq⟩
    rw [← eq, sourceBlockBit source block row runs sourceBlock represented] at hp
    exact Finset.mem_filter.mpr hp
  · intro hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
    exact (sourceBlockBit source block row runs sourceBlock represented bit x).mpr
      (Finset.mem_filter.mp hx)

public theorem sourceMinority_charge {X : Type*} {n lo hi : ℕ} (source : X ≃ Fin n)
    (block : Finset X) (row : X → Bool) (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (ordered : lo ≤ hi) (hiFit : hi ≤ n)
    (sourceBlock : ∀ x, x ∈ block ↔ lo ≤ (source x).val ∧ (source x).val < hi)
    (represented : ∀ x ∈ block, decide ((source x).val ∈ representedOnes runs) = row x) :
    minorityRunBit runs lo hi = !(blockMajority block row) ∧
      (enumerateRunMinority runs lo hi).length = (blockExceptions block row (blockMajority block row)).card := by
  have card := sourceBlockBitCount source block row runs valid ordered hiFit sourceBlock represented
  have ones : blockBitCount runs true lo hi = (blockExceptions block row false).card := card true
  have zeros : blockBitCount runs false lo hi = (blockExceptions block row true).card := card false
  have choice : minorityRunBit runs lo hi = !(blockMajority block row) := by
    unfold minorityRunBit blockMajority
    rw [ones, zeros]
    by_cases h : (blockExceptions block row false).card ≤ (blockExceptions block row true).card
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]
  exact ⟨choice, by rw [enumerateRunMinority, enumerateBlockBit_length, card, choice, Bool.not_not]⟩

public theorem transportMinority_sorted {X : Type*} {n lo hi dstLo dstHi w : ℕ}
    (source target : X ≃ Fin n) (block : Finset X) (row : X → Bool)
    (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (ordered : lo ≤ hi) (hiFit : hi ≤ n) (wordCapacity : n ≤ 2 ^ w)
    (sourceBlock : ∀ x, x ∈ block ↔ lo ≤ (source x).val ∧ (source x).val < hi)
    (targetBlock : ∀ x, x ∈ block ↔ dstLo ≤ (target x).val ∧ (target x).val < dstHi)
    (represented : ∀ x ∈ block, decide ((source x).val ∈ representedOnes runs) = row x) :
    let bit := minorityRunBit runs lo hi
    let sourceMarks := enumerateRunMinority runs lo hi
    let mapped := sourceMarks.map (translateRunPosition source target)
    let marks := radixSortPositions w mapped
    marks.Pairwise (· < ·) ∧ (∀ p ∈ marks, dstLo ≤ p ∧ p < dstHi) ∧
    marks.length = (blockExceptions block row (blockMajority block row)).card ∧
    (∀ x, (∃ r ∈ reconstructBlockRuns bit dstLo dstHi marks,
        r.1 ≤ (target x).val ∧ (target x).val < r.2) ↔ x ∈ block ∧ row x = true) := by
  dsimp only
  let bit := minorityRunBit runs lo hi
  let positions := enumerateRunMinority runs lo hi
  let mapped := positions.map (translateRunPosition source target)
  let marks := radixSortPositions w mapped
  have range (p : ℕ) (hp : p ∈ positions) : p < n :=
    ((Finset.mem_Ico.mp (Finset.mem_filter.mp
      ((mem_enumerateBlockBit_iff runs valid bit ordered p).mp hp)).1).2).trans_le hiFit
  have origin (p : ℕ) (hp : p ∈ positions) :
      ∃ x ∈ blockExceptions block row (!bit), (source x).val = p ∧
        translateRunPosition source target p = (target x).val := by
    let x := source.symm ⟨p, range p hp⟩
    have eq : (source x).val = p := by simp [x]
    have inBits := (mem_enumerateBlockBit_iff runs valid bit ordered p).mp hp
    rw [← eq, sourceBlockBit source block row runs sourceBlock represented] at inBits
    exact ⟨x, Finset.mem_filter.mpr inBits, eq, by rw [← eq, translateRunPosition_source]⟩
  have nodup : mapped.Nodup := by
    apply List.Nodup.map_on _ (enumerateBlockBit_nodup runs valid bit ordered)
    intro p hp q hq eq
    obtain ⟨x, _, hx, tx⟩ := origin p hp
    obtain ⟨y, _, hy, ty⟩ := origin q hq
    rw [tx, ty] at eq
    have xy := target.injective (Fin.ext eq)
    exact hx.symm.trans (xy ▸ hy)
  have mappedFit : ∀ p ∈ mapped, p < 2 ^ w := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨x, _, _, tx⟩ := origin q hq
    rw [tx]
    exact (target x).isLt.trans_le wordCapacity
  obtain ⟨perm, sorted⟩ := radixSortPositions_correct w mappedFit nodup
  have targetBounds (x : X) (hx : x ∈ block) :
      dstLo ≤ (target x).val ∧ (target x).val < dstHi := (targetBlock x).mp hx
  have inside : ∀ p ∈ marks, dstLo ≤ p ∧ p < dstHi := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hp)
    obtain ⟨x, hx, _, tx⟩ := origin q hq
    rw [tx]
    exact targetBounds x (Finset.mem_filter.mp hx).1
  have exactMarks : ∀ x ∈ block, (target x).val ∈ marks ↔
      target x ∈ (blockExceptions block row (!bit)).map target.toEmbedding := by
    intro x hx
    constructor
    · intro h
      obtain ⟨q, hq, eq⟩ := List.mem_map.mp (perm.mem_iff.mp h)
      obtain ⟨y, hy, _, ty⟩ := origin q hq
      rw [ty] at eq
      exact Finset.mem_map.mpr ⟨y, hy, Fin.ext eq⟩
    · intro h
      obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      apply perm.mem_iff.mpr
      apply List.mem_map.mpr
      refine ⟨(source y).val, ?_, ?_⟩
      · apply (mem_enumerateBlockBit_iff runs valid bit ordered _).mpr
        exact (sourceBlockBit source block row runs sourceBlock represented _ _).mpr
          (Finset.mem_filter.mp hy)
      · rw [translateRunPosition_source]
        exact congrArg Fin.val eq
  have count := (sourceMinority_charge source block row runs valid ordered hiFit sourceBlock represented).2
  have length : marks.length = _ := perm.length_eq.trans ((List.length_map _).trans count)
  refine ⟨sorted, inside, length, ?_⟩
  intro x
  by_cases hx : x ∈ block
  · simp only [hx, true_and]
    exact reconstructBlockRuns_permuted block row bit target sorted inside targetBounds exactMarks hx
  · have outside : ¬ ∃ r ∈ reconstructBlockRuns bit dstLo dstHi marks,
        r.1 ≤ (target x).val ∧ (target x).val < r.2 := by
      intro covers
      have bounds := (reconstructBlockRuns_mem bit sorted inside).mp covers
      exact hx ((targetBlock x).mpr ⟨bounds.1, bounds.2.1⟩)
    exact ⟨fun covers ↦ (outside covers).elim, fun rowInBlock ↦ (hx rowInBlock.1).elim⟩

#print axioms sourceBlockBitCount
#print axioms sourceMinority_charge
#print axioms transportMinority_sorted

public theorem buildRunPositionTable_steps {w n data table : ℕ}
    (source target : Fin n ≃ Fin n) {σ : UDG.Ram.Store w}
    {tape : UDG.Ram.BitTape} {cursor : ℕ}
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w n)))
    (dataReg : σ.reg 1 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 2 = some (.word (BitVec.ofNat w table)))
    (tableFit : table + n ≤ 2 ^ w) (dataFit : data + n < 2 ^ w)
    (disjoint : data + n ≤ table ∨ table + n ≤ data)
    (oldIds : ∀ i (hi : i < n), σ.memory (BitVec.ofNat w (data + i)) =
      some (.word (BitVec.ofNat w (source.symm ⟨i, hi⟩).val)))
    (targetRanks : ∀ i (hi : i < n), σ.memory (BitVec.ofNat w (table + i)) =
      some (.word (BitVec.ofNat w (target ⟨i, hi⟩).val))) :
    ∃ out : UDG.Ram.Store w,
      UDG.Ram.Steps (UDG.Ram.machineStep mapPositionsProgram.toProgram)
        tape (σ.at 0) cursor (9 * n + 1) (out.at mapPositionsProgram.size) cursor ∧
      (∀ i < n, out.memory (BitVec.ofNat w (data + i)) =
        some (.word (BitVec.ofNat w (translateRunPosition source target i)))) ∧
      (∀ addr, (∀ j < n, addr ≠ BitVec.ofNat w (data + j)) → out.memory addr = σ.memory addr) := by
  let oldId := fun p ↦ if hp : p < n then (source.symm ⟨p, hp⟩).val else 0
  let newRank := fun x ↦ if hx : x < n then (target ⟨x, hx⟩).val else 0
  have oldFit (i : ℕ) (hi : i < n) : oldId i < n := by
    simp only [oldId, hi, dite_true]
    exact (source.symm ⟨i, hi⟩).isLt
  have targetFit (i : ℕ) (hi : i < n) : newRank i < n := by
    simp only [newRank, hi, dite_true]
    exact (target ⟨i, hi⟩).isLt
  obtain ⟨out, run, _, _, entries, frame⟩ :=
    mapPositionsProgram_steps (source := oldId) (dest := newRank) countReg dataReg tableReg
      tableFit dataFit disjoint (fun i hi ↦ ⟨oldFit i hi, by simpa [oldId, hi] using oldIds i hi⟩)
      (fun i hi ↦ ⟨(targetFit i hi).trans_le (by omega), by simpa [newRank, hi] using targetRanks i hi⟩)
  refine ⟨out, run, ?_, frame⟩
  intro i hi
  obtain ⟨word, entry, value⟩ := entries i hi
  have eq : newRank (oldId i) = translateRunPosition source target i := by
    simp [newRank, oldId, hi, translateRunPosition, (source.symm ⟨i, hi⟩).isLt]
  rw [eq] at value
  have fit : translateRunPosition source target i < 2 ^ w := by
    rw [← eq]
    exact (targetFit _ (oldFit i hi)).trans_le (by omega)
  have same : word = BitVec.ofNat w (translateRunPosition source target i) := by
    apply BitVec.eq_of_toNat_eq
    simpa [Nat.mod_eq_of_lt fit] using value
  exact same ▸ entry

#print axioms buildRunPositionTable_steps

end BaselineAudit
