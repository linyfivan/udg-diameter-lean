module

public import IntervalBlockMapAudit
public import IntervalRadixLoopAudit
import all IntervalSelectLoopAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareBlockRadix : Stmt :=
  .seq (loadProbeSlot 0 17) (.seq (loadProbeSlot 2 16) (.seq (loadProbeSlot 3 14)
    (.seq (.prim (.wordConst 4 0)) (.prim (.wordConst 5 1)))))

private theorem prepareBlockRadix_exec {w base data alternate count : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (reserved : 17 ≤ base) (baseFit : base < 2 ^ w)
    (dataReg : σ.reg 1 = some (.word (BitVec.ofNat w data)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (widthCell : σ.memory (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w)))
    (alternateCell : σ.memory (BitVec.ofNat w (base - 16)) =
      some (.word (BitVec.ofNat w alternate)))
    (countCell : σ.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w count))) :
    ∃ out : Store w, Exec tape prepareBlockRadix σ cursor 11 (.normal out cursor) ∧
      RadixRegisters data alternate count 0 w out ∧ out.memory = σ.memory := by
  let s := ((σ.writeWord 4 (BitVec.ofNat w 17)).writeWord 7
    (BitVec.ofNat w (base - 17))).writeWord 0 (BitVec.ofNat w w)
  let t := ((s.writeWord 4 (BitVec.ofNat w 16)).writeWord 7
    (BitVec.ofNat w (base - 16))).writeWord 2 (BitVec.ofNat w alternate)
  let u := ((t.writeWord 4 (BitVec.ofNat w 14)).writeWord 7
    (BitVec.ofNat w (base - 14))).writeWord 3 (BitVec.ofNat w count)
  let v := u.writeWord 4 0
  let out := v.writeWord 5 1
  have a : Exec tape (loadProbeSlot 0 17) σ cursor 3 (.normal s cursor) :=
    loadProbeSlot_exec 0 baseReg reserved baseFit widthCell
  have b : Exec tape (loadProbeSlot 2 16) s cursor 3 (.normal t cursor) :=
    loadProbeSlot_exec 2 (by simpa [s, Store.writeWord] using baseReg) (by omega) baseFit alternateCell
  have c : Exec tape (loadProbeSlot 3 14) t cursor 3 (.normal u cursor) :=
    loadProbeSlot_exec 3 (by simpa [t, s, Store.writeWord] using baseReg) (by omega) baseFit countCell
  have d : Exec tape (.prim (.wordConst 4 0)) u cursor 1 (.normal v cursor) := by
    simpa [v] using (Exec.wordConst (tape := tape) (σ := u) (cursor := cursor) 4 (Nat.two_pow_pos w))
  have e : Exec tape (.prim (.wordConst 5 1)) v cursor 1 (.normal out cursor) := by
    have one : 1 < 2 ^ w := by omega
    simpa [out] using (Exec.wordConst (tape := tape) (σ := v) (cursor := cursor) 5 one)
  refine ⟨out, Exec.seqNormal a (Exec.seqNormal b (Exec.seqNormal c (Exec.seqNormal d e))), ?_, rfl⟩
  constructor <;> simp [out, v, u, t, s, Store.writeWord, dataReg]

@[expose] public def enumerateSortBlockProgram : Stmt :=
  .seq enumerateMapBlockProgram (.seq prepareBlockRadix radixLoop)

public theorem enumerateSortBlockProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo hi data alternate table domain innerDigits outerDigits : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dest : ℕ → ℕ)
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (dataReg : σ.reg 5 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 6 = some (.word (BitVec.ofNat w table)))
    (reserved : 17 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (within : hi ≤ domain)
    (buffers : RadixBuffers w data alternate (enumerateRunMinority runs lo hi).length)
    (aboveData : base + 3 * runs.size ≤ data - 1)
    (aboveAlternate : base + 3 * runs.size ≤ alternate - 1)
    (tableFit : table + domain ≤ 2 ^ w)
    (separateTable : table + domain ≤ base - 15 ∨ base ≤ table)
    (separateData : data + (enumerateRunMinority runs lo hi).length ≤ table ∨ table + domain ≤ data)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (widthCell : σ.memory (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w)))
    (alternateCell : σ.memory (BitVec.ofNat w (base - 16)) =
      some (.word (BitVec.ofNat w alternate)))
    (distinct : ((enumerateRunMinority runs lo hi).map dest).Nodup)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    let sorted := radixSortPositions w (positions.map dest)
    let finalBase := if w % 2 = 0 then data else alternate
    ∃ (k : ℕ) (out : Store w),
      Exec tape enumerateSortBlockProgram σ cursor k (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w finalBase)) ∧
      PositionWords finalBase sorted out.memory ∧
      sorted.Perm (positions.map dest) ∧ sorted.Pairwise (· < ·) ∧
      out.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w positions.length)) ∧
      out.memory (BitVec.ofNat w (base - 12)) =
        some (.word (if minorityRunBit runs lo hi then 1 else 0)) ∧
      (∀ addr, (∀ off, 1 ≤ off → off ≤ 15 → addr ≠ BitVec.ofNat w (base - off)) →
        OutsidePositions (data - 1) (positions.length + 3) addr →
        OutsidePositions (alternate - 1) (positions.length + 3) addr →
        out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 124 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101) * positions.length +
        (20 * positions.length + 23) * w := by
  let positions := enumerateRunMinority runs lo hi
  let xs := positions.map dest
  have sameLength : xs.length = positions.length := List.length_map dest
  have baseFit : base < 2 ^ w := by have cap := array.capacity; omega
  have dataFit : data + positions.length < 2 ^ w := by
    have hf := buffers.firstFit
    change data + positions.length + 1 < 2 ^ w at hf
    omega
  obtain ⟨mapCost, mapped, mapRun, mappedData, mappedBase, mappedWords, countWord, bitWord,
    mapFrame, mapBound⟩ :=
    enumerateMapBlockProgram_exec (tape := tape) (cursor := cursor) dest array valid
      sizeReg loReg hiReg baseReg dataReg tableReg (by omega) ordered limit within (by omega) dataFit
      tableFit separateTable separateData tableWords inner outer
  have slotNat (off : ℕ) : (BitVec.ofNat w (base - off)).toNat = base - off := by
    simp [Nat.mod_eq_of_lt ((Nat.sub_le base off).trans_lt baseFit)]
  have dataNat (j : ℕ) (hj : j < positions.length) :
      (BitVec.ofNat w (data + j)).toNat = data + j := by
    have hf : data + j < 2 ^ w := by omega
    simp [Nat.mod_eq_of_lt hf]
  have untouched (off : ℕ) (lower : 15 < off) (upper : off ≤ base) :
      mapped.memory (BitVec.ofNat w (base - off)) = σ.memory (BitVec.ofNat w (base - off)) := by
    apply mapFrame
    · intro other hpos hbound eq
      have h := congrArg BitVec.toNat eq
      rw [slotNat, slotNat] at h
      omega
    · intro j hj eq
      have h := congrArg BitVec.toNat eq
      rw [slotNat, dataNat j hj] at h
      omega
  obtain ⟨ready, setup, regs, readyMem⟩ :=
    prepareBlockRadix_exec (tape := tape) (cursor := cursor) reserved baseFit mappedData mappedBase
      ((untouched 17 (by decide) reserved).trans widthCell)
      ((untouched 16 (by decide) (by omega)).trans alternateCell) countWord
  have layout : RadixBuffers w data alternate xs.length := by
    simpa only [sameLength] using buffers
  have registers : RadixRegisters data alternate xs.length 0 w ready := by
    simpa only [sameLength] using regs
  have words : PositionWords data xs ready.memory := by
    rw [readyMem]
    exact mappedWords
  have mappedFit : ∀ x ∈ xs, x < 2 ^ w := by
    intro x hx
    change x ∈ positions.map dest at hx
    obtain ⟨j, member, rfl⟩ := List.mem_map.mp hx
    have inBlock := (mem_enumerateBlockBit_iff runs valid _ ordered j).mp member
    have below := (Finset.mem_Ico.mp (Finset.mem_filter.mp inBlock).1).2
    exact (tableWords j (below.trans_le within)).1
  obtain ⟨out, radixCost, sortRun, finalReg, sortedWords, sortBound, sortFrame⟩ :=
    radixLoop_exec (tape := tape) (cursor := cursor) (Nat.zero_add w).le mappedFit layout registers words
  obtain ⟨perm, strict⟩ := radixSortPositions_correct w mappedFit distinct
  have eq : radixPassesFrom 0 w xs = radixSortPositions w xs := by
    simpa only [radixSortPositions, Nat.zero_add] using radixPassesFrom_eq 0 w xs
  have saved (off : ℕ) (pos : 0 < off) :
      out.memory (BitVec.ofNat w (base - off)) = mapped.memory (BitVec.ofNat w (base - off)) := by
    rw [sortFrame _ (Or.inl ?_) (Or.inl ?_), readyMem]
    all_goals rw [slotNat]; omega
  have run := Exec.seqNormal mapRun (Exec.seqNormal setup sortRun)
  refine ⟨mapCost + (11 + radixCost), out, run, finalReg, eq ▸ sortedWords, perm, strict,
    (saved 14 (by decide)).trans countWord, (saved 12 (by decide)).trans bitWord, ?_, ?_⟩
  · intro addr hmeta hdata halt
    rw [sameLength] at sortFrame
    rw [sortFrame addr hdata halt, readyMem]
    apply mapFrame addr hmeta
    intro j hj heq
    have exactAddr := dataNat j hj
    rw [heq] at hdata
    unfold OutsidePositions at hdata
    rw [exactAddr] at hdata
    have hp := buffers.firstPositive
    omega
  · rw [sameLength] at sortBound
    dsimp only [positions] at sortBound ⊢
    omega

public theorem enumerateSortBlockProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo hi data alternate table domain innerDigits outerDigits : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dest : ℕ → ℕ)
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (dataReg : σ.reg 5 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 6 = some (.word (BitVec.ofNat w table)))
    (reserved : 17 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (within : hi ≤ domain)
    (buffers : RadixBuffers w data alternate (enumerateRunMinority runs lo hi).length)
    (aboveData : base + 3 * runs.size ≤ data - 1)
    (aboveAlternate : base + 3 * runs.size ≤ alternate - 1)
    (tableFit : table + domain ≤ 2 ^ w)
    (separateTable : table + domain ≤ base - 15 ∨ base ≤ table)
    (separateData : data + (enumerateRunMinority runs lo hi).length ≤ table ∨ table + domain ≤ data)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (widthCell : σ.memory (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w)))
    (alternateCell : σ.memory (BitVec.ofNat w (base - 16)) =
      some (.word (BitVec.ofNat w alternate)))
    (distinct : ((enumerateRunMinority runs lo hi).map dest).Nodup)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    let sorted := radixSortPositions w (positions.map dest)
    let finalBase := if w % 2 = 0 then data else alternate
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep enumerateSortBlockProgram.toProgram) tape (σ.at 0) cursor k
        (out.at enumerateSortBlockProgram.size) cursor ∧
      out.reg 1 = some (.word (BitVec.ofNat w finalBase)) ∧
      PositionWords finalBase sorted out.memory ∧
      sorted.Perm (positions.map dest) ∧ sorted.Pairwise (· < ·) ∧
      out.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w positions.length)) ∧
      out.memory (BitVec.ofNat w (base - 12)) =
        some (.word (if minorityRunBit runs lo hi then 1 else 0)) ∧
      (∀ addr, (∀ off, 1 ≤ off → off ≤ 15 → addr ≠ BitVec.ofNat w (base - off)) →
        OutsidePositions (data - 1) (positions.length + 3) addr →
        OutsidePositions (alternate - 1) (positions.length + 3) addr →
        out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 124 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101) * positions.length +
        (20 * positions.length + 23) * w := by
  obtain ⟨k, out, run, reg, words, perm, sorted, count, bit, frame, bound⟩ :=
    enumerateSortBlockProgram_exec (tape := tape) (cursor := cursor) dest array valid
      sizeReg loReg hiReg baseReg dataReg tableReg reserved ordered limit within buffers aboveData
      aboveAlternate tableFit separateTable separateData tableWords widthCell alternateCell distinct inner outer
  refine ⟨k, out, ?_, reg, words, perm, sorted, count, bit, frame, bound⟩
  simpa [Reaches] using run.compile_correct enumerateSortBlockProgram.toProgram 0
    enumerateSortBlockProgram.contains_toProgram

#print axioms enumerateSortBlockProgram_exec
#print axioms enumerateSortBlockProgram_steps

end BaselineAudit
