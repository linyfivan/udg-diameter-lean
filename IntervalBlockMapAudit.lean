module

public import IntervalMinorityRamAudit
public import IntervalMapRamAudit
public import IntervalScatterRamAudit
import all IntervalSelectLoopAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareMinorityMap : Stmt :=
  .seq (loadProbeSlot 0 14) (.seq (loadProbeSlot 1 13) (loadProbeSlot 2 15))

private theorem prepareMinorityMap_exec {w base count data table : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (reserved : 15 ≤ base) (baseFit : base < 2 ^ w)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (countWord : σ.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w count)))
    (dataWord : σ.memory (BitVec.ofNat w (base - 13)) = some (.word (BitVec.ofNat w data)))
    (tableWord : σ.memory (BitVec.ofNat w (base - 15)) = some (.word (BitVec.ofNat w table))) :
    ∃ out : Store w, Exec tape prepareMinorityMap σ cursor 9 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w data)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w table)) ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  let s := ((σ.writeWord 4 (BitVec.ofNat w 14)).writeWord 7
    (BitVec.ofNat w (base - 14))).writeWord 0 (BitVec.ofNat w count)
  let t := ((s.writeWord 4 (BitVec.ofNat w 13)).writeWord 7
    (BitVec.ofNat w (base - 13))).writeWord 1 (BitVec.ofNat w data)
  let out := ((t.writeWord 4 (BitVec.ofNat w 15)).writeWord 7
    (BitVec.ofNat w (base - 15))).writeWord 2 (BitVec.ofNat w table)
  have a : Exec tape (loadProbeSlot 0 14) σ cursor 3 (.normal s cursor) :=
    loadProbeSlot_exec 0 baseReg (by omega) baseFit countWord
  have b : Exec tape (loadProbeSlot 1 13) s cursor 3 (.normal t cursor) :=
    loadProbeSlot_exec 1 (by simpa [s, Store.writeWord] using baseReg) (by omega) baseFit dataWord
  have c : Exec tape (loadProbeSlot 2 15) t cursor 3 (.normal out cursor) :=
    loadProbeSlot_exec 2 (by simpa [t, s, Store.writeWord] using baseReg) reserved baseFit tableWord
  refine ⟨out, Exec.seqNormal a (Exec.seqNormal b c), ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, t, s, Store.writeWord]

@[expose] public def enumerateMapBlockProgram : Stmt :=
  .seq (storeProbeSlot 6 15) (.seq enumerateMinorityProgram
    (.seq prepareMinorityMap mapPositionsProgram))

private theorem blockAddr_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (ne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

public theorem enumerateMapBlockProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo hi data table domain innerDigits outerDigits : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dest : ℕ → ℕ)
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (dataReg : σ.reg 5 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 6 = some (.word (BitVec.ofNat w table)))
    (reserved : 15 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (within : hi ≤ domain)
    (separate : base + 3 * runs.size ≤ data)
    (dataFit : data + (enumerateRunMinority runs lo hi).length < 2 ^ w)
    (tableFit : table + domain ≤ 2 ^ w)
    (separateTable : table + domain ≤ base - 15 ∨ base ≤ table)
    (separateData : data + (enumerateRunMinority runs lo hi).length ≤ table ∨ table + domain ≤ data)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    ∃ (k : ℕ) (out : Store w),
      Exec tape enumerateMapBlockProgram σ cursor k (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w data)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w base)) ∧
      PositionWords data (positions.map dest) out.memory ∧
      out.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w positions.length)) ∧
      out.memory (BitVec.ofNat w (base - 12)) =
        some (.word (if minorityRunBit runs lo hi then 1 else 0)) ∧
      (∀ addr, (∀ off, 1 ≤ off → off ≤ 15 → addr ≠ BitVec.ofNat w (base - off)) →
        (∀ j < positions.length, addr ≠ BitVec.ofNat w (data + j)) →
        out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 112 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101) * positions.length := by
  let positions := enumerateRunMinority runs lo hi
  let slot (off : ℕ) := BitVec.ofNat w (base - off)
  let saved := ((σ.writeWord 4 (BitVec.ofNat w 15)).writeWord 7 (slot 15)).writeCellWord
    (slot 15) (BitVec.ofNat w table)
  have baseFit : base < 2 ^ w := by have cap := array.capacity; omega
  have save : Exec tape (storeProbeSlot 6 15) σ cursor 3 (.normal saved cursor) :=
    storeProbeSlot_exec 6 (by decide) (by decide) baseReg tableReg reserved baseFit
  have savedFrame (addr : BitVec w) (different : addr ≠ slot 15) :
      saved.memory addr = σ.memory addr := by
    simp [saved, Store.writeCellWord, different]
  have savedAt : saved.memory (slot 15) = some (.word (BitVec.ofNat w table)) := by
    simp [saved, Store.writeCellWord]
  have arraySaved : RankedRunMemory runs base saved.memory := by
    refine ⟨array.capacity, array.valuesFit, ?_⟩
    intro i hi field
    rw [savedFrame _ (blockAddr_ne (array.address_lt hi field) (by omega) (by omega))]
    exact array.cells i hi field
  obtain ⟨cost, listed, enum, reg, dataWord, countWord, bitWord, locations, listedFrame, costBound⟩ :=
    enumerateMinorityProgram_exec (tape := tape) (cursor := cursor) arraySaved valid
      (by simpa [saved, Store.writeCellWord, Store.writeWord] using sizeReg)
      (by simpa [saved, Store.writeCellWord, Store.writeWord] using loReg)
      (by simpa [saved, Store.writeCellWord, Store.writeWord] using hiReg)
      (by simpa [saved, Store.writeCellWord, Store.writeWord] using baseReg)
      (by simpa [saved, Store.writeCellWord, Store.writeWord] using dataReg)
      (by omega) ordered limit separate dataFit inner outer
  have countFit (j : ℕ) (hj : j < positions.length) : data + j < 2 ^ w := by
    change data + positions.length < 2 ^ w at dataFit
    omega
  have slotFit (off : ℕ) : base - off < 2 ^ w := (Nat.sub_le _ _).trans_lt baseFit
  have outDistinct (off j : ℕ) (hj : j < positions.length) (offPos : 0 < off) :
      slot off ≠ BitVec.ofNat w (data + j) :=
    blockAddr_ne (slotFit off) (countFit j hj) (by omega)
  have savedMapWord : listed.memory (slot 15) = some (.word (BitVec.ofNat w table)) := by
    rw [listedFrame _ (fun off lo hi ↦ blockAddr_ne (slotFit 15) (slotFit off) (by omega))
      (fun j hj ↦ outDistinct 15 j hj (by decide))]
    exact savedAt
  obtain ⟨ready, setup, readyCount, readyData, readyTable, readyBase, readyMem⟩ :=
    prepareMinorityMap_exec (tape := tape) (cursor := cursor) reserved baseFit
      (reg.trans (by simpa [saved, Store.writeCellWord, Store.writeWord] using baseReg))
      countWord dataWord savedMapWord
  have listInput (j : ℕ) (hj : j < positions.length) :
      positions[j] < domain ∧ ready.memory (BitVec.ofNat w (data + j)) =
        some (.word (BitVec.ofNat w positions[j])) := by
    obtain ⟨pos, index, word, _⟩ := locations j hj
    change positions[j]? = some pos at index
    have eq : positions[j] = pos := by
      simpa only [List.getElem?_eq_getElem hj, Option.some.injEq] using index
    have member : pos ∈ enumerateBlockBit runs (minorityRunBit runs lo hi) lo hi := by
      rw [← eq]
      exact List.getElem_mem hj
    have found := (mem_enumerateBlockBit_iff runs valid _ ordered pos).mp member
    have lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp found).1).2
    exact ⟨by rw [eq]; omega, by rw [readyMem, eq]; exact word⟩
  let source (j : ℕ) := positions[j]?.getD 0
  have readySource (j : ℕ) (hj : j < positions.length) :
      source j < domain ∧ ready.memory (BitVec.ofNat w (data + j)) =
        some (.word (BitVec.ofNat w (source j))) := by
    simpa only [source, List.getElem?_eq_getElem hj, Option.getD_some] using listInput j hj
  have readyMap (x : ℕ) (hx : x < domain) :
      ready.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))) := by
    have addressFit : table + x < 2 ^ w := by omega
    rw [readyMem, listedFrame _ (fun off low high ↦ blockAddr_ne addressFit (slotFit off) (by omega))
      (fun j hj ↦ blockAddr_ne addressFit (countFit j hj) (by omega)),
      savedFrame _ (blockAddr_ne addressFit (slotFit 15) (by omega))]
    exact (tableWords x hx).2
  obtain ⟨out, mapped, mappedData, _, mappedBase, results, mapFrame⟩ := mapPositionsProgram_exec (tape := tape)
    (cursor := cursor) readyCount readyData readyTable tableFit dataFit separateData readySource readyMap
  have exec := Exec.seqNormal save (Exec.seqNormal enum (Exec.seqNormal setup mapped))
  refine ⟨3 + (cost + (9 + (9 * positions.length + 1))), out, exec,
    mappedData.trans readyData, mappedBase.trans (readyBase.trans (reg.trans ?_)), ?_, ?_, ?_, ?_, ?_⟩
  · simpa [saved, Store.writeCellWord, Store.writeWord] using baseReg
  · intro j hj
    have before : j < positions.length := by simpa only [List.length_map] using hj
    simpa only [source, List.getElem?_eq_getElem before, Option.getD_some, List.getElem_map] using
      results j before
  · rw [mapFrame _ (fun j hj ↦ outDistinct 14 j hj (by decide)), readyMem]
    exact countWord
  · rw [mapFrame _ (fun j hj ↦ outDistinct 12 j hj (by decide)), readyMem]
    exact bitWord
  · intro addr outside different
    rw [mapFrame _ different, readyMem, listedFrame _ (fun off lo hi ↦ outside off lo (by omega))
      different, savedFrame _ (outside 15 (by decide) le_rfl)]
  · change _ ≤ 30 * innerDigits + 112 +
      (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101) * positions.length
    change cost ≤ 30 * innerDigits + 99 +
      (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) * positions.length at costBound
    rw [show 15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101 =
      (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) + 9 by omega, Nat.add_mul]
    omega

public theorem enumerateMapBlockProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo hi data table domain innerDigits outerDigits : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dest : ℕ → ℕ)
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (dataReg : σ.reg 5 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 6 = some (.word (BitVec.ofNat w table)))
    (reserved : 15 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (within : hi ≤ domain)
    (separate : base + 3 * runs.size ≤ data)
    (dataFit : data + (enumerateRunMinority runs lo hi).length < 2 ^ w)
    (tableFit : table + domain ≤ 2 ^ w)
    (separateTable : table + domain ≤ base - 15 ∨ base ≤ table)
    (separateData : data + (enumerateRunMinority runs lo hi).length ≤ table ∨ table + domain ≤ data)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep enumerateMapBlockProgram.toProgram) tape (σ.at 0) cursor k
        (out.at enumerateMapBlockProgram.size) cursor ∧
      PositionWords data (positions.map dest) out.memory ∧
      out.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w positions.length)) ∧
      out.memory (BitVec.ofNat w (base - 12)) =
        some (.word (if minorityRunBit runs lo hi then 1 else 0)) ∧
      (∀ addr, (∀ off, 1 ≤ off → off ≤ 15 → addr ≠ BitVec.ofNat w (base - off)) →
        (∀ j < positions.length, addr ≠ BitVec.ofNat w (data + j)) →
        out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 112 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101) * positions.length := by
  obtain ⟨k, out, run, _, _, words, count, bit, frame, bound⟩ :=
    enumerateMapBlockProgram_exec (tape := tape) (cursor := cursor) dest array valid sizeReg loReg hiReg
      baseReg dataReg tableReg reserved ordered limit within separate dataFit tableFit separateTable
      separateData tableWords inner outer
  refine ⟨k, out, ?_, words, count, bit, frame, bound⟩
  simpa [Reaches] using run.compile_correct enumerateMapBlockProgram.toProgram 0
    enumerateMapBlockProgram.contains_toProgram

#print axioms enumerateMapBlockProgram_steps

end BaselineAudit
