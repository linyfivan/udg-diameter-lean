module

public import IntervalPrefixRamAudit
public import IntervalSelectAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

public structure SelectProbeMemory {w : ℕ} (runs : Array RankedRun) (base lo ordinal : ℕ)
    (bit : Bool) (memory : BitVec w → Option (Value w)) : Prop where
  belowBase : 4 ≤ base
  loRank : memory (BitVec.ofNat w (base - 1)) =
    some (.word (BitVec.ofNat w (runPrefixRank runs lo)))
  lower : memory (BitVec.ofNat w (base - 2)) = some (.word (BitVec.ofNat w lo))
  target : memory (BitVec.ofNat w (base - 3)) = some (.word (BitVec.ofNat w ordinal))
  selectedBit : memory (BitVec.ofNat w (base - 4)) = some (.word (if bit then 1 else 0))

@[expose] public def loadProbeSlot (dst : Register) (offset : ℕ) : Stmt :=
  .seq (.prim (.wordConst 4 offset))
    (.seq (.prim (.wordBinary .sub 7 3 4)) (.prim (.load .word dst 7)))

public theorem loadProbeSlot_exec {w base offset : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (dst : Register) {value : BitVec w}
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base))) (within : offset ≤ base)
    (baseFit : base < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w (base - offset)) = some (.word value)) :
    Exec tape (loadProbeSlot dst offset) σ cursor 3
      (.normal (((σ.writeWord 4 (BitVec.ofNat w offset)).writeWord 7
        (BitVec.ofNat w (base - offset))).writeWord dst value) cursor) := by
  have fits := within.trans_lt baseFit
  let a := σ.writeWord 4 (BitVec.ofNat w offset)
  let b := a.writeWord 7 (BitVec.ofNat w (base - offset))
  have ea := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 fits
  have eb : Exec tape (.prim (.wordBinary .sub 7 3 4)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 7 3 4 (b := BitVec.ofNat w offset)
      (by simpa [a, Store.writeWord] using baseReg) (by simp [a])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le base offset fits within)
  have ec := Exec.loadWord (σ := b) (tape := tape) (cursor := cursor) dst 7
    (by simp [b] : b.reg 7 = some (.word (BitVec.ofNat w (base - offset)))) cell
  exact Exec.seqNormal ea (Exec.seqNormal eb ec)

private theorem eval_le_nat {w a b : ℕ} (afit : a < 2 ^ w) (bfit : b < 2 ^ w) :
    evalWordBinary .le (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (if a ≤ b then 1 else 0)) := by
  simp [evalWordBinary, comparisonWord, BitVec.ule_eq_decide, Nat.mod_eq_of_lt afit,
    Nat.mod_eq_of_lt bfit]

private theorem prefixRank_mono {runs : Array RankedRun} (valid : RankedRunsValid runs)
    {lo hi : ℕ} (le : lo ≤ hi) : runPrefixRank runs lo ≤ runPrefixRank runs hi := by
  rw [runPrefixRank_eq_card runs valid, runPrefixRank_eq_card runs valid]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm, lt⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hm, lt.trans_le le⟩

private theorem rankDifference_le {runs : Array RankedRun} (valid : RankedRunsValid runs)
    {lo hi : ℕ} (le : lo ≤ hi) : runPrefixRank runs hi - runPrefixRank runs lo ≤ hi - lo := by
  rw [runPrefixRank_sub_eq_card runs valid le, ← Nat.card_Ico lo hi]
  exact Finset.card_le_card Finset.inter_subset_right

@[expose] public def probeZeroCount : Stmt :=
  .seq (loadProbeSlot 5 2)
    (.seq (.prim (.wordBinary .sub 5 2 5)) (.prim (.wordBinary .sub 1 5 1)))

private theorem probeZeroCount_exec {w base lo endpoint ones : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (queryReg : σ.reg 2 = some (.word (BitVec.ofNat w endpoint)))
    (onesReg : σ.reg 1 = some (.word (BitVec.ofNat w ones)))
    (loCell : σ.memory (BitVec.ofNat w (base - 2)) = some (.word (BitVec.ofNat w lo)))
    (baseFit : base < 2 ^ w) (baseGe : 2 ≤ base) (endpointFit : endpoint < 2 ^ w)
    (loLe : lo ≤ endpoint) (onesLe : ones ≤ endpoint - lo) :
    ∃ out : Store w, Exec tape probeZeroCount σ cursor 5 (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (endpoint - lo - ones))) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  let a := ((σ.writeWord 4 (BitVec.ofNat w 2)).writeWord 7 (BitVec.ofNat w (base - 2))).writeWord
    5 (BitVec.ofNat w lo)
  let b := a.writeWord 5 (BitVec.ofNat w (endpoint - lo))
  let out := b.writeWord 1 (BitVec.ofNat w (endpoint - lo - ones))
  have loFit := loLe.trans_lt endpointFit
  have onesFit : ones < 2 ^ w := (onesLe.trans (Nat.sub_le _ _)).trans_lt endpointFit
  have ea := loadProbeSlot_exec (tape := tape) (cursor := cursor) 5 baseReg baseGe baseFit loCell
  have eb : Exec tape (.prim (.wordBinary .sub 5 2 5)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 5 2 5 (b := BitVec.ofNat w lo)
      (by simpa [a, Store.writeWord] using queryReg) (by simp [a])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ loFit loLe])
  have ec : Exec tape (.prim (.wordBinary .sub 1 5 1)) b cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 1 5 1 (a := BitVec.ofNat w (endpoint - lo))
      (by simp [b]) (by simpa [b, a, Store.writeWord] using onesReg)
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ onesFit onesLe])
  exact ⟨out, Exec.seqNormal ea (Exec.seqNormal eb ec),
    by simp [out], by simp [out, b, a, Store.writeWord], by simp [out, b, a, Store.writeWord], rfl⟩

@[expose] public def probeBitCountTail : Stmt :=
  .seq (loadProbeSlot 5 1)
    (.seq (.prim (.wordBinary .sub 1 1 5))
      (.seq (loadProbeSlot 6 4)
        (.seq (.ite 6 probeZeroCount (.prim (.wordBinary .and 1 1 1)))
          (.seq (loadProbeSlot 5 3) (.prim (.wordBinary .le 1 1 5))))))

@[expose] public def selectProbeProgram : Stmt :=
  .seq runPrefixRankProgram probeBitCountTail

private theorem probeBitCountTail_exec {w : ℕ} {runs : Array RankedRun}
    {base lo endpoint ordinal : ℕ} {bit : Bool} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (valid : RankedRunsValid runs) (workspace : SelectProbeMemory runs base lo ordinal bit σ.memory)
    (rankReg : σ.reg 1 = some (.word (BitVec.ofNat w (runPrefixRank runs endpoint))))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (queryReg : σ.reg 2 = some (.word (BitVec.ofNat w endpoint)))
    (baseFit : base < 2 ^ w) (endpointFit : endpoint < 2 ^ w) (ordinalFit : ordinal < 2 ^ w)
    (ordered : lo ≤ endpoint) :
    ∃ (k : ℕ) (out : Store w), k ≤ 18 ∧ Exec tape probeBitCountTail σ cursor k (.normal out cursor) ∧
      out.reg 1 = some (.word (if blockBitCount runs bit lo endpoint ≤ ordinal then 1 else 0)) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  let loRank := runPrefixRank runs lo
  let ones := runPrefixRank runs endpoint - loRank
  let bitWord : BitVec w := if bit then 1 else 0
  let a := ((σ.writeWord 4 (BitVec.ofNat w 1)).writeWord 7 (BitVec.ofNat w (base - 1))).writeWord
    5 (BitVec.ofNat w loRank)
  let b := a.writeWord 1 (BitVec.ofNat w ones)
  let c := ((b.writeWord 4 (BitVec.ofNat w 4)).writeWord 7 (BitVec.ofNat w (base - 4))).writeWord
    6 bitWord
  have ge := workspace.belowBase
  have loRankFit := runPrefixRank_lt_capacity valid (ordered.trans_lt endpointFit)
  have loRankLe := prefixRank_mono valid ordered
  have onesLe : ones ≤ endpoint - lo := rankDifference_le valid ordered
  have ea := loadProbeSlot_exec (tape := tape) (cursor := cursor) 5 baseReg
    (by omega : 1 ≤ base) baseFit workspace.loRank
  have eb : Exec tape (.prim (.wordBinary .sub 1 1 5)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 1 1 5 (b := BitVec.ofNat w loRank)
      (by simpa [a, Store.writeWord] using rankReg) (by simp [a])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ loRankFit loRankLe)
  have cbase : c.reg 3 = σ.reg 3 := by simp [c, b, a, Store.writeWord]
  have cquery : c.reg 2 = σ.reg 2 := by simp [c, b, a, Store.writeWord]
  have ec : Exec tape (loadProbeSlot 6 4) b cursor 3 (.normal c cursor) :=
    loadProbeSlot_exec 6 (by simpa [b, a, Store.writeWord] using baseReg)
      ge baseFit workspace.selectedBit
  have cbit : c.reg 6 = some (.word bitWord) := by simp [c]
  have cones : c.reg 1 = some (.word (BitVec.ofNat w ones)) := by simp [c, b, Store.writeWord]
  let count := blockBitCount runs bit lo endpoint
  have choose : ∃ k ≤ 7, ∃ d : Store w,
      Exec tape (.ite 6 probeZeroCount (.prim (.wordBinary .and 1 1 1))) c cursor k (.normal d cursor) ∧
      d.reg 1 = some (.word (BitVec.ofNat w count)) ∧
      d.reg 2 = σ.reg 2 ∧ d.reg 3 = σ.reg 3 ∧ d.memory = σ.memory := by
    cases bit with
    | false =>
      obtain ⟨d, e, res, query, arrBase, mem⟩ :=
        probeZeroCount_exec (tape := tape) (cursor := cursor) (cbase.trans baseReg)
          (cquery.trans queryReg) cones workspace.lower baseFit (by omega) endpointFit ordered onesLe
      exact ⟨7, by decide, d, Exec.iteZeroNormal cbit e, res, query.trans cquery, arrBase.trans cbase, mem⟩
    | true =>
      let d := c.writeWord 1 (BitVec.ofNat w ones)
      have e : Exec tape (.prim (.wordBinary .and 1 1 1)) c cursor 1 (.normal d cursor) :=
        Exec.wordBinary .and 1 1 1 cones cones (by simp [evalWordBinary])
      have nz : (1 : BitVec w) ≠ 0 :=
        encoded_nonzero (by omega : 1 < 2 ^ w) (by decide : (1 : ℕ) ≠ 0)
      exact ⟨2, by decide, d, Exec.iteNonzero cbit nz e, by simp [d, count, blockBitCount, ones, loRank],
        by simpa [d, Store.writeWord] using cquery, by simpa [d, Store.writeWord] using cbase, rfl⟩
  obtain ⟨k, hk, d, branch, countReg, dquery, dbase, dmem⟩ := choose
  let e := ((d.writeWord 4 (BitVec.ofNat w 3)).writeWord 7 (BitVec.ofNat w (base - 3))).writeWord
    5 (BitVec.ofNat w ordinal)
  let out := e.writeWord 1 (if count ≤ ordinal then 1 else 0)
  have ed : Exec tape (loadProbeSlot 5 3) d cursor 3 (.normal e cursor) :=
    loadProbeSlot_exec 5 (dbase.trans baseReg) (by omega) baseFit (by rw [dmem]; exact workspace.target)
  have countFit : count < 2 ^ w := by
    have le : count ≤ endpoint - lo := by
      cases bit
      · exact Nat.sub_le _ _
      · exact onesLe
    omega
  have ef : Exec tape (.prim (.wordBinary .le 1 1 5)) e cursor 1 (.normal out cursor) :=
    Exec.wordBinary .le 1 1 5 (by simpa [e, Store.writeWord] using countReg) (by simp [e])
      (eval_le_nat countFit ordinalFit)
  refine ⟨3 + (1 + (3 + (k + (3 + 1)))), out, by omega, ?_, by simp [out, count],
    ?_, ?_, dmem⟩
  · exact Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec
      (Exec.seqNormal branch (Exec.seqNormal ed ef))))
  · simpa [out, e, Store.writeWord] using dquery
  · simpa [out, e, Store.writeWord] using dbase

public theorem selectProbeProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo endpoint ordinal : ℕ} {bit : Bool} {σ : Store w} {tape : BitTape} {cursor digits : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (workspace : SelectProbeMemory runs base lo ordinal bit σ.memory)
    (regs : RunCutRegisters σ 0 runs.size endpoint base)
    (endpointFit : endpoint < 2 ^ w) (ordinalFit : ordinal < 2 ^ w)
    (ordered : lo ≤ endpoint) (window : runs.size < 2 ^ digits) :
    ∃ (k : ℕ) (out : Store w), Exec tape selectProbeProgram σ cursor k (.normal out cursor) ∧
      out.reg 1 = some (.word (if blockBitCount runs bit lo endpoint ≤ ordinal then 1 else 0)) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory ∧ k ≤ 15 * digits + 45 := by
  obtain ⟨k, s, rank, result, mem, bound, query, arrBase⟩ :=
    runPrefixRankProgram_exec (tape := tape) (cursor := cursor) array valid regs endpointFit window
  have workspace' : SelectProbeMemory runs base lo ordinal bit s.memory := mem ▸ workspace
  have baseFit : base < 2 ^ w := by have cap := array.capacity; omega
  obtain ⟨j, out, hj, tail, cmp, oq, ob, om⟩ :=
    probeBitCountTail_exec (tape := tape) (cursor := cursor) valid workspace' result
      (arrBase.trans regs.arrayBase) (query.trans regs.query) baseFit endpointFit ordinalFit ordered
  exact ⟨k + j, out, Exec.seqNormal rank tail, cmp, oq.trans query, ob.trans arrBase,
    om.trans mem, by omega⟩

public theorem selectProbeProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo endpoint ordinal : ℕ} {bit : Bool} {σ : Store w} {tape : BitTape} {cursor digits : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (workspace : SelectProbeMemory runs base lo ordinal bit σ.memory)
    (regs : RunCutRegisters σ 0 runs.size endpoint base)
    (endpointFit : endpoint < 2 ^ w) (ordinalFit : ordinal < 2 ^ w)
    (ordered : lo ≤ endpoint) (window : runs.size < 2 ^ digits) :
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep selectProbeProgram.toProgram) tape (σ.at 0) cursor k
        (out.at selectProbeProgram.size) cursor ∧
      out.reg 1 = some (.word (if blockBitCount runs bit lo endpoint ≤ ordinal then 1 else 0)) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory ∧ k ≤ 15 * digits + 45 := by
  obtain ⟨k, out, h, result, query, arrBase, memory, bound⟩ :=
    selectProbeProgram_exec (tape := tape) (cursor := cursor)
      valid array workspace regs endpointFit ordinalFit ordered window
  refine ⟨k, out, ?_, result, query, arrBase, memory, bound⟩
  simpa [Reaches] using h.compile_correct selectProbeProgram.toProgram 0
    selectProbeProgram.contains_toProgram

#print axioms selectProbeProgram_exec
#print axioms selectProbeProgram_steps

@[expose] public def cacheSelectLowerRank : Stmt :=
  .seq runPrefixRankProgram
    (.seq (.prim (.wordConst 4 1))
      (.seq (.prim (.wordBinary .sub 7 3 4)) (.prim (.store 7 1))))

public theorem cacheSelectLowerRank_exec {w : ℕ} {runs : Array RankedRun}
    {base lo ordinal : ℕ} {bit : Bool} {σ : Store w} {tape : BitTape} {cursor digits : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (regs : RunCutRegisters σ 0 runs.size lo base)
    (below : 4 ≤ base) (loFit : lo < 2 ^ w) (window : runs.size < 2 ^ digits)
    (lower : σ.memory (BitVec.ofNat w (base - 2)) = some (.word (BitVec.ofNat w lo)))
    (target : σ.memory (BitVec.ofNat w (base - 3)) = some (.word (BitVec.ofNat w ordinal)))
    (selected : σ.memory (BitVec.ofNat w (base - 4)) = some (.word (if bit then 1 else 0))) :
    ∃ (k : ℕ) (out : Store w), Exec tape cacheSelectLowerRank σ cursor k (.normal out cursor) ∧
      RankedRunMemory runs base out.memory ∧ SelectProbeMemory runs base lo ordinal bit out.memory ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 1) → out.memory addr = σ.memory addr) ∧
      out.reg 3 = σ.reg 3 ∧ k ≤ 15 * digits + 30 := by
  obtain ⟨k, s, rank, result, mem, bound, _, baseReg⟩ :=
    runPrefixRankProgram_exec (tape := tape) (cursor := cursor) array valid regs loFit window
  have cap := array.capacity
  have oneFit : 1 < 2 ^ w := by omega
  have oneLe : 1 ≤ base := by omega
  let a := s.writeWord 4 (BitVec.ofNat w 1)
  let addr := BitVec.ofNat w (base - 1)
  let b := a.writeWord 7 addr
  let out := b.writeCellWord addr (BitVec.ofNat w (runPrefixRank runs lo))
  have ea := Exec.wordConst (σ := s) (tape := tape) (cursor := cursor) 4 oneFit
  have eb : Exec tape (.prim (.wordBinary .sub 7 3 4)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 7 3 4 (b := BitVec.ofNat w 1)
      (by simpa [a, Store.writeWord] using baseReg.trans regs.arrayBase)
      (by simp [a])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ oneFit oneLe)
  have ec : Exec tape (.prim (.store 7 1)) b cursor 1 (.normal out cursor) :=
    Exec.storeWord 7 1 (addr := addr) (by simp [b]) (by simpa [b, a, Store.writeWord] using result)
  have frame (address : BitVec w) (ne : address ≠ addr) : out.memory address = σ.memory address := by
    simpa [out, b, a, Store.writeCellWord, ne] using congrFun mem address
  have distinct {address : ℕ} (fit : address < 2 ^ w) (ne : address ≠ base - 1) :
      BitVec.ofNat w address ≠ addr := by
    intro h
    exact ne (by simpa [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (by omega : base - 1 < 2 ^ w)] using (congrArg BitVec.toNat h))
  refine ⟨k + (1 + (1 + 1)), out, Exec.seqNormal rank (Exec.seqNormal ea (Exec.seqNormal eb ec)),
    ⟨cap, array.valuesFit, ?_⟩, ⟨below, ?_, ?_, ?_, ?_⟩, frame, ?_, by omega⟩
  · intro i hi field
    have ne : base + 3 * i + field.val ≠ base - 1 := by omega
    rw [frame _ (distinct (array.address_lt hi field) ne)]
    exact array.cells i hi field
  · simp [out, Store.writeCellWord, addr]
  · rw [frame _ (distinct (by omega) (by omega))]
    exact lower
  · rw [frame _ (distinct (by omega) (by omega))]
    exact target
  · rw [frame _ (distinct (by omega) (by omega))]
    exact selected
  · simpa [out, b, a, Store.writeCellWord, Store.writeWord] using baseReg

#print axioms cacheSelectLowerRank_exec

end BaselineAudit
