module

public import IntervalSelectLoopAudit
import all IntervalSelectLoopAudit
import all IntervalSelectAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def OutsideSelectWorkspace {w : ℕ} (base : ℕ) (addr : BitVec w) : Prop :=
  ∀ off : ℕ, 1 ≤ off → off ≤ 7 → addr ≠ BitVec.ofNat w (base - off)

@[expose] public def initSelectSlots : Stmt :=
  .seq (storeProbeSlot 0 7)
    (.seq (storeProbeSlot 1 2)
      (.seq (storeProbeSlot 5 3)
        (.seq (storeProbeSlot 6 4)
          (.seq (.prim (.wordConst 4 1))
            (.seq (.prim (.wordBinary .add 5 1 4))
              (.seq (storeProbeSlot 5 5)
                (.seq (.prim (.wordBinary .sub 0 2 1))
                  (.seq (storeProbeSlot 0 6)
                    (.seq (.prim (.wordBinary .and 2 1 1))
                      (.seq (loadProbeSlot 1 7) (.prim (.wordConst 0 0))))))))))))

private def savedSlot {w : ℕ} (s : Store w) (base off : ℕ) (value : BitVec w) : Store w :=
  ((s.writeWord 4 (BitVec.ofNat w off)).writeWord 7
    (BitVec.ofNat w (base - off))).writeCellWord (BitVec.ofNat w (base - off)) value

@[simp] private theorem savedSlot_reg {w base off : ℕ} (s : Store w) (v : BitVec w)
    {r : Register} (h₄ : r ≠ 4) (h₇ : r ≠ 7) :
    (savedSlot s base off v).reg r = s.reg r := by
  simp [savedSlot, Store.writeCellWord, Store.writeWord, h₄, h₇]

@[simp] private theorem savedSlot_memory {w base off : ℕ} (s : Store w) (v addr : BitVec w) :
    (savedSlot s base off v).memory addr =
      if addr = BitVec.ofNat w (base - off) then some (.word v) else s.memory addr := rfl

private theorem selectSlot_ne {w base a b : ℕ} (baseFit : base < 2 ^ w)
    (ha : a ≤ base) (hb : b ≤ base) (different : a ≠ b) :
    BitVec.ofNat w (base - a) ≠ BitVec.ofNat w (base - b) := by
  intro eq
  have h := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.sub_le base a).trans_lt baseFit),
    Nat.mod_eq_of_lt ((Nat.sub_le base b).trans_lt baseFit)] at h
  omega

private theorem initSelectSlots_exec {w count lo hi base ordinal : ℕ} {bit : Bool} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w count)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (ordinalReg : σ.reg 5 = some (.word (BitVec.ofNat w ordinal)))
    (bitReg : σ.reg 6 = some (.word (if bit then 1 else 0)))
    (reserved : 7 ≤ base) (baseFit : base < 2 ^ w)
    (ordered : lo ≤ hi) (hiFit : hi < 2 ^ w) :
    ∃ out : Store w, Exec tape initSelectSlots σ cursor 26 (.normal out cursor) ∧
      RunCutRegisters out 0 count lo base ∧
      SelectWindowMemory base (lo + 1) (hi - lo) count out.memory ∧
      out.memory (BitVec.ofNat w (base - 2)) = some (.word (BitVec.ofNat w lo)) ∧
      out.memory (BitVec.ofNat w (base - 3)) = some (.word (BitVec.ofNat w ordinal)) ∧
      out.memory (BitVec.ofNat w (base - 4)) = some (.word (if bit then 1 else 0)) ∧
      (∀ address, OutsideSelectWorkspace base address → out.memory address = σ.memory address) := by
  let bitWord : BitVec w := if bit then 1 else 0
  let a := savedSlot σ base 7 (BitVec.ofNat w count)
  let b := savedSlot a base 2 (BitVec.ofNat w lo)
  let c := savedSlot b base 3 (BitVec.ofNat w ordinal)
  let d := savedSlot c base 4 bitWord
  let e := d.writeWord 4 (BitVec.ofNat w 1)
  let f := e.writeWord 5 (BitVec.ofNat w (lo + 1))
  let g := savedSlot f base 5 (BitVec.ofNat w (lo + 1))
  let h := g.writeWord 0 (BitVec.ofNat w (hi - lo))
  let j := savedSlot h base 6 (BitVec.ofNat w (hi - lo))
  let p := j.writeWord 2 (BitVec.ofNat w lo)
  let q := ((p.writeWord 4 (BitVec.ofNat w 7)).writeWord 7 (BitVec.ofNat w (base - 7))).writeWord
    1 (BitVec.ofNat w count)
  let out := q.writeWord 0 (BitVec.ofNat w 0)
  have oneFit : 1 < 2 ^ w := by omega
  have loFit := ordered.trans_lt hiFit
  have ea : Exec tape (storeProbeSlot 0 7) σ cursor 3 (.normal a cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide) baseReg sizeReg reserved baseFit
  have eb : Exec tape (storeProbeSlot 1 2) a cursor 3 (.normal b cursor) :=
    storeProbeSlot_exec 1 (by decide) (by decide) (by simpa [a] using baseReg)
      (by simpa [a] using loReg) (by omega) baseFit
  have ec : Exec tape (storeProbeSlot 5 3) b cursor 3 (.normal c cursor) :=
    storeProbeSlot_exec 5 (by decide) (by decide) (by simpa [b, a] using baseReg)
      (by simpa [b, a] using ordinalReg) (by omega) baseFit
  have ed : Exec tape (storeProbeSlot 6 4) c cursor 3 (.normal d cursor) :=
    storeProbeSlot_exec 6 (by decide) (by decide) (by simpa [c, b, a] using baseReg)
      (by simpa [c, b, a, bitWord] using bitReg) (by omega) baseFit
  have ee := Exec.wordConst (σ := d) (tape := tape) (cursor := cursor) 4 oneFit
  have ef : Exec tape (.prim (.wordBinary .add 5 1 4)) e cursor 1 (.normal f cursor) :=
    Exec.wordBinary .add 5 1 4 (b := BitVec.ofNat w 1)
      (by simpa [e, d, c, b, a, Store.writeWord] using loReg) (by simp [e])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have eg : Exec tape (storeProbeSlot 5 5) f cursor 3 (.normal g cursor) :=
    storeProbeSlot_exec 5 (by decide) (by decide)
      (by simpa [f, e, d, c, b, a, Store.writeWord] using baseReg)
      (by simp [f]) (by omega) baseFit
  have eh : Exec tape (.prim (.wordBinary .sub 0 2 1)) g cursor 1 (.normal h cursor) :=
    Exec.wordBinary .sub 0 2 1
      (by simpa [g, f, e, d, c, b, a, Store.writeWord] using hiReg)
      (by simpa [g, f, e, d, c, b, a, Store.writeWord] using loReg)
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ loFit ordered])
  have ej : Exec tape (storeProbeSlot 0 6) h cursor 3 (.normal j cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide)
      (by simpa [h, g, f, e, d, c, b, a, Store.writeWord] using baseReg)
      (by simp [h]) (by omega) baseFit
  have pl : j.reg 1 = some (.word (BitVec.ofNat w lo)) := by
    simpa [j, h, g, f, e, d, c, b, a, Store.writeWord] using loReg
  have ep : Exec tape (.prim (.wordBinary .and 2 1 1)) j cursor 1 (.normal p cursor) :=
    Exec.wordBinary .and 2 1 1 pl pl (by simp [evalWordBinary])
  have dia {u v : ℕ} (hu : u ≤ 7) (hv : v ≤ 7) (ne : u ≠ v) :
      BitVec.ofNat w (base - u) ≠ BitVec.ofNat w (base - v) :=
    selectSlot_ne baseFit (hu.trans reserved) (hv.trans reserved) ne
  have countCell : p.memory (BitVec.ofNat w (base - 7)) = some (.word (BitVec.ofNat w count)) := by
    simp [p, j, h, g, f, e, d, c, b, a, dia (u := 7) (v := 6) (by decide) (by decide) (by decide),
      dia (u := 7) (v := 5) (by decide) (by decide) (by decide),
      dia (u := 7) (v := 4) (by decide) (by decide) (by decide),
      dia (u := 7) (v := 3) (by decide) (by decide) (by decide),
      dia (u := 7) (v := 2) (by decide) (by decide) (by decide)]
  have eq : Exec tape (loadProbeSlot 1 7) p cursor 3 (.normal q cursor) :=
    loadProbeSlot_exec 1 (by simpa [p, j, h, g, f, e, d, c, b, a, Store.writeWord] using baseReg)
      reserved baseFit countCell
  have eo := Exec.wordConst (σ := q) (tape := tape) (cursor := cursor) 0 (Nat.two_pow_pos w)
  refine ⟨out, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨reserved, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal ed
      (Exec.seqNormal ee (Exec.seqNormal ef (Exec.seqNormal eg (Exec.seqNormal eh
        (Exec.seqNormal ej (Exec.seqNormal ep (Exec.seqNormal eq eo))))))))))
  · simp [out]
  · simp [out, q, Store.writeWord]
  · simp [out, q, p, Store.writeWord]
  · simpa [out, q, p, j, h, g, f, e, d, c, b, a, Store.writeWord] using baseReg
  · simp [out, q, p, j, h, g, dia (u := 5) (v := 6) (by decide) (by decide) (by decide)]
  · simp [out, q, p, j]
  · exact countCell
  · simp [out, q, p, j, h, g, f, e, d, c, b,
      dia (u := 2) (v := 6) (by decide) (by decide) (by decide),
      dia (u := 2) (v := 5) (by decide) (by decide) (by decide),
      dia (u := 2) (v := 4) (by decide) (by decide) (by decide),
      dia (u := 2) (v := 3) (by decide) (by decide) (by decide)]
  · simp [out, q, p, j, h, g, f, e, d, c,
      dia (u := 3) (v := 6) (by decide) (by decide) (by decide),
      dia (u := 3) (v := 5) (by decide) (by decide) (by decide),
      dia (u := 3) (v := 4) (by decide) (by decide) (by decide)]
  · simp [out, q, p, j, h, g, f, e, d, bitWord,
      dia (u := 4) (v := 6) (by decide) (by decide) (by decide),
      dia (u := 4) (v := 5) (by decide) (by decide) (by decide)]
  · intro address frame
    simp [out, q, p, j, h, g, f, e, d, c, b, a,
      frame 2 (by decide) (by decide), frame 3 (by decide) (by decide),
      frame 4 (by decide) (by decide), frame 5 (by decide) (by decide),
      frame 6 (by decide) (by decide), frame 7 (by decide) (by decide)]

@[expose] public def initSelectWorkspace : Stmt :=
  .seq initSelectSlots (.seq cacheSelectLowerRank (loadProbeSlot 0 6))

public theorem initSelectWorkspace_exec {w : ℕ} {runs : Array RankedRun}
    {lo hi base ordinal digits : ℕ} {bit : Bool} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (ordinalReg : σ.reg 5 = some (.word (BitVec.ofNat w ordinal)))
    (bitReg : σ.reg 6 = some (.word (if bit then 1 else 0)))
    (reserved : 7 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (inner : runs.size < 2 ^ digits) :
    ∃ (k : ℕ) (out : Store w), Exec tape initSelectWorkspace σ cursor k (.normal out cursor) ∧
      RankedRunMemory runs base out.memory ∧ SelectProbeMemory runs base lo ordinal bit out.memory ∧
      SelectWindowMemory base (lo + 1) (hi - lo) runs.size out.memory ∧
      out.reg 0 = some (.word (BitVec.ofNat w (hi - lo))) ∧ out.reg 3 = σ.reg 3 ∧
      (∀ address, OutsideSelectWorkspace base address → out.memory address = σ.memory address) ∧
      k ≤ 15 * digits + 59 := by
  have cap := array.capacity
  have baseFit : base < 2 ^ w := by omega
  obtain ⟨s, setup, regs, state, loCell, ordCell, bitCell, setupFrame⟩ :=
    initSelectSlots_exec (tape := tape) (cursor := cursor)
      sizeReg loReg hiReg baseReg ordinalReg bitReg reserved baseFit ordered (by omega)
  have sa : RankedRunMemory runs base s.memory := by
    refine ⟨cap, array.valuesFit, ?_⟩
    intro i hi field
    have outside : OutsideSelectWorkspace base (BitVec.ofNat w (base + 3 * i + field.val)) := by
      intro off pos hOff eq
      have h := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (array.address_lt hi field),
        Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt baseFit)] at h
      omega
    rw [setupFrame _ outside]
    exact array.cells i hi field
  obtain ⟨j, t, cache, ta, args, cacheFrame, tb, hj⟩ :=
    cacheSelectLowerRank_exec (tape := tape) (cursor := cursor)
      valid sa regs (by omega) (by omega) inner loCell ordCell bitCell
  have tstate : SelectWindowMemory base (lo + 1) (hi - lo) runs.size t.memory := by
    refine ⟨reserved, ?_, ?_, ?_⟩
    · rw [cacheFrame _ (selectSlot_ne baseFit (by omega) (by omega) (by decide))]
      exact state.lower
    · rw [cacheFrame _ (selectSlot_ne baseFit (by omega) (by omega) (by decide))]
      exact state.length
    · rw [cacheFrame _ (selectSlot_ne baseFit (by omega) (by omega) (by decide))]
      exact state.runCount
  let out := ((t.writeWord 4 (BitVec.ofNat w 6)).writeWord 7 (BitVec.ofNat w (base - 6))).writeWord
    0 (BitVec.ofNat w (hi - lo))
  have last : Exec tape (loadProbeSlot 0 6) t cursor 3 (.normal out cursor) :=
    loadProbeSlot_exec 0 (tb.trans regs.arrayBase) (by omega) baseFit tstate.length
  refine ⟨26 + (j + 3), out, Exec.seqNormal setup (Exec.seqNormal cache last), ta, args,
    tstate, by simp [out], ?_, ?_, by omega⟩
  · simpa [out, Store.writeWord] using tb.trans (regs.arrayBase.trans baseReg.symm)
  · intro address outside
    exact (cacheFrame address (outside 1 (by decide) (by decide))).trans
      (setupFrame address outside)

@[expose] public def selectOrdinalWithInit : Stmt :=
  .seq initSelectWorkspace selectOrdinalProgram

public theorem selectOrdinalWithInit_exec {w : ℕ} {runs : Array RankedRun}
    {lo hi base ordinal innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (ordinalReg : σ.reg 5 = some (.word (BitVec.ofNat w ordinal)))
    (bitReg : σ.reg 6 = some (.word (if bit then 1 else 0)))
    (reserved : 7 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (ordinalFit : ordinal < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    ∃ (k : ℕ) (out : Store w), Exec tape selectOrdinalWithInit σ cursor k (.normal out cursor) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi ordinal).1)) ∧
      out.reg 3 = σ.reg 3 ∧
      (∀ address, OutsideSelectWorkspace base address → out.memory address = σ.memory address) ∧
      k ≤ 15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 65 := by
  obtain ⟨k, s, init, sa, args, ws, lenReg, sb, mem, hk⟩ :=
    initSelectWorkspace_exec (tape := tape) (cursor := cursor)
      array valid sizeReg loReg hiReg baseReg ordinalReg bitReg reserved ordered limit inner
  obtain ⟨j, out, search, result, ob, frame, hj⟩ :=
    selectOrdinalProgram_exec (tape := tape) (cursor := cursor)
      valid sa args ws lenReg (sb.trans baseReg) ordered limit ordinalFit inner outer
  refine ⟨k + j, out, Exec.seqNormal init search, result, ob.trans sb, ?_, by omega⟩
  intro address outside
  exact (frame address (outside 5 (by decide) (by decide)) (outside 6 (by decide) (by decide))).trans
    (mem address outside)

#print axioms initSelectWorkspace_exec
#print axioms selectOrdinalWithInit_exec

public theorem selectBlockBit_ordinal_spec (runs : Array RankedRun) (valid : RankedRunsValid runs)
    (bit : Bool) {lo hi ordinal : ℕ} (ordered : lo ≤ hi)
    (inRange : ordinal < blockBitCount runs bit lo hi) :
    let chosen := (selectBlockBit runs bit lo hi ordinal).1
    chosen ∈ blockBitPositions runs bit lo hi ∧ blockBitCount runs bit lo chosen = ordinal := by
  rw [blockBitCount_eq_card runs valid bit ordered] at inRange
  obtain ⟨p, hp, rank⟩ := exists_position_of_ordinal runs bit lo hi ordinal inRange
  have lower := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
  have ordinalEq : blockBitCount runs bit lo p = ordinal :=
    (blockBitCount_eq_card runs valid bit lower).trans rank
  have result : (selectBlockBit runs bit lo hi ordinal).1 = p := by
    rw [← ordinalEq, selectBlockBit_eq runs valid bit hp]
  exact result.symm ▸ ⟨hp, ordinalEq⟩

public theorem selectOrdinalWithInit_steps {w : ℕ} {runs : Array RankedRun}
    {lo hi base ordinal innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (ordinalReg : σ.reg 5 = some (.word (BitVec.ofNat w ordinal)))
    (bitReg : σ.reg 6 = some (.word (if bit then 1 else 0)))
    (reserved : 7 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (ordinalFit : ordinal < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep selectOrdinalWithInit.toProgram) tape (σ.at 0) cursor k
        (out.at selectOrdinalWithInit.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi ordinal).1)) ∧
      out.reg 3 = σ.reg 3 ∧
      (∀ address, OutsideSelectWorkspace base address → out.memory address = σ.memory address) ∧
      k ≤ 15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 65 := by
  obtain ⟨k, out, exec, result, baseFrame, mem, bound⟩ :=
    selectOrdinalWithInit_exec (tape := tape) (cursor := cursor)
      array valid sizeReg loReg hiReg baseReg ordinalReg bitReg reserved ordered limit
      ordinalFit inner outer
  refine ⟨k, out, ?_, result, baseFrame, mem, bound⟩
  simpa [Reaches] using exec.compile_correct selectOrdinalWithInit.toProgram 0
    selectOrdinalWithInit.contains_toProgram

#print axioms selectBlockBit_ordinal_spec
#print axioms selectOrdinalWithInit_steps

end BaselineAudit
