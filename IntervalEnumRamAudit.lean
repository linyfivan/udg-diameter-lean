module

public import IntervalSelectInitAudit
import all IntervalSelectLoopAudit
import all IntervalSelectInitAudit

namespace BaselineAudit

open UDG.Ram

public structure EnumArguments {w : ℕ} (base count lo hi output : ℕ) (bit : Bool)
    (memory : BitVec w → Option (Value w)) : Prop where
  countWord : memory (BitVec.ofNat w (base - 9)) = some (.word (BitVec.ofNat w count))
  lowerWord : memory (BitVec.ofNat w (base - 10)) = some (.word (BitVec.ofNat w lo))
  upperWord : memory (BitVec.ofNat w (base - 11)) = some (.word (BitVec.ofNat w hi))
  bitWord : memory (BitVec.ofNat w (base - 12)) = some (.word (if bit then 1 else 0))
  outputWord : memory (BitVec.ofNat w (base - 13)) = some (.word (BitVec.ofNat w output))

@[expose] public def prepareEnumOrdinal : Stmt :=
  .seq (.prim (.wordConst 4 1))
    (.seq (.prim (.wordBinary .sub 5 0 4))
      (.seq (storeProbeSlot 5 8)
        (.seq (loadProbeSlot 0 9)
          (.seq (loadProbeSlot 1 10) (.seq (loadProbeSlot 2 11) (loadProbeSlot 6 12))))))

private def loadedSlot {w : ℕ} (store : Store w) (base off : ℕ) (dst : Register)
    (value : BitVec w) : Store w :=
  ((store.writeWord 4 (BitVec.ofNat w off)).writeWord 7
    (BitVec.ofNat w (base - off))).writeWord dst value

@[simp] private theorem loadedSlot_result {w : ℕ} (s : Store w) (base off : ℕ)
    (r : Register) (v : BitVec w) : (loadedSlot s base off r v).reg r = some (.word v) := by
  simp [loadedSlot]

@[simp] private theorem loadedSlot_other {w : ℕ} (s : Store w) (base off : ℕ)
    (r dst : Register) (v : BitVec w) (h : r ≠ dst) (h₄ : r ≠ 4) (h₇ : r ≠ 7) :
    (loadedSlot s base off dst v).reg r = s.reg r := by
  simp [loadedSlot, Store.writeWord, h, h₄, h₇]

@[simp] private theorem loadedSlot_memory {w : ℕ} (s : Store w) (base off : ℕ)
    (dst : Register) (v : BitVec w) : (loadedSlot s base off dst v).memory = s.memory := rfl

private theorem prepareEnumOrdinal_exec {w base count lo hi output remaining : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (args : EnumArguments base count lo hi output bit σ.memory)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (remReg : σ.reg 0 = some (.word (BitVec.ofNat w remaining)))
    (reserved : 13 ≤ base) (baseFit : base < 2 ^ w) (positive : 0 < remaining) :
    ∃ out : Store w, Exec tape prepareEnumOrdinal σ cursor 17 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w lo)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w hi)) ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 5 = some (.word (BitVec.ofNat w (remaining - 1))) ∧
      out.reg 6 = some (.word (if bit then 1 else 0)) ∧
      out.memory (BitVec.ofNat w (base - 8)) = some (.word (BitVec.ofNat w (remaining - 1))) ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 8) → out.memory addr = σ.memory addr) := by
  let a := σ.writeWord 4 (BitVec.ofNat w 1)
  let ord := BitVec.ofNat w (remaining - 1)
  let b := a.writeWord 5 ord
  let c := savedSlot b base 8 ord
  let d := loadedSlot c base 9 0 (BitVec.ofNat w count)
  let e := loadedSlot d base 10 1 (BitVec.ofNat w lo)
  let f := loadedSlot e base 11 2 (BitVec.ofNat w hi)
  let out := loadedSlot f base 12 6 (if bit then 1 else 0)
  have oneFit : 1 < 2 ^ w := by omega
  have ea := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 oneFit
  have eb : Exec tape (.prim (.wordBinary .sub 5 0 4)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 5 0 4 (b := BitVec.ofNat w 1)
      (by simpa [a, Store.writeWord] using remReg) (by simp [a])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ oneFit (by omega))
  have ec : Exec tape (storeProbeSlot 5 8) b cursor 3 (.normal c cursor) :=
    storeProbeSlot_exec 5 (by decide) (by decide) (by simpa [b, a, Store.writeWord] using baseReg)
      (by simp [b]) (by omega) baseFit
  have cbase : c.reg 3 = σ.reg 3 := by simp [c, b, a, Store.writeWord]
  have frame (addr : BitVec w) (ne : addr ≠ BitVec.ofNat w (base - 8)) :
      c.memory addr = σ.memory addr := by simp [c, b, a, ne]
  have ne (off : ℕ) (bound : off ≤ 13) (h : off ≠ 8) :
      BitVec.ofNat w (base - off) ≠ BitVec.ofNat w (base - 8) :=
    selectSlot_ne baseFit (bound.trans reserved) (by omega) h
  have ed : Exec tape (loadProbeSlot 0 9) c cursor 3 (.normal d cursor) :=
    loadProbeSlot_exec 0 (cbase.trans baseReg) (by omega) baseFit
      (by rw [frame _ (ne 9 (by decide) (by decide))]; exact args.countWord)
  have ee : Exec tape (loadProbeSlot 1 10) d cursor 3 (.normal e cursor) :=
    loadProbeSlot_exec 1 (by simpa [d, cbase] using baseReg) (by omega) baseFit
      (by rw [show d.memory = c.memory by rfl, frame _ (ne 10 (by decide) (by decide))]
          exact args.lowerWord)
  have ef : Exec tape (loadProbeSlot 2 11) e cursor 3 (.normal f cursor) :=
    loadProbeSlot_exec 2 (by simpa [e, d, cbase] using baseReg) (by omega) baseFit
      (by rw [show e.memory = c.memory by rfl, frame _ (ne 11 (by decide) (by decide))]
          exact args.upperWord)
  have eg : Exec tape (loadProbeSlot 6 12) f cursor 3 (.normal out cursor) :=
    loadProbeSlot_exec 6 (by simpa [f, e, d, cbase] using baseReg) (by omega) baseFit
      (by rw [show f.memory = c.memory by rfl, frame _ (ne 12 (by decide) (by decide))]
          exact args.bitWord)
  refine ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal ed
      (Exec.seqNormal ee (Exec.seqNormal ef eg))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, frame⟩
  · simp [out, f, e, d]
  · simp [out, f, e]
  · simp [out, f]
  · simp [out, f, e, d, cbase]
  · simp [out, f, e, d, c, b, ord]
  · simp [out]
  · simp [out, f, e, d, c, ord]

@[expose] public def storeEnumOrdinal : Stmt :=
  .seq (loadProbeSlot 0 8)
    (.seq (loadProbeSlot 5 13)
      (.seq (.prim (.wordBinary .add 5 5 0)) (.prim (.store 5 2))))

private theorem storeEnumOrdinal_exec {w base output ordinal pos : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (posReg : σ.reg 2 = some (.word (BitVec.ofNat w pos)))
    (counter : σ.memory (BitVec.ofNat w (base - 8)) = some (.word (BitVec.ofNat w ordinal)))
    (outCell : σ.memory (BitVec.ofNat w (base - 13)) = some (.word (BitVec.ofNat w output)))
    (reserved : 13 ≤ base) (baseFit : base < 2 ^ w) :
    ∃ out : Store w, Exec tape storeEnumOrdinal σ cursor 8 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w ordinal)) ∧ out.reg 3 = σ.reg 3 ∧
      out.memory = (σ.writeCellWord (BitVec.ofNat w (output + ordinal)) (BitVec.ofNat w pos)).memory := by
  let a := loadedSlot σ base 8 0 (BitVec.ofNat w ordinal)
  let b := loadedSlot a base 13 5 (BitVec.ofNat w output)
  let c := b.writeWord 5 (BitVec.ofNat w (output + ordinal))
  let out := c.writeCellWord (BitVec.ofNat w (output + ordinal)) (BitVec.ofNat w pos)
  have ea : Exec tape (loadProbeSlot 0 8) σ cursor 3 (.normal a cursor) :=
    loadProbeSlot_exec 0 baseReg (by omega) baseFit counter
  have eb : Exec tape (loadProbeSlot 5 13) a cursor 3 (.normal b cursor) :=
    loadProbeSlot_exec 5 (by simpa [a] using baseReg) reserved baseFit outCell
  have ec : Exec tape (.prim (.wordBinary .add 5 5 0)) b cursor 1 (.normal c cursor) :=
    Exec.wordBinary .add 5 5 0 (a := BitVec.ofNat w output) (b := BitVec.ofNat w ordinal)
      (by simp [b]) (by simp [b, a]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have ed : Exec tape (.prim (.store 5 2)) c cursor 1 (.normal out cursor) :=
    Exec.storeWord 5 2 (addr := BitVec.ofNat w (output + ordinal))
      (by simp [c]) (by simpa [c, b, a, Store.writeWord] using posReg)
  exact ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec ed)),
    by simp [out, c, b, a, Store.writeCellWord, Store.writeWord],
    by simp [out, c, b, a, Store.writeCellWord, Store.writeWord], rfl⟩

@[expose] public def OutsideEnumScratch {w : ℕ} (base : ℕ) (addr : BitVec w) : Prop :=
  ∀ off : ℕ, 1 ≤ off → off ≤ 8 → addr ≠ BitVec.ofNat w (base - off)

private theorem natWord_ne {w a b : ℕ} (afit : a < 2 ^ w) (bfit : b < 2 ^ w) (h : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact h (by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt afit, Nat.mod_eq_of_lt bfit]
      using (congrArg BitVec.toNat eq))

private theorem outsideScratch_above {w base addr : ℕ} (reserved : 13 ≤ base)
    (baseFit : base < 2 ^ w) (above : base ≤ addr) (addrFit : addr < 2 ^ w) :
    OutsideEnumScratch base (BitVec.ofNat w addr) := by
  intro off lo hi
  exact natWord_ne addrFit ((Nat.sub_le _ _).trans_lt baseFit) (by omega)

private theorem outsideScratch_args {w base off : ℕ} (reserved : 13 ≤ base)
    (baseFit : base < 2 ^ w) (lower : 9 ≤ off) (upper : off ≤ 13) :
    OutsideEnumScratch base (BitVec.ofNat w (base - off)) := by
  intro i lo hi
  exact selectSlot_ne baseFit (by omega) (by omega) (by omega)

private theorem preserveEnumArgs {w base count lo hi output : ℕ} {bit : Bool}
    {a b : BitVec w → Option (Value w)} (args : EnumArguments base count lo hi output bit a)
    (frame : ∀ off, 9 ≤ off → off ≤ 13 →
      b (BitVec.ofNat w (base - off)) = a (BitVec.ofNat w (base - off))) :
    EnumArguments base count lo hi output bit b := by
  exact ⟨(frame 9 (by decide) (by decide)).trans args.countWord,
    (frame 10 (by decide) (by decide)).trans args.lowerWord,
    (frame 11 (by decide) (by decide)).trans args.upperWord,
    (frame 12 (by decide) (by decide)).trans args.bitWord,
    (frame 13 (by decide) (by decide)).trans args.outputWord⟩

@[expose] public def enumOrdinalBody : Stmt :=
  .seq prepareEnumOrdinal (.seq selectOrdinalWithInit storeEnumOrdinal)

private theorem enumOrdinalBody_exec {w : ℕ} {runs : Array RankedRun}
    {base lo hi output total remaining innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (args : EnumArguments base runs.size lo hi output bit σ.memory)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (remReg : σ.reg 0 = some (.word (BitVec.ofNat w remaining)))
    (reserved : 13 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (separate : base + 3 * runs.size ≤ output) (outputFit : output + total < 2 ^ w)
    (positive : 0 < remaining) (remLe : remaining ≤ total)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let ord := remaining - 1
    ∃ (k : ℕ) (out : Store w), Exec tape enumOrdinalBody σ cursor k (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w ord)) ∧ out.reg 3 = σ.reg 3 ∧
      RankedRunMemory runs base out.memory ∧ EnumArguments base runs.size lo hi output bit out.memory ∧
      out.memory (BitVec.ofNat w (output + ord)) =
        some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi ord).1)) ∧
      (∀ addr, OutsideEnumScratch base addr → addr ≠ BitVec.ofNat w (output + ord) →
        out.memory addr = σ.memory addr) ∧
      k ≤ 15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 90 := by
  dsimp only
  let ord := remaining - 1
  let outAddr : BitVec w := BitVec.ofNat w (output + ord)
  let pos := (selectBlockBit runs bit lo hi ord).1
  have cap := array.capacity
  have baseFit : base < 2 ^ w := by omega
  have addrFit : output + ord < 2 ^ w := by dsimp [ord]; omega
  obtain ⟨s, prep, size, lower, upper, sb, ordr, bitr, counter, sframe⟩ :=
    prepareEnumOrdinal_exec (tape := tape) (cursor := cursor)
      args baseReg remReg reserved baseFit positive
  have sa : RankedRunMemory runs base s.memory := by
    refine ⟨cap, array.valuesFit, ?_⟩
    intro i hi field
    have outside := outsideScratch_above reserved baseFit (by omega : base ≤ base + 3*i + field.val)
      (array.address_lt hi field)
    rw [sframe _ (outside 8 (by decide) (by decide))]
    exact array.cells i hi field
  obtain ⟨q, t, choose, selected, tb, tframe, hq⟩ :=
    selectOrdinalWithInit_exec (tape := tape) (cursor := cursor)
      sa valid size lower upper (sb.trans baseReg) ordr bitr (by omega) ordered limit
      (by omega) inner outer
  have frameBefore (addr : BitVec w) (outside : OutsideEnumScratch base addr) :
      t.memory addr = σ.memory addr :=
    (tframe addr (fun i lo hi ↦ outside i lo (by omega))).trans
      (sframe addr (outside 8 (by decide) (by decide)))
  have savedCounter : t.memory (BitVec.ofNat w (base - 8)) = some (.word (BitVec.ofNat w ord)) := by
    rw [tframe _ (fun off lo hi ↦ selectSlot_ne baseFit (by omega) (by omega) (by omega))]
    exact counter
  have savedOutput : t.memory (BitVec.ofNat w (base - 13)) = some (.word (BitVec.ofNat w output)) :=
    (frameBefore _ (outsideScratch_args reserved baseFit (by decide) (by decide))).trans args.outputWord
  obtain ⟨out, save, lastOrd, lastBase, write⟩ :=
    storeEnumOrdinal_exec (tape := tape) (cursor := cursor) (tb.trans (sb.trans baseReg))
      selected savedCounter savedOutput reserved baseFit
  have frame (addr : BitVec w) (outside : OutsideEnumScratch base addr) (different : addr ≠ outAddr) :
      out.memory addr = σ.memory addr := by
    rw [write]
    simpa [Store.writeCellWord, show addr ≠ BitVec.ofNat w (output + ord) from different] using
      frameBefore addr outside
  refine ⟨17 + (q + 8), out, Exec.seqNormal prep (Exec.seqNormal choose save), lastOrd,
    lastBase.trans (tb.trans sb), ⟨cap, array.valuesFit, ?_⟩, preserveEnumArgs args ?_, ?_, frame, by omega⟩
  · intro i hi field
    have fit := array.address_lt hi field
    have outside := outsideScratch_above reserved baseFit (by omega : base ≤ base + 3*i + field.val) fit
    have ne : base + 3 * i + field.val ≠ output + ord := by
      have fieldLt := field.isLt
      omega
    rw [frame _ outside (natWord_ne fit addrFit ne)]
    exact array.cells i hi field
  · intro off lo hi
    apply frame _ (outsideScratch_args reserved baseFit lo hi)
    exact natWord_ne ((Nat.sub_le _ _).trans_lt baseFit) addrFit (by omega)
  · rw [write]
    simp [Store.writeCellWord, ord]

@[expose] public def enumerateOrdinalsProgram : Stmt :=
  .loop 0 enumOrdinalBody

private theorem enumerateOrdinalsProgram_exec_from {w : ℕ} {runs : Array RankedRun}
    {base lo hi output total remaining innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (args : EnumArguments base runs.size lo hi output bit σ.memory)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (remReg : σ.reg 0 = some (.word (BitVec.ofNat w remaining)))
    (reserved : 13 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (separate : base + 3 * runs.size ≤ output) (outputFit : output + total < 2 ^ w)
    (remLe : remaining ≤ total) (inner : runs.size < 2 ^ innerDigits)
    (outer : hi - lo < 2 ^ outerDigits) :
    ∃ (k : ℕ) (out : Store w), Exec tape enumerateOrdinalsProgram σ cursor k (.normal out cursor) ∧
      out.reg 3 = σ.reg 3 ∧
      (∀ j < remaining, out.memory (BitVec.ofNat w (output + j)) =
        some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi j).1))) ∧
      (∀ addr, OutsideEnumScratch base addr →
        (∀ j < remaining, addr ≠ BitVec.ofNat w (output + j)) → out.memory addr = σ.memory addr) ∧
      k ≤ (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) * remaining + 1 := by
  induction remaining generalizing σ with
  | zero =>
    refine ⟨1, σ, Exec.loopExit remReg, rfl, ?_, fun _ _ _ ↦ rfl, by simp⟩
    intro j hj
    omega
  | succ n ih =>
    obtain ⟨q, s, step, nextReg, sb, sa, saved, entry, frame, hq⟩ :=
      enumOrdinalBody_exec (tape := tape) (cursor := cursor)
        array valid args baseReg remReg reserved ordered limit separate outputFit
        (Nat.succ_pos _) remLe inner outer
    have next : s.reg 0 = some (.word (BitVec.ofNat w n)) := by simpa using nextReg
    obtain ⟨r, out, rest, ob, entries, restFrame, hr⟩ :=
      ih sa saved (sb.trans baseReg) next (by omega)
    have succFit : n + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (n + 1) ≠ 0 :=
      natWord_ne (b := 0) succFit (Nat.two_pow_pos w) (by omega)
    refine ⟨q + 2 + r, out, Exec.loopNormal remReg nonzero step rest, ob.trans sb, ?_, ?_, ?_⟩
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lower | eq
      · exact entries j lower
      · subst j
        have baseFit : base < 2 ^ w := array.capacity |> fun h ↦ (Nat.le_add_right _ _).trans_lt h
        have addrFit : output + n < 2 ^ w := by omega
        have above : base ≤ output + n := by omega
        have remains (j : ℕ) (le : j < n) :
            BitVec.ofNat w (output + n) ≠ BitVec.ofNat w (output + j) :=
          natWord_ne addrFit (by omega) (by omega)
        exact (restFrame _ (outsideScratch_above reserved baseFit above addrFit) remains).trans
          (by simpa using entry)
    · intro addr outside outputFrame
      exact (restFrame addr outside (fun j hj ↦ outputFrame j (hj.trans (Nat.lt_succ_self _)))).trans
        (frame addr outside (outputFrame n (Nat.lt_succ_self _)))
    · let charge := 15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92
      change q + 2 + r ≤ charge * (n + 1) + 1
      change r ≤ charge * n + 1 at hr
      have bodyCost : q + 2 ≤ charge := by dsimp [charge]; omega
      calc
        q + 2 + r ≤ charge + (charge * n + 1) := Nat.add_le_add bodyCost hr
        _ = charge * (n + 1) + 1 := by rw [Nat.mul_succ]; omega

public theorem enumerateOrdinalsProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo hi output innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (args : EnumArguments base runs.size lo hi output bit σ.memory)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w (blockBitCount runs bit lo hi))))
    (reserved : 13 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (separate : base + 3 * runs.size ≤ output)
    (outputFit : output + blockBitCount runs bit lo hi < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let count := blockBitCount runs bit lo hi
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep enumerateOrdinalsProgram.toProgram) tape (σ.at 0) cursor k
        (out.at enumerateOrdinalsProgram.size) cursor ∧ out.reg 3 = σ.reg 3 ∧
      (∀ j < count, out.memory (BitVec.ofNat w (output + j)) =
        some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi j).1))) ∧
      (∀ addr, OutsideEnumScratch base addr →
        (∀ j < count, addr ≠ BitVec.ofNat w (output + j)) → out.memory addr = σ.memory addr) ∧
      k ≤ (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) * count + 1 := by
  obtain ⟨k, out, h, baseFrame, entries, frame, bound⟩ :=
    enumerateOrdinalsProgram_exec_from (tape := tape) (cursor := cursor)
      array valid args baseReg countReg reserved ordered limit separate outputFit le_rfl inner outer
  refine ⟨k, out, ?_, baseFrame, entries, frame, bound⟩
  simpa [Reaches] using h.compile_correct enumerateOrdinalsProgram.toProgram 0
    enumerateOrdinalsProgram.contains_toProgram

#print axioms enumerateOrdinalsProgram_steps

public theorem enumOrdinal_output_index {w : ℕ} {runs : Array RankedRun} (valid : RankedRunsValid runs)
    (bit : Bool) {lo hi j : ℕ} (ordered : lo ≤ hi) (fits : hi < 2 ^ w)
    (ordinal : j < blockBitCount runs bit lo hi) :
    let entries := enumerateBlockBit runs bit lo hi
    let pos := (selectBlockBit runs bit lo hi j).1
    entries[j]? = some pos ∧ (BitVec.ofNat w pos).toNat = pos := by
  dsimp only
  have spec := selectBlockBit_ordinal_spec runs valid bit ordered ordinal
  have upper := (Finset.mem_Ico.mp (Finset.mem_filter.mp spec.1).1).2
  have fit := upper.trans fits
  constructor
  · simp [enumerateBlockBit, ordinal]
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]

#print axioms enumOrdinal_output_index

end BaselineAudit
