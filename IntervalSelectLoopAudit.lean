module

public import IntervalSelectProbeAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

public structure SelectWindowMemory {w : ℕ} (base lo len count : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  below : 7 ≤ base
  lower : memory (BitVec.ofNat w (base - 5)) = some (.word (BitVec.ofNat w lo))
  length : memory (BitVec.ofNat w (base - 6)) = some (.word (BitVec.ofNat w len))
  runCount : memory (BitVec.ofNat w (base - 7)) = some (.word (BitVec.ofNat w count))

@[expose] public def storeProbeSlot (src : Register) (offset : ℕ) : Stmt :=
  .seq (.prim (.wordConst 4 offset))
    (.seq (.prim (.wordBinary .sub 7 3 4)) (.prim (.store 7 src)))

private theorem storeProbeSlot_exec {w base offset : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (src : Register) {value : BitVec w}
    (notFour : src ≠ 4) (notSeven : src ≠ 7)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (valueReg : σ.reg src = some (.word value)) (within : offset ≤ base) (baseFit : base < 2 ^ w) :
    Exec tape (storeProbeSlot src offset) σ cursor 3
      (.normal (((σ.writeWord 4 (BitVec.ofNat w offset)).writeWord 7
        (BitVec.ofNat w (base - offset))).writeCellWord (BitVec.ofNat w (base - offset)) value)
        cursor) := by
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
  have ec := Exec.storeWord (σ := b) (tape := tape) (cursor := cursor) 7 src
    (by simp [b] : b.reg 7 = some (.word (BitVec.ofNat w (base - offset))))
    (by simpa [b, a, Store.writeWord, notFour, notSeven] using valueReg)
  exact Exec.seqNormal ea (Exec.seqNormal eb ec)

@[expose] public def prepareSelectProbe : Stmt :=
  .seq (.prim (.wordConst 4 2))
    (.seq (.prim (.wordBinary .div 5 0 4))
      (.seq (loadProbeSlot 6 5)
        (.seq (.prim (.wordBinary .add 2 6 5))
          (.seq (loadProbeSlot 1 7) (.prim (.wordConst 0 0))))))

private theorem prepareSelectProbe_exec {w base lo len count : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (workspace : SelectWindowMemory base lo len count σ.memory)
    (lenReg : σ.reg 0 = some (.word (BitVec.ofNat w len)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (baseFit : base < 2 ^ w) (lenFit : len < 2 ^ w) :
    ∃ out : Store w, Exec tape prepareSelectProbe σ cursor 10 (.normal out cursor) ∧
      RunCutRegisters out 0 count (lo + len / 2) base ∧ out.memory = σ.memory := by
  have ge := workspace.below
  have twoFit : 2 < 2 ^ w := by omega
  let a := σ.writeWord 4 (BitVec.ofNat w 2)
  let b := a.writeWord 5 (BitVec.ofNat w (len / 2))
  let c := ((b.writeWord 4 (BitVec.ofNat w 5)).writeWord 7 (BitVec.ofNat w (base - 5))).writeWord
    6 (BitVec.ofNat w lo)
  let d := c.writeWord 2 (BitVec.ofNat w (lo + len / 2))
  let e := ((d.writeWord 4 (BitVec.ofNat w 7)).writeWord 7 (BitVec.ofNat w (base - 7))).writeWord
    1 (BitVec.ofNat w count)
  let out := e.writeWord 0 (BitVec.ofNat w 0)
  have ea := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 twoFit
  have eb : Exec tape (.prim (.wordBinary .div 5 0 4)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .div 5 0 4 (by simpa [a, Store.writeWord] using lenReg)
      (by simp [a]) (eval_div_two lenFit twoFit)
  have ec : Exec tape (loadProbeSlot 6 5) b cursor 3 (.normal c cursor) :=
    loadProbeSlot_exec 6 (by simpa [b, a, Store.writeWord] using baseReg)
      (by omega) baseFit workspace.lower
  have ed : Exec tape (.prim (.wordBinary .add 2 6 5)) c cursor 1 (.normal d cursor) :=
    Exec.wordBinary .add 2 6 5 (a := BitVec.ofNat w lo) (b := BitVec.ofNat w (len / 2))
      (by simp [c]) (by simp [c, b, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have ee : Exec tape (loadProbeSlot 1 7) d cursor 3 (.normal e cursor) :=
    loadProbeSlot_exec 1 (by simpa [d, c, b, a, Store.writeWord] using baseReg)
      ge baseFit workspace.runCount
  have eo := Exec.wordConst (σ := e) (tape := tape) (cursor := cursor) 0 (Nat.two_pow_pos w)
  refine ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal ed
    (Exec.seqNormal ee eo)))), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [out]
  · simp [out, e, Store.writeWord]
  · simp [out, e, d, Store.writeWord]
  · simpa [out, e, d, c, b, a, Store.writeWord] using baseReg

@[expose] public def shrinkSelectRight : Stmt :=
  .seq (.prim (.wordConst 4 1))
    (.seq (.prim (.wordBinary .sub 0 0 5))
      (.seq (.prim (.wordBinary .sub 0 0 4)) (.prim (.wordBinary .add 2 2 4))))

private theorem shrinkSelectRight_exec {w len midpoint : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (lenReg : σ.reg 0 = some (.word (BitVec.ofNat w len)))
    (halfReg : σ.reg 5 = some (.word (BitVec.ofNat w (len / 2))))
    (midReg : σ.reg 2 = some (.word (BitVec.ofNat w midpoint)))
    (positive : 0 < len) (lenFit : len < 2 ^ w) (oneFit : 1 < 2 ^ w) :
    ∃ out : Store w, Exec tape shrinkSelectRight σ cursor 4 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w (len - len / 2 - 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (midpoint + 1))) ∧
      out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  let a := σ.writeWord 4 (BitVec.ofNat w 1)
  let b := a.writeWord 0 (BitVec.ofNat w (len - len / 2))
  let c := b.writeWord 0 (BitVec.ofNat w (len - len / 2 - 1))
  let out := c.writeWord 2 (BitVec.ofNat w (midpoint + 1))
  have halfFit : len / 2 < 2 ^ w := by omega
  have ea := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 oneFit
  have eb : Exec tape (.prim (.wordBinary .sub 0 0 5)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 0 0 5 (by simpa [a, Store.writeWord] using lenReg)
      (by simpa [a, Store.writeWord] using halfReg)
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ halfFit (by omega))
  have ec : Exec tape (.prim (.wordBinary .sub 0 0 4)) b cursor 1 (.normal c cursor) :=
    Exec.wordBinary .sub 0 0 4 (a := BitVec.ofNat w (len - len / 2)) (b := BitVec.ofNat w 1)
      (by simp [b]) (by simp [b, a, Store.writeWord])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ oneFit (by omega))
  have ed : Exec tape (.prim (.wordBinary .add 2 2 4)) c cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 2 2 4 (b := BitVec.ofNat w 1)
      (by simpa [c, b, a, Store.writeWord] using midReg) (by simp [c, b, a, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  exact ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec ed)),
    by simp [out, c, Store.writeWord], by simp [out], by simp [out, c, b, a, Store.writeWord], rfl⟩

@[expose] public def finishSelectProbe : Stmt :=
  .seq (loadProbeSlot 0 6)
    (.seq (.prim (.wordConst 4 2))
      (.seq (.prim (.wordBinary .div 5 0 4))
        (.seq (.ite 1 (.prim (.wordBinary .and 0 5 5))
          (.seq shrinkSelectRight (storeProbeSlot 2 5))) (storeProbeSlot 0 6))))

private theorem finishSelectProbe_exec {w base lo len count : ℕ}
    {right : Prop} [Decidable right] {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (workspace : SelectWindowMemory base lo len count σ.memory)
    (testReg : σ.reg 1 = some (.word (if right then 1 else 0)))
    (midReg : σ.reg 2 = some (.word (BitVec.ofNat w (lo + len / 2))))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (baseFit : base < 2 ^ w) (lenFit : len < 2 ^ w) (positive : 0 < len) :
    let nextLo := if right then lo + len / 2 + 1 else lo
    let nextLen := if right then len - len / 2 - 1 else len / 2
    ∃ (k : ℕ) (out : Store w), k ≤ 16 ∧ Exec tape finishSelectProbe σ cursor k (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w nextLen)) ∧ out.reg 3 = σ.reg 3 ∧
      SelectWindowMemory base nextLo nextLen count out.memory ∧
      (∀ address, address ≠ BitVec.ofNat w (base - 5) →
        address ≠ BitVec.ofNat w (base - 6) → out.memory address = σ.memory address) := by
  dsimp only
  have ge := workspace.below
  have oneFit : 1 < 2 ^ w := by omega
  have twoFit : 2 < 2 ^ w := by omega
  let lowerAddr := BitVec.ofNat w (base - 5)
  let lenAddr := BitVec.ofNat w (base - 6)
  let countAddr := BitVec.ofNat w (base - 7)
  have distinct {m n : ℕ} (hm : m ≤ base) (hn : n ≤ base) (h : m ≠ n) :
      BitVec.ofNat w (base - m) ≠ BitVec.ofNat w (base - n) := by
    intro eq
    have sizes := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.sub_le base m).trans_lt baseFit),
      Nat.mod_eq_of_lt ((Nat.sub_le base n).trans_lt baseFit)] at sizes
    omega
  have ln : lowerAddr ≠ lenAddr := distinct (by omega) (by omega) (by decide)
  have cl : countAddr ≠ lowerAddr := distinct (by omega) (by omega) (by decide)
  have cn : countAddr ≠ lenAddr := distinct (by omega) (by omega) (by decide)
  let a := ((σ.writeWord 4 (BitVec.ofNat w 6)).writeWord 7 lenAddr).writeWord 0 (BitVec.ofNat w len)
  let b := a.writeWord 4 (BitVec.ofNat w 2)
  let c := b.writeWord 5 (BitVec.ofNat w (len / 2))
  have ea := loadProbeSlot_exec (tape := tape) (cursor := cursor) 0 baseReg
    (by omega : 6 ≤ base) baseFit workspace.length
  have eb := Exec.wordConst (σ := a) (tape := tape) (cursor := cursor) 4 twoFit
  have ec : Exec tape (.prim (.wordBinary .div 5 0 4)) b cursor 1 (.normal c cursor) :=
    Exec.wordBinary .div 5 0 4 (by simp [b, a, Store.writeWord]) (by simp [b])
      (eval_div_two lenFit twoFit)
  have cbase : c.reg 3 = σ.reg 3 := by simp [c, b, a, Store.writeWord]
  have ctest : c.reg 1 = some (.word (if right then 1 else 0)) := by
    simpa [c, b, a, Store.writeWord] using testReg
  generalize hz : (if right then lo + len / 2 + 1 else lo) = nextLo
  generalize hw : (if right then len - len / 2 - 1 else len / 2) = nextLen
  have branch : ∃ (j : ℕ) (d : Store w), j ≤ 8 ∧
      Exec tape (.ite 1 (.prim (.wordBinary .and 0 5 5))
        (.seq shrinkSelectRight (storeProbeSlot 2 5))) c cursor j (.normal d cursor) ∧
      d.reg 0 = some (.word (BitVec.ofNat w nextLen)) ∧ d.reg 3 = σ.reg 3 ∧
      d.memory lowerAddr = some (.word (BitVec.ofNat w nextLo)) ∧
      (∀ address, address ≠ lowerAddr → d.memory address = σ.memory address) := by
    by_cases h : right
    · simp only [h, ite_true] at hz hw ctest
      obtain ⟨s, step, remaining, newLo, sb, sm⟩ :=
        shrinkSelectRight_exec (tape := tape) (cursor := cursor)
          (by simp [c, b, a, Store.writeWord] : c.reg 0 = some (.word (BitVec.ofNat w len)))
          (by simp [c]) (by simpa [c, b, a, Store.writeWord] using midReg) positive lenFit oneFit
      let d := ((s.writeWord 4 (BitVec.ofNat w 5)).writeWord 7 lowerAddr).writeCellWord lowerAddr
        (BitVec.ofNat w (lo + len / 2 + 1))
      have save : Exec tape (storeProbeSlot 2 5) s cursor 3 (.normal d cursor) :=
        storeProbeSlot_exec 2 (by decide) (by decide) (sb.trans (cbase.trans baseReg))
          newLo (by omega) baseFit
      have nz : (1 : BitVec w) ≠ 0 := encoded_nonzero oneFit (by decide : (1 : ℕ) ≠ 0)
      refine ⟨8, d, by decide, Exec.iteNonzero ctest nz (Exec.seqNormal step save), ?_, ?_, ?_, ?_⟩
      · rw [← hw]
        simpa [d, Store.writeCellWord, Store.writeWord] using remaining
      · simpa [d, Store.writeCellWord, Store.writeWord] using sb.trans cbase
      · simp [d, Store.writeCellWord, hz]
      · intro address ne
        simpa [d, Store.writeCellWord, ne, c, b, a] using congrFun sm address
    · simp only [h, ite_false] at hz hw ctest
      let d := c.writeWord 0 (BitVec.ofNat w (len / 2))
      have p : c.reg 5 = some (.word (BitVec.ofNat w (len / 2))) := by simp [c]
      have step : Exec tape (.prim (.wordBinary .and 0 5 5)) c cursor 1 (.normal d cursor) :=
        Exec.wordBinary .and 0 5 5 p p (by simp [evalWordBinary])
      refine ⟨3, d, by decide, Exec.iteZeroNormal ctest step, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
      · simp [d, hw]
      · simpa [d, Store.writeWord] using cbase
      · rw [← hz]
        exact workspace.lower
  obtain ⟨j, d, hj, step, dlen, dbase, dlo, frame⟩ := branch
  let out := ((d.writeWord 4 (BitVec.ofNat w 6)).writeWord 7 lenAddr).writeCellWord lenAddr
    (BitVec.ofNat w nextLen)
  have save : Exec tape (storeProbeSlot 0 6) d cursor 3 (.normal out cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide) (dbase.trans baseReg) dlen (by omega) baseFit
  refine ⟨3 + (1 + (1 + (j + 3))), out, by omega,
    Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal step save))),
    ?_, ?_, ⟨ge, ?_, ?_, ?_⟩, ?_⟩
  · simpa [out, Store.writeCellWord, Store.writeWord] using dlen
  · simpa [out, Store.writeCellWord, Store.writeWord] using dbase
  · change out.memory lowerAddr = _
    simpa [out, Store.writeCellWord, ln] using dlo
  · change out.memory lenAddr = _
    simp [out, Store.writeCellWord]
  · change out.memory countAddr = _
    rw [show out.memory countAddr = d.memory countAddr by simp [out, Store.writeCellWord, cn],
      frame _ cl]
    exact workspace.runCount
  · intro address hl hn
    simpa [out, Store.writeCellWord, show address ≠ lenAddr from hn] using frame address hl

@[expose] public def selectLoopBody : Stmt :=
  .seq prepareSelectProbe (.seq selectProbeProgram finishSelectProbe)

private theorem selectLoopBody_exec {w : ℕ} {runs : Array RankedRun}
    {base lo len start ordinal digits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (args : SelectProbeMemory runs base start ordinal bit σ.memory)
    (workspace : SelectWindowMemory base lo len runs.size σ.memory)
    (lenReg : σ.reg 0 = some (.word (BitVec.ofNat w len)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (lower : start ≤ lo) (capacity : lo + len < 2 ^ w) (positive : 0 < len)
    (ordinalFit : ordinal < 2 ^ w) (window : runs.size < 2 ^ digits) :
    let right := blockBitCount runs bit start (lo + len / 2) ≤ ordinal
    let nextLo := if right then lo + len / 2 + 1 else lo
    let nextLen := if right then len - len / 2 - 1 else len / 2
    ∃ (k : ℕ) (out : Store w), Exec tape selectLoopBody σ cursor k (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w nextLen)) ∧ out.reg 3 = σ.reg 3 ∧
      SelectWindowMemory base nextLo nextLen runs.size out.memory ∧
      RankedRunMemory runs base out.memory ∧ SelectProbeMemory runs base start ordinal bit out.memory ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 5) → addr ≠ BitVec.ofNat w (base - 6) →
        out.memory addr = σ.memory addr) ∧ k ≤ 15 * digits + 71 := by
  dsimp only
  have cap := array.capacity
  have baseFit : base < 2 ^ w := by omega
  have lenFit : len < 2 ^ w := by omega
  obtain ⟨s, sprep, regs, smem⟩ :=
    prepareSelectProbe_exec (tape := tape) (cursor := cursor) workspace lenReg baseReg baseFit lenFit
  obtain ⟨q, t, probe, result, mid, basePreserved, tmem, hq⟩ :=
    selectProbeProgram_exec (tape := tape) (cursor := cursor) valid (smem ▸ array) (smem ▸ args)
      regs (by omega) ordinalFit (by omega) window
  have tmem' : t.memory = σ.memory := tmem.trans smem
  have tbase := basePreserved.trans regs.arrayBase
  obtain ⟨z, out, hz, finish, remaining, obase, newState, frame⟩ :=
    finishSelectProbe_exec (tape := tape) (cursor := cursor) (tmem' ▸ workspace) result
      (mid.trans regs.query) tbase baseFit lenFit positive
  have unchanged (address : ℕ) (fit : address < 2 ^ w)
      (h₅ : address ≠ base - 5) (h₆ : address ≠ base - 6) :
      out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address) := by
    have different {slot : ℕ} (h : address ≠ base - slot) :
        BitVec.ofNat w address ≠ BitVec.ofNat w (base - slot) := by
      intro eq
      exact h (by
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
          Nat.mod_eq_of_lt ((Nat.sub_le base slot).trans_lt baseFit)] using (congrArg BitVec.toNat eq))
    exact (frame _ (different h₅) (different h₆)).trans (congrFun tmem' _)
  have ge := workspace.below
  refine ⟨10 + (q + z), out, Exec.seqNormal sprep (Exec.seqNormal probe finish), remaining,
    obase.trans (tbase.trans baseReg.symm), newState,
    ⟨cap, array.valuesFit, ?_⟩, ⟨args.belowBase, ?_, ?_, ?_, ?_⟩, ?_, by omega⟩
  · intro i hi field
    rw [unchanged _ (array.address_lt hi field) (by omega) (by omega)]
    exact array.cells i hi field
  · rw [unchanged (base - 1) (by omega) (by omega) (by omega)]
    exact args.loRank
  · rw [unchanged (base - 2) (by omega) (by omega) (by omega)]
    exact args.lower
  · rw [unchanged (base - 3) (by omega) (by omega) (by omega)]
    exact args.target
  · rw [unchanged (base - 4) (by omega) (by omega) (by omega)]
    exact args.selectedBit
  · intro address h₅ h₆
    exact (frame address h₅ h₆).trans (congrFun tmem' address)

@[expose] public def selectLoop : Stmt :=
  .loop 0 selectLoopBody

public theorem selectLoop_exec {w : ℕ} {runs : Array RankedRun}
    {base lo len start ordinal digits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (args : SelectProbeMemory runs base start ordinal bit σ.memory)
    (state : SelectWindowMemory base lo len runs.size σ.memory)
    (lenReg : σ.reg 0 = some (.word (BitVec.ofNat w len)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (lower : start ≤ lo) (capacity : lo + len < 2 ^ w)
    (ordinalFit : ordinal < 2 ^ w) (window : runs.size < 2 ^ digits) :
    let cut := prefixCut (fun x ↦ decide (blockBitCount runs bit start x ≤ ordinal)) lo len
    ∃ (k : ℕ) (out : Store w), Exec tape selectLoop σ cursor k (.normal out cursor) ∧
      out.reg 3 = σ.reg 3 ∧
      SelectWindowMemory base cut.1 0 runs.size out.memory ∧
      lo ≤ cut.1 ∧ cut.1 ≤ lo + len ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 5) → addr ≠ BitVec.ofNat w (base - 6) →
        out.memory addr = σ.memory addr) ∧ k ≤ (15 * digits + 73) * cut.2 + 1 := by
  let test : ℕ → Bool := fun x ↦ decide (blockBitCount runs bit start x ≤ ordinal)
  induction len using Nat.strong_induction_on generalizing σ lo with
  | h len ih =>
    by_cases empty : len = 0
    · subst len
      refine ⟨1, σ, Exec.loopExit lenReg, rfl, ?_, ?_, ?_, fun _ _ _ ↦ rfl, ?_⟩
      · simpa [prefixCut] using state
      · simp [prefixCut]
      · simp [prefixCut]
      · simp [prefixCut]
    · have positive : 0 < len := Nat.pos_of_ne_zero empty
      let yes := blockBitCount runs bit start (lo + len / 2) ≤ ordinal
      let nextLo := if yes then lo + len / 2 + 1 else lo
      let nextLen := if yes then len - len / 2 - 1 else len / 2
      obtain ⟨q, s, body, nextLenReg, nextBase, nextState, nextArray, nextArgs, bodyFrame, hq⟩ :=
        selectLoopBody_exec (tape := tape) (cursor := cursor)
          valid array args state lenReg baseReg lower capacity positive ordinalFit window
      have advance : lo ≤ nextLo := by dsimp [nextLo]; split <;> omega
      have shrink : nextLen < len := by dsimp [nextLen]; split <;> omega
      have inside : nextLo + nextLen ≤ lo + len := by
        dsimp [nextLo, nextLen]
        by_cases h : yes <;> simp only [h, ite_true, ite_false] <;> omega
      obtain ⟨r, out, rest, outBase, outState, cutGe, cutLe, restFrame, hr⟩ :=
        ih nextLen shrink nextArray nextArgs nextState nextLenReg (nextBase.trans baseReg)
          (lower.trans advance) (inside.trans_lt capacity)
      have recur : prefixCut test lo len =
          ((prefixCut test nextLo nextLen).1, (prefixCut test nextLo nextLen).2 + 1) := by
        rw [prefixCut]
        by_cases h : yes <;> simp [test, nextLo, nextLen, empty, yes, h]
      change ∃ (k : ℕ) (out : Store w), Exec tape selectLoop σ cursor k (.normal out cursor) ∧
        out.reg 3 = σ.reg 3 ∧ SelectWindowMemory base (prefixCut test lo len).1 0 runs.size out.memory ∧
        lo ≤ (prefixCut test lo len).1 ∧ (prefixCut test lo len).1 ≤ lo + len ∧
        (∀ addr, addr ≠ BitVec.ofNat w (base - 5) → addr ≠ BitVec.ofNat w (base - 6) →
          out.memory addr = σ.memory addr) ∧ k ≤ (15 * digits + 73) * (prefixCut test lo len).2 + 1
      rw [recur]
      have nonzero : BitVec.ofNat w len ≠ 0 := encoded_nonzero (by omega) empty
      refine ⟨q + 2 + r, out, Exec.loopNormal lenReg nonzero body rest, outBase.trans nextBase,
        outState, advance.trans cutGe, cutLe.trans inside, ?_, ?_⟩
      · intro address h₅ h₆
        exact (restFrame address h₅ h₆).trans (bodyFrame address h₅ h₆)
      · change r ≤ (15 * digits + 73) * (prefixCut test nextLo nextLen).2 + 1 at hr
        change q + 2 + r ≤ (15 * digits + 73) * ((prefixCut test nextLo nextLen).2 + 1) + 1
        rw [Nat.mul_succ]
        omega

#print axioms selectLoop_exec

@[expose] public def selectOrdinalProgram : Stmt :=
  .seq selectLoop
    (.seq (loadProbeSlot 2 5)
      (.seq (.prim (.wordConst 4 1)) (.prim (.wordBinary .sub 2 2 4))))

public theorem selectOrdinalProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo hi ordinal innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (args : SelectProbeMemory runs base lo ordinal bit σ.memory)
    (state : SelectWindowMemory base (lo + 1) (hi - lo) runs.size σ.memory)
    (lenReg : σ.reg 0 = some (.word (BitVec.ofNat w (hi - lo))))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (ordinalFit : ordinal < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    ∃ (k : ℕ) (out : Store w), Exec tape selectOrdinalProgram σ cursor k (.normal out cursor) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi ordinal).1)) ∧
      out.reg 3 = σ.reg 3 ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 5) → addr ≠ BitVec.ofNat w (base - 6) →
        out.memory addr = σ.memory addr) ∧ k ≤ (15 * innerDigits + 73) * outerDigits + 6 := by
  let test : ℕ → Bool := fun x ↦ decide (blockBitCount runs bit lo x ≤ ordinal)
  let cut := prefixCut test (lo + 1) (hi - lo)
  have probes : cut.2 ≤ outerDigits := prefixCut_probes_le test (lo + 1) (hi - lo) outerDigits outer
  obtain ⟨q, s, loop, sb, ws, cutGe, _, frame, hq⟩ :=
    selectLoop_exec (tape := tape) (cursor := cursor) valid array args state lenReg baseReg
      (Nat.le_succ _) (by omega) ordinalFit inner
  change lo + 1 ≤ cut.1 at cutGe
  change q ≤ (15 * innerDigits + 73) * cut.2 + 1 at hq
  have cap := array.capacity
  have ge := ws.below
  have baseFit : base < 2 ^ w := by omega
  have oneFit : 1 < 2 ^ w := by omega
  let a := ((s.writeWord 4 (BitVec.ofNat w 5)).writeWord 7 (BitVec.ofNat w (base - 5))).writeWord
    2 (BitVec.ofNat w cut.1)
  let b := a.writeWord 4 (BitVec.ofNat w 1)
  let out := b.writeWord 2 (BitVec.ofNat w (cut.1 - 1))
  have ea := loadProbeSlot_exec (tape := tape) (cursor := cursor) 2 (sb.trans baseReg)
    (by omega : 5 ≤ base) baseFit ws.lower
  have eb := Exec.wordConst (σ := a) (tape := tape) (cursor := cursor) 4 oneFit
  have ec : Exec tape (.prim (.wordBinary .sub 2 2 4)) b cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 2 2 4 (a := BitVec.ofNat w cut.1) (b := BitVec.ofNat w 1)
      (by simp [b, a, Store.writeWord]) (by simp [b])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ oneFit (by omega))
  have product := Nat.mul_le_mul_left (15 * innerDigits + 73) probes
  refine ⟨q + (3 + (1 + 1)), out, Exec.seqNormal loop (Exec.seqNormal ea (Exec.seqNormal eb ec)),
    ?_, ?_, frame, by omega⟩
  · change out.reg 2 = some (.word (BitVec.ofNat w (cut.1 - 1)))
    simp [out]
  · simpa [out, b, a, Store.writeWord] using sb

public theorem selectOrdinalProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo hi ordinal innerDigits outerDigits : ℕ} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (valid : RankedRunsValid runs) (array : RankedRunMemory runs base σ.memory)
    (args : SelectProbeMemory runs base lo ordinal bit σ.memory)
    (state : SelectWindowMemory base (lo + 1) (hi - lo) runs.size σ.memory)
    (lenReg : σ.reg 0 = some (.word (BitVec.ofNat w (hi - lo))))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (ordinalFit : ordinal < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep selectOrdinalProgram.toProgram) tape (σ.at 0) cursor k
        (out.at selectOrdinalProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (selectBlockBit runs bit lo hi ordinal).1)) ∧
      out.reg 3 = σ.reg 3 ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 5) → addr ≠ BitVec.ofNat w (base - 6) →
        out.memory addr = σ.memory addr) ∧ k ≤ (15 * innerDigits + 73) * outerDigits + 6 := by
  obtain ⟨k, out, exec, result, baseFrame, mem, bound⟩ :=
    selectOrdinalProgram_exec (tape := tape) (cursor := cursor)
      valid array args state lenReg baseReg ordered limit ordinalFit inner outer
  refine ⟨k, out, ?_, result, baseFrame, mem, bound⟩
  simpa [Reaches] using exec.compile_correct selectOrdinalProgram.toProgram 0
    selectOrdinalProgram.contains_toProgram

#print axioms selectOrdinalProgram_exec
#print axioms selectOrdinalProgram_steps

end BaselineAudit
