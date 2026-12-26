module

public import IntervalEnumRamAudit
import all IntervalEnumRamAudit
import all IntervalSelectInitAudit
import all IntervalSelectLoopAudit
import all IntervalSelectProbeAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def OutsideMinorityWorkspace {w : ℕ} (base : ℕ) (addr : BitVec w) : Prop :=
  ∀ off : ℕ, 1 ≤ off → off ≤ 14 → addr ≠ BitVec.ofNat w (base - off)

public structure MinorityInputs {w : ℕ} (base count lo hi output : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  countWord : memory (BitVec.ofNat w (base - 9)) = some (.word (BitVec.ofNat w count))
  lowerWord : memory (BitVec.ofNat w (base - 10)) = some (.word (BitVec.ofNat w lo))
  upperWord : memory (BitVec.ofNat w (base - 11)) = some (.word (BitVec.ofNat w hi))
  outputWord : memory (BitVec.ofNat w (base - 13)) = some (.word (BitVec.ofNat w output))

@[expose] public def prepareMinorityLower : Stmt :=
  .seq (storeProbeSlot 0 9)
    (.seq (storeProbeSlot 1 10)
      (.seq (storeProbeSlot 2 11)
        (.seq (storeProbeSlot 5 13)
          (.seq (.prim (.wordBinary .and 2 1 1))
            (.seq (.prim (.wordBinary .and 1 0 0)) (.prim (.wordConst 0 0)))))))

private theorem prepareMinorityLower_exec {w base count lo hi output : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w count)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (outputReg : σ.reg 5 = some (.word (BitVec.ofNat w output)))
    (reserved : 13 ≤ base) (baseFit : base < 2 ^ w) :
    ∃ out : Store w, Exec tape prepareMinorityLower σ cursor 15 (.normal out cursor) ∧
      RunCutRegisters out 0 count lo base ∧ MinorityInputs base count lo hi output out.memory ∧
      (∀ addr, OutsideMinorityWorkspace base addr → out.memory addr = σ.memory addr) := by
  let a := savedSlot σ base 9 (BitVec.ofNat w count)
  let b := savedSlot a base 10 (BitVec.ofNat w lo)
  let c := savedSlot b base 11 (BitVec.ofNat w hi)
  let d := savedSlot c base 13 (BitVec.ofNat w output)
  let e := d.writeWord 2 (BitVec.ofNat w lo)
  let f := e.writeWord 1 (BitVec.ofNat w count)
  let out := f.writeWord 0 (BitVec.ofNat w 0)
  have ea : Exec tape (storeProbeSlot 0 9) σ cursor 3 (.normal a cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide) baseReg sizeReg (by omega) baseFit
  have eb : Exec tape (storeProbeSlot 1 10) a cursor 3 (.normal b cursor) :=
    storeProbeSlot_exec 1 (by decide) (by decide) (by simpa [a] using baseReg)
      (by simpa [a] using loReg) (by omega) baseFit
  have ec : Exec tape (storeProbeSlot 2 11) b cursor 3 (.normal c cursor) :=
    storeProbeSlot_exec 2 (by decide) (by decide) (by simpa [b, a] using baseReg)
      (by simpa [b, a] using hiReg) (by omega) baseFit
  have ed : Exec tape (storeProbeSlot 5 13) c cursor 3 (.normal d cursor) :=
    storeProbeSlot_exec 5 (by decide) (by decide) (by simpa [c, b, a] using baseReg)
      (by simpa [c, b, a] using outputReg) reserved baseFit
  have loRead : d.reg 1 = some (.word (BitVec.ofNat w lo)) := by simpa [d, c, b, a] using loReg
  have ee : Exec tape (.prim (.wordBinary .and 2 1 1)) d cursor 1 (.normal e cursor) :=
    Exec.wordBinary .and 2 1 1 loRead loRead (by simp [evalWordBinary])
  have sizeRead : e.reg 0 = some (.word (BitVec.ofNat w count)) := by
    simpa [e, d, c, b, a, Store.writeWord] using sizeReg
  have ef : Exec tape (.prim (.wordBinary .and 1 0 0)) e cursor 1 (.normal f cursor) :=
    Exec.wordBinary .and 1 0 0 sizeRead sizeRead (by simp [evalWordBinary])
  have eo := Exec.wordConst (σ := f) (tape := tape) (cursor := cursor) 0 (Nat.two_pow_pos w)
  have ne {i j : ℕ} (hi : i ≤ 13) (hj : j ≤ 13) (h : i ≠ j) :
      BitVec.ofNat w (base - i) ≠ BitVec.ofNat w (base - j) :=
    selectSlot_ne baseFit (hi.trans reserved) (hj.trans reserved) h
  refine ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal ed
    (Exec.seqNormal ee (Exec.seqNormal ef eo))))), ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [out]
  · simp [out, f, Store.writeWord]
  · simp [out, f, e, Store.writeWord]
  · simpa [out, f, e, d, c, b, a, Store.writeWord] using baseReg
  · simp [out, f, e, d, c, b, a, ne (i := 9) (j := 13) (by decide) (by decide) (by decide),
      ne (i := 9) (j := 11) (by decide) (by decide) (by decide),
      ne (i := 9) (j := 10) (by decide) (by decide) (by decide)]
  · simp [out, f, e, d, c, b, ne (i := 10) (j := 13) (by decide) (by decide) (by decide),
      ne (i := 10) (j := 11) (by decide) (by decide) (by decide)]
  · simp [out, f, e, d, c, ne (i := 11) (j := 13) (by decide) (by decide) (by decide)]
  · simp [out, f, e, d]
  · intro addr outside
    simp [out, f, e, d, c, b, a, outside 9 (by decide) (by decide),
      outside 10 (by decide) (by decide), outside 11 (by decide) (by decide),
      outside 13 (by decide) (by decide)]

@[expose] public def prepareMinorityUpper : Stmt :=
  .seq (storeProbeSlot 1 1)
    (.seq (loadProbeSlot 2 11) (.seq (loadProbeSlot 1 9) (.prim (.wordConst 0 0))))

private theorem prepareMinorityUpper_exec {w base count lo hi output lowRank : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (args : MinorityInputs base count lo hi output σ.memory)
    (rankReg : σ.reg 1 = some (.word (BitVec.ofNat w lowRank)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (reserved : 13 ≤ base) (baseFit : base < 2 ^ w) :
    ∃ out : Store w, Exec tape prepareMinorityUpper σ cursor 10 (.normal out cursor) ∧
      RunCutRegisters out 0 count hi base ∧
      out.memory (BitVec.ofNat w (base - 1)) = some (.word (BitVec.ofNat w lowRank)) ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 1) → out.memory addr = σ.memory addr) := by
  let a := savedSlot σ base 1 (BitVec.ofNat w lowRank)
  let b := loadedSlot a base 11 2 (BitVec.ofNat w hi)
  let c := loadedSlot b base 9 1 (BitVec.ofNat w count)
  let out := c.writeWord 0 (BitVec.ofNat w 0)
  have ea : Exec tape (storeProbeSlot 1 1) σ cursor 3 (.normal a cursor) :=
    storeProbeSlot_exec 1 (by decide) (by decide) baseReg rankReg (by omega) baseFit
  have ne {off : ℕ} (h : off ≤ 13) (ne : off ≠ 1) :
      BitVec.ofNat w (base - off) ≠ BitVec.ofNat w (base - 1) :=
    selectSlot_ne baseFit (h.trans reserved) (by omega) ne
  have eb : Exec tape (loadProbeSlot 2 11) a cursor 3 (.normal b cursor) :=
    loadProbeSlot_exec 2 (by simpa [a] using baseReg) (by omega) baseFit
      (by simpa [a, ne (off := 11) (by decide) (by decide)] using args.upperWord)
  have ec : Exec tape (loadProbeSlot 1 9) b cursor 3 (.normal c cursor) :=
    loadProbeSlot_exec 1 (by simpa [b, a] using baseReg) (by omega) baseFit
      (by simpa [b, a, ne (off := 9) (by decide) (by decide)] using args.countWord)
  have eo := Exec.wordConst (σ := c) (tape := tape) (cursor := cursor) 0 (Nat.two_pow_pos w)
  refine ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec eo)), ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [out]
  · simp [out, c, Store.writeWord]
  · simp [out, c, b, Store.writeWord]
  · simpa [out, c, b, a, Store.writeWord] using baseReg
  · simp [out, c, b, a]
  · intro addr neq
    simp [out, c, b, a, neq]

@[expose] public def finishMinorityChoice : Stmt :=
  .seq (loadProbeSlot 5 1)
    (.seq (.prim (.wordBinary .sub 1 1 5))
      (.seq (loadProbeSlot 5 10)
        (.seq (.prim (.wordBinary .sub 5 2 5))
          (.seq (.prim (.wordBinary .sub 5 5 1))
            (.seq (.prim (.wordBinary .le 6 1 5))
              (.seq (.ite 6 (.prim (.wordBinary .and 0 5 5)) (.prim (.wordBinary .and 0 1 1)))
                (storeProbeSlot 6 12)))))))

private theorem finishMinorityChoice_exec {w : ℕ} {runs : Array RankedRun} {base lo hi output : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (valid : RankedRunsValid runs) (input : MinorityInputs base runs.size lo hi output σ.memory)
    (rankReg : σ.reg 1 = some (.word (BitVec.ofNat w (runPrefixRank runs hi))))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (cache : σ.memory (BitVec.ofNat w (base - 1)) =
      some (.word (BitVec.ofNat w (runPrefixRank runs lo))))
    (reserved : 13 ≤ base) (ordered : lo ≤ hi) (hiFit : hi < 2 ^ w) (baseFit : base < 2 ^ w) :
    let bit := minorityRunBit runs lo hi
    ∃ (k : ℕ) (out : Store w), Exec tape finishMinorityChoice σ cursor k (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w (blockBitCount runs bit lo hi))) ∧
      out.reg 3 = σ.reg 3 ∧ EnumArguments base runs.size lo hi output bit out.memory ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 12) → out.memory addr = σ.memory addr) ∧ k ≤ 16 := by
  dsimp only
  let ones := runPrefixRank runs hi - runPrefixRank runs lo
  let zeros := hi - lo - ones
  let choose := ones ≤ zeros
  let bitWord : BitVec w := if choose then 1 else 0
  let a := loadedSlot σ base 1 5 (BitVec.ofNat w (runPrefixRank runs lo))
  let b := a.writeWord 1 (BitVec.ofNat w ones)
  let c := loadedSlot b base 10 5 (BitVec.ofNat w lo)
  let d := c.writeWord 5 (BitVec.ofNat w (hi - lo))
  let e := d.writeWord 5 (BitVec.ofNat w zeros)
  let f := e.writeWord 6 bitWord
  let s := f.writeWord 0 (BitVec.ofNat w (if choose then ones else zeros))
  let out := savedSlot s base 12 bitWord
  have onesLe : ones ≤ hi - lo := rankDifference_le valid ordered
  have onesFit : ones < 2 ^ w := (onesLe.trans (Nat.sub_le _ _)).trans_lt hiFit
  have zerosFit : zeros < 2 ^ w :=
    ((Nat.sub_le (hi - lo) ones).trans (Nat.sub_le _ _)).trans_lt hiFit
  have loRankFit := runPrefixRank_lt_capacity valid (ordered.trans_lt hiFit)
  have loFit := ordered.trans_lt hiFit
  have ea := loadProbeSlot_exec (tape := tape) (cursor := cursor) 5 baseReg
    (by omega : 1 ≤ base) baseFit cache
  have eb : Exec tape (.prim (.wordBinary .sub 1 1 5)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .sub 1 1 5 (b := BitVec.ofNat w (runPrefixRank runs lo))
      (by simpa [a] using rankReg) (by simp [a])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ loRankFit (prefixRank_mono valid ordered))
  have ec : Exec tape (loadProbeSlot 5 10) b cursor 3 (.normal c cursor) :=
    loadProbeSlot_exec 5 (by simpa [b, a, Store.writeWord] using baseReg)
      (by omega) baseFit input.lowerWord
  have ed : Exec tape (.prim (.wordBinary .sub 5 2 5)) c cursor 1 (.normal d cursor) :=
    Exec.wordBinary .sub 5 2 5 (b := BitVec.ofNat w lo)
      (by simpa [c, b, a, Store.writeWord] using hiReg) (by simp [c])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ loFit ordered])
  have eones : e.reg 1 = some (.word (BitVec.ofNat w ones)) := by
    simp [e, d, c, b, Store.writeWord]
  have ee : Exec tape (.prim (.wordBinary .sub 5 5 1)) d cursor 1 (.normal e cursor) :=
    Exec.wordBinary .sub 5 5 1 (a := BitVec.ofNat w (hi - lo)) (b := BitVec.ofNat w ones)
      (by simp [d]) (by simp [d, c, b, Store.writeWord])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le _ _ onesFit onesLe)
  have ef : Exec tape (.prim (.wordBinary .le 6 1 5)) e cursor 1 (.normal f cursor) :=
    Exec.wordBinary .le 6 1 5 eones (by simp [e]) (eval_le_nat onesFit zerosFit)
  have branch : ∃ j ≤ 3,
      Exec tape (.ite 6 (.prim (.wordBinary .and 0 5 5)) (.prim (.wordBinary .and 0 1 1)))
        f cursor j (.normal s cursor) := by
    by_cases h : choose
    · have test : f.reg 6 = some (.word 1) := by simp [f, bitWord, h]
      have pos : (1 : BitVec w) ≠ 0 := by
        exact natWord_ne (a := 1) (b := 0) (by omega) (Nat.two_pow_pos w) (by decide)
      have reg : f.reg 1 = some (.word (BitVec.ofNat w ones)) := by
        simpa [f, Store.writeWord] using eones
      have op : Exec tape (.prim (.wordBinary .and 0 1 1)) f cursor 1 (.normal s cursor) :=
        Exec.wordBinary .and 0 1 1 reg reg (by simp [evalWordBinary, h])
      exact ⟨2, by decide, Exec.iteNonzero test pos op⟩
    · have test : f.reg 6 = some (.word 0) := by simp [f, bitWord, h]
      have reg : f.reg 5 = some (.word (BitVec.ofNat w zeros)) := by simp [f, e, Store.writeWord]
      have op : Exec tape (.prim (.wordBinary .and 0 5 5)) f cursor 1 (.normal s cursor) :=
        Exec.wordBinary .and 0 5 5 reg reg (by simp [evalWordBinary, h])
      exact ⟨3, by decide, Exec.iteZeroNormal test op⟩
  obtain ⟨j, hj, take⟩ := branch
  have save : Exec tape (storeProbeSlot 6 12) s cursor 3 (.normal out cursor) :=
    storeProbeSlot_exec 6 (by decide) (by decide)
      (by simpa [s, f, e, d, c, b, a, Store.writeWord] using baseReg)
      (by simp [s, f, Store.writeWord]) (by omega) baseFit
  have frame (addr : BitVec w) (h : addr ≠ BitVec.ofNat w (base - 12)) :
      out.memory addr = σ.memory addr := by simp [out, s, f, e, d, c, b, a, h]
  have ne {off : ℕ} (h : off ≤ 13) (neq : off ≠ 12) :
      BitVec.ofNat w (base - off) ≠ BitVec.ofNat w (base - 12) :=
    selectSlot_ne baseFit (h.trans reserved) (by omega) neq
  have bitEq : minorityRunBit runs lo hi = decide choose := by
    rfl
  refine ⟨3 + (1 + (3 + (1 + (1 + (1 + (j + 3)))))), out, ?_, ?_, ?_, ?_, frame, by omega⟩
  · exact Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec (Exec.seqNormal ed
      (Exec.seqNormal ee (Exec.seqNormal ef (Exec.seqNormal take save))))))
  · by_cases h : choose <;>
      simp [out, s, bitEq, h, blockBitCount, ones, zeros]
  · simp [out, s, f, e, d, c, b, a, Store.writeWord]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (frame _ (ne (by decide) (by decide))).trans input.countWord
    · exact (frame _ (ne (by decide) (by decide))).trans input.lowerWord
    · exact (frame _ (ne (by decide) (by decide))).trans input.upperWord
    · by_cases h : choose <;> simp [out, bitEq, bitWord, h]
    · exact (frame _ (ne (by decide) (by decide))).trans input.outputWord

@[expose] public def chooseMinorityProgram : Stmt :=
  .seq prepareMinorityLower
    (.seq runPrefixRankProgram
      (.seq prepareMinorityUpper (.seq runPrefixRankProgram finishMinorityChoice)))

private theorem preserveMinorityArray {w : ℕ} {base : ℕ} {runs : Array RankedRun}
    {before after : BitVec w → Option (Value w)} (array : RankedRunMemory runs base before)
    (reserved : 13 ≤ base)
    (frame : ∀ addr, OutsideMinorityWorkspace base addr → after addr = before addr) :
    RankedRunMemory runs base after := by
  refine ⟨array.capacity, array.valuesFit, ?_⟩
  intro i hi field
  have cap := array.capacity
  have outside : OutsideMinorityWorkspace base (BitVec.ofNat w (base + 3 * i + field.val)) := by
    intro off h₁ h₂
    exact natWord_ne (array.address_lt hi field) (by omega) (by omega)
  rw [frame _ outside]
  exact array.cells i hi field

public theorem chooseMinorityProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo hi output digits : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (outputReg : σ.reg 5 = some (.word (BitVec.ofNat w output)))
    (reserved : 13 ≤ base) (ordered : lo ≤ hi) (hiFit : hi < 2 ^ w)
    (window : runs.size < 2 ^ digits) :
    let bit := minorityRunBit runs lo hi
    ∃ (k : ℕ) (out : Store w), Exec tape chooseMinorityProgram σ cursor k (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w (blockBitCount runs bit lo hi))) ∧ out.reg 3 = σ.reg 3 ∧
      RankedRunMemory runs base out.memory ∧ EnumArguments base runs.size lo hi output bit out.memory ∧
      (∀ addr, OutsideMinorityWorkspace base addr → out.memory addr = σ.memory addr) ∧
      k ≤ 30 * digits + 95 := by
  dsimp only
  have cap := array.capacity
  have baseFit : base < 2 ^ w := by omega
  obtain ⟨s, prep, regs, input, sf⟩ :=
    prepareMinorityLower_exec (tape := tape) (cursor := cursor)
      sizeReg loReg hiReg baseReg outputReg reserved baseFit
  have sa := preserveMinorityArray array reserved sf
  obtain ⟨a, t, lower, rank, tm, ta, _, tb⟩ :=
    runPrefixRankProgram_exec (tape := tape) (cursor := cursor)
      sa valid regs (ordered.trans_lt hiFit) window
  have ti : MinorityInputs base runs.size lo hi output t.memory := tm ▸ input
  obtain ⟨u, prepHi, upperRegs, cache, uf⟩ :=
    prepareMinorityUpper_exec (tape := tape) (cursor := cursor)
      ti rank (tb.trans regs.arrayBase) reserved baseFit
  have framedThroughUpper (addr : BitVec w) (outside : OutsideMinorityWorkspace base addr) :
      u.memory addr = σ.memory addr :=
    (uf addr (outside 1 (by decide) (by decide))).trans ((congrFun tm addr).trans (sf addr outside))
  have ua := preserveMinorityArray array reserved framedThroughUpper
  have ne {off : ℕ} (h : off ≤ 13) (neq : off ≠ 1) :
      BitVec.ofNat w (base - off) ≠ BitVec.ofNat w (base - 1) :=
    selectSlot_ne baseFit (h.trans reserved) (by omega) neq
  have ui : MinorityInputs base runs.size lo hi output u.memory :=
    ⟨(uf _ (ne (by decide) (by decide))).trans ti.countWord,
      (uf _ (ne (by decide) (by decide))).trans ti.lowerWord,
      (uf _ (ne (by decide) (by decide))).trans ti.upperWord,
      (uf _ (ne (by decide) (by decide))).trans ti.outputWord⟩
  obtain ⟨b, v, upper, result, vm, vb, vq, va⟩ :=
    runPrefixRankProgram_exec (tape := tape) (cursor := cursor) ua valid upperRegs hiFit window
  have vi : MinorityInputs base runs.size lo hi output v.memory := vm ▸ ui
  have vcache : v.memory (BitVec.ofNat w (base - 1)) =
      some (.word (BitVec.ofNat w (runPrefixRank runs lo))) := by rw [vm]; exact cache
  obtain ⟨c, out, finish, countReg, ob, args, oframe, cost⟩ :=
    finishMinorityChoice_exec (tape := tape) (cursor := cursor) valid vi result
      (vq.trans upperRegs.query) (va.trans upperRegs.arrayBase) vcache reserved ordered hiFit baseFit
  have frame (addr : BitVec w) (outside : OutsideMinorityWorkspace base addr) :
      out.memory addr = σ.memory addr :=
    (oframe addr (outside 12 (by decide) (by decide))).trans
      ((congrFun vm addr).trans (framedThroughUpper addr outside))
  refine ⟨15 + (a + (10 + (b + c))), out,
    Exec.seqNormal prep (Exec.seqNormal lower (Exec.seqNormal prepHi (Exec.seqNormal upper finish))),
    countReg, ?_, preserveMinorityArray array reserved frame, args, frame, by omega⟩
  exact (ob.trans (va.trans upperRegs.arrayBase)).trans baseReg.symm

#print axioms chooseMinorityProgram_exec

@[expose] public def enumerateMinorityProgram : Stmt :=
  .seq chooseMinorityProgram (.seq (storeProbeSlot 0 14) enumerateOrdinalsProgram)

public theorem enumerateMinorityProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo hi output innerDigits outerDigits : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (outputReg : σ.reg 5 = some (.word (BitVec.ofNat w output)))
    (reserved : 14 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (separate : base + 3 * runs.size ≤ output)
    (outputFit : output + (enumerateRunMinority runs lo hi).length < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    ∃ (k : ℕ) (out : Store w),
      Exec tape enumerateMinorityProgram σ cursor k (.normal out cursor) ∧ out.reg 3 = σ.reg 3 ∧
      out.memory (BitVec.ofNat w (base - 13)) = some (.word (BitVec.ofNat w output)) ∧
      out.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w positions.length)) ∧
      out.memory (BitVec.ofNat w (base - 12)) =
        some (.word (if minorityRunBit runs lo hi then 1 else 0)) ∧
      (∀ j < positions.length, ∃ pos, positions[j]? = some pos ∧
        out.memory (BitVec.ofNat w (output + j)) = some (.word (BitVec.ofNat w pos)) ∧
        (BitVec.ofNat w pos).toNat = pos) ∧
      (∀ addr, OutsideMinorityWorkspace base addr →
        (∀ j < positions.length, addr ≠ BitVec.ofNat w (output + j)) →
        out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 99 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) * positions.length := by
  dsimp only
  let bit := minorityRunBit runs lo hi
  let count := blockBitCount runs bit lo hi
  let positions := enumerateRunMinority runs lo hi
  have len : positions.length = count := enumerateBlockBit_length runs bit lo hi
  have hiFit : hi < 2 ^ w := by omega
  have baseFit : base < 2 ^ w := by have cap := array.capacity; omega
  have fits : output + count < 2 ^ w := len ▸ outputFit
  obtain ⟨a, s, choose, countReg, sb, sa, args, sf, ha⟩ :=
    chooseMinorityProgram_exec (tape := tape) (cursor := cursor)
      array valid sizeReg loReg hiReg baseReg outputReg (by omega) ordered hiFit inner
  let t := savedSlot s base 14 (BitVec.ofNat w count)
  have save : Exec tape (storeProbeSlot 0 14) s cursor 3 (.normal t cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide) (sb.trans baseReg) countReg reserved baseFit
  have tbase : t.reg 3 = σ.reg 3 := by simpa [t] using sb
  have tcount : t.reg 0 = some (.word (BitVec.ofNat w count)) := by simpa [t] using countReg
  have tf (addr : BitVec w) (h : addr ≠ BitVec.ofNat w (base - 14)) :
      t.memory addr = s.memory addr := by simp [t, h]
  have ta := preserveMinorityArray sa (by omega) (fun addr h ↦ tf addr (h 14 (by decide) (by decide)))
  have targ : EnumArguments base runs.size lo hi output bit t.memory :=
    preserveEnumArgs args fun off low high ↦
      tf _ (selectSlot_ne baseFit (by omega) reserved (by omega))
  obtain ⟨b, out, run, ob, entries, frame, hb⟩ :=
    enumerateOrdinalsProgram_exec_from (tape := tape) (cursor := cursor)
      ta valid targ (tbase.trans baseReg) tcount (by omega) ordered limit separate fits le_rfl inner outer
  have exec : Exec tape enumerateMinorityProgram σ cursor (a + (3 + b)) (.normal out cursor) :=
    Exec.seqNormal choose (Exec.seqNormal save run)
  have metadata {off : ℕ} (h₁ : 12 ≤ off) (h₂ : off ≤ 14) :
      out.memory (BitVec.ofNat w (base - off)) = t.memory (BitVec.ofNat w (base - off)) := by
    refine frame _ (fun i lo hi ↦ selectSlot_ne baseFit (by omega) (by omega) (by omega)) ?_
    intro j hj
    exact natWord_ne ((Nat.sub_le _ _).trans_lt baseFit) (by omega) (by omega)
  refine ⟨a + (3 + b), out, exec, ob.trans tbase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (metadata (off := 13) (by decide) (by decide)).trans targ.outputWord
  · rw [metadata (off := 14) (by decide) (by decide)]
    have length_eq : (enumerateRunMinority runs lo hi).length = count := len
    rw [length_eq]
    simp [t]
  · exact (metadata (off := 12) (by decide) (by decide)).trans targ.bitWord
  · intro j hj
    have inRange : j < count := len ▸ hj
    have ⟨atIndex, exactWord⟩ := enumOrdinal_output_index valid bit ordered hiFit inRange
    exact ⟨_, atIndex, entries j inRange, exactWord⟩
  · intro addr outside other
    exact (frame addr (fun off h₁ h₂ ↦ outside off h₁ (by omega))
      (fun j hj ↦ other j (len.symm ▸ hj))).trans
      ((tf addr (outside 14 (by decide) (by decide))).trans (sf addr outside))
  · change b ≤ (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) * count + 1 at hb
    rw [show (enumerateRunMinority runs lo hi).length = count from len]
    omega

public theorem enumerateMinorityProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo hi output innerDigits outerDigits : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (outputReg : σ.reg 5 = some (.word (BitVec.ofNat w output)))
    (reserved : 14 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w)
    (separate : base + 3 * runs.size ≤ output)
    (outputFit : output + (enumerateRunMinority runs lo hi).length < 2 ^ w)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep enumerateMinorityProgram.toProgram) tape (σ.at 0) cursor k
        (out.at enumerateMinorityProgram.size) cursor ∧ out.reg 3 = σ.reg 3 ∧
      out.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w positions.length)) ∧
      out.memory (BitVec.ofNat w (base - 12)) =
        some (.word (if minorityRunBit runs lo hi then 1 else 0)) ∧
      (∀ j < positions.length, ∃ pos, positions[j]? = some pos ∧
        out.memory (BitVec.ofNat w (output + j)) = some (.word (BitVec.ofNat w pos)) ∧
        (BitVec.ofNat w pos).toNat = pos) ∧
      (∀ addr, OutsideMinorityWorkspace base addr →
        (∀ j < positions.length, addr ≠ BitVec.ofNat w (output + j)) →
        out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 99 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 92) * positions.length := by
  obtain ⟨k, out, exec, br, _, len, bit, words, frame, bound⟩ :=
    enumerateMinorityProgram_exec array valid sizeReg loReg hiReg baseReg outputReg reserved
      ordered limit separate outputFit inner outer
  refine ⟨k, out, ?_, br, len, bit, words, frame, bound⟩
  simpa [Reaches] using exec.compile_correct enumerateMinorityProgram.toProgram 0
    enumerateMinorityProgram.contains_toProgram

#print axioms enumerateMinorityProgram_exec
#print axioms enumerateMinorityProgram_steps

end BaselineAudit
