module

public import IntervalRamAudit

namespace BaselineAudit

open UDG.Ram

public structure RunCutRegisters {w : ℕ} (σ : Store w) (lo len endpoint base : ℕ) : Prop where
  lower : σ.reg 0 = some (.word (BitVec.ofNat w lo))
  length : σ.reg 1 = some (.word (BitVec.ofNat w len))
  query : σ.reg 2 = some (.word (BitVec.ofNat w endpoint))
  arrayBase : σ.reg 3 = some (.word (BitVec.ofNat w base))

@[expose] public def runCutPrepare : Stmt :=
  .seq (.prim (.wordConst 4 2))
    (.seq (.prim (.wordBinary .div 5 1 4))
      (.seq (.prim (.wordBinary .add 6 0 5))
        (.seq loadRunStart (.prim (.wordBinary .lt 7 7 2)))))

@[expose] public def runCutKeepLeft : Stmt :=
  .prim (.wordBinary .and 1 5 5)

@[expose] public def runCutKeepRight : Stmt :=
  .seq (.prim (.wordConst 4 1))
    (.seq (.prim (.wordBinary .sub 1 1 5))
      (.seq (.prim (.wordBinary .sub 1 1 4)) (.prim (.wordBinary .add 0 6 4))))

@[expose] public def runCutBody : Stmt :=
  .seq runCutPrepare (.ite 7 runCutKeepLeft runCutKeepRight)

@[expose] public def runCutProgram : Stmt :=
  .loop 1 runCutBody

private theorem encoded_nonzero {w n : ℕ} (fit : n < 2 ^ w) (nonzero : n ≠ 0) :
    BitVec.ofNat w n ≠ 0 := by
  intro eq
  exact nonzero (by
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] using (congrArg BitVec.toNat eq))

private theorem eval_div_two {w n : ℕ} (fit : n < 2 ^ w) (two : 2 < 2 ^ w) :
    evalWordBinary .div (.word (BitVec.ofNat w n)) (.word (BitVec.ofNat w 2)) =
      some (.word (BitVec.ofNat w (n / 2))) := by
  have nz := encoded_nonzero two (by decide : (2 : ℕ) ≠ 0)
  have half : n / 2 < 2 ^ w := (Nat.div_le_self n 2).trans_lt fit
  simp only [evalWordBinary, nz, ite_false, Option.some.injEq, Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat w n / BitVec.ofNat w 2).toNat = _
  simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt two, Nat.mod_eq_of_lt half]

private theorem eval_lt_nat {w a b : ℕ} (afit : a < 2 ^ w) (bfit : b < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (if a < b then 1 else 0)) := by
  simp [evalWordBinary, comparisonWord, BitVec.ult_eq_decide, Nat.mod_eq_of_lt afit,
    Nat.mod_eq_of_lt bfit]

private theorem runCutPrepare_exec {w : ℕ} {runs : Array RankedRun}
    {base lo len endpoint : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (regs : RunCutRegisters σ lo len endpoint base)
    (within : lo + len ≤ runs.size) (nonempty : 0 < len) (endpointFit : endpoint < 2 ^ w) :
    ∃ out : Store w, Exec tape runCutPrepare σ cursor 8 (.normal out cursor) ∧
      RunCutRegisters out lo len endpoint base ∧ out.memory = σ.memory ∧
      out.reg 5 = some (.word (BitVec.ofNat w (len / 2))) ∧
      out.reg 6 = some (.word (BitVec.ofNat w (lo + len / 2))) ∧
      out.reg 7 = some (.word (if (rankedRunAt runs (lo + len / 2)).start < endpoint then 1 else 0)) := by
  let mid := len / 2
  let index := lo + mid
  let start := (rankedRunAt runs index).start
  have cap := array.capacity
  have indexBound : index < runs.size := by dsimp [index, mid]; omega
  have fitsTwo : 2 < 2 ^ w := by omega
  have lenFit : len < 2 ^ w := by omega
  have startFit : start < 2 ^ w := by
    simpa [start, RankedRun.field] using (array.valuesFit index indexBound 0)
  let s1 := σ.writeWord 4 (BitVec.ofNat w 2)
  let s2 := s1.writeWord 5 (BitVec.ofNat w mid)
  let s3 := s2.writeWord 6 (BitVec.ofNat w index)
  let s4 := (s3.writeWord 4 (BitVec.ofNat w 3)).writeWord 7 (BitVec.ofNat w start)
  let s5 := s4.writeWord 7 (if start < endpoint then 1 else 0)
  have a := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 fitsTwo
  have b : Exec tape (.prim (.wordBinary .div 5 1 4)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.wordBinary .div 5 1 4
      (by simpa [s1, Store.writeWord] using regs.length) (by simp [s1]) (eval_div_two lenFit fitsTwo)
  have c : Exec tape (.prim (.wordBinary .add 6 0 5)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .add 6 0 5 (b := BitVec.ofNat w mid)
      (by simpa [s2, s1, Store.writeWord] using regs.lower)
      (by simp [s2]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, index])
  have d : Exec tape loadRunStart s3 cursor 4 (.normal s4 cursor) :=
    loadRunStart_exec (by exact array) indexBound
      (by simpa [s3, s2, s1, Store.writeWord] using regs.arrayBase) (by simp [s3])
  have e : Exec tape (.prim (.wordBinary .lt 7 7 2)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordBinary .lt 7 7 2 (by simp [s4])
      (by simpa [s4, s3, s2, s1, Store.writeWord] using regs.query) (eval_lt_nat startFit endpointFit)
  refine ⟨s5, Exec.seqNormal a (Exec.seqNormal b (Exec.seqNormal c (Exec.seqNormal d e))), ?_⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa [s5, s4, s3, s2, s1, Store.writeWord] using regs.lower
  · simpa [s5, s4, s3, s2, s1, Store.writeWord] using regs.length
  · simpa [s5, s4, s3, s2, s1, Store.writeWord] using regs.query
  · simpa [s5, s4, s3, s2, s1, Store.writeWord] using regs.arrayBase
  · rfl
  · simp [s5, s4, s3, s2, s1, Store.writeWord, mid]
  · simp [s5, s4, s3, s2, s1, Store.writeWord, index, mid]
  · simp [s5, start, index, mid]

private theorem runCutKeepRight_exec {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {lo len endpoint base : ℕ} (regs : RunCutRegisters σ lo len endpoint base)
    (midReg : σ.reg 5 = some (.word (BitVec.ofNat w (len / 2))))
    (idxReg : σ.reg 6 = some (.word (BitVec.ofNat w (lo + len / 2))))
    (positive : 0 < len) (lenFit : len < 2 ^ w) :
    ∃ out : Store w, Exec tape runCutKeepRight σ cursor 4 (.normal out cursor) ∧
      RunCutRegisters out (lo + len / 2 + 1) (len - len / 2 - 1) endpoint base ∧
      out.memory = σ.memory := by
  have oneFit : 1 < 2 ^ w := by omega
  have midFits : len / 2 < 2 ^ w := by omega
  have midLe : len / 2 ≤ len := by omega
  have minusMidPositive : 1 ≤ len - len / 2 := by omega
  let s1 := σ.writeWord 4 (BitVec.ofNat w 1)
  let s2 := s1.writeWord 1 (BitVec.ofNat w (len - len / 2))
  let s3 := s2.writeWord 1 (BitVec.ofNat w (len - len / 2 - 1))
  let s4 := s3.writeWord 0 (BitVec.ofNat w (lo + len / 2 + 1))
  have a := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 oneFit
  have b : Exec tape (.prim (.wordBinary .sub 1 1 5)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.wordBinary .sub 1 1 5 (by simpa [s1, Store.writeWord] using regs.length)
      (by simpa [s1, Store.writeWord] using midReg)
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ midFits midLe])
  have c : Exec tape (.prim (.wordBinary .sub 1 1 4)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .sub 1 1 4 (a := BitVec.ofNat w (len - len / 2)) (b := BitVec.ofNat w 1)
      (by simp [s2]) (by simp [s2, s1, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ oneFit minusMidPositive])
  have d : Exec tape (.prim (.wordBinary .add 0 6 4)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 0 6 4 (b := BitVec.ofNat w 1)
      (by simpa [s3, s2, s1, Store.writeWord] using idxReg)
      (by simp [s3, s2, s1, Store.writeWord]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  refine ⟨s4, Exec.seqNormal a (Exec.seqNormal b (Exec.seqNormal c d)), ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [s4]
  · simp [s4, s3, Store.writeWord]
  · simpa [s4, s3, s2, s1, Store.writeWord] using regs.query
  · simpa [s4, s3, s2, s1, Store.writeWord] using regs.arrayBase

private theorem runCutBody_exec {w : ℕ} {runs : Array RankedRun}
    {base lo len endpoint : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (regs : RunCutRegisters σ lo len endpoint base)
    (within : lo + len ≤ runs.size) (positive : 0 < len) (endpointFit : endpoint < 2 ^ w) :
    let yes := (rankedRunAt runs (lo + len / 2)).start < endpoint
    ∃ (k : ℕ) (out : Store w), k = (if yes then 13 else 11) ∧
      Exec tape runCutBody σ cursor k (.normal out cursor) ∧
      RunCutRegisters out (if yes then lo + len / 2 + 1 else lo)
        (if yes then len - len / 2 - 1 else len / 2) endpoint base ∧ out.memory = σ.memory := by
  dsimp only
  obtain ⟨s, pre, sregs, memory, midReg, idxReg, testReg⟩ :=
    runCutPrepare_exec (tape := tape) (cursor := cursor) array regs within positive endpointFit
  have cap := array.capacity
  have lenFit : len < 2 ^ w := by omega
  by_cases yes : (rankedRunAt runs (lo + len / 2)).start < endpoint
  · simp only [yes, ite_true] at testReg ⊢
    obtain ⟨out, body, outRegs, outMemory⟩ :=
      runCutKeepRight_exec (tape := tape) (cursor := cursor) sregs midReg idxReg positive lenFit
    have nz : (1 : BitVec w) ≠ 0 :=
      encoded_nonzero (by omega : 1 < 2 ^ w) (by decide : (1 : ℕ) ≠ 0)
    exact ⟨13, out, rfl, Exec.seqNormal pre (Exec.iteNonzero testReg nz body), outRegs,
      outMemory.trans memory⟩
  · simp only [yes, ite_false] at testReg ⊢
    let out := s.writeWord 1 (BitVec.ofNat w (len / 2))
    have body : Exec tape runCutKeepLeft s cursor 1 (.normal out cursor) :=
      Exec.wordBinary .and 1 5 5 midReg midReg (by simp [evalWordBinary])
    have outRegs : RunCutRegisters out lo (len / 2) endpoint base := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [out, Store.writeWord] using sregs.lower
      · simp [out]
      · simpa [out, Store.writeWord] using sregs.query
      · simpa [out, Store.writeWord] using sregs.arrayBase
    exact ⟨11, out, rfl, Exec.seqNormal pre (Exec.iteZeroNormal testReg body), outRegs, memory⟩

public theorem runCutProgram_exec {w : ℕ} {runs : Array RankedRun}
    {base lo len endpoint : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (regs : RunCutRegisters σ lo len endpoint base)
    (within : lo + len ≤ runs.size) (endpointFit : endpoint < 2 ^ w) :
    let cut := prefixCut (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) lo len
    ∃ (k : ℕ) (out : Store w), Exec tape runCutProgram σ cursor k (.normal out cursor) ∧
      RunCutRegisters out cut.1 0 endpoint base ∧ out.memory = σ.memory ∧ k ≤ 15 * cut.2 + 1 := by
  let test : ℕ → Bool := fun i ↦ decide ((rankedRunAt runs i).start < endpoint)
  induction len using Nat.strong_induction_on generalizing σ lo with
  | h len ih =>
    by_cases empty : len = 0
    · subst len
      refine ⟨1, σ, Exec.loopExit regs.length, ?_, rfl, ?_⟩
      · simpa [prefixCut] using regs
      · simp [prefixCut]
    · have positive : 0 < len := Nat.pos_of_ne_zero empty
      have cap := array.capacity
      have lenFit : len < 2 ^ w := by omega
      let yes := (rankedRunAt runs (lo + len / 2)).start < endpoint
      let nextLo := if yes then lo + len / 2 + 1 else lo
      let nextLen := if yes then len - len / 2 - 1 else len / 2
      obtain ⟨bodyCost, store, hcost, body, nextRegs, nextMemory⟩ :=
        runCutBody_exec (tape := tape) (cursor := cursor) array regs within positive endpointFit
      have bodyBound : bodyCost ≤ 13 := by
        rw [hcost]
        split <;> decide
      have nextWithin : nextLo + nextLen ≤ runs.size := by
        dsimp [nextLo, nextLen]
        by_cases h : yes <;> simp only [h, ite_true, ite_false] <;> omega
      have nextSmaller : nextLen < len := by
        dsimp [nextLen]
        split <;> omega
      have nextArray : RankedRunMemory runs base store.memory := nextMemory ▸ array
      obtain ⟨restCost, out, rest, outRegs, memory, bound⟩ :=
        ih nextLen nextSmaller nextArray nextRegs nextWithin
      have recur : prefixCut test lo len =
          ((prefixCut test nextLo nextLen).1, (prefixCut test nextLo nextLen).2 + 1) := by
        rw [prefixCut]
        by_cases h : yes
        · simp [test, nextLo, nextLen, empty, yes, h]
        · simp [test, nextLo, nextLen, empty, yes, h]
      change ∃ (k : ℕ) (out : Store w), Exec tape runCutProgram σ cursor k (.normal out cursor) ∧
        RunCutRegisters out (prefixCut test lo len).1 0 endpoint base ∧
        out.memory = σ.memory ∧ k ≤ 15 * (prefixCut test lo len).2 + 1
      rw [recur]
      change restCost ≤ 15 * (prefixCut test nextLo nextLen).2 + 1 at bound
      exact ⟨bodyCost + 2 + restCost, out,
        Exec.loopNormal regs.length (encoded_nonzero lenFit empty) body rest, outRegs,
        memory.trans nextMemory, by
          change bodyCost + 2 + restCost ≤ 15 * ((prefixCut test nextLo nextLen).2 + 1) + 1
          omega⟩

public theorem runCutProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo len endpoint : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (regs : RunCutRegisters σ lo len endpoint base)
    (within : lo + len ≤ runs.size) (endpointFit : endpoint < 2 ^ w)
    {digits : ℕ} (window : len < 2 ^ digits) :
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep runCutProgram.toProgram) tape (σ.at 0) cursor k
        (out.at runCutProgram.size) cursor ∧
      RunCutRegisters out
        (prefixCut (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) lo len).1
        0 endpoint base ∧ out.memory = σ.memory ∧ k ≤ 15 * digits + 1 := by
  obtain ⟨k, out, exec, result, memory, cost⟩ :=
    runCutProgram_exec (tape := tape) (cursor := cursor) array regs within endpointFit
  have probes := prefixCut_probes_le
    (fun i ↦ decide ((rankedRunAt runs i).start < endpoint)) lo len digits window
  refine ⟨k, out, ?_, result, memory, by omega⟩
  simpa [Reaches] using exec.compile_correct runCutProgram.toProgram 0 runCutProgram.contains_toProgram

#print axioms runCutProgram_exec
#print axioms runCutProgram_steps

end BaselineAudit
