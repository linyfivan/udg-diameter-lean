module

public import RealCutProbeRamAudit
public import IntervalSearchAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def realCutSearchBody : Stmt :=
  .seq realCutProbe (.ite 7 runCutKeepLeft runCutKeepRight)

@[expose] public def realCutSearch : Stmt :=
  .loop 1 realCutSearchBody

private theorem realCutKeepRight_exec {w lo len base : ℕ} {query : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (regs : RealCutRegisters σ lo len query base)
    (midReg : σ.reg 5 = some (.word (BitVec.ofNat w (len / 2))))
    (rankReg : σ.reg 6 = some (.word (BitVec.ofNat w (lo + len / 2))))
    (nonempty : 0 < len) (lenFit : len < 2 ^ w) (oneFit : 1 < 2 ^ w) :
    ∃ out : Store w, Exec tape runCutKeepRight σ cursor 4 (.normal out cursor) ∧
      RealCutRegisters out (lo + len / 2 + 1) (len - len / 2 - 1) query base ∧
      out.memory = σ.memory := by
  have midFits : len / 2 < 2 ^ w := by omega
  have midLe : len / 2 ≤ len := by omega
  have minusMidPositive : 1 ≤ len - len / 2 := by omega
  let withOne := σ.writeWord 4 (BitVec.ofNat w 1)
  let afterMid := withOne.writeWord 1 (BitVec.ofNat w (len - len / 2))
  let short := afterMid.writeWord 1 (BitVec.ofNat w (len - len / 2 - 1))
  let out := short.writeWord 0 (BitVec.ofNat w (lo + len / 2 + 1))
  have one := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 oneFit
  have subMid : Exec tape (.prim (.wordBinary .sub 1 1 5)) withOne cursor 1
      (.normal afterMid cursor) :=
    Exec.wordBinary .sub 1 1 5 (by simpa [withOne, Store.writeWord] using regs.length)
      (by simpa [withOne, Store.writeWord] using midReg)
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ midFits midLe])
  have subOne : Exec tape (.prim (.wordBinary .sub 1 1 4)) afterMid cursor 1
      (.normal short cursor) :=
    Exec.wordBinary .sub 1 1 4 (a := BitVec.ofNat w (len - len / 2)) (b := BitVec.ofNat w 1)
      (by simp [afterMid]) (by simp [afterMid, withOne, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ oneFit minusMidPositive])
  have advance : Exec tape (.prim (.wordBinary .add 0 6 4)) short cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 0 6 4 (b := BitVec.ofNat w 1)
      (by simpa [short, afterMid, withOne, Store.writeWord] using rankReg)
      (by simp [short, afterMid, withOne, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  refine ⟨out, Exec.seqNormal one (Exec.seqNormal subMid (Exec.seqNormal subOne advance)),
    ⟨?_, ?_, ?_, ?_⟩, rfl⟩
  · simp [out]
  · simp [out, short, Store.writeWord]
  · simpa [out, short, afterMid, withOne, Store.writeWord] using regs.queryReg
  · simpa [out, short, afterMid, withOne, Store.writeWord] using regs.arrayBase

private theorem realCutSearchBody_exec {w lo len base count : ℕ} {cut : ℕ → ℝ} {query : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RealCutMemory cut base count σ.memory) (regs : RealCutRegisters σ lo len query base)
    (within : lo + len ≤ count) (nonempty : 0 < len) (lenFit : len < 2 ^ w)
    (twoFit : 2 < 2 ^ w) :
    let hit := cut (lo + len / 2) < query
    ∃ (k : ℕ) (out : Store w), k = (if hit then 11 else 9) ∧
      Exec tape realCutSearchBody σ cursor k (.normal out cursor) ∧
      RealCutRegisters out (if hit then lo + len / 2 + 1 else lo)
        (if hit then len - len / 2 - 1 else len / 2) query base ∧ out.memory = σ.memory := by
  dsimp only
  obtain ⟨probed, probe, _, nextRegs, memory, _, midReg, rankReg, testReg⟩ :=
    realCutProbe_steps (tape := tape) (cursor := cursor) array regs within nonempty lenFit twoFit
  by_cases hit : cut (lo + len / 2) < query
  · simp only [hit, decide_true, comparisonWord, ite_true] at testReg ⊢
    have oneFit : 1 < 2 ^ w := by omega
    obtain ⟨out, shrink, outRegs, outMemory⟩ :=
      realCutKeepRight_exec (tape := tape) (cursor := cursor)
        nextRegs midReg rankReg nonempty lenFit oneFit
    have nz : (1 : BitVec w) ≠ 0 := encoded_nonzero oneFit (by decide : (1 : ℕ) ≠ 0)
    exact ⟨11, out, rfl, Exec.seqNormal probe (Exec.iteNonzero testReg nz shrink),
      outRegs, outMemory.trans memory⟩
  · simp only [hit, decide_false, comparisonWord, Bool.false_eq_true, ite_false] at testReg ⊢
    let out := probed.writeWord 1 (BitVec.ofNat w (len / 2))
    have shrink : Exec tape runCutKeepLeft probed cursor 1 (.normal out cursor) :=
      Exec.wordBinary .and 1 5 5 midReg midReg (by simp [evalWordBinary])
    have outRegs : RealCutRegisters out lo (len / 2) query base := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [out, Store.writeWord] using nextRegs.lower
      · simp [out]
      · simpa [out, Store.writeWord] using nextRegs.queryReg
      · simpa [out, Store.writeWord] using nextRegs.arrayBase
    exact ⟨9, out, rfl, Exec.seqNormal probe (Exec.iteZeroNormal testReg shrink), outRegs, memory⟩

public theorem realCutSearch_exec {w lo len base count : ℕ} {cut : ℕ → ℝ} {query : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RealCutMemory cut base count σ.memory) (regs : RealCutRegisters σ lo len query base)
    (within : lo + len ≤ count) (windowFit : lo + len < 2 ^ w) (twoFit : 2 < 2 ^ w) :
    let result := prefixCut (fun i ↦ decide (cut i < query)) lo len
    ∃ (k : ℕ) (out : Store w), Exec tape realCutSearch σ cursor k (.normal out cursor) ∧
      RealCutRegisters out result.1 0 query base ∧ result.1 < 2 ^ w ∧
      out.memory = σ.memory ∧ k ≤ 13 * result.2 + 1 := by
  let test : ℕ → Bool := fun i ↦ decide (cut i < query)
  induction len using Nat.strong_induction_on generalizing σ lo with
  | h len ih =>
    by_cases empty : len = 0
    · subst len
      refine ⟨1, σ, Exec.loopExit regs.length, ?_, ?_, rfl, ?_⟩
      · simpa [prefixCut] using regs
      · simpa [prefixCut] using windowFit
      · simp [prefixCut]
    · have positive : 0 < len := Nat.pos_of_ne_zero empty
      have lenFit : len < 2 ^ w := by omega
      let hit := cut (lo + len / 2) < query
      let nextLo := if hit then lo + len / 2 + 1 else lo
      let nextLen := if hit then len - len / 2 - 1 else len / 2
      obtain ⟨bodyCost, store, cost, body, nextRegs, nextMemory⟩ :=
        realCutSearchBody_exec (tape := tape) (cursor := cursor) array regs within positive lenFit twoFit
      have bodyBound : bodyCost ≤ 11 := by
        rw [cost]
        split <;> decide
      have nextUpper : nextLo + nextLen ≤ lo + len := by
        dsimp [nextLo, nextLen]
        by_cases h : hit <;> simp only [h, ite_true, ite_false] <;> omega
      have nextSmaller : nextLen < len := by
        dsimp [nextLen]
        split <;> omega
      have nextArray : RealCutMemory cut base count store.memory := nextMemory ▸ array
      obtain ⟨restCost, out, rest, outRegs, resultFit, memory, bound⟩ :=
        ih nextLen nextSmaller nextArray nextRegs (nextUpper.trans within)
          (nextUpper.trans_lt windowFit)
      have recur : prefixCut test lo len =
          ((prefixCut test nextLo nextLen).1, (prefixCut test nextLo nextLen).2 + 1) := by
        rw [prefixCut]
        by_cases h : hit <;> simp [test, nextLo, nextLen, empty, hit, h]
      change ∃ (k : ℕ) (out : Store w), Exec tape realCutSearch σ cursor k (.normal out cursor) ∧
        RealCutRegisters out (prefixCut test lo len).1 0 query base ∧
        (prefixCut test lo len).1 < 2 ^ w ∧ out.memory = σ.memory ∧
        k ≤ 13 * (prefixCut test lo len).2 + 1
      rw [recur]
      change restCost ≤ 13 * (prefixCut test nextLo nextLen).2 + 1 at bound
      exact ⟨bodyCost + 2 + restCost, out,
        Exec.loopNormal regs.length (encoded_nonzero lenFit empty) body rest, outRegs,
        resultFit, memory.trans nextMemory, by
          change bodyCost + 2 + restCost ≤ 13 * ((prefixCut test nextLo nextLen).2 + 1) + 1
          omega⟩

public theorem realCutSearch_steps {w lo len base count digits : ℕ} {cut : ℕ → ℝ} {query : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RealCutMemory cut base count σ.memory) (regs : RealCutRegisters σ lo len query base)
    (within : lo + len ≤ count) (windowFit : lo + len < 2 ^ w) (twoFit : 2 < 2 ^ w)
    (window : len < 2 ^ digits) :
    let result := prefixCut (fun i ↦ decide (cut i < query)) lo len
    ∃ (k : ℕ) (out : Store w),
      Steps (machineStep realCutSearch.toProgram) tape (σ.at 0) cursor k
        (out.at realCutSearch.size) cursor ∧
      RealCutRegisters out result.1 0 query base ∧ result.1 < 2 ^ w ∧
      out.memory = σ.memory ∧ k ≤ 13 * digits + 1 := by
  obtain ⟨k, out, exec, result, resultFit, memory, cost⟩ :=
    realCutSearch_exec (tape := tape) (cursor := cursor) array regs within windowFit twoFit
  have probes := prefixCut_probes_le (fun i ↦ decide (cut i < query)) lo len digits window
  refine ⟨k, out, ?_, result, resultFit, memory, by omega⟩
  simpa [Reaches] using exec.compile_correct realCutSearch.toProgram 0 realCutSearch.contains_toProgram

#print axioms realCutSearch_exec
#print axioms realCutSearch_steps

end BaselineAudit
