module

public import RealCutProbeRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def clipPresentLowerArcCrossing (loSlot hiSlot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 6 loSlot))
    (.seq (.prim (.load .real 6 6))
      (.seq (.prim (.wordConst 7 hiSlot))
        (.seq (.prim (.load .real 7 7))
          (.seq (.prim (.realBinary .lt 6 6 5))
            (.seq (.prim (.realBinary .lt 7 5 7)) (.prim (.wordBinary .and 0 6 7)))))))

@[expose] public def clipLowerArcCrossing (loSlot hiSlot : ℕ) : Stmt :=
  .ite 0 (.prim (.wordConst 0 0)) (clipPresentLowerArcCrossing loSlot hiSlot)

public theorem clipPresentLowerArcCrossing_exec {w loSlot hiSlot : ℕ} {lo hi x : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi))
    (abscissa : σ.reg 5 = some (.real x)) :
    ∃ out, Exec tape (clipPresentLowerArcCrossing loSlot hiSlot) σ cursor 7 (.normal out cursor) ∧
      out.reg 0 = some (comparisonWord w (decide (x ∈ Ioo lo hi))) ∧ out.memory = σ.memory ∧
      ∀ r, r ≠ 0 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  let a := σ.writeWord 6 (BitVec.ofNat w loSlot)
  let b := a.writeRegisterValue 6 (.real lo)
  let c := b.writeWord 7 (BitVec.ofNat w hiSlot)
  let d := c.writeRegisterValue 7 (.real hi)
  let e := d.writeRegisterValue 6 (comparisonWord w (decide (lo < x)))
  let f := e.writeRegisterValue 7 (comparisonWord w (decide (x < hi)))
  let out := f.writeWord 0 (if x ∈ Ioo lo hi then 1 else 0)
  have getLo : Exec tape (.prim (.wordConst 6 loSlot)) σ cursor 1 (.normal a cursor) :=
    Exec.wordConst 6 loFits
  have loadLo : Exec tape (.prim (.load .real 6 6)) a cursor 1 (.normal b cursor) :=
    Exec.loadRealValue 6 6 (addr := BitVec.ofNat w loSlot) (by simp [a]) loCell
  have getHi : Exec tape (.prim (.wordConst 7 hiSlot)) b cursor 1 (.normal c cursor) :=
    Exec.wordConst 7 hiFits
  have loadHi : Exec tape (.prim (.load .real 7 7)) c cursor 1 (.normal d cursor) :=
    Exec.loadRealValue 7 7 (addr := BitVec.ofNat w hiSlot) (by simp [c]) hiCell
  have before : Exec tape (.prim (.realBinary .lt 6 6 5)) d cursor 1 (.normal e cursor) :=
    Exec.realBinaryValue .lt 6 6 5
      (by simp [d, c, b, Store.writeRegisterValue, Store.writeWord])
      (by simpa [d, c, b, a, Store.writeRegisterValue, Store.writeWord] using abscissa) rfl
  have after : Exec tape (.prim (.realBinary .lt 7 5 7)) e cursor 1 (.normal f cursor) :=
    Exec.realBinaryValue .lt 7 5 7
      (by simpa [e, d, c, b, a, Store.writeRegisterValue, Store.writeWord] using abscissa)
      (by simp [e, d, Store.writeRegisterValue]) rfl
  have both : Exec tape (.prim (.wordBinary .and 0 6 7)) f cursor 1 (.normal out cursor) := by
    apply Exec.wordBinary .and 0 6 7 (a := if lo < x then 1 else 0) (b := if x < hi then 1 else 0)
    · simp [f, e, Store.writeRegisterValue, comparisonWord]
    · simp [f, comparisonWord]
    · by_cases first : lo < x <;> by_cases second : x < hi <;>
        simp [evalWordBinary, mem_Ioo, first, second]
  have run : Exec tape (clipPresentLowerArcCrossing loSlot hiSlot) σ cursor 7 (.normal out cursor) :=
    Exec.seqNormal getLo (Exec.seqNormal loadLo (Exec.seqNormal getHi (Exec.seqNormal loadHi
      (Exec.seqNormal before (Exec.seqNormal after both)))))
  refine ⟨out, run, by simp [out, comparisonWord], rfl, ?_⟩
  intro r notZero notSix notSeven
  simp [out, f, e, d, c, b, a, Store.writeRegisterValue, Store.writeWord, notZero, notSix, notSeven]

public theorem clipLowerArcCrossing_steps {w loSlot hiSlot : ℕ} {lo hi : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (candidate : Option ℝ)
    (oneFits : 1 < 2 ^ w) (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi))
    (tag : σ.reg 0 = some (comparisonWord w candidate.isSome))
    (payload : ∀ x, candidate = some x → σ.reg 5 = some (.real x)) :
    let accepted := candidate.any (fun x ↦ decide (x ∈ Ioo lo hi))
    let cost := if candidate.isSome then 8 else 3
    ∃ out, Exec tape (clipLowerArcCrossing loSlot hiSlot) σ cursor cost (.normal out cursor) ∧
      Steps (machineStep (clipLowerArcCrossing loSlot hiSlot).toProgram)
        tape (σ.at 0) cursor cost (out.at (clipLowerArcCrossing loSlot hiSlot).size) cursor ∧
      out.reg 0 = some (comparisonWord w accepted) ∧ out.memory = σ.memory ∧
      ∀ r, r ≠ 0 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  cases candidate with
  | none =>
    let out := σ.writeWord 0 0
    have zero : Exec tape (.prim (.wordConst 0 0)) σ cursor 1 (.normal out cursor) :=
      Exec.wordConst 0 (Nat.two_pow_pos w)
    have test : σ.reg 0 = some (.word 0) := tag
    have run : Exec tape (clipLowerArcCrossing loSlot hiSlot) σ cursor 3 (.normal out cursor) :=
      Exec.iteZeroNormal test zero
    refine ⟨out, run, ?_, by simp [out, comparisonWord], rfl, ?_⟩
    · simpa [Reaches] using run.compile_correct (clipLowerArcCrossing loSlot hiSlot).toProgram 0
        (clipLowerArcCrossing loSlot hiSlot).contains_toProgram
    · intro r notTag _ _
      exact Store.writeWord_reg_other σ 0 notTag
  | some x =>
    have one : (1 : BitVec w) ≠ 0 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits] at this
    obtain ⟨out, clip, accept, mem, regs⟩ :=
      clipPresentLowerArcCrossing_exec (tape := tape) (cursor := cursor) loFits hiFits loCell hiCell (payload x rfl)
    have run : Exec tape (clipLowerArcCrossing loSlot hiSlot) σ cursor 8 (.normal out cursor) :=
      Exec.iteNonzero tag one clip
    refine ⟨out, run, ?_, accept, mem, regs⟩
    simpa [Reaches] using run.compile_correct (clipLowerArcCrossing loSlot hiSlot).toProgram 0
      (clipLowerArcCrossing loSlot hiSlot).contains_toProgram

#print axioms clipPresentLowerArcCrossing_exec
#print axioms clipLowerArcCrossing_steps

end BaselineAudit
