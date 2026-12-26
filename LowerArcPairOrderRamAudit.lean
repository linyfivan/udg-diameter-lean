module

public import RedBlueArcRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def swapArcRealRegisters (a b : Register) : Stmt :=
  .seq (.prim (.realBinary .add 6 a 5))
    (.seq (.prim (.realBinary .add a b 5)) (.prim (.realBinary .add b 6 5)))

private theorem swapArcRealRegisters_exec {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {x y : ℝ} (a b : Register) (different : a ≠ b) (aFive : a ≠ 5)
    (aSix : a ≠ 6) (bSix : b ≠ 6)
    (left : σ.reg a = some (.real x)) (right : σ.reg b = some (.real y))
    (zero : σ.reg 5 = some (.real 0)) :
    ∃ out, Exec tape (swapArcRealRegisters a b) σ cursor 3 (.normal out cursor) ∧
      out.reg a = some (.real y) ∧ out.reg b = some (.real x) ∧ out.memory = σ.memory ∧
      ∀ r, r ≠ a → r ≠ b → r ≠ 6 → out.reg r = σ.reg r := by
  let saved := σ.writeRegisterValue 6 (.real x)
  let moved := saved.writeRegisterValue a (.real y)
  let out := moved.writeRegisterValue b (.real x)
  have save : Exec tape (.prim (.realBinary .add 6 a 5)) σ cursor 1 (.normal saved cursor) :=
    Exec.realBinaryValue .add 6 a 5 left zero (by simp [evalRealBinary])
  have moveLeft : Exec tape (.prim (.realBinary .add a b 5)) saved cursor 1 (.normal moved cursor) :=
    Exec.realBinaryValue .add a b 5
      (by simpa [saved, Store.writeRegisterValue, bSix] using right)
      (by simpa [saved, Store.writeRegisterValue] using zero) (by simp [evalRealBinary])
  have moveRight : Exec tape (.prim (.realBinary .add b 6 5)) moved cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .add b 6 5 (a := x) (by simp [moved, saved, Store.writeRegisterValue, Ne.symm aSix])
      (by simpa [moved, saved, Store.writeRegisterValue, aFive, Ne.symm aFive] using zero)
      (by simp [evalRealBinary])
  refine ⟨out, Exec.seqNormal save (Exec.seqNormal moveLeft moveRight), ?_, by simp [out], rfl, ?_⟩
  · simp [out, moved, Store.writeRegisterValue, different]
  · intro r notA notB notSix
    simp [out, moved, saved, Store.writeRegisterValue, notA, notB, notSix]

@[expose] public def orderLowerArcPair : Stmt :=
  .seq (.prim (.realConst 5 0))
    (.seq (.prim (.realBinary .le 7 1 3))
      (.ite 7 (.seq (swapArcRealRegisters 1 3) (swapArcRealRegisters 2 4)) (.prim (.realConst 5 0))))

public theorem orderLowerArcPair_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {a b c e : ℝ} (oneFits : 1 < 2 ^ w)
    (ax : σ.reg 1 = some (.real a)) (by₀ : σ.reg 2 = some (.real b))
    (cx : σ.reg 3 = some (.real c)) (ey : σ.reg 4 = some (.real e)) :
    let left := if a ≤ c then (a, b) else (c, e)
    let right := if a ≤ c then (c, e) else (a, b)
    let steps := if a ≤ c then 4 else 10
    ∃ out, Exec tape orderLowerArcPair σ cursor steps (.normal out cursor) ∧
      Steps (machineStep orderLowerArcPair.toProgram) tape (σ.at 0) cursor steps
        (out.at orderLowerArcPair.size) cursor ∧
      left.1 ≤ right.1 ∧
      out.reg 1 = some (.real left.1) ∧ out.reg 2 = some (.real left.2) ∧
      out.reg 3 = some (.real right.1) ∧ out.reg 4 = some (.real right.2) ∧
      out.reg 0 = σ.reg 0 ∧ out.memory = σ.memory := by
  intro left right steps
  let zeroed := σ.writeRegisterValue 5 (.real 0)
  let flagged := zeroed.writeRegisterValue 7 (comparisonWord w (decide (a ≤ c)))
  have zero : Exec tape (.prim (.realConst 5 0)) σ cursor 1 (.normal zeroed cursor) :=
    by simpa only [zeroed, Rat.cast_zero] using
      (Exec.realConstant (σ := σ) (tape := tape) (cursor := cursor) 5 0)
  have compare : Exec tape (.prim (.realBinary .le 7 1 3)) zeroed cursor 1 (.normal flagged cursor) :=
    Exec.realBinaryValue .le 7 1 3 (by simpa [zeroed, Store.writeRegisterValue] using ax)
      (by simpa [zeroed, Store.writeRegisterValue] using cx) rfl
  by_cases ordered : a ≤ c
  · have one : (1 : BitVec w) ≠ 0 := by
      intro equal
      have := congrArg BitVec.toNat equal
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits] at this
    have test : flagged.reg 7 = some (.word 1) := by simp [flagged, comparisonWord, ordered]
    let out := flagged.writeRegisterValue 5 (.real 0)
    have keep : Exec tape (.prim (.realConst 5 0)) flagged cursor 1 (.normal out cursor) :=
      by simpa only [out, Rat.cast_zero] using
        (Exec.realConstant (σ := flagged) (tape := tape) (cursor := cursor) 5 0)
    have run : Exec tape orderLowerArcPair σ cursor 4 (.normal out cursor) :=
      Exec.seqNormal zero (Exec.seqNormal compare (Exec.iteNonzero test one keep))
    refine ⟨out, by simpa [steps, ordered] using run, ?_, by simp [left, right, ordered],
      ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [Reaches, steps, ordered] using
        run.compile_correct orderLowerArcPair.toProgram 0 orderLowerArcPair.contains_toProgram
    all_goals simp_all [out, flagged, zeroed, left, right, Store.writeRegisterValue]
  · have test : flagged.reg 7 = some (.word 0) := by simp [flagged, comparisonWord, ordered]
    have a' : flagged.reg 1 = some (.real a) := by
      simpa [flagged, zeroed, Store.writeRegisterValue] using ax
    have c' : flagged.reg 3 = some (.real c) := by
      simpa [flagged, zeroed, Store.writeRegisterValue] using cx
    have z' : flagged.reg 5 = some (.real 0) := by simp [flagged, zeroed, Store.writeRegisterValue]
    obtain ⟨swappedX, swapX, leftX, rightX, memX, keepX⟩ :=
      swapArcRealRegisters_exec (tape := tape) (cursor := cursor) 1 3
        (by decide) (by decide) (by decide) (by decide) a' c' z'
    have b' : swappedX.reg 2 = some (.real b) := by
      rw [keepX 2 (by decide) (by decide) (by decide)]
      simpa [flagged, zeroed, Store.writeRegisterValue] using by₀
    have e' : swappedX.reg 4 = some (.real e) := by
      rw [keepX 4 (by decide) (by decide) (by decide)]
      simpa [flagged, zeroed, Store.writeRegisterValue] using ey
    obtain ⟨out, swapY, leftY, rightY, memY, keepY⟩ :=
      swapArcRealRegisters_exec (tape := tape) (cursor := cursor) 2 4
        (by decide) (by decide) (by decide) (by decide) b' e'
        ((keepX 5 (by decide) (by decide) (by decide)).trans z')
    have run : Exec tape orderLowerArcPair σ cursor 10 (.normal out cursor) :=
      Exec.seqNormal zero (Exec.seqNormal compare (Exec.iteZeroNormal test (Exec.seqNormal swapX swapY)))
    refine ⟨out, by simpa [steps, ordered] using run, ?_,
      by simpa [left, right, ordered] using (le_of_not_ge ordered : c ≤ a),
      ?_, by simpa [left, ordered] using leftY, ?_, by simpa [right, ordered] using rightY, ?_, memY.trans memX⟩
    · simpa [Reaches, steps, ordered] using
        run.compile_correct orderLowerArcPair.toProgram 0 orderLowerArcPair.contains_toProgram
    · rw [keepY 1 (by decide) (by decide) (by decide)]
      simpa [left, ordered] using leftX
    · rw [keepY 3 (by decide) (by decide) (by decide)]
      simpa [right, ordered] using rightX
    · rw [keepY 0 (by decide) (by decide) (by decide), keepX 0 (by decide) (by decide) (by decide)]
      simp [flagged, zeroed, Store.writeRegisterValue]

#print axioms orderLowerArcPair_steps

end BaselineAudit
