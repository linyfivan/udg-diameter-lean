module

public import RedBlueArcRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public noncomputable def replaceArcHeight (old new : Option ℝ) : Bool :=
  match new with
  | none => false
  | some height => match old with
    | none => true
    | some prior => decide (prior ≤ height)

@[expose] public def decideArcReplacement : Stmt :=
  .ite 6 (.prim (.wordConst 6 0))
    (.ite 5 (.prim (.wordConst 6 1)) (.prim (.realBinary .le 6 4 7)))

public theorem decideArcReplacement_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (old new : Option ℝ)
    (oldPresent : σ.reg 5 = some (comparisonWord w old.isSome))
    (newPresent : σ.reg 6 = some (comparisonWord w new.isSome))
    (oldHeight : ∀ h, old = some h → σ.reg 4 = some (.real h))
    (newHeight : ∀ h, new = some h → σ.reg 7 = some (.real h))
    (fit : 1 < 2 ^ w) :
    ∃ (out : Store w) (cost : ℕ),
      Exec tape decideArcReplacement σ cursor cost (.normal out cursor) ∧
      Steps (machineStep decideArcReplacement.toProgram) tape (σ.at 0) cursor cost
        (out.at decideArcReplacement.size) cursor ∧
      out.reg 6 = some (comparisonWord w (replaceArcHeight old new)) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 7 = σ.reg 7 ∧ out.memory = σ.memory ∧ cost ≤ 4 := by
  have nonzero : (1 : BitVec w) ≠ 0 := by
    intro h
    have eq := congrArg BitVec.toNat h
    change 1 % 2 ^ w = 0 at eq
    rw [Nat.mod_eq_of_lt fit] at eq
    contradiction
  have compile {out : Store w} {cost : ℕ}
      (run : Exec tape decideArcReplacement σ cursor cost (.normal out cursor)) :
      Steps (machineStep decideArcReplacement.toProgram) tape (σ.at 0) cursor cost
        (out.at decideArcReplacement.size) cursor := by
    simpa [Reaches] using run.compile_correct decideArcReplacement.toProgram 0
      decideArcReplacement.contains_toProgram
  cases new with
  | none =>
    let out := σ.writeWord 6 0
    have test : σ.reg 6 = some (.word 0) := by simpa [comparisonWord] using newPresent
    have clear : Exec tape (.prim (.wordConst 6 0)) σ cursor 1 (.normal out cursor) :=
      Exec.wordConst 6 (Nat.two_pow_pos w)
    have run : Exec tape decideArcReplacement σ cursor 3 (.normal out cursor) :=
      Exec.iteZeroNormal test clear
    exact ⟨out, 3, run, compile run, by simp [out, replaceArcHeight, comparisonWord],
      by simp [out, Store.writeWord], by simp [out, Store.writeWord], rfl, by decide⟩
  | some height =>
    have test : σ.reg 6 = some (.word 1) := by simpa [comparisonWord] using newPresent
    cases old with
    | none =>
      let out := σ.writeWord 6 1
      have empty : σ.reg 5 = some (.word 0) := by simpa [comparisonWord] using oldPresent
      have mark : Exec tape (.prim (.wordConst 6 1)) σ cursor 1 (.normal out cursor) :=
        Exec.wordConst 6 fit
      have run : Exec tape decideArcReplacement σ cursor 4 (.normal out cursor) :=
        Exec.iteNonzero test nonzero (Exec.iteZeroNormal empty mark)
      exact ⟨out, 4, run, compile run, by simp [out, replaceArcHeight, comparisonWord],
        by simp [out, Store.writeWord], by simp [out, Store.writeWord], rfl, by decide⟩
    | some prior =>
      let out := σ.writeRegisterValue 6 (comparisonWord w (decide (prior ≤ height)))
      have present : σ.reg 5 = some (.word 1) := by simpa [comparisonWord] using oldPresent
      have compare : Exec tape (.prim (.realBinary .le 6 4 7)) σ cursor 1 (.normal out cursor) :=
        Exec.realBinaryValue .le 6 4 7 (oldHeight prior rfl) (newHeight height rfl) rfl
      have run : Exec tape decideArcReplacement σ cursor 3 (.normal out cursor) :=
        Exec.iteNonzero test nonzero (Exec.iteNonzero present nonzero compare)
      exact ⟨out, 3, run, compile run, by simp [out, replaceArcHeight],
        by simp [out, Store.writeRegisterValue], by simp [out, Store.writeRegisterValue], rfl, by decide⟩

#print axioms decideArcReplacement_steps

end BaselineAudit
