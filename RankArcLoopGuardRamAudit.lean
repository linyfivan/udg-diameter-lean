module

public import RankArcStackLayoutAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def rankArcLoopGuard (base : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 base))
    (.seq (.prim (.wordBinary .lt 7 7 5)) (.prim (.wordBinary .and 7 7 6)))

public theorem rankArcLoopGuard_steps {w base : ℕ} {items : List (BitVec w × BitVec w)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (ok : Bool)
    (fits : base + 2 * items.length < 2 ^ w)
    (stack : RankArcStackReady base items σ) (result : σ.reg 6 = some (comparisonWord w ok)) :
    ∃ out, Exec tape (rankArcLoopGuard base) σ cursor 3 (.normal out cursor) ∧
      Steps (machineStep (rankArcLoopGuard base).toProgram) tape (σ.at 0) cursor 3
        (out.at (rankArcLoopGuard base).size) cursor ∧
      out.reg 7 = some (comparisonWord w (!items.isEmpty && ok)) ∧
      out.reg 6 = σ.reg 6 ∧ RankArcStackReady base items out ∧ out.memory = σ.memory := by
  let s₁ := σ.writeWord 7 (BitVec.ofNat w base)
  let s₂ := s₁.writeWord 7 (if items.isEmpty then 0 else 1)
  let out := s₂.writeWord 7 (if !items.isEmpty && ok then 1 else 0)
  have baseFits : base < 2 ^ w := by omega
  have notEmpty : (base < base + 2 * items.length) ↔ items.isEmpty = false := by
    cases items <;> simp
  have bound : Exec tape (.prim (.wordConst 7 base)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordConst 7 baseFits
  have regEnd : s₁.reg 5 = some (.word (BitVec.ofNat w (base + 2 * items.length))) := by
    simpa [s₁, Store.writeWord] using stack.1
  have evalNonempty :
      evalWordBinary (w := w) .lt (.word (BitVec.ofNat w base))
        (.word (BitVec.ofNat w (base + 2 * items.length))) =
          some (.word (if items.isEmpty then 0 else 1)) := by
    rw [eval_lt_nat baseFits fits]
    cases empty : items.isEmpty <;> simp [notEmpty, empty]
  have pending : Exec tape (.prim (.wordBinary .lt 7 7 5)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .lt 7 7 5 (by simp [s₁]) regEnd evalNonempty
  have resultWord : s₂.reg 6 = some (.word (if ok then 1 else 0)) := by
    simpa [s₂, s₁, Store.writeWord, comparisonWord] using result
  have evalAnd : evalWordBinary (w := w) .and (.word (if items.isEmpty then 0 else 1))
      (.word (if ok then 1 else 0)) = some (.word (if !items.isEmpty && ok then 1 else 0)) := by
    cases items.isEmpty <;> cases ok <;> simp [evalWordBinary]
  have test : Exec tape (.prim (.wordBinary .and 7 7 6)) s₂ cursor 1 (.normal out cursor) :=
    Exec.wordBinary .and 7 7 6 (by simp [s₂]) resultWord evalAnd
  have run : Exec tape (rankArcLoopGuard base) σ cursor 3 (.normal out cursor) :=
    Exec.seqNormal bound (Exec.seqNormal pending test)
  refine ⟨out, run, ?_, by simp [out, comparisonWord], ?_, ?_, rfl⟩
  · simpa [Reaches] using run.compile_correct (rankArcLoopGuard base).toProgram 0
      (rankArcLoopGuard base).contains_toProgram
  · simp [out, s₂, s₁, Store.writeWord]
  · simpa [RankArcStackReady, out, s₂, s₁, Store.writeWord] using stack

#print axioms rankArcLoopGuard_steps

end BaselineAudit
