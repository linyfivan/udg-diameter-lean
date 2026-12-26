module

public import RankArcRangeLazyAudit
public import RedBlueArcRamAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def arcFieldHitFromHeight : Stmt :=
  .ite 6 (.prim (.wordBinary .or 6 6 6)) (.prim (.realBinary .le 6 7 5))

public theorem arcFieldHitFromHeight_steps {w : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (field : Option ℝ) (query : ℝ)
    (fits : 1 < 2 ^ w)
    (tag : σ.reg 6 = some (comparisonWord w field.isSome))
    (height : ∀ h, field = some h → σ.reg 7 = some (.real h))
    (input : ∀ h, field = some h → σ.reg 5 = some (.real query)) :
    ∃ (k : ℕ) (out : Store w), Exec tape arcFieldHitFromHeight σ cursor k (.normal out cursor) ∧
      Steps (machineStep arcFieldHitFromHeight.toProgram) tape (σ.at 0) cursor k
        (out.at arcFieldHitFromHeight.size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide ((field.map (fun h ↦ (h : WithTop ℝ))).getD ⊤ ≤
        (query : WithTop ℝ)))) ∧ out.memory = σ.memory ∧ k ≤ 3 := by
  cases field with
  | none =>
    have zero : σ.reg 6 = some (.word 0) := tag
    let out := σ.writeWord 6 0
    have body : Exec tape (.prim (.wordBinary .or 6 6 6)) σ cursor 1 (.normal out cursor) :=
      Exec.wordBinary .or 6 6 6 zero zero (by simp [evalWordBinary])
    have run : Exec tape arcFieldHitFromHeight σ cursor 3 (.normal out cursor) :=
      Exec.iteZeroNormal zero body
    refine ⟨3, out, run, ?_, ?_, rfl, le_rfl⟩
    · simpa [Reaches] using run.compile_correct arcFieldHitFromHeight.toProgram 0 arcFieldHitFromHeight.contains_toProgram
    · simp [out, comparisonWord]
  | some h =>
    have one : σ.reg 6 = some (.word 1) := tag
    have nonzero : (1 : BitVec w) ≠ 0 := encoded_nonzero fits (by decide : (1 : ℕ) ≠ 0)
    let out := σ.writeRegisterValue 6 (comparisonWord w (decide (h ≤ query)))
    have body : Exec tape (.prim (.realBinary .le 6 7 5)) σ cursor 1 (.normal out cursor) :=
      Exec.realBinaryValue .le 6 7 5 (height h rfl) (input h rfl) rfl
    have run : Exec tape arcFieldHitFromHeight σ cursor 2 (.normal out cursor) :=
      Exec.iteNonzero one nonzero body
    refine ⟨2, out, run, ?_, ?_, rfl, by decide⟩
    · simpa [Reaches] using run.compile_correct arcFieldHitFromHeight.toProgram 0 arcFieldHitFromHeight.contains_toProgram
    · simp [out]

#print axioms arcFieldHitFromHeight_steps

end BaselineAudit
