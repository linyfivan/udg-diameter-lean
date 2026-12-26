module

public import GridTypeAudit
public import RedBlueArcRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def computeCellResidues : Stmt :=
  .seq (.prim (.realConst 2 6))
    (.seq (.prim (.realBinary .div 4 0 2))
      (.seq (.prim (.realUnary .floor 4 4))
        (.seq (.prim (.realBinary .mul 4 2 4))
          (.seq (.prim (.realBinary .sub 4 0 4))
            (.seq (.prim (.realBinary .div 5 1 2))
              (.seq (.prim (.realUnary .floor 5 5))
                (.seq (.prim (.realBinary .mul 5 2 5))
                  (.prim (.realBinary .sub 5 1 5)))))))))

public theorem computeCellResidues_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (cell : ℤ × ℤ) (x : σ.reg 0 = some (.real (cell.1 : ℝ)))
    (y : σ.reg 1 = some (.real (cell.2 : ℝ))) :
    ∃ out, Exec tape computeCellResidues σ cursor 9 (.normal out cursor) ∧
      Steps (machineStep computeCellResidues.toProgram) tape (σ.at 0) cursor 9
        (out.at computeCellResidues.size) cursor ∧
      out.reg 4 = some (.real ((halfUnitCellType cell).1 : ℝ)) ∧
      out.reg 5 = some (.real ((halfUnitCellType cell).2 : ℝ)) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧ out.memory = σ.memory := by
  let a : ℝ := cell.1
  let b : ℝ := cell.2
  let fa : ℝ := (⌊a / 6⌋ : ℤ)
  let fb : ℝ := (⌊b / 6⌋ : ℤ)
  let s1 := σ.writeRegisterValue 2 (.real 6)
  let s2 := s1.writeRegisterValue 4 (.real (a / 6))
  let s3 := s2.writeRegisterValue 4 (.real fa)
  let s4 := s3.writeRegisterValue 4 (.real (6 * fa))
  let s5 := s4.writeRegisterValue 4 (.real (a - 6 * fa))
  let s6 := s5.writeRegisterValue 5 (.real (b / 6))
  let s7 := s6.writeRegisterValue 5 (.real fb)
  let s8 := s7.writeRegisterValue 5 (.real (6 * fb))
  let out := s8.writeRegisterValue 5 (.real (b - 6 * fb))
  have e1 : Exec tape (.prim (.realConst 2 6)) σ cursor 1 (.normal s1 cursor) := by
    simpa [s1] using (Exec.realConstant (σ := σ) (tape := tape) (cursor := cursor) 2 6)
  have e2 : Exec tape (.prim (.realBinary .div 4 0 2)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.realBinaryValue .div 4 0 2 (a := a) (b := 6) (by simpa [s1, Store.writeRegisterValue] using x)
      (by simp [s1]) (by norm_num [evalRealBinary])
  have e3 : Exec tape (.prim (.realUnary .floor 4 4)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.realUnaryValue .floor 4 4 (by simp [s2]) rfl
  have e4 : Exec tape (.prim (.realBinary .mul 4 2 4)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.realBinaryValue .mul 4 2 4 (by simp [s3, s2, s1, Store.writeRegisterValue]) (by simp [s3]) rfl
  have e5 : Exec tape (.prim (.realBinary .sub 4 0 4)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.realBinaryValue .sub 4 0 4 (by simpa [s4, s3, s2, s1, Store.writeRegisterValue] using x)
      (by simp [s4]) rfl
  have e6 : Exec tape (.prim (.realBinary .div 5 1 2)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.realBinaryValue .div 5 1 2 (a := b) (b := 6) (by simpa [s5, s4, s3, s2, s1, Store.writeRegisterValue] using y)
      (by simp [s5, s4, s3, s2, s1, Store.writeRegisterValue]) (by norm_num [evalRealBinary])
  have e7 : Exec tape (.prim (.realUnary .floor 5 5)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.realUnaryValue .floor 5 5 (by simp [s6]) rfl
  have e8 : Exec tape (.prim (.realBinary .mul 5 2 5)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.realBinaryValue .mul 5 2 5
      (by simp [s7, s6, s5, s4, s3, s2, s1, Store.writeRegisterValue]) (by simp [s7]) rfl
  have e9 : Exec tape (.prim (.realBinary .sub 5 1 5)) s8 cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .sub 5 1 5
      (by simpa [s8, s7, s6, s5, s4, s3, s2, s1, Store.writeRegisterValue] using y)
      (by simp [s8]) rfl
  have exec : Exec tape computeCellResidues σ cursor 9 (.normal out cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
      (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 e9)))))))
  refine ⟨out, exec, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa [Reaches] using exec.compile_correct computeCellResidues.toProgram 0 computeCellResidues.contains_toProgram
  · simpa [out, s8, s7, s6, s5, Store.writeRegisterValue, a, fa, halfUnitCellType] using
      halfUnitCellType_realResidue cell.1
  · simpa [out, b, fb, halfUnitCellType] using halfUnitCellType_realResidue cell.2
  · simp [out, s8, s7, s6, s5, s4, s3, s2, s1, Store.writeRegisterValue]
  · simp [out, s8, s7, s6, s5, s4, s3, s2, s1, Store.writeRegisterValue]

#print axioms computeCellResidues_steps

end BaselineAudit
