module

public import CellOffsetArcAudit
public import RedBlueArcRamAudit
import all GridSeedBfsAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def computeHalfUnitCell : Stmt :=
  .seq (.prim (.realConst 2 2))
    (.seq (.prim (.realBinary .mul 3 2 0))
      (.seq (.prim (.realUnary .floor 3 3))
        (.seq (.prim (.realBinary .mul 4 2 1)) (.prim (.realUnary .floor 4 4)))))

public theorem computeHalfUnitCell_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {p : ℝ × ℝ} (x : σ.reg 0 = some (.real p.1)) (y : σ.reg 1 = some (.real p.2)) :
    ∃ out, Exec tape computeHalfUnitCell σ cursor 5 (.normal out cursor) ∧
      Steps (machineStep computeHalfUnitCell.toProgram) tape (σ.at 0) cursor 5
        (out.at computeHalfUnitCell.size) cursor ∧
      out.reg 3 = some (.real ((halfUnitCell p).1 : ℝ)) ∧
      out.reg 4 = some (.real ((halfUnitCell p).2 : ℝ)) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧ out.memory = σ.memory := by
  let s1 := σ.writeRegisterValue 2 (.real 2)
  let s2 := s1.writeRegisterValue 3 (.real (2 * p.1))
  let s3 := s2.writeRegisterValue 3 (.real (⌊2 * p.1⌋ : ℝ))
  let s4 := s3.writeRegisterValue 4 (.real (2 * p.2))
  let out := s4.writeRegisterValue 4 (.real (⌊2 * p.2⌋ : ℝ))
  have c : Exec tape (.prim (.realConst 2 2)) σ cursor 1 (.normal s1 cursor) := by
    simpa [s1] using (Exec.realConstant (σ := σ) (tape := tape) (cursor := cursor) 2 2)
  have mx : Exec tape (.prim (.realBinary .mul 3 2 0)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.realBinaryValue .mul 3 2 0 (by simp [s1])
      (by simpa [s1, Store.writeRegisterValue] using x) rfl
  have fx : Exec tape (.prim (.realUnary .floor 3 3)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.realUnaryValue .floor 3 3 (by simp [s2]) rfl
  have my : Exec tape (.prim (.realBinary .mul 4 2 1)) s3 cursor 1 (.normal s4 cursor) := by
    apply Exec.realBinaryValue .mul 4 2 1 (a := 2) (b := p.2)
    · simp [s3, s2, s1, Store.writeRegisterValue]
    · simpa [s3, s2, s1, Store.writeRegisterValue] using y
    · rfl
  have fy : Exec tape (.prim (.realUnary .floor 4 4)) s4 cursor 1 (.normal out cursor) :=
    Exec.realUnaryValue .floor 4 4 (by simp [s4]) rfl
  have exec : Exec tape computeHalfUnitCell σ cursor 5 (.normal out cursor) :=
    Exec.seqNormal c (Exec.seqNormal mx (Exec.seqNormal fx (Exec.seqNormal my fy)))
  refine ⟨out, exec, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa [Reaches] using exec.compile_correct computeHalfUnitCell.toProgram 0 computeHalfUnitCell.contains_toProgram
  all_goals simp [out, s4, s3, s2, s1, Store.writeRegisterValue, halfUnitCell]

@[expose] public def projectCellOffset : Stmt :=
  .seq (.prim (.realBinary .mul 4 2 1))
    (.seq (.prim (.realBinary .mul 7 3 0))
      (.seq (.prim (.realBinary .sub 4 4 7))
        (.seq (.prim (.realBinary .mul 5 2 0))
          (.seq (.prim (.realBinary .mul 7 3 1))
            (.seq (.prim (.realBinary .add 5 5 7))
              (.seq (.prim (.realBinary .mul 6 2 2))
                (.seq (.prim (.realBinary .mul 7 3 3))
                  (.prim (.realBinary .add 6 6 7)))))))))

public theorem projectCellOffset_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {p : ℝ × ℝ} {i j : ℤ}
    (x : σ.reg 0 = some (.real p.1)) (y : σ.reg 1 = some (.real p.2))
    (a : σ.reg 2 = some (.real (i : ℝ))) (b : σ.reg 3 = some (.real (j : ℝ))) :
    ∃ out, Exec tape projectCellOffset σ cursor 9 (.normal out cursor) ∧
      Steps (machineStep projectCellOffset.toProgram) tape (σ.at 0) cursor 9
        (out.at projectCellOffset.size) cursor ∧
      out.reg 4 = some (.real (cellTransverse i j p)) ∧
      out.reg 5 = some (.real (cellForward i j p)) ∧
      out.reg 6 = some (.real ((i : ℝ)^2 + (j : ℝ)^2)) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  let s1 := σ.writeRegisterValue 4 (.real ((i : ℝ) * p.2))
  let s2 := s1.writeRegisterValue 7 (.real ((j : ℝ) * p.1))
  let s3 := s2.writeRegisterValue 4 (.real ((i : ℝ) * p.2 - (j : ℝ) * p.1))
  let s4 := s3.writeRegisterValue 5 (.real ((i : ℝ) * p.1))
  let s5 := s4.writeRegisterValue 7 (.real ((j : ℝ) * p.2))
  let s6 := s5.writeRegisterValue 5 (.real ((i : ℝ) * p.1 + (j : ℝ) * p.2))
  let s7 := s6.writeRegisterValue 6 (.real ((i : ℝ) * (i : ℝ)))
  let s8 := s7.writeRegisterValue 7 (.real ((j : ℝ) * (j : ℝ)))
  let out := s8.writeRegisterValue 6 (.real ((i : ℝ) * (i : ℝ) + (j : ℝ) * (j : ℝ)))
  have e1 : Exec tape (.prim (.realBinary .mul 4 2 1)) σ cursor 1 (.normal s1 cursor) :=
    Exec.realBinaryValue .mul 4 2 1 a y rfl
  have e2 : Exec tape (.prim (.realBinary .mul 7 3 0)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.realBinaryValue .mul 7 3 0 (by simpa [s1, Store.writeRegisterValue] using b)
      (by simpa [s1, Store.writeRegisterValue] using x) rfl
  have e3 : Exec tape (.prim (.realBinary .sub 4 4 7)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.realBinaryValue .sub 4 4 7
      (by simp [s2, s1, Store.writeRegisterValue]) (by simp [s2]) rfl
  have e4 : Exec tape (.prim (.realBinary .mul 5 2 0)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.realBinaryValue .mul 5 2 0
      (by simpa [s3, s2, s1, Store.writeRegisterValue] using a)
      (by simpa [s3, s2, s1, Store.writeRegisterValue] using x) rfl
  have e5 : Exec tape (.prim (.realBinary .mul 7 3 1)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.realBinaryValue .mul 7 3 1
      (by simpa [s4, s3, s2, s1, Store.writeRegisterValue] using b)
      (by simpa [s4, s3, s2, s1, Store.writeRegisterValue] using y) rfl
  have e6 : Exec tape (.prim (.realBinary .add 5 5 7)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.realBinaryValue .add 5 5 7
      (by simp [s5, s4, Store.writeRegisterValue]) (by simp [s5]) rfl
  have e7 : Exec tape (.prim (.realBinary .mul 6 2 2)) s6 cursor 1 (.normal s7 cursor) := by
    have reg : s6.reg 2 = some (.real (i : ℝ)) := by
      simpa [s6, s5, s4, s3, s2, s1, Store.writeRegisterValue] using a
    exact Exec.realBinaryValue .mul 6 2 2 reg reg rfl
  have e8 : Exec tape (.prim (.realBinary .mul 7 3 3)) s7 cursor 1 (.normal s8 cursor) := by
    have reg : s7.reg 3 = some (.real (j : ℝ)) := by
      simpa [s7, s6, s5, s4, s3, s2, s1, Store.writeRegisterValue] using b
    exact Exec.realBinaryValue .mul 7 3 3 reg reg rfl
  have e9 : Exec tape (.prim (.realBinary .add 6 6 7)) s8 cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .add 6 6 7
      (by simp [s8, s7, Store.writeRegisterValue]) (by simp [s8]) rfl
  have exec : Exec tape projectCellOffset σ cursor 9 (.normal out cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
      (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 e9)))))))
  refine ⟨out, exec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa [Reaches] using exec.compile_correct projectCellOffset.toProgram 0 projectCellOffset.contains_toProgram
  all_goals simp [out, s8, s7, s6, s5, s4, s3, s2, s1, Store.writeRegisterValue,
    cellTransverse, cellForward, pow_two]
  ring

#print axioms projectCellOffset_steps

#print axioms computeHalfUnitCell_steps

end BaselineAudit
