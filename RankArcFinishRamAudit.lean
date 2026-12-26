module

public import RankArcQueryBitAudit
public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def finishRankArcField (avoid : Bool) (inheritedSlot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 4 inheritedSlot))
    (.seq (.prim (.load .word 7 4))
      (if avoid then
        .seq (.prim (.wordBinary .or 6 6 7))
          (.seq (.prim (.wordConst 5 1)) (.prim (.wordBinary .xor 6 6 5)))
      else .prim (.wordBinary .or 6 6 7)))

private theorem rankArcOr_eval (w : ℕ) (a b : Bool) :
    evalWordBinary .or (comparisonWord w a) (comparisonWord w b) =
      some (comparisonWord w (a || b)) := by
  cases a <;> cases b <;> simp [comparisonWord, evalWordBinary]

private theorem rankArcNot_eval (w : ℕ) (a : Bool) :
    evalWordBinary .xor (comparisonWord w a) (.word 1) = some (comparisonWord w (!a)) := by
  cases a <;> simp [comparisonWord, evalWordBinary]

public theorem finishRankArcField_steps {w inheritedSlot : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (avoid inheritedHit fieldHit : Bool)
    (fits : inheritedSlot < 2 ^ w) (one : 1 < 2 ^ w)
    (state : σ.reg 6 = some (comparisonWord w fieldHit))
    (ancestor : σ.memory (BitVec.ofNat w inheritedSlot) = some (comparisonWord w inheritedHit)) :
    let steps := if avoid then 5 else 3
    ∃ out, Exec tape (finishRankArcField avoid inheritedSlot) σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (finishRankArcField avoid inheritedSlot).toProgram) tape (σ.at 0) cursor
        steps (out.at (finishRankArcField avoid inheritedSlot).size) cursor ∧
      out.reg 6 = some (comparisonWord w (rankArcFinishCheck avoid inheritedHit fieldHit)) ∧
      out.memory = σ.memory := by
  let address := BitVec.ofNat w inheritedSlot
  let s1 := σ.writeWord 4 address
  let s2 := s1.writeWord 7 (if inheritedHit then 1 else 0)
  let s3 := s2.writeWord 6 (if fieldHit || inheritedHit then 1 else 0)
  have c : Exec tape (.prim (.wordConst 4 inheritedSlot)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 4 fits
  have read : Exec tape (.prim (.load .word 7 4)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadWord 7 4 (addr := address) (by simp [s1]) (by simpa [s1, address, comparisonWord] using ancestor)
  have joined : Exec tape (.prim (.wordBinary .or 6 6 7)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .or 6 6 7 (by simpa [s2, s1, Store.writeWord] using (show σ.reg 6 = some (.word (if fieldHit then 1 else 0)) by simpa [comparisonWord] using state))
      (by simp [s2]) (rankArcOr_eval w fieldHit inheritedHit)
  cases avoid
  · have run : Exec tape (finishRankArcField false inheritedSlot) σ cursor 3 (.normal s3 cursor) :=
      Exec.seqNormal c (Exec.seqNormal read joined)
    refine ⟨s3, run, ?_, by simp [s3, rankArcFinishCheck, comparisonWord, Bool.or_comm], rfl⟩
    simpa [Reaches] using run.compile_correct (finishRankArcField false inheritedSlot).toProgram 0
      (finishRankArcField false inheritedSlot).contains_toProgram
  · let s4 := s3.writeWord 5 1
    let out := s4.writeWord 6 (if !(fieldHit || inheritedHit) then 1 else 0)
    have constant : Exec tape (.prim (.wordConst 5 1)) s3 cursor 1 (.normal s4 cursor) :=
      Exec.wordConst 5 one
    have negate : Exec tape (.prim (.wordBinary .xor 6 6 5)) s4 cursor 1 (.normal out cursor) :=
      Exec.wordBinary .xor 6 6 5 (by simp [s4, s3, Store.writeWord])
        (by simp [s4]) (rankArcNot_eval w (fieldHit || inheritedHit))
    have run : Exec tape (finishRankArcField true inheritedSlot) σ cursor 5 (.normal out cursor) :=
      Exec.seqNormal c (Exec.seqNormal read (Exec.seqNormal joined (Exec.seqNormal constant negate)))
    refine ⟨out, run, ?_, by simp [out, rankArcFinishCheck, comparisonWord, Bool.or_comm], rfl⟩
    simpa [Reaches] using run.compile_correct (finishRankArcField true inheritedSlot).toProgram 0
      (finishRankArcField true inheritedSlot).contains_toProgram

#print axioms finishRankArcField_steps

end BaselineAudit
