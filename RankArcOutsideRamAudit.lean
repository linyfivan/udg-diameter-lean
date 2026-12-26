module

public import RankArcFrameRamAudit
public import RankArcLoopGuardRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def skipRankArcOutside (frame stackBase : ℕ) : Stmt :=
  .seq (restoreRankArcFrame frame) (.seq (.prim (.wordConst 6 1)) (rankArcLoopGuard stackBase))

public theorem skipRankArcOutside_steps {w frame stackBase : ℕ}
    {pending : List (BitVec w × BitVec w)} {node inherited : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (saved : RankArcFrameMemory frame node (BitVec.ofNat w (stackBase + 2 * pending.length))
      inherited σ.memory)
    (cells : RankArcStackCells stackBase σ.memory pending)
    (fits : stackBase + 2 * pending.length < 2 ^ w) :
    ∃ out : Store w,
      Exec tape (skipRankArcOutside frame stackBase) σ cursor 8 (.normal out cursor) ∧
      Steps (machineStep (skipRankArcOutside frame stackBase).toProgram) tape (σ.at 0) cursor 8
        (out.at (skipRankArcOutside frame stackBase).size) cursor ∧
      RankArcStackReady stackBase pending out ∧ out.reg 6 = some (comparisonWord w true) ∧
      out.reg 7 = some (comparisonWord w !pending.isEmpty) ∧ out.memory = σ.memory := by
  obtain ⟨restored, restore, _, _, stackEnd, _, restoreMemory⟩ :=
    restoreRankArcFrame_steps (tape := tape) (cursor := cursor) saved
  let confirmed := restored.writeWord 6 1
  have oneFits : 1 < 2 ^ w := by
    have capacity := saved.capacity
    omega
  have succeed : Exec tape (.prim (.wordConst 6 1)) restored cursor 1 (.normal confirmed cursor) :=
    Exec.wordConst 6 oneFits
  have ready : RankArcStackReady stackBase pending confirmed := by
    refine ⟨?_, ?_⟩
    · simpa [confirmed, Store.writeWord] using stackEnd
    · simpa [confirmed, restoreMemory] using cells
  have result : confirmed.reg 6 = some (comparisonWord w true) := by
    simp [confirmed, comparisonWord]
  obtain ⟨out, check, _, pendingBit, keepResult, readyOut, checkMemory⟩ :=
    rankArcLoopGuard_steps (tape := tape) (cursor := cursor) true fits ready result
  have run : Exec tape (skipRankArcOutside frame stackBase) σ cursor 8 (.normal out cursor) :=
    Exec.seqNormal restore (Exec.seqNormal succeed check)
  refine ⟨out, run, ?_, readyOut, keepResult.trans result, ?_, checkMemory.trans restoreMemory⟩
  · simpa [Reaches] using run.compile_correct (skipRankArcOutside frame stackBase).toProgram 0
      (skipRankArcOutside frame stackBase).contains_toProgram
  · simpa only [Bool.and_true] using pendingBit

#print axioms skipRankArcOutside_steps

end BaselineAudit
