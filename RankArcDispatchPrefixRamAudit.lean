module

public import RankArcFrameRamAudit
public import RankArcChildrenHeaderRamAudit
public import RankArcTerminalFlagRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareRankArcDispatch (frame : ℕ) : Stmt :=
  .seq (loadRankArcControl 4 4 frame)
    (.seq loadRankArcChildrenHeader rankArcTerminalFlag)

public theorem prepareRankArcDispatch_steps
    {w frame node count vectorBase : ℕ} {stackEnd inherited : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (contained : Bool)
    (saved : RankArcFrameMemory frame (BitVec.ofNat w node) stackEnd inherited σ.memory)
    (children : RankArcChildrenHeaderMemory node count vectorBase σ.memory)
    (wholeReg : σ.reg 7 = some (comparisonWord w contained)) :
    ∃ out, Exec tape (prepareRankArcDispatch frame) σ cursor 11 (.normal out cursor) ∧
      Steps (machineStep (prepareRankArcDispatch frame).toProgram) tape (σ.at 0) cursor 11
        (out.at (prepareRankArcDispatch frame).size) cursor ∧
      out.reg 4 = some (.word (BitVec.ofNat w node)) ∧
      out.reg 7 = some (comparisonWord w (contained || decide (count = 0))) ∧
      out.memory = σ.memory := by
  have fits := saved.capacity
  obtain ⟨addressed, load, pointer, mem, regs⟩ :=
    loadRankArcControl_exec (tape := tape) (cursor := cursor) 4 4 (by omega) saved.nodeCell
  obtain ⟨headed, setHeader, _, countReg, _, _, _, pointerReg, _, _, keepWhole, headerMem, _⟩ :=
    loadRankArcChildrenHeader_steps (tape := tape) (cursor := cursor) (node := node)
      (by rwa [mem]) pointer
  obtain ⟨out, flag, _, terminal, flagMem, flagRegs⟩ :=
    rankArcTerminalFlag_steps (tape := tape) (cursor := cursor) contained children.countFits countReg
      (keepWhole.trans ((regs 7 (by decide) (by decide)).trans wholeReg))
  have run : Exec tape (prepareRankArcDispatch frame) σ cursor 11 (.normal out cursor) :=
    Exec.seqNormal load (Exec.seqNormal setHeader flag)
  refine ⟨out, run, ?_, (flagRegs 4 (by decide) (by decide)).trans (pointerReg.trans pointer),
    terminal, flagMem.trans (headerMem.trans mem)⟩
  simpa [Reaches] using run.compile_correct (prepareRankArcDispatch frame).toProgram 0
    (prepareRankArcDispatch frame).contains_toProgram

#print axioms prepareRankArcDispatch_steps

end BaselineAudit
