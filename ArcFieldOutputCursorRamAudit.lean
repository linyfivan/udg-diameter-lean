module

public import RankArcControlSlotRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def loadArcFieldOutputCursors (endSlot centerSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 endSlot) (loadRankArcControl 1 7 centerSlot)

public theorem loadArcFieldOutputCursors_steps {w endSlot centerSlot endpoint center : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (endFits : endSlot < 2 ^ w) (centerFits : centerSlot < 2 ^ w)
    (endpointCell : σ.memory (BitVec.ofNat w endSlot) = some (.word (BitVec.ofNat w endpoint)))
    (centerCell : σ.memory (BitVec.ofNat w centerSlot) = some (.word (BitVec.ofNat w center))) :
    let stmt := loadArcFieldOutputCursors endSlot centerSlot
    ∃ out, Exec tape stmt σ cursor 4 (.normal out cursor) ∧
      Steps (machineStep stmt.toProgram) tape (σ.at 0) cursor 4 (out.at stmt.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w endpoint)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w center)) ∧
      out.reg 6 = σ.reg 6 ∧ out.memory = σ.memory := by
  obtain ⟨loadedEnd, first, endpointReg, oldMemory, oldRegs⟩ :=
    loadRankArcControl_exec (tape := tape) (cursor := cursor) 0 7 endFits endpointCell
  obtain ⟨out, second, centerReg, newMemory, newRegs⟩ :=
    loadRankArcControl_exec (σ := loadedEnd) (tape := tape) (cursor := cursor) 1 7
      centerFits (by rwa [oldMemory])
  let stmt := loadArcFieldOutputCursors endSlot centerSlot
  have run : Exec tape stmt σ cursor 4 (.normal out cursor) := Exec.seqNormal first second
  refine ⟨out, run, ?_, (newRegs 0 (by decide) (by decide)).trans endpointReg, centerReg,
    (newRegs 6 (by decide) (by decide)).trans (oldRegs 6 (by decide) (by decide)),
    newMemory.trans oldMemory⟩
  simpa [Reaches] using run.compile_correct stmt.toProgram 0 stmt.contains_toProgram

#print axioms loadArcFieldOutputCursors_steps

end BaselineAudit
