module

public import ArcFieldEmitRamAudit

namespace BaselineAudit

open UDG.Ram

private theorem loadArcEmitReal_exec {w slot : ℕ} {value : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (dst : Register) (fits : slot < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w slot) = some (.real value)) :
    let out := (σ.writeWord 6 (BitVec.ofNat w slot)).writeRegisterValue dst (.real value)
    Exec tape (.seq (.prim (.wordConst 6 slot)) (.prim (.load .real dst 6))) σ cursor 2
      (.normal out cursor) := by
  let addressed := σ.writeWord 6 (BitVec.ofNat w slot)
  have select : Exec tape (.prim (.wordConst 6 slot)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordConst 6 fits
  have load : Exec tape (.prim (.load .real dst 6)) addressed cursor 1
      (.normal (addressed.writeRegisterValue dst (.real value)) cursor) :=
    Exec.loadRealValue dst 6 (addr := BitVec.ofNat w slot) (by simp [addressed]) cell
  exact Exec.seqNormal select load

@[expose] public def emitArcFieldSegmentFromSlots (stopSlot xSlot ySlot : ℕ) : Stmt :=
  .seq (.seq (.prim (.wordConst 6 stopSlot)) (.prim (.load .real 2 6)))
    (.seq (.seq (.prim (.wordConst 6 xSlot)) (.prim (.load .real 3 6)))
      (.seq (.seq (.prim (.wordConst 6 ySlot)) (.prim (.load .real 4 6)))
        (.seq (.prim (.wordConst 5 1)) emitArcFieldSegment)))

public theorem emitArcFieldSegmentFromSlots_steps
    {w endpoint center stopSlot xSlot ySlot : ℕ} {stop a b : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (endReg : σ.reg 0 = some (.word (BitVec.ofNat w endpoint)))
    (centerReg : σ.reg 1 = some (.word (BitVec.ofNat w center)))
    (stopFits : stopSlot < 2 ^ w) (xFits : xSlot < 2 ^ w) (yFits : ySlot < 2 ^ w)
    (stopCell : σ.memory (BitVec.ofNat w stopSlot) = some (.real stop))
    (xCell : σ.memory (BitVec.ofNat w xSlot) = some (.real a))
    (yCell : σ.memory (BitVec.ofNat w ySlot) = some (.real b))
    (endpointFits : endpoint + 1 < 2 ^ w) (centerFits : center + 2 < 2 ^ w) :
    ∃ out, Exec tape (emitArcFieldSegmentFromSlots stopSlot xSlot ySlot) σ cursor 13 (.normal out cursor) ∧
      Steps (machineStep (emitArcFieldSegmentFromSlots stopSlot xSlot ySlot).toProgram)
        tape (σ.at 0) cursor 13 (out.at (emitArcFieldSegmentFromSlots stopSlot xSlot ySlot).size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + 1))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 2))) ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (center + 1) then some (.real b)
        else if address = BitVec.ofNat w center then some (.real a)
        else if address = BitVec.ofNat w endpoint then some (.real stop) else σ.memory address) := by
  let loadedStop := (σ.writeWord 6 (BitVec.ofNat w stopSlot)).writeRegisterValue 2 (.real stop)
  let loadedX := (loadedStop.writeWord 6 (BitVec.ofNat w xSlot)).writeRegisterValue 3 (.real a)
  let loadedY := (loadedX.writeWord 6 (BitVec.ofNat w ySlot)).writeRegisterValue 4 (.real b)
  let ready := loadedY.writeWord 5 1
  have loadStop : Exec tape (.seq (.prim (.wordConst 6 stopSlot)) (.prim (.load .real 2 6))) σ cursor 2
      (.normal loadedStop cursor) :=
    loadArcEmitReal_exec 2 stopFits stopCell
  have loadX : Exec tape (.seq (.prim (.wordConst 6 xSlot)) (.prim (.load .real 3 6))) loadedStop cursor 2
      (.normal loadedX cursor) :=
    loadArcEmitReal_exec 3 xFits xCell
  have loadY : Exec tape (.seq (.prim (.wordConst 6 ySlot)) (.prim (.load .real 4 6))) loadedX cursor 2
      (.normal loadedY cursor) :=
    loadArcEmitReal_exec 4 yFits yCell
  have one : Exec tape (.prim (.wordConst 5 1)) loadedY cursor 1 (.normal ready cursor) :=
    Exec.wordConst 5 (by omega)
  obtain ⟨out, emit, _, nextEnd, nextCenter, _, _, mem, _⟩ :=
    emitArcFieldSegment_steps (tape := tape) (cursor := cursor) (σ := ready) (stop := stop) (a := a) (b := b)
      (by simpa [ready, loadedY, loadedX, loadedStop, Store.writeRegisterValue, Store.writeWord] using endReg)
      (by simpa [ready, loadedY, loadedX, loadedStop, Store.writeRegisterValue, Store.writeWord] using centerReg)
      (by simp [ready, loadedY, loadedX, loadedStop, Store.writeRegisterValue, Store.writeWord])
      (by simp [ready, loadedY, loadedX, Store.writeRegisterValue, Store.writeWord])
      (by simp [ready, loadedY, Store.writeRegisterValue, Store.writeWord])
      (by simp [ready]) endpointFits centerFits
  have run : Exec tape (emitArcFieldSegmentFromSlots stopSlot xSlot ySlot) σ cursor 13
      (.normal out cursor) :=
    Exec.seqNormal loadStop (Exec.seqNormal loadX (Exec.seqNormal loadY (Exec.seqNormal one emit)))
  refine ⟨out, run, ?_, nextEnd, nextCenter, mem⟩
  simpa [Reaches] using run.compile_correct (emitArcFieldSegmentFromSlots stopSlot xSlot ySlot).toProgram 0
    (emitArcFieldSegmentFromSlots stopSlot xSlot ySlot).contains_toProgram

#print axioms emitArcFieldSegmentFromSlots_steps

end BaselineAudit
