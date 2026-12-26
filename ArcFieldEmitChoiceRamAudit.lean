module

public import ArcFieldEmitFromSlotsRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def emitChosenArcFieldSegment (stopSlot leftX leftY rightX rightY : ℕ) : Stmt :=
  .ite 6 (emitArcFieldSegmentFromSlots stopSlot rightX rightY)
    (emitArcFieldSegmentFromSlots stopSlot leftX leftY)

public theorem emitChosenArcFieldSegment_steps
    {w endpoint center stopSlot leftX leftY rightX rightY : ℕ} {stop a b c e : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (useLeft : Bool)
    (endReg : σ.reg 0 = some (.word (BitVec.ofNat w endpoint)))
    (centerReg : σ.reg 1 = some (.word (BitVec.ofNat w center)))
    (flag : σ.reg 6 = some (comparisonWord w useLeft))
    (fits : ∀ s ∈ [stopSlot, leftX, leftY, rightX, rightY], s < 2 ^ w)
    (stopCell : σ.memory (BitVec.ofNat w stopSlot) = some (.real stop))
    (leftXCell : σ.memory (BitVec.ofNat w leftX) = some (.real a))
    (leftYCell : σ.memory (BitVec.ofNat w leftY) = some (.real b))
    (rightXCell : σ.memory (BitVec.ofNat w rightX) = some (.real c))
    (rightYCell : σ.memory (BitVec.ofNat w rightY) = some (.real e))
    (endpointFits : endpoint + 1 < 2 ^ w) (centerFits : center + 2 < 2 ^ w) :
    let stmt := emitChosenArcFieldSegment stopSlot leftX leftY rightX rightY
    let cost := if useLeft then 14 else 15
    ∃ out, Exec tape stmt σ cursor cost (.normal out cursor) ∧
      Steps (machineStep stmt.toProgram) tape (σ.at 0) cursor cost (out.at stmt.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + 1))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 2))) ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (center + 1) then some (.real (if useLeft then b else e))
        else if address = BitVec.ofNat w center then some (.real (if useLeft then a else c))
        else if address = BitVec.ofNat w endpoint then some (.real stop) else σ.memory address) := by
  have oneFits : 1 < 2 ^ w := by omega
  have one : (1 : BitVec w) ≠ 0 := by
    intro equal
    have := congrArg BitVec.toNat equal
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits] at this
  let stmt := emitChosenArcFieldSegment stopSlot leftX leftY rightX rightY
  have compile {out : Store w} {cost : ℕ} (run : Exec tape stmt σ cursor cost (.normal out cursor)) :
      Steps (machineStep stmt.toProgram) tape (σ.at 0) cursor cost (out.at stmt.size) cursor := by
    simpa [Reaches] using run.compile_correct stmt.toProgram 0 stmt.contains_toProgram
  cases useLeft
  · obtain ⟨out, write, _, nextEnd, nextCenter, memory⟩ :=
      emitArcFieldSegmentFromSlots_steps (tape := tape) (cursor := cursor) endReg centerReg
        (fits stopSlot (by simp)) (fits rightX (by simp)) (fits rightY (by simp))
        stopCell rightXCell rightYCell endpointFits centerFits
    have run : Exec tape stmt σ cursor 15 (.normal out cursor) := Exec.iteZeroNormal flag write
    exact ⟨out, run, compile run, nextEnd, nextCenter, memory⟩
  · obtain ⟨out, write, _, nextEnd, nextCenter, memory⟩ :=
      emitArcFieldSegmentFromSlots_steps (tape := tape) (cursor := cursor) endReg centerReg
        (fits stopSlot (by simp)) (fits leftX (by simp)) (fits leftY (by simp))
        stopCell leftXCell leftYCell endpointFits centerFits
    have run : Exec tape stmt σ cursor 14 (.normal out cursor) := Exec.iteNonzero flag one write
    exact ⟨out, run, compile run, nextEnd, nextCenter, memory⟩

#print axioms emitChosenArcFieldSegment_steps

end BaselineAudit
