module

public import ArcFieldEmitFromSlotsRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def emitTwoArcFieldSegments (firstStop firstX firstY secondStop secondX secondY : ℕ) : Stmt :=
  .seq (emitArcFieldSegmentFromSlots firstStop firstX firstY)
    (emitArcFieldSegmentFromSlots secondStop secondX secondY)

public theorem emitTwoArcFieldSegments_steps
    {w endpoint center firstStop firstX firstY secondStop secondX secondY : ℕ}
    {stop₁ a₁ b₁ stop₂ a₂ b₂ : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (endReg : σ.reg 0 = some (.word (BitVec.ofNat w endpoint)))
    (centerReg : σ.reg 1 = some (.word (BitVec.ofNat w center)))
    (fitSlots : ∀ s ∈ [firstStop, firstX, firstY, secondStop, secondX, secondY], s < 2 ^ w)
    (firstStopCell : σ.memory (BitVec.ofNat w firstStop) = some (.real stop₁))
    (firstXCell : σ.memory (BitVec.ofNat w firstX) = some (.real a₁))
    (firstYCell : σ.memory (BitVec.ofNat w firstY) = some (.real b₁))
    (secondStopCell : σ.memory (BitVec.ofNat w secondStop) = some (.real stop₂))
    (secondXCell : σ.memory (BitVec.ofNat w secondX) = some (.real a₂))
    (secondYCell : σ.memory (BitVec.ofNat w secondY) = some (.real b₂))
    (live : ∀ s ∈ [secondStop, secondX, secondY], s ∉ ({endpoint, center, center + 1} : Set ℕ))
    (endpointFits : endpoint + 2 < 2 ^ w) (centerFits : center + 4 < 2 ^ w) :
    ∃ out, Exec tape (emitTwoArcFieldSegments firstStop firstX firstY secondStop secondX secondY)
        σ cursor 26 (.normal out cursor) ∧
      Steps (machineStep (emitTwoArcFieldSegments firstStop firstX firstY secondStop secondX secondY).toProgram)
        tape (σ.at 0) cursor 26 (out.at (emitTwoArcFieldSegments firstStop firstX firstY secondStop secondX secondY).size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + 2))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 4))) ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (center + 3) then some (.real b₂)
        else if address = BitVec.ofNat w (center + 2) then some (.real a₂)
        else if address = BitVec.ofNat w (endpoint + 1) then some (.real stop₂)
        else if address = BitVec.ofNat w (center + 1) then some (.real b₁)
        else if address = BitVec.ofNat w center then some (.real a₁)
        else if address = BitVec.ofNat w endpoint then some (.real stop₁)
        else σ.memory address) := by
  obtain ⟨middle, first, _, nextEnd, nextCenter, firstWrite⟩ :=
    emitArcFieldSegmentFromSlots_steps (tape := tape) (cursor := cursor) endReg centerReg
      (fitSlots firstStop (by simp)) (fitSlots firstX (by simp)) (fitSlots firstY (by simp))
      firstStopCell firstXCell firstYCell (by omega) (by omega)
  have noAlias {s t : ℕ} (sf : s < 2 ^ w) (tf : t < 2 ^ w) (ne : s ≠ t) :
      BitVec.ofNat w s ≠ BitVec.ofNat w t := by
    intro eq
    apply ne
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt sf, Nat.mod_eq_of_lt tf] using congrArg BitVec.toNat eq
  have preserved (s : ℕ) (fits : s < 2 ^ w) (member : s ∈ [secondStop, secondX, secondY]) :
      middle.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    have fresh := live s member
    have notEnd : s ≠ endpoint := fun eq ↦ fresh (by simp [eq])
    have notX : s ≠ center := fun eq ↦ fresh (by simp [eq])
    have notY : s ≠ center + 1 := fun eq ↦ fresh (by simp [eq])
    simp [firstWrite, noAlias fits (by omega : endpoint < 2 ^ w) notEnd,
      noAlias fits (by omega : center < 2 ^ w) notX,
      noAlias fits (by omega : center + 1 < 2 ^ w) notY]
  have secondStopFit := fitSlots secondStop (by simp)
  have secondXFit := fitSlots secondX (by simp)
  have secondYFit := fitSlots secondY (by simp)
  obtain ⟨out, second, _, endResult, centerResult, secondWrite⟩ :=
    emitArcFieldSegmentFromSlots_steps (tape := tape) (cursor := cursor) nextEnd nextCenter
      secondStopFit secondXFit secondYFit ((preserved secondStop secondStopFit (by simp)).trans secondStopCell)
      ((preserved secondX secondXFit (by simp)).trans secondXCell)
      ((preserved secondY secondYFit (by simp)).trans secondYCell) (by omega) (by omega)
  have run : Exec tape (emitTwoArcFieldSegments firstStop firstX firstY secondStop secondX secondY) σ cursor 26
      (.normal out cursor) := Exec.seqNormal first second
  refine ⟨out, run, ?_, endResult, centerResult, ?_⟩
  · simpa [Reaches] using run.compile_correct
      (emitTwoArcFieldSegments firstStop firstX firstY secondStop secondX secondY).toProgram 0
      (emitTwoArcFieldSegments firstStop firstX firstY secondStop secondX secondY).contains_toProgram
  · rw [secondWrite, firstWrite]

#print axioms emitTwoArcFieldSegments_steps

end BaselineAudit
