module

public import ArcFieldDescriptorRamAudit
public import OptionalArcFieldHitRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def queryArcFieldAtDescriptor (header xSlot ySlot : ℕ) : Stmt :=
  .seq (prepareArcFieldDescriptor header xSlot) (queryOptionalArcField header ySlot)

public theorem queryArcFieldAtDescriptor_steps
    {w header xSlot ySlot descriptor centerBase endBase : ℕ}
    {R lo hi x y : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (layout : ArcFieldDescriptorMemory descriptor (arcFieldPieceCount field) endBase centerBase σ.memory)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w descriptor)))
    (headerFits : header + 1 < 2 ^ w) (xFits : xSlot < 2 ^ w) (yFits : ySlot < 2 ^ w)
    (xCell : σ.memory (BitVec.ofNat w xSlot) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w ySlot) = some (.real y))
    (radius : σ.memory (BitVec.ofNat w header) = some (.real R))
    (yFresh : ySlot ≠ header + 1)
    (endFresh : header + 1 ∉ Ico endBase (endBase + arcFieldPieceCount field))
    (centerFresh : header + 1 ∉ Ico centerBase (centerBase + 2 * arcFieldPieceCount field))
    (arrays : match field with
      | none => True
      | some pieces =>
        RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length σ.memory ∧
        RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2) σ.memory) :
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (queryArcFieldAtDescriptor header xSlot ySlot) σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (queryArcFieldAtDescriptor header xSlot ySlot).toProgram)
        tape (σ.at 0) cursor steps (out.at (queryArcFieldAtDescriptor header xSlot ySlot).size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide (target x ≤ (y : WithTop ℝ)))) ∧
      out.memory = (fun address ↦ if address = BitVec.ofNat w (header + 1)
        then some (.word (BitVec.ofNat w centerBase)) else σ.memory address) ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount field + 1) + 40 := by
  obtain ⟨prepared, prep, _, regs, _, written⟩ :=
    prepareArcFieldDescriptor_steps (tape := tape) (cursor := cursor)
      layout pointer xFits xCell headerFits
  have preserved (address : ℕ) (fits : address < 2 ^ w) (fresh : address ≠ header + 1) :
      prepared.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address) := by
    rw [written]
    dsimp only
    rw [ite_eq_right]
    intro equality
    apply fresh
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt headerFits]
      using congrArg BitVec.toNat equality
  have memory : OptionalArcFieldMemory header centerBase endBase R field prepared.memory := by
    cases field with
    | none => trivial
    | some pieces =>
      obtain ⟨ends, centers⟩ := arrays
      have endCapacity := ends.capacity
      have centerCapacity := centers.capacity
      simp only [arcFieldPieceCount] at endFresh centerFresh
      have outsideEnds (address : ℕ) (lower : endBase ≤ address)
          (upper : address < endBase + pieces.length) : address ≠ header + 1 := by
        rintro rfl
        exact endFresh ⟨lower, upper⟩
      have outsideCenters (address : ℕ) (lower : centerBase ≤ address)
          (upper : address < centerBase + 2 * pieces.length) : address ≠ header + 1 := by
        rintro rfl
        exact centerFresh ⟨lower, upper⟩
      refine ⟨⟨endCapacity, ?_⟩, ⟨centerCapacity, ?_, ?_⟩, ⟨headerFits, ?_, ?_⟩⟩
      · intro i hi
        rw [preserved _ (by omega) (outsideEnds _ (by omega) (by omega))]
        exact ends.cells i hi
      · intro i
        have hi := i.isLt
        rw [preserved _ (by omega) (outsideCenters _ (by omega) (by omega))]
        exact centers.xCells i
      · intro i
        have hi := i.isLt
        rw [preserved _ (by omega) (outsideCenters _ (by omega) (by omega))]
        exact centers.yCells i
      · rwa [preserved _ (by omega) (by omega)]
      · simp [written]
  have oneFits : 1 < 2 ^ w := by
    have capacity := layout.capacity
    omega
  obtain ⟨k, out, hitRun, _, result, unchanged, bound⟩ :=
    queryOptionalArcField_steps (tape := tape) (cursor := cursor) field represents positive point
      memory regs yFits oneFits ((preserved _ yFits yFresh).trans yCell)
  have run : Exec tape (queryArcFieldAtDescriptor header xSlot ySlot) σ cursor (11 + k)
      (.normal out cursor) := Exec.seqNormal prep hitRun
  refine ⟨_, out, run, ?_, result, unchanged.trans written, by omega⟩
  simpa [Reaches] using run.compile_correct (queryArcFieldAtDescriptor header xSlot ySlot).toProgram 0
    (queryArcFieldAtDescriptor header xSlot ySlot).contains_toProgram

#print axioms queryArcFieldAtDescriptor_steps

end BaselineAudit
