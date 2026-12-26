module

public import ArcFieldDescriptorQueryRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def rankArcPackedFieldAddresses (descriptor count endBase centerBase : ℕ) : Set ℕ :=
  Ico descriptor (descriptor + 3) ∪ Ico endBase (endBase + count) ∪
    Ico centerBase (centerBase + 2 * count)

public structure RankArcPackedFieldMemory {w : ℕ} (descriptor endBase centerBase : ℕ)
    (field : Option (List (ℝ × (ℝ × ℝ)))) (memory : BitVec w → Option (Value w)) : Prop where
  descriptorCells : ArcFieldDescriptorMemory descriptor (arcFieldPieceCount field)
    endBase centerBase memory
  arrays : match field with
    | none => True
    | some pieces =>
      RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length memory ∧
      RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2) memory

public theorem RankArcPackedFieldMemory.congr {w descriptor endBase centerBase : ℕ}
    {field : Option (List (ℝ × (ℝ × ℝ)))} {old new : BitVec w → Option (Value w)}
    (layout : RankArcPackedFieldMemory descriptor endBase centerBase field old)
    (preserved : ∀ a ∈ rankArcPackedFieldAddresses descriptor (arcFieldPieceCount field) endBase centerBase,
      a < 2 ^ w → new (BitVec.ofNat w a) = old (BitVec.ofNat w a)) :
    RankArcPackedFieldMemory descriptor endBase centerBase field new := by
  have data := layout.descriptorCells
  have fits := data.capacity
  have descriptorLive (addr : ℕ) (lower : descriptor ≤ addr) (upper : addr < descriptor + 3) :
      new (BitVec.ofNat w addr) = old (BitVec.ofNat w addr) :=
    preserved addr (Or.inl (Or.inl ⟨lower, upper⟩)) (by omega)
  refine ⟨⟨fits, ?_, ?_, ?_⟩, ?_⟩
  · rw [descriptorLive descriptor (by omega) (by omega)]
    exact data.countCell
  · rw [descriptorLive (descriptor + 1) (by omega) (by omega)]
    exact data.endpointCell
  · rw [descriptorLive (descriptor + 2) (by omega) (by omega)]
    exact data.centerCell
  cases field with
  | none => trivial
  | some pieces =>
    obtain ⟨ends, centers⟩ := layout.arrays
    have endFit := ends.capacity
    have centerFit := centers.capacity
    have centerLive (addr : ℕ) (lower : centerBase ≤ addr) (upper : addr < centerBase + 2 * pieces.length) :
        new (BitVec.ofNat w addr) = old (BitVec.ofNat w addr) :=
      preserved addr (Or.inr ⟨lower, upper⟩) (by omega)
    refine ⟨⟨endFit, ?_⟩, ⟨centerFit, ?_, ?_⟩⟩
    · intro i hi
      rw [preserved (endBase + i) (Or.inl (Or.inr ⟨by omega, by exact Nat.add_lt_add_left hi endBase⟩))
        (by omega)]
      exact ends.cells i hi
    · intro i
      have hi := i.isLt
      rw [centerLive _ (by omega) (by omega)]
      exact centers.xCells i
    · intro i
      have hi := i.isLt
      rw [centerLive _ (by omega) (by omega)]
      exact centers.yCells i

#print axioms RankArcPackedFieldMemory.congr

end BaselineAudit
