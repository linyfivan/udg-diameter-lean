module

public import ArcFieldDescriptorQueryRamAudit
public import RankArcNodeDescriptorRamAudit
public import RankArcFinishRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def RankArcFieldMode.negates : RankArcFieldMode → Bool
  | .hit => true
  | .own | .cover => false

@[expose] public def queryRankArcNodeField (mode : RankArcFieldMode)
    (header xSlot ySlot inheritedSlot : ℕ) : Stmt :=
  .seq (selectRankArcNodeDescriptor mode)
    (.seq (queryArcFieldAtDescriptor header xSlot ySlot)
      (finishRankArcField mode.negates inheritedSlot))

public theorem queryRankArcNodeField_steps
    {w node header xSlot ySlot inheritedSlot centerBase endBase : ℕ}
    {R lo hi x y : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (mode : RankArcFieldMode) (field : Option (List (ℝ × (ℝ × ℝ)))) (inheritedHit : Bool)
    (represents : arcFieldRepresents R lo hi field target)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (layout : ArcFieldDescriptorMemory (node + mode.offset) (arcFieldPieceCount field)
      endBase centerBase σ.memory)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w node)))
    (headerFits : header + 1 < 2 ^ w) (xFits : xSlot < 2 ^ w) (yFits : ySlot < 2 ^ w)
    (inheritedFits : inheritedSlot < 2 ^ w)
    (xCell : σ.memory (BitVec.ofNat w xSlot) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w ySlot) = some (.real y))
    (radius : σ.memory (BitVec.ofNat w header) = some (.real R))
    (ancestor : σ.memory (BitVec.ofNat w inheritedSlot) = some (comparisonWord w inheritedHit))
    (yFresh : ySlot ≠ header + 1) (inheritedFresh : inheritedSlot ≠ header + 1)
    (endFresh : header + 1 ∉ Ico endBase (endBase + arcFieldPieceCount field))
    (centerFresh : header + 1 ∉ Ico centerBase (centerBase + 2 * arcFieldPieceCount field))
    (arrays : match field with
      | none => True
      | some pieces =>
        RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length σ.memory ∧
        RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2) σ.memory) :
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (queryRankArcNodeField mode header xSlot ySlot inheritedSlot)
        σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (queryRankArcNodeField mode header xSlot ySlot inheritedSlot).toProgram)
        tape (σ.at 0) cursor steps (out.at (queryRankArcNodeField mode header xSlot ySlot inheritedSlot).size) cursor ∧
      out.reg 6 = some (comparisonWord w
        (rankArcFinishCheck mode.negates inheritedHit (decide (target x ≤ (y : WithTop ℝ))))) ∧
      out.memory = (fun address ↦ if address = BitVec.ofNat w (header + 1)
        then some (.word (BitVec.ofNat w centerBase)) else σ.memory address) ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount field + 1) + 47 := by
  obtain ⟨selected, select, _, dereference, unchanged, _⟩ :=
    selectRankArcNodeDescriptor_steps (tape := tape) (cursor := cursor) mode pointer layout.capacity
  obtain ⟨k, compared, compare, _, fieldHit, written, bound⟩ :=
    queryArcFieldAtDescriptor_steps (tape := tape) (cursor := cursor) field represents positive point
      (by rwa [unchanged]) dereference headerFits xFits yFits (by rwa [unchanged])
      (by rwa [unchanged]) (by rwa [unchanged]) yFresh endFresh centerFresh (by rwa [unchanged])
  have separate : BitVec.ofNat w inheritedSlot ≠ BitVec.ofNat w (header + 1) := by
    intro equality
    apply inheritedFresh
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt inheritedFits, Nat.mod_eq_of_lt headerFits]
      using congrArg BitVec.toNat equality
  have ancestorCell : compared.memory (BitVec.ofNat w inheritedSlot) = some (comparisonWord w inheritedHit) := by
    simp [written, separate, unchanged, ancestor]
  have oneFits : 1 < 2 ^ w := by omega
  obtain ⟨out, finish, _, result, preserved⟩ :=
    finishRankArcField_steps (tape := tape) (cursor := cursor) mode.negates inheritedHit
      (decide (target x ≤ (y : WithTop ℝ))) inheritedFits oneFits fieldHit ancestorCell
  let finishCost := if mode.negates then 5 else 3
  have run : Exec tape (queryRankArcNodeField mode header xSlot ySlot inheritedSlot)
      σ cursor (2 + (k + finishCost)) (.normal out cursor) :=
    Exec.seqNormal select (Exec.seqNormal compare finish)
  have cost : finishCost ≤ 5 := by simp [finishCost]; split <;> decide
  refine ⟨_, out, run, ?_, result, ?_, by omega⟩
  · simpa [Reaches] using run.compile_correct (queryRankArcNodeField mode header xSlot ySlot inheritedSlot).toProgram
      0 (queryRankArcNodeField mode header xSlot ySlot inheritedSlot).contains_toProgram
  · rw [preserved, written, unchanged]

#print axioms queryRankArcNodeField_steps

end BaselineAudit
