module

public import RankArcQuerySpaceAudit
public import RankArcNodeFieldRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def queryAndRestoreRankArcField (slots : RankArcQuerySlots) (mode : RankArcFieldMode) :
    Stmt :=
  .seq (queryRankArcNodeField mode slots.radius slots.queryX slots.queryY (slots.frame + 2))
    (restoreRankArcFrame slots.frame)

public theorem queryAndRestoreRankArcField_steps
    {w maxFrames lo hi address childCount vectorBase : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {node : RankArcCacheNode} {pending : List (BitVec w × BitVec w)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (mode : RankArcFieldMode) (inherited : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase node σ.memory)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right) (point : x ∈ Icc left right)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w address)))
    (frame : RankArcFrameMemory slots.frame (BitVec.ofNat w address)
      (BitVec.ofNat w (slots.stack + 2 * pending.length)) (if inherited then 1 else 0) σ.memory)
    (stack : RankArcStackCells slots.stack σ.memory pending) (enough : pending.length ≤ maxFrames) :
    ∃ (steps : ℕ) (out : Store w), Exec tape (queryAndRestoreRankArcField slots mode) σ cursor steps
        (.normal out cursor) ∧
      Steps (machineStep (queryAndRestoreRankArcField slots mode).toProgram)
        tape (σ.at 0) cursor steps (out.at (queryAndRestoreRankArcField slots mode).size) cursor ∧
      out.reg 4 = some (.word (BitVec.ofNat w address)) ∧ RankArcStackReady slots.stack pending out ∧
      out.reg 6 = some (comparisonWord w
        (rankArcFinishCheck mode.negates inherited (rankArcFieldHitBit R x y (mode.field node)))) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount (mode.field node) + 1) + 51 := by
  obtain ⟨target, represents⟩ := valid mode
  obtain ⟨ends, centers, field, clean⟩ := packed.fields mode
  have scratchIn : slots.radius + 1 ∈ slots.mutable maxFrames := Or.inr (by simp)
  have freshY : slots.queryY ≠ slots.radius + 1 := by
    intro eq
    exact metadata.clean slots.queryY (by simp) (eq ▸ scratchIn)
  have inheritedFresh : slots.frame + 2 ≠ slots.radius + 1 := by
    intro eq
    apply space.scratchFrame
    rw [← eq]
    exact ⟨by omega, by omega⟩
  have endsFresh : slots.radius + 1 ∉ Ico ends (ends + arcFieldPieceCount (mode.field node)) :=
    fun mem ↦ disjoint_left.mp clean (Or.inl (Or.inr mem)) scratchIn
  have centersFresh : slots.radius + 1 ∉ Ico centers (centers + 2 * arcFieldPieceCount (mode.field node)) :=
    fun mem ↦ disjoint_left.mp clean (Or.inr mem) scratchIn
  have arrays : match mode.field node with
      | none => True
      | some pieces =>
        RealCutMemory (arcSavedEndpoint pieces) ends pieces.length σ.memory ∧
        RedCenterMemory centers (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2) σ.memory := by
    generalize mode.field node = f at field ⊢
    cases f <;> exact field.arrays
  obtain ⟨readCost, checked, read, _, accepted, written, readBound⟩ :=
    queryRankArcNodeField_steps (tape := tape) (cursor := cursor) mode (mode.field node) inherited
      represents positive point field.descriptorCells pointer space.headerFits metadata.xFit metadata.yFit
      frame.capacity metadata.queryX metadata.queryY metadata.radius (by simpa [comparisonWord] using frame.inheritedCell)
      freshY inheritedFresh endsFresh centersFresh arrays
  have unchanged (a : ℕ) (fits : a < 2 ^ w) (fresh : a ≠ slots.radius + 1) :
      checked.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
    have neq : BitVec.ofNat w a ≠ BitVec.ofNat w (slots.radius + 1) := by
      intro eq
      apply fresh
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt space.headerFits]
        using congrArg BitVec.toNat eq
    simp [written, neq]
  have frameWord (a : ℕ) (member : a ∈ slots.frameArea) :
      checked.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
    have capacity := frame.capacity
    exact unchanged a (by have upper := member.2; omega)
      (fun h ↦ space.scratchFrame (h ▸ member))
  have frameValid : RankArcFrameMemory slots.frame (BitVec.ofNat w address)
      (BitVec.ofNat w (slots.stack + 2 * pending.length)) (if inherited then 1 else 0) checked.memory :=
    ⟨frame.capacity, (frameWord _ ⟨by omega, by omega⟩).trans frame.nodeCell,
      (frameWord _ ⟨by omega, by omega⟩).trans frame.stackCell,
      (frameWord _ ⟨by omega, by omega⟩).trans frame.inheritedCell⟩
  obtain ⟨out, restore, _, nodeReg, stackReg, keepAccepted, restoredMemory⟩ :=
    restoreRankArcFrame_steps (tape := tape) (cursor := cursor) frameValid
  have run : Exec tape (queryAndRestoreRankArcField slots mode) σ cursor (readCost + 4) (.normal out cursor) :=
    Exec.seqNormal read restore
  refine ⟨_, out, run, ?_, nodeReg, ⟨stackReg, ?_⟩, ?_, ?_, by omega⟩
  · simpa [Reaches] using run.compile_correct (queryAndRestoreRankArcField slots mode).toProgram 0
      (queryAndRestoreRankArcField slots mode).contains_toProgram
  · rw [restoredMemory]
    refine stack.congr ?_
    intro a used
    have membership : a ∈ slots.stackArea maxFrames := ⟨used.1, by have upper := used.2; omega⟩
    have cap := space.stackFits
    exact unchanged a (by have upper := membership.2; omega)
      (fun eq ↦ space.scratchStack (eq ▸ membership))
  · have hit : rankArcFieldHitBit R x y (mode.field node) = decide (target x ≤ (y : WithTop ℝ)) := by
      rw [rankArcFieldHitBit, evaluateArcField_eq represents positive point]
    rw [keepAccepted, accepted, hit]
  · intro a fits clean
    rw [restoredMemory]
    exact unchanged a fits (by rintro rfl; exact clean scratchIn)

#print axioms queryAndRestoreRankArcField_steps

end BaselineAudit
