module

public import RankArcPackedTreeMemoryAudit
public import RankArcVisitStartRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure RankArcQuerySlots where
  queryBounds : ℕ
  radius : ℕ
  queryX : ℕ
  queryY : ℕ
  frame : ℕ
  stack : ℕ

@[expose] public def RankArcQuerySlots.stackArea (slots : RankArcQuerySlots) (maxFrames : ℕ) : Set ℕ :=
  Ico slots.stack (slots.stack + 2 * maxFrames)

@[expose] public def RankArcQuerySlots.frameArea (slots : RankArcQuerySlots) : Set ℕ :=
  Ico slots.frame (slots.frame + 3)

@[expose] public def RankArcQuerySlots.mutable (slots : RankArcQuerySlots) (maxFrames : ℕ) : Set ℕ :=
  slots.stackArea maxFrames ∪ slots.frameArea ∪ {slots.radius + 1}

public structure RankArcQuerySpace (w : ℕ) (slots : RankArcQuerySlots) (maxFrames : ℕ) : Prop where
  stackFits : slots.stack + 2 * maxFrames < 2 ^ w
  frameFits : slots.frame + 2 < 2 ^ w
  headerFits : slots.radius + 1 < 2 ^ w
  stackFrame : Disjoint (slots.stackArea maxFrames) slots.frameArea
  scratchStack : slots.radius + 1 ∉ slots.stackArea maxFrames
  scratchFrame : slots.radius + 1 ∉ slots.frameArea

public theorem RankArcQuerySpace.cursorFits {w maxFrames : ℕ} {slots : RankArcQuerySlots}
    (space : RankArcQuerySpace w slots maxFrames) {frames : ℕ} (enough : frames ≤ maxFrames) :
    slots.stack + 2 * frames < 2 ^ w := by
  have fits := space.stackFits
  omega

public theorem RankArcQuerySpace.activeStackFrame {w maxFrames : ℕ} {slots : RankArcQuerySlots}
    (space : RankArcQuerySpace w slots maxFrames) {frames : ℕ} (enough : frames ≤ maxFrames) :
    Disjoint (Ico slots.stack (slots.stack + 2 * frames)) slots.frameArea := by
  apply space.stackFrame.mono_left
  intro a h
  exact ⟨h.1, by have upper := h.2; omega⟩

public structure RankArcQueryMetadata {w : ℕ} (slots : RankArcQuerySlots) (maxFrames lo hi : ℕ)
    (R x y : ℝ) (memory : BitVec w → Option (Value w)) : Prop where
  boundsFit : slots.queryBounds + 1 < 2 ^ w
  radiusFit : slots.radius < 2 ^ w
  xFit : slots.queryX < 2 ^ w
  yFit : slots.queryY < 2 ^ w
  loFit : lo < 2 ^ w
  hiFit : hi < 2 ^ w
  clean : ∀ a ∈ [slots.queryBounds, slots.queryBounds + 1, slots.radius, slots.queryX, slots.queryY],
    a ∉ slots.mutable maxFrames
  lower : memory (BitVec.ofNat w slots.queryBounds) = some (.word (BitVec.ofNat w lo))
  upper : memory (BitVec.ofNat w (slots.queryBounds + 1)) = some (.word (BitVec.ofNat w hi))
  radius : memory (BitVec.ofNat w slots.radius) = some (.real R)
  queryX : memory (BitVec.ofNat w slots.queryX) = some (.real x)
  queryY : memory (BitVec.ofNat w slots.queryY) = some (.real y)

public theorem RankArcQueryMetadata.congr {w maxFrames lo hi : ℕ} {slots : RankArcQuerySlots}
    {R x y : ℝ} {before after : BitVec w → Option (Value w)}
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y before)
    (update : RankArcMemoryPreserved (slots.mutable maxFrames) before after) :
    RankArcQueryMetadata slots maxFrames lo hi R x y after := by
  have boundsFit := metadata.boundsFit
  refine ⟨boundsFit, metadata.radiusFit, metadata.xFit, metadata.yFit, metadata.loFit, metadata.hiFit, metadata.clean,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (update _ (by omega) (metadata.clean _ (by simp))).trans metadata.lower
  · exact (update _ boundsFit (metadata.clean _ (by simp))).trans metadata.upper
  · exact (update _ metadata.radiusFit (metadata.clean _ (by simp))).trans metadata.radius
  · exact (update _ metadata.xFit (metadata.clean _ (by simp))).trans metadata.queryX
  · exact (update _ metadata.yFit (metadata.clean _ (by simp))).trans metadata.queryY

public theorem RankArcPackedNodeMemory.toRankArcRangeMemory
    {w maxFrames lo hi address count vectorBase : ℕ} {slots : RankArcQuerySlots} {node : RankArcCacheNode}
    {R x y : ℝ} {memory : BitVec w → Option (Value w)}
    (layout : RankArcPackedNodeMemory (slots.mutable maxFrames) address count vectorBase node memory)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y memory) :
    RankArcRangeMemory slots.queryBounds address lo hi node.interval.1 node.interval.2 memory := by
  have fits := layout.capacity
  exact ⟨metadata.boundsFit, by omega, metadata.lower, metadata.upper, layout.lower, layout.upper⟩

#print axioms RankArcQuerySpace.cursorFits
#print axioms RankArcQuerySpace.activeStackFrame
#print axioms RankArcQueryMetadata.congr
#print axioms RankArcPackedNodeMemory.toRankArcRangeMemory

end BaselineAudit
