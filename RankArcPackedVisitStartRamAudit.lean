module

public import RankArcQuerySpaceAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem startRankArcPackedVisit_steps
    {w maxFrames address lo hi count vectorBase : ℕ} {slots : RankArcQuerySlots}
    {R x y : ℝ} {node : RankArcCacheNode} {pending : List (BitVec w × BitVec w)}
    {inherited : BitVec w} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address count vectorBase node σ.memory)
    (ready : RankArcStackReady slots.stack ((BitVec.ofNat w address, inherited) :: pending) σ)
    (enough : pending.length + 1 ≤ maxFrames) :
    ∃ out, Exec tape (startRankArcVisit slots.queryBounds slots.frame) σ cursor 27 (.normal out cursor) ∧
      RankArcFrameMemory slots.frame (BitVec.ofNat w address)
        (BitVec.ofNat w (slots.stack + 2 * pending.length)) inherited out.memory ∧
      RankArcStackCells slots.stack out.memory pending ∧
      out.reg 6 = some (comparisonWord w (decide (lo < hi ∧ node.interval.1 < hi ∧ lo < node.interval.2))) ∧
      out.reg 7 = some (comparisonWord w (decide (lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi))) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory := by
  have cleanNode (a : ℕ) (inside : a ∈ Ico address (address + 13)) :
      a ∉ slots.mutable maxFrames :=
    disjoint_left.mp packed.headerClean inside
  have readOnly (a : ℕ) (member : a ∈ [slots.queryBounds, slots.queryBounds + 1, address, address + 1]) :
      a ∉ slots.frameArea := by
    intro frame
    have dirty : a ∈ slots.mutable maxFrames := Or.inl (Or.inr frame)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact metadata.clean _ (by simp) dirty
    · exact metadata.clean _ (by simp) dirty
    · exact cleanNode _ ⟨by omega, by omega⟩ dirty
    · exact cleanNode _ ⟨by omega, by omega⟩ dirty
  obtain ⟨out, run, _, saved, rest, overlap, contained, preserved⟩ :=
    startRankArcVisit_steps (tape := tape) (cursor := cursor) ready (space.cursorFits enough)
      space.frameFits (packed.toRankArcRangeMemory metadata) metadata.loFit metadata.hiFit packed.lowerFits
      packed.upperFits readOnly (space.activeStackFrame (by omega : pending.length ≤ maxFrames))
  exact ⟨out, run, saved, rest, overlap, contained,
    fun a fits clean ↦ preserved a fits (fun frame ↦ clean (Or.inl (Or.inr frame)))⟩

#print axioms startRankArcPackedVisit_steps

end BaselineAudit
