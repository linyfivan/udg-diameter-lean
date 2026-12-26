module

public import RankArcStackLayoutAudit
public import RankArcFrameRamAudit
public import RankArcNodeBoundsRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure RankArcRangeMemory {w : ℕ} (queryHeader node lo hi nodeLo nodeHi : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  queryCapacity : queryHeader + 1 < 2 ^ w
  nodeCapacity : node + 1 < 2 ^ w
  lower : memory (BitVec.ofNat w queryHeader) = some (.word (BitVec.ofNat w lo))
  upper : memory (BitVec.ofNat w (queryHeader + 1)) = some (.word (BitVec.ofNat w hi))
  nodeLower : memory (BitVec.ofNat w node) = some (.word (BitVec.ofNat w nodeLo))
  nodeUpper : memory (BitVec.ofNat w (node + 1)) = some (.word (BitVec.ofNat w nodeHi))

@[expose] public def startRankArcVisit (queryHeader frame : ℕ) : Stmt :=
  .seq popRankArcWork (.seq (saveRankArcFrame frame) (guardRankArcNode queryHeader))

public theorem startRankArcVisit_steps
    {w stackBase queryHeader frame node lo hi nodeLo nodeHi : ℕ}
    {pending : List (BitVec w × BitVec w)} {inherited : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (stack : RankArcStackReady stackBase ((BitVec.ofNat w node, inherited) :: pending) σ)
    (stackFits : stackBase + 2 * (pending.length + 1) < 2 ^ w)
    (frameFits : frame + 2 < 2 ^ w)
    (bounds : RankArcRangeMemory queryHeader node lo hi nodeLo nodeHi σ.memory)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (nodeLoFit : nodeLo < 2 ^ w) (nodeHiFit : nodeHi < 2 ^ w)
    (readOnly : ∀ a ∈ [queryHeader, queryHeader + 1, node, node + 1], a ∉ Ico frame (frame + 3))
    (separate : Disjoint (Ico stackBase (stackBase + 2 * pending.length)) (Ico frame (frame + 3))) :
    ∃ out, Exec tape (startRankArcVisit queryHeader frame) σ cursor 27 (.normal out cursor) ∧
      Steps (machineStep (startRankArcVisit queryHeader frame).toProgram) tape (σ.at 0) cursor 27
        (out.at (startRankArcVisit queryHeader frame).size) cursor ∧
      RankArcFrameMemory frame (BitVec.ofNat w node)
        (BitVec.ofNat w (stackBase + 2 * pending.length)) inherited out.memory ∧
      RankArcStackCells stackBase out.memory pending ∧
      out.reg 6 = some (comparisonWord w (decide (lo < hi ∧ nodeLo < hi ∧ lo < nodeHi))) ∧
      out.reg 7 = some (comparisonWord w (decide (lo ≤ nodeLo ∧ nodeHi ≤ hi))) ∧
      ∀ a : ℕ, a < 2 ^ w → a ∉ Ico frame (frame + 3) →
        out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
  obtain ⟨popped, pop, _, rest, nodePtr, ancestor, poppedMemory, _⟩ :=
    popRankArcStack_steps (tape := tape) (cursor := cursor) stackFits stack
  obtain ⟨saved, save, _, frameMemory, savedMemory, savedRegs⟩ :=
    saveRankArcFrame_steps (tape := tape) (cursor := cursor) frameFits nodePtr rest.1 ancestor
  have queryCapacity := bounds.queryCapacity
  have nodeCapacity := bounds.nodeCapacity
  have readGuard (a : ℕ) (fits : a < 2 ^ w) (mem : a ∈ [queryHeader, queryHeader + 1, node, node + 1]) :
      saved.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
    rw [savedMemory a fits (readOnly a mem), poppedMemory]
  obtain ⟨out, guard, _, _, _, memory, _, intersects, contained⟩ :=
    guardRankArcNode_steps (tape := tape) (cursor := cursor) (σ := saved) (nodeAddr := node)
      ((savedRegs 4 (by decide)).trans nodePtr)
      queryCapacity nodeCapacity loFit hiFit nodeLoFit nodeHiFit
      ((readGuard queryHeader (by omega) (by simp)).trans bounds.lower)
      ((readGuard (queryHeader + 1) queryCapacity (by simp)).trans bounds.upper)
      ((readGuard node (by omega) (by simp)).trans bounds.nodeLower)
      ((readGuard (node + 1) nodeCapacity (by simp)).trans bounds.nodeUpper)
  have run : Exec tape (startRankArcVisit queryHeader frame) σ cursor 27 (.normal out cursor) :=
    Exec.seqNormal pop (Exec.seqNormal save guard)
  refine ⟨out, run, ?_, ?_, ?_, intersects, contained, ?_⟩
  · simpa [Reaches] using run.compile_correct (startRankArcVisit queryHeader frame).toProgram 0
      (startRankArcVisit queryHeader frame).contains_toProgram
  · rwa [memory]
  · rw [memory]
    refine rest.2.congr ?_
    intro a mem
    exact savedMemory a (by have upper := mem.2; omega) (disjoint_left.mp separate mem)
  · intro a fits fresh
    rw [memory, savedMemory a fits fresh, poppedMemory]

#print axioms startRankArcVisit_steps

end BaselineAudit
