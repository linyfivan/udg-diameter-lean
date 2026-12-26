module

public import RankArcVisitFieldRamAudit
public import RankArcNodeChildrenRamAudit
public import RankArcLoopGuardRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def terminalRankArcVisit (slots : RankArcQuerySlots) (mode : RankArcFieldMode) : Stmt :=
  .seq (queryAndRestoreRankArcField slots mode) (rankArcLoopGuard slots.stack)

@[expose] public def finishRankArcExpansion (slots : RankArcQuerySlots) : Stmt :=
  .seq (.prim (.wordConst 6 1)) (rankArcLoopGuard slots.stack)

@[expose] public def expandRankArcVisit (slots : RankArcQuerySlots) : Stmt :=
  .seq (queryAndRestoreRankArcField slots .own)
    (.seq pushRankArcNodeChildren (finishRankArcExpansion slots))

public theorem terminalRankArcVisit_steps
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
    let accepted := rankArcFinishCheck mode.negates inherited (rankArcFieldHitBit R x y (mode.field node))
    ∃ (steps : ℕ) (out : Store w), Exec tape (terminalRankArcVisit slots mode) σ cursor steps
        (.normal out cursor) ∧
      RankArcStackReady slots.stack pending out ∧
      out.reg 6 = some (comparisonWord w accepted) ∧
      out.reg 7 = some (comparisonWord w (!pending.isEmpty && accepted)) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount (mode.field node) + 1) + 54 := by
  obtain ⟨k, restored, query, _, _, ready, result, memory, cost⟩ :=
    queryAndRestoreRankArcField_steps (tape := tape) (cursor := cursor) mode inherited space metadata
      packed valid positive point pointer frame stack enough
  obtain ⟨out, guard, _, test, stays, ready', unchanged⟩ :=
    rankArcLoopGuard_steps (tape := tape) (cursor := cursor) _ (space.cursorFits enough) ready result
  exact ⟨k + 3, out, Exec.seqNormal query guard, ready', stays.trans result, test,
    fun address fits clean ↦ by rw [unchanged, memory address fits clean], by omega⟩

public theorem finishRankArcExpansion_steps
    {w : ℕ} {slots : RankArcQuerySlots} {pending : List (BitVec w × BitVec w)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (oneFits : 1 < 2 ^ w) (fits : slots.stack + 2 * pending.length < 2 ^ w)
    (stack : RankArcStackReady slots.stack pending σ) :
    ∃ out, Exec tape (finishRankArcExpansion slots) σ cursor 4 (.normal out cursor) ∧
      RankArcStackReady slots.stack pending out ∧
      out.reg 6 = some (comparisonWord w true) ∧
      out.reg 7 = some (comparisonWord w !pending.isEmpty) ∧ out.memory = σ.memory := by
  let accepted := σ.writeWord 6 1
  have accept : Exec tape (.prim (.wordConst 6 1)) σ cursor 1 (.normal accepted cursor) :=
    Exec.wordConst 6 oneFits
  have acceptedStack : RankArcStackReady slots.stack pending accepted := by
    simpa [RankArcStackReady, accepted, Store.writeWord] using stack
  have acceptedReg : accepted.reg 6 = some (comparisonWord w true) := by
    simp [accepted, comparisonWord]
  obtain ⟨out, guard, _, test, result, ready, mem⟩ :=
    rankArcLoopGuard_steps (tape := tape) (cursor := cursor) true fits acceptedStack acceptedReg
  exact ⟨out, Exec.seqNormal accept guard, ready, result.trans acceptedReg, by simpa using test, mem⟩

public theorem expandRankArcVisit_steps
    {w maxFrames lo hi address childCount vectorBase : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {node : RankArcCacheNode} {pending : List (BitVec w × BitVec w)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (child : ℕ → BitVec w) (inherited : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase node σ.memory)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right) (point : x ∈ Icc left right)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w address)))
    (frame : RankArcFrameMemory slots.frame (BitVec.ofNat w address)
      (BitVec.ofNat w (slots.stack + 2 * pending.length)) (if inherited then 1 else 0) σ.memory)
    (stack : RankArcStackCells slots.stack σ.memory pending)
    (enough : pending.length + childCount ≤ maxFrames)
    (vectorFits : vectorBase + childCount ≤ 2 ^ w)
    (clean : Disjoint (Ico vectorBase (vectorBase + childCount)) (slots.mutable maxFrames))
    (cells : ∀ i < childCount,
      σ.memory (BitVec.ofNat w (vectorBase + i)) = some (.word (child i))) :
    let bit := if inherited || rankArcFieldHitBit R x y node.own then (1 : BitVec w) else 0
    let next := ((List.range childCount).map fun i ↦ (child i, bit)) ++ pending
    ∃ (steps : ℕ) (out : Store w), Exec tape (expandRankArcVisit slots) σ cursor steps
        (.normal out cursor) ∧
      RankArcStackReady slots.stack next out ∧
      out.reg 6 = some (comparisonWord w true) ∧
      out.reg 7 = some (comparisonWord w !next.isEmpty) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount node.own + 1) + 62 + 10 * childCount := by
  intro bit next
  obtain ⟨k, restored, query, _, nodeReg, ready, nextBit, update, cost⟩ :=
    queryAndRestoreRankArcField_steps (tape := tape) (cursor := cursor) .own inherited space metadata
      packed valid positive point pointer frame stack (by omega)
  have belongs (a : ℕ)
      (h : a ∈ Ico (slots.stack + 2 * pending.length) (slots.stack + 2 * (pending.length + childCount))) :
      a ∈ slots.mutable maxFrames :=
    Or.inl (Or.inl ⟨by have lower := h.1; omega, by have upper := h.2; omega⟩)
  have liveAddress (i : ℕ) (hi : i < childCount) :
      vectorBase + i ∉ slots.mutable maxFrames :=
    disjoint_left.mp clean ⟨by omega, by omega⟩
  have encodedBit : restored.reg 6 = some (.word bit) := by
    simpa [bit, RankArcFieldMode.negates, RankArcFieldMode.field, rankArcFinishCheck, comparisonWord] using nextBit
  obtain ⟨pushed, push, _, expanded, _, preserved⟩ :=
    pushRankArcNodeChildren_steps (tape := tape) (cursor := cursor) child (packed.congr update).children
      ready nodeReg encodedBit (space.cursorFits enough) vectorFits
      (fun i hi ↦ (update _ (by omega) (liveAddress i hi)).trans (cells i hi))
      (fun i hi mem ↦ liveAddress i hi (belongs _ mem))
  have nextFits : slots.stack + 2 * next.length < 2 ^ w := by
    apply space.cursorFits
    simpa [next, Nat.add_comm] using enough
  have wordOne : 1 < 2 ^ w := by
    have frameFits := space.frameFits
    omega
  obtain ⟨out, finish, stack', accepted, test, unchanged⟩ :=
    finishRankArcExpansion_steps (tape := tape) (cursor := cursor) wordOne nextFits expanded
  have exactBound : k ≤ 13 * Nat.clog 2 (arcFieldPieceCount node.own + 1) + 51 := cost
  refine ⟨_, out, Exec.seqNormal query (Exec.seqNormal push finish), stack', accepted, test, ?_, by omega⟩
  intro a fits immutable
  rw [unchanged, preserved a fits (fun h ↦ immutable (belongs a h)), update a fits immutable]

#print axioms terminalRankArcVisit_steps
#print axioms finishRankArcExpansion_steps
#print axioms expandRankArcVisit_steps

end BaselineAudit
