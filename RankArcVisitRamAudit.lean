module

public import RankArcOutsideRamAudit
public import RankArcVisitArmsRamAudit
public import RankArcDispatchPrefixRamAudit
public import RankArcPackedWorkAudit
public import RankArcPackedVisitStartRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def rankArcTerminalMode (avoid : Bool) : RankArcFieldMode :=
  if avoid then .hit else .cover

@[expose] public def dispatchRankArcVisit (slots : RankArcQuerySlots) (avoid : Bool) : Stmt :=
  .seq (prepareRankArcDispatch slots.frame)
    (.ite 7 (expandRankArcVisit slots) (terminalRankArcVisit slots (rankArcTerminalMode avoid)))

@[expose] public def visitRankArcNode (slots : RankArcQuerySlots) (avoid : Bool) : Stmt :=
  .seq (startRankArcVisit slots.queryBounds slots.frame)
    (.ite 6 (skipRankArcOutside slots.frame slots.stack) (dispatchRankArcVisit slots avoid))

private theorem rankArcVisit_one_ne_zero {w : ℕ} (fits : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := by
  intro equal
  have := congrArg BitVec.toNat equal
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at this

public theorem dispatchRankArcTerminal_steps
    {w maxFrames lo hi address childCount vectorBase : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {node : RankArcCacheNode} {pending : List (BitVec w × BitVec w)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (avoid inherited contained : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase node σ.memory)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right) (point : x ∈ Icc left right)
    (flag : σ.reg 7 = some (comparisonWord w contained))
    (terminal : contained || decide (childCount = 0))
    (frame : RankArcFrameMemory slots.frame (BitVec.ofNat w address)
      (BitVec.ofNat w (slots.stack + 2 * pending.length)) (if inherited then 1 else 0) σ.memory)
    (stack : RankArcStackCells slots.stack σ.memory pending) (enough : pending.length ≤ maxFrames) :
    let mode := rankArcTerminalMode avoid
    let accepted := rankArcFinishCheck avoid inherited (rankArcFieldHitBit R x y (mode.field node))
    ∃ (steps : ℕ) (out : Store w), Exec tape (dispatchRankArcVisit slots avoid) σ cursor steps
        (.normal out cursor) ∧
      RankArcStackReady slots.stack pending out ∧ out.reg 6 = some (comparisonWord w accepted) ∧
      out.reg 7 = some (comparisonWord w (!pending.isEmpty && accepted)) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount (mode.field node) + 1) + 66 := by
  intro mode accepted
  obtain ⟨prepared, prep, _, pointer, readyFlag, unchanged⟩ :=
    prepareRankArcDispatch_steps (tape := tape) (cursor := cursor) contained frame packed.children flag
  have mem : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory prepared.memory := by
    intro a _ _
    rw [unchanged]
  obtain ⟨k, out, check, ready, value, test, changed, limit⟩ :=
    terminalRankArcVisit_steps (tape := tape) (cursor := cursor) mode inherited space
      (metadata.congr mem) (packed.congr mem) valid positive point pointer (by rwa [unchanged])
      (by rwa [unchanged]) enough
  have testWord : prepared.reg 7 = some (.word 1) := by
    rw [readyFlag, terminal]
    rfl
  have oneFits : 1 < 2 ^ w := by
    have validFrame := space.frameFits
    omega
  have modeNegates : mode.negates = avoid := by cases avoid <;> rfl
  have run : Exec tape (dispatchRankArcVisit slots avoid) σ cursor (11 + (k + 1)) (.normal out cursor) :=
    Exec.seqNormal prep (Exec.iteNonzero testWord (rankArcVisit_one_ne_zero oneFits) check)
  exact ⟨_, out, run, ready, by simpa only [modeNegates] using value,
    by simpa only [modeNegates] using test, mem.trans changed, by omega⟩

public theorem dispatchRankArcExpansion_steps
    {w maxFrames lo hi address childCount vectorBase : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {node : RankArcCacheNode} {pending : List (BitVec w × BitVec w)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (child : ℕ → BitVec w) (avoid inherited contained : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address childCount vectorBase node σ.memory)
    (valid : RankArcNodeFieldsValid R left right node) (positive : left < right) (point : x ∈ Icc left right)
    (flag : σ.reg 7 = some (comparisonWord w contained))
    (partialNode : (contained || decide (childCount = 0)) = false)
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
    ∃ (steps : ℕ) (out : Store w), Exec tape (dispatchRankArcVisit slots avoid) σ cursor steps
        (.normal out cursor) ∧
      RankArcStackReady slots.stack next out ∧
      out.reg 6 = some (comparisonWord w true) ∧
      out.reg 7 = some (comparisonWord w !next.isEmpty) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount node.own + 1) + 75 + 10 * childCount := by
  intro bit next
  obtain ⟨prepared, prep, _, pointer, readyFlag, unchanged⟩ :=
    prepareRankArcDispatch_steps (tape := tape) (cursor := cursor) contained frame packed.children flag
  have mem : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory prepared.memory := by
    intro a _ _
    rw [unchanged]
  obtain ⟨k, out, expand, ready, value, test, changed, limit⟩ :=
    expandRankArcVisit_steps (tape := tape) (cursor := cursor) child inherited space
      (metadata.congr mem) (packed.congr mem) valid positive point pointer (by rwa [unchanged])
      (by rwa [unchanged]) enough vectorFits clean (by rwa [unchanged])
  have testWord : prepared.reg 7 = some (.word 0) := by
    rw [readyFlag, partialNode]
    rfl
  have run : Exec tape (dispatchRankArcVisit slots avoid) σ cursor (11 + (k + 2)) (.normal out cursor) :=
    Exec.seqNormal prep (Exec.iteZeroNormal testWord expand)
  exact ⟨_, out, run, ready, value, test, mem.trans changed, by omega⟩

public theorem visitRankArcNode_outside_steps
    {w maxFrames address lo hi count vectorBase : ℕ} {slots : RankArcQuerySlots}
    {R x y : ℝ} {node : RankArcCacheNode} {pending : List (BitVec w × BitVec w)}
    {inherited : BitVec w} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (avoid : Bool) (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address count vectorBase node σ.memory)
    (ready : RankArcStackReady slots.stack ((BitVec.ofNat w address, inherited) :: pending) σ)
    (enough : pending.length + 1 ≤ maxFrames)
    (outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo) :
    ∃ out, Exec tape (visitRankArcNode slots avoid) σ cursor 37 (.normal out cursor) ∧
      RankArcStackReady slots.stack pending out ∧ out.reg 6 = some (comparisonWord w true) ∧
      out.reg 7 = some (comparisonWord w !pending.isEmpty) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory := by
  obtain ⟨saved, start, frame, rest, flag, _, update⟩ :=
    startRankArcPackedVisit_steps (tape := tape) (cursor := cursor) space metadata packed ready enough
  have notOverlap : ¬ (lo < hi ∧ node.interval.1 < hi ∧ lo < node.interval.2) := by omega
  have zero : saved.reg 6 = some (.word 0) := by simpa [comparisonWord, notOverlap] using flag
  obtain ⟨out, skip, _, finalStack, yes, test, stays⟩ :=
    skipRankArcOutside_steps (tape := tape) (cursor := cursor) frame rest
      (space.cursorFits (by omega : pending.length ≤ maxFrames))
  have run : Exec tape (visitRankArcNode slots avoid) σ cursor 37 (.normal out cursor) :=
    Exec.seqNormal start (Exec.iteZeroNormal zero skip)
  exact ⟨out, run, finalStack, yes, test, fun a fits clean ↦ by rw [stays, update a fits clean]⟩

private theorem rankArc_isEmpty_eq {A B : Type*} {l : List A} {r : List B}
    (same : l.length = r.length) : l.isEmpty = r.isEmpty := by
  cases l <;> cases r <;> simp_all

public theorem visitRankArcNode_refines {w maxFrames pieceCap lo hi : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (avoid : Bool) (item : RankArcWork) (tail : List RankArcWork)
    (space : RankArcQuerySpace w slots maxFrames) (positive : left < right) (point : x ∈ Icc left right)
    (live : RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y (item :: tail) σ) :
    let overhead := 13 * Nat.clog 2 (pieceCap + 1) + 103
    ∃ (k : ℕ) (out : Store w), Exec tape (visitRankArcNode slots avoid) σ cursor k (.normal out cursor) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      match stepRankArcWork avoid R x y lo hi item tail with
      | none => out.reg 7 = some (.word 0) ∧ out.reg 6 = some (comparisonWord w false) ∧ k ≤ overhead
      | some next => RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y next out ∧
          k + 10 * tail.length ≤ overhead + 10 * next.length := by
  intro overhead
  let conclusion : Prop :=
    ∃ (k : ℕ) (out : Store w), Exec tape (visitRankArcNode slots avoid) σ cursor k (.normal out cursor) ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      match stepRankArcWork avoid R x y lo hi item tail with
      | none => out.reg 7 = some (.word 0) ∧ out.reg 6 = some (comparisonWord w false) ∧ k ≤ overhead
      | some next => RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y next out ∧
          k + 10 * tail.length ≤ overhead + 10 * next.length
  rcases live with ⟨encoded, ramStack, packedList, metadata, budget, _, _⟩
  cases encoded with
  | nil => cases packedList
  | cons root rawTail =>
    have rootPacked := packedList.get (i := 0) (by simp) (by simp)
    have tailPacked := (List.forall₂_cons_left_iff.mp packedList)
    obtain ⟨_, _, _, tailLink, eq⟩ := tailPacked
    injection eq with _ tailEq
    subst tailEq
    obtain ⟨address, pointer, ancestor, packedTree, validTree, treeCap⟩ :=
      (show RankArcPackedWork (slots.mutable maxFrames) σ.memory R left right pieceCap root item from rootPacked)
    have rootEq : root = (BitVec.ofNat w address, if item.inheritedHit then 1 else 0) :=
      Prod.ext pointer ancestor
    rw [rootEq] at ramStack
    have rawLength := tailLink.length_eq
    have oldLength := (rankArcWork_length_le_budget lo hi (item :: tail)).trans budget
    have fits : rawTail.length + 1 ≤ maxFrames := by
      simpa only [List.length_cons, rawLength] using oldLength
    have oneFits : 1 < 2 ^ w := by
      have frameFit := space.frameFits
      omega
    have keepTail {out : Store w} (update : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory) :
        List.Forall₂ (RankArcPackedWork (slots.mutable maxFrames) out.memory R left right pieceCap) rawTail tail :=
      tailLink.imp (fun _ _ h ↦ h.congr update)
    have finish {k : ℕ} {out : Store w} (ok : Bool)
        (meaning : stepRankArcWork avoid R x y lo hi item tail = if ok then some tail else none)
        (run : Exec tape (visitRankArcNode slots avoid) σ cursor k (.normal out cursor))
        (stack : RankArcStackReady slots.stack rawTail out)
        (answer : out.reg 6 = some (comparisonWord w ok))
        (running : out.reg 7 = some (comparisonWord w (!rawTail.isEmpty && ok)))
        (update : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory)
        (charged : k ≤ overhead) :
        ∃ (k : ℕ) (out : Store w), Exec tape (visitRankArcNode slots avoid) σ cursor k (.normal out cursor) ∧
          RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
          match stepRankArcWork avoid R x y lo hi item tail with
          | none => out.reg 7 = some (.word 0) ∧ out.reg 6 = some (comparisonWord w false) ∧ k ≤ overhead
          | some next => RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y next out ∧
              k + 10 * tail.length ≤ overhead + 10 * next.length := by
      refine ⟨k, out, run, update, ?_⟩
      rw [meaning]
      cases ok
      · exact ⟨by simpa [comparisonWord] using running, answer, charged⟩
      · have pendingBudget : 1 + rankArcWorkBudget lo hi tail = rankArcWorkBudget lo hi (item :: tail) := by
          have charge := stepRankArcWork_budget avoid R x y lo hi item tail
          rw [meaning] at charge
          exact charge
        exact ⟨⟨rawTail, stack, keepTail update, metadata.congr update, by omega, answer,
          by simpa [rankArc_isEmpty_eq rawLength] using running⟩, Nat.add_le_add_right charged _⟩
    have skip {count vectorBase : ℕ} {node : RankArcCacheNode}
        (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address count vectorBase node σ.memory)
        (outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo)
        (meaning : stepRankArcWork avoid R x y lo hi item tail = some tail) : conclusion := by
      obtain ⟨out, run, stack, yes, test, updated⟩ :=
        visitRankArcNode_outside_steps (tape := tape) (cursor := cursor) avoid space metadata packed ramStack
          fits outside
      exact finish true meaning run stack yes (by simpa using test) updated (by dsimp [overhead]; omega)
    have stop {count vectorBase : ℕ} {node : RankArcCacheNode}
        (packed : RankArcPackedNodeMemory (slots.mutable maxFrames) address count vectorBase node σ.memory)
        (valid : RankArcNodeFieldsValid R left right node) (cap : node.pieceCount ≤ pieceCap)
        (overlaps : ¬ (hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo))
        (terminal : decide (lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi) || decide (count = 0))
        (meaning : stepRankArcWork avoid R x y lo hi item tail =
          if rankArcFinishCheck avoid item.inheritedHit
            (rankArcFieldHitBit R x y ((rankArcTerminalMode avoid).field node)) then some tail else none) : conclusion := by
      obtain ⟨saved, start, frame, rest, intersection, full, update⟩ :=
        startRankArcPackedVisit_steps (tape := tape) (cursor := cursor) space metadata packed ramStack fits
      obtain ⟨k, out, dispatch, stack, yes, test, changed, cost⟩ :=
        dispatchRankArcTerminal_steps (tape := tape) (cursor := cursor) avoid item.inheritedHit _
          space (metadata.congr update) (packed.congr update) valid positive point full terminal
          frame rest (by omega)
      have hit : lo < hi ∧ node.interval.1 < hi ∧ lo < node.interval.2 := by omega
      have testWord : saved.reg 6 = some (.word 1) := by
        simpa [comparisonWord, hit] using intersection
      have run : Exec tape (visitRankArcNode slots avoid) σ cursor (27 + (k + 1)) (.normal out cursor) :=
        Exec.seqNormal start (Exec.iteNonzero testWord (rankArcVisit_one_ne_zero oneFits) dispatch)
      have digits :
          Nat.clog 2 (arcFieldPieceCount ((rankArcTerminalMode avoid).field node) + 1) ≤
            Nat.clog 2 (pieceCap + 1) :=
        Nat.clog_mono_right 2 (Nat.succ_le_succ (((rankArcTerminalMode avoid).pieceCount_le node).trans cap))
      exact finish _ meaning run stack yes test (update.trans changed) (by dsimp [overhead]; omega)
    rcases item with ⟨depth, tree, inherited⟩
    cases packedTree with
    | @leaf address vectorBase node packed =>
      by_cases outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo
      · exact skip packed outside (by simp [stepRankArcWork, outside])
      · apply stop packed validTree treeCap outside (by simp)
        cases avoid <;> simp [stepRankArcWork, outside, rankArcTerminalMode, RankArcFieldMode.field]
    | @branch depth address vectorBase last node children childAddr packed vectorFits clean cells descend =>
      by_cases outside : hi ≤ lo ∨ hi ≤ node.interval.1 ∨ node.interval.2 ≤ lo
      · exact skip packed outside (by simp [stepRankArcWork, outside])
      · by_cases whole : lo ≤ node.interval.1 ∧ node.interval.2 ≤ hi
        · apply stop packed validTree.1 treeCap.1 outside (by simp [whole])
          cases avoid <;> simp [stepRankArcWork, outside, whole, rankArcTerminalMode, RankArcFieldMode.field]
        · let nextBit := inherited || rankArcFieldHitBit R x y node.own
          let next := (List.finRange (last + 1)).map (fun i ↦ RankArcWork.mk depth (children i) nextBit) ++ tail
          have meaning : stepRankArcWork avoid R x y lo hi ⟨depth + 1, .branch node last children, inherited⟩ tail =
              some next := by
            simp [stepRankArcWork, outside, whole, next, nextBit]
          have successorPaid : 1 + rankArcWorkBudget lo hi next =
              rankArcWorkBudget lo hi (⟨depth + 1, .branch node last children, inherited⟩ :: tail) := by
            simpa only [meaning] using
              stepRankArcWork_budget avoid R x y lo hi ⟨depth + 1, .branch node last children, inherited⟩ tail
          have predecessorBudget :
              rankArcWorkBudget lo hi (⟨depth + 1, .branch node last children, inherited⟩ :: tail) ≤ maxFrames :=
            budget
          have nextBudget : rankArcWorkBudget lo hi next ≤ maxFrames := by omega
          have countNext : next.length = tail.length + (last + 1) := by
            simp [next, Nat.add_comm]
          have enough : rawTail.length + (last + 1) ≤ maxFrames := by
            have := (rankArcWork_length_le_budget lo hi next).trans nextBudget
            omega
          obtain ⟨saved, start, frame, rest, intersection, full, update⟩ :=
            startRankArcPackedVisit_steps (tape := tape) (cursor := cursor) space metadata packed ramStack fits
          obtain ⟨k, out, dispatch, newStack, yes, test, changed, cost⟩ :=
            dispatchRankArcExpansion_steps (tape := tape) (cursor := cursor)
              (rankArcChildAddressWord childAddr) avoid inherited _ space (metadata.congr update)
              (packed.congr update) validTree.1 positive point full (by simp [whole]) frame rest enough
              vectorFits clean (fun i hi ↦ by
                rw [update _ (by omega) (disjoint_left.mp clean ⟨by omega, by omega⟩)]
                simpa [rankArcChildAddressWord, hi] using cells ⟨i, hi⟩)
          have hit : lo < hi ∧ node.interval.1 < hi ∧ lo < node.interval.2 := by omega
          have testWord : saved.reg 6 = some (.word 1) := by
            simpa [comparisonWord, hit] using intersection
          have run : Exec tape (visitRankArcNode slots avoid) σ cursor (27 + (k + 1)) (.normal out cursor) :=
            Exec.seqNormal start (Exec.iteNonzero testWord (rankArcVisit_one_ne_zero oneFits) dispatch)
          let rawNext := ((List.range (last + 1)).map fun i ↦
            (rankArcChildAddressWord childAddr i, if nextBit then (1 : BitVec w) else 0)) ++ rawTail
          have newChildren := rankArcPackedWork_children childAddr children nextBit descend validTree.2 treeCap.2
          have nextLink : List.Forall₂
              (RankArcPackedWork (slots.mutable maxFrames) out.memory R left right pieceCap) rawNext next :=
            List.rel_append (newChildren.imp (fun _ _ h ↦ h.congr (update.trans changed)))
              (keepTail (update.trans changed))
          have rawTest : out.reg 7 = some (comparisonWord w !rawNext.isEmpty) := test
          have nextReady : RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y next out :=
            ⟨rawNext, newStack, nextLink, metadata.congr (update.trans changed), nextBudget, yes,
              by simpa only [rankArc_isEmpty_eq nextLink.length_eq] using rawTest⟩
          have pieces : arcFieldPieceCount node.own ≤ pieceCap :=
            (RankArcFieldMode.own.pieceCount_le node).trans treeCap.1
          have digits : Nat.clog 2 (arcFieldPieceCount node.own + 1) ≤ Nat.clog 2 (pieceCap + 1) :=
            Nat.clog_mono_right 2 (Nat.succ_le_succ pieces)
          refine ⟨_, out, run, update.trans changed, ?_⟩
          rw [meaning]
          exact ⟨nextReady, by dsimp [overhead]; omega⟩

#print axioms dispatchRankArcTerminal_steps
#print axioms dispatchRankArcExpansion_steps
#print axioms visitRankArcNode_outside_steps
#print axioms visitRankArcNode_refines

end BaselineAudit
