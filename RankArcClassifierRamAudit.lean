module

public import RankArcQueryLoopRamAudit
public import RankArcControlSlotRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def rankArcClassWord (w : ℕ) : Option Bool → Value w
  | none => .word 0
  | some true => .word 1
  | some false => .word 2

@[expose] public def classifyPackedRankArcRange (slots : RankArcQuerySlots) (rootSlot : ℕ) : Stmt :=
  let readRoot := loadRankArcControl 4 4 rootSlot
  .seq readRoot (.seq (queryRankArcRange slots false)
    (.ite 6 (.seq readRoot (.seq (queryRankArcRange slots true) (.prim (.wordBinary .add 6 6 6))))
      (.prim (.wordConst 6 1))))

public theorem classifyPackedRankArcRange_steps
    {w maxFrames pieceCap lo hi depth rootSlot rootAddress : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress tree)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (rootFits : rootSlot < 2 ^ w) (rootClean : rootSlot ∉ slots.mutable maxFrames)
    (rootCell : σ.memory (BitVec.ofNat w rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (budget : rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ maxFrames) :
    let q := (13 * Nat.clog 2 (pieceCap + 1) + 115) *
      rankRangeProbes RankArcCacheNode.interval lo hi tree + 2
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (classifyPackedRankArcRange slots rootSlot) σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (classifyPackedRankArcRange slots rootSlot).toProgram)
        tape (σ.at 0) cursor steps (out.at (classifyPackedRankArcRange slots rootSlot).size) cursor ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      out.reg 6 = some (rankArcClassWord w (cachedRankArcClassifier R x y tree lo hi)) ∧
      steps ≤ 2 * q + 7 := by
  intro q
  obtain ⟨first, rootRead, rootReg, firstMemory, _⟩ :=
    loadRankArcControl_exec (tape := tape) (cursor := cursor) 4 4 rootFits rootCell
  have firstUpdate : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory first.memory :=
    fun _ _ _ ↦ by rw [firstMemory]
  obtain ⟨k, covered, coverRun, _, coverUpdate, firstResult, coverCost⟩ :=
    queryRankArcRange_steps (tape := tape) (cursor := cursor) false space
      (metadata.congr firstUpdate) (packed.congr firstUpdate) valid cap positive point rootReg budget
  have coveredMemory := firstUpdate.trans coverUpdate
  have coverBit : cachedRankArcBitRangeCheck false R x lo hi y tree false =
      cachedRankArcRangeCheck false R x lo hi y tree ⊤ := by
    simpa using cachedRankArcBitRangeCheck_eq false R x lo hi y tree (⊤ : WithTop ℝ)
  have frameWidth := space.frameFits
  have oneFits : 1 < 2 ^ w := by omega
  by_cases allCovered : cachedRankArcRangeCheck false R x lo hi y tree ⊤ = true
  · have test : covered.reg 6 = some (.word 1) := by
      simpa [coverBit, allCovered, comparisonWord] using firstResult
    have one : (1 : BitVec w) ≠ 0 := by
      intro equal
      have := congrArg BitVec.toNat equal
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits] at this
    let out := covered.writeWord 6 1
    have yes : Exec tape (.prim (.wordConst 6 1)) covered cursor 1 (.normal out cursor) :=
      Exec.wordConst 6 oneFits
    have run : Exec tape (classifyPackedRankArcRange slots rootSlot) σ cursor (2 + (k + (1 + 1)))
        (.normal out cursor) := Exec.seqNormal rootRead (Exec.seqNormal coverRun (Exec.iteNonzero test one yes))
    refine ⟨_, out, run, ?_, coveredMemory, ?_, ?_⟩
    · simpa [Reaches] using run.compile_correct (classifyPackedRankArcRange slots rootSlot).toProgram 0
        (classifyPackedRankArcRange slots rootSlot).contains_toProgram
    · simp [cachedRankArcClassifier, allCovered, rankArcClassWord, out]
    · change k ≤ q at coverCost
      omega
  · have coverFalse : cachedRankArcRangeCheck false R x lo hi y tree ⊤ = false :=
      Bool.eq_false_of_not_eq_true allCovered
    have test : covered.reg 6 = some (.word 0) := by
      simpa [coverBit, coverFalse, comparisonWord] using firstResult
    obtain ⟨second, secondRead, secondRoot, secondMemory, _⟩ :=
      loadRankArcControl_exec (tape := tape) (cursor := cursor) (σ := covered) 4 4 rootFits
        ((coveredMemory rootSlot rootFits rootClean).trans rootCell)
    have secondUpdate : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory second.memory := by
      intro a afit clean
      rw [secondMemory, coveredMemory a afit clean]
    obtain ⟨l, avoided, avoidRun, _, avoidUpdate, secondResult, avoidCost⟩ :=
      queryRankArcRange_steps (tape := tape) (cursor := cursor) true space
        (metadata.congr secondUpdate) (packed.congr secondUpdate) valid cap positive point secondRoot budget
    let noHit := cachedRankArcRangeCheck true R x lo hi y tree ⊤
    have avoidBit : cachedRankArcBitRangeCheck true R x lo hi y tree false = noHit := by
      simpa [noHit] using cachedRankArcBitRangeCheck_eq true R x lo hi y tree (⊤ : WithTop ℝ)
    let out := avoided.writeWord 6 (if noHit then 2 else 0)
    have tagged : avoided.reg 6 = some (.word (if noHit then 1 else 0)) := by
      simpa only [avoidBit, comparisonWord] using secondResult
    have encode : Exec tape (.prim (.wordBinary .add 6 6 6)) avoided cursor 1 (.normal out cursor) :=
      Exec.wordBinary .add 6 6 6 tagged tagged (by
        split <;> simp [evalWordBinary]
        exact BitVec.ofNat_add_ofNat 1 1)
    have sub : Exec tape (.seq (loadRankArcControl 4 4 rootSlot)
        (.seq (queryRankArcRange slots true) (.prim (.wordBinary .add 6 6 6))))
        covered cursor (2 + (l + 1)) (.normal out cursor) :=
      Exec.seqNormal secondRead (Exec.seqNormal avoidRun encode)
    have run : Exec tape (classifyPackedRankArcRange slots rootSlot) σ cursor
        (2 + (k + (2 + (l + 1) + 2))) (.normal out cursor) :=
      Exec.seqNormal rootRead (Exec.seqNormal coverRun (Exec.iteZeroNormal test sub))
    refine ⟨_, out, run, ?_, secondUpdate.trans avoidUpdate, ?_, ?_⟩
    · simpa [Reaches] using run.compile_correct (classifyPackedRankArcRange slots rootSlot).toProgram 0
        (classifyPackedRankArcRange slots rootSlot).contains_toProgram
    · have code : cachedRankArcClassifier R x y tree lo hi = if noHit then some false else none := by
        simp [cachedRankArcClassifier, coverFalse, noHit]
      rw [code]
      by_cases accepted : noHit = true <;> simp [out, accepted, rankArcClassWord]
    · change k ≤ q at coverCost
      change l ≤ q at avoidCost
      omega

#print axioms classifyPackedRankArcRange_steps

end BaselineAudit
