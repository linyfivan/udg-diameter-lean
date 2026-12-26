module

public import RankArcVisitRamAudit
public import RankArcWorkLoopRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def initRankArcWork (slots : RankArcQuerySlots) : Stmt :=
  .seq (.prim (.wordConst 5 slots.stack))
    (.seq (.prim (.wordConst 6 0))
      (.seq pushRankArcWork (finishRankArcExpansion slots)))

@[expose] public def queryRankArcRange (slots : RankArcQuerySlots) (avoid : Bool) : Stmt :=
  .seq (initRankArcWork slots) (.loop 7 (visitRankArcNode slots avoid))

public theorem initRankArcWork_steps {w maxFrames pieceCap lo hi depth rootAddress : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress tree)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (rootReg : σ.reg 4 = some (.word (BitVec.ofNat w rootAddress)))
    (budget : rankArcWorkBudget lo hi [⟨depth, tree, false⟩] ≤ maxFrames) :
    ∃ out, Exec tape (initRankArcWork slots) σ cursor 11 (.normal out cursor) ∧
      RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y [⟨depth, tree, false⟩] out ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory := by
  have enough : 1 ≤ maxFrames := (rankArcWork_length_le_budget lo hi [⟨depth, tree, false⟩]).trans budget
  have fits := space.cursorFits enough
  let withBase := σ.writeWord 5 (BitVec.ofNat w slots.stack)
  let withBit := withBase.writeWord 6 0
  have setBase : Exec tape (.prim (.wordConst 5 slots.stack)) σ cursor 1 (.normal withBase cursor) :=
    Exec.wordConst 5 (by omega)
  have setBit : Exec tape (.prim (.wordConst 6 0)) withBase cursor 1 (.normal withBit cursor) :=
    Exec.wordConst 6 (Nat.two_pow_pos w)
  have empty : RankArcStackReady slots.stack [] withBit := by
    exact ⟨by simp [withBit, withBase, Store.writeWord], trivial⟩
  have pointer : withBit.reg 4 = some (.word (BitVec.ofNat w rootAddress)) := by
    simpa [withBit, withBase, Store.writeWord] using rootReg
  obtain ⟨pushed, push, _, singleton, written, _⟩ :=
    pushRankArcStack_steps (tape := tape) (cursor := cursor) fits empty pointer
      (by simp [withBit] : withBit.reg 6 = some (.word 0))
  have oneFits : 1 < 2 ^ w := by
    have frameFit := space.frameFits
    omega
  obtain ⟨out, accept, stack, result, test, unchanged⟩ :=
    finishRankArcExpansion_steps (tape := tape) (cursor := cursor) oneFits fits singleton
  have update : RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory := by
    intro a addressFits clean
    have outside : a ∉ Ico (slots.stack + 2 * ([] : List (BitVec w × BitVec w)).length)
        (slots.stack + 2 * ([] : List (BitVec w × BitVec w)).length + 2) := by
      intro h
      have lower := h.1
      have upper := h.2
      exact clean (Or.inl (Or.inl ⟨by simp at lower; exact lower, by simp at upper; omega⟩))
    rw [unchanged, written a addressFits outside]
    rfl
  have link : RankArcPackedWork (slots.mutable maxFrames) out.memory R left right pieceCap
      (BitVec.ofNat w rootAddress, 0) ⟨depth, tree, false⟩ :=
    ⟨rootAddress, rfl, rfl, packed.congr update, valid, cap⟩
  have run : Exec tape (initRankArcWork slots) σ cursor 11 (.normal out cursor) :=
    Exec.seqNormal setBase (Exec.seqNormal setBit (Exec.seqNormal push accept))
  exact ⟨out, run, ⟨_, stack, .cons link .nil, metadata.congr update, budget, result, test⟩, update⟩

public theorem queryRankArcRange_steps
    {w maxFrames pieceCap lo hi depth rootAddress : ℕ} {slots : RankArcQuerySlots}
    {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (avoid : Bool)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (packed : RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress tree)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (rootReg : σ.reg 4 = some (.word (BitVec.ofNat w rootAddress)))
    (budget : rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ maxFrames) :
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (queryRankArcRange slots avoid) σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (queryRankArcRange slots avoid).toProgram)
        tape (σ.at 0) cursor steps (out.at (queryRankArcRange slots avoid).size) cursor ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      out.reg 6 = some (comparisonWord w (cachedRankArcBitRangeCheck avoid R x lo hi y tree false)) ∧
      steps ≤ (13 * Nat.clog 2 (pieceCap + 1) + 115) *
        rankRangeProbes RankArcCacheNode.interval lo hi tree + 2 := by
  let pending := [RankArcWork.mk depth tree false]
  have initialBudget : rankArcWorkBudget lo hi pending = rankRangeProbes RankArcCacheNode.interval lo hi tree := by
    simp [pending, rankArcWorkBudget]
  obtain ⟨initialized, init, ready, originalMemory⟩ :=
    initRankArcWork_steps (tape := tape) (cursor := cursor) space metadata packed valid cap rootReg
      (show rankArcWorkBudget lo hi pending ≤ maxFrames by rwa [initialBudget])
  have oneFits : 1 < 2 ^ w := by
    have frameFit := space.frameFits
    omega
  obtain ⟨k, out, loop, loopMemory, result, paid⟩ :=
    execRankArcWorkLoop (tape := tape) (cursor := cursor) avoid R x y lo hi
      (13 * Nat.clog 2 (pieceCap + 1) + 103) (visitRankArcNode slots avoid)
      (RankArcWorkReady slots maxFrames pieceCap lo hi R left right x y)
      (fun s t ↦ RankArcMemoryPreserved (slots.mutable maxFrames) s.memory t.memory)
      (fun _ _ _ _ ↦ rfl) (fun a b ↦ a.trans b) oneFits
      (fun _ _ ⟨_, _, _, _, _, _, test⟩ ↦ test)
      (fun _ _ ⟨_, _, _, _, _, accepted, _⟩ ↦ accepted)
      (fun item tail _ h ↦ visitRankArcNode_refines avoid item tail space positive point h)
      pending ready
  have run : Exec tape (queryRankArcRange slots avoid) σ cursor (11 + k) (.normal out cursor) :=
    Exec.seqNormal init loop
  have bit : (runRankArcWork avoid R x y lo hi pending).1 =
      cachedRankArcBitRangeCheck avoid R x lo hi y tree false := by
    simpa [pending, rankArcWorkValue] using (runRankArcWork_spec avoid R x y lo hi pending).1
  refine ⟨_, out, run, ?_, originalMemory.trans loopMemory, by simpa only [bit] using result, ?_⟩
  · simpa [Reaches] using run.compile_correct (queryRankArcRange slots avoid).toProgram 0
      (queryRankArcRange slots avoid).contains_toProgram
  · rw [initialBudget] at paid
    change k + 10 ≤ (13 * Nat.clog 2 (pieceCap + 1) + 115) *
      rankRangeProbes RankArcCacheNode.interval lo hi tree + 1 at paid
    omega

public theorem queryCanonicalRankArcRange_steps
    {A : Type*} {w maxFrames lo hi fanout depth base length rootAddress : ℕ}
    {slots : RankArcQuerySlots} {R left right x y : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (avoid : Bool) (start stop : A → ℕ) (center : A → ℝ × ℝ) (records : Finset A)
    (fanoutPos : 0 < fanout) (nonempty : 0 < length) (capacity : length ≤ fanout ^ depth)
    (space : RankArcQuerySpace w slots maxFrames)
    (metadata : RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory)
    (positive : left < right) (point : x ∈ Icc left right)
    (full : ∀ r ∈ records, ∀ a ∈ Icc left right, 0 ≤ R - (a - (center r).1)^2)
    (rootReg : σ.reg 4 = some (.word (BitVec.ofNat w rootAddress)))
    (scratch : 1 + 2 * fanout * depth ≤ maxFrames)
    (packed : RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress
      (buildRankArcCache start stop center R left right (canonicalRankLayout fanout depth base length) records)) :
    let cache := buildRankArcCache start stop center R left right (canonicalRankLayout fanout depth base length) records
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (queryRankArcRange slots avoid) σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (queryRankArcRange slots avoid).toProgram)
        tape (σ.at 0) cursor steps (out.at (queryRankArcRange slots avoid).size) cursor ∧
      RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
      out.reg 6 = some (comparisonWord w (cachedRankArcRangeCheck avoid R x lo hi y cache ⊤)) ∧
      steps ≤ (13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
        (1 + 2 * fanout * depth) + 2 := by
  intro cache
  let tree := canonicalRankLayout fanout depth base length
  have probes : rankRangeProbes RankArcCacheNode.interval lo hi cache ≤ 1 + 2 * fanout * depth := by
    dsimp only [cache]
    rw [rankArcCacheProbes_eq]
    have count := (rankRangeProbes_le tree
      (canonicalRankLayout_valid fanout depth base length fanoutPos nonempty capacity)
      (canonicalRankLayout_disjointFanout fanout depth base length fanoutPos nonempty capacity)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two lo hi tree.block)) _)
    simpa [tree, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using count
  have valid := buildRankArcCache_fieldsValid start stop center R left right positive tree records full
  obtain ⟨k, out, run, compiled, written, result, cost⟩ :=
    queryRankArcRange_steps (tape := tape) (cursor := cursor) avoid space metadata packed valid
      (rankArcCacheTotalPieces_caps cache) positive point rootReg (probes.trans scratch)
  have value : cachedRankArcBitRangeCheck avoid R x lo hi y cache false =
      cachedRankArcRangeCheck avoid R x lo hi y cache ⊤ := by
    simpa using cachedRankArcBitRangeCheck_eq avoid R x lo hi y cache (⊤ : WithTop ℝ)
  change out.reg 6 = some (comparisonWord w (cachedRankArcBitRangeCheck avoid R x lo hi y cache false)) at result
  rw [value] at result
  exact ⟨k, out, run, compiled, written, result,
    cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ probes) _)⟩

#print axioms initRankArcWork_steps
#print axioms queryRankArcRange_steps
#print axioms queryCanonicalRankArcRange_steps

end BaselineAudit
