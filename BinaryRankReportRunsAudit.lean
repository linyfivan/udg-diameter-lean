module

public import BinaryRankReportProgramAudit
public import BinaryRankReportLengthAudit
public import IntervalCoalesceRamAudit
public import RankCachedReportAudit
public import RankArcCacheFieldsAudit
public import RankArcRangeLazyAudit
public import RankArcTreePieceCapAudit
public import CanonicalRankLayoutAudit
public import RankArcCacheBuildAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def reportRunsSetup (L : BinaryReportLayout) (outBaseSlot destSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 L.outSlot)
    (.seq (loadRankArcControl 1 1 outBaseSlot)
      (.seq (.prim (.wordBinary .sub 0 0 1))
        (.seq (.prim (.wordConst 5 3))
          (.seq (.prim (.wordBinary .div 0 0 5))
            (.seq (.prim (.wordConst 5 1)) (loadRankArcControl 2 2 destSlot))))))

@[expose] public def binaryReportRunsProgram (L : BinaryReportLayout) (outBaseSlot destSlot : ℕ) :
    Stmt :=
  .seq (binaryReportProgram L) (.seq (reportRunsSetup L outBaseSlot destSlot) coalesceRunsProgram)

public theorem binaryReportRunsProgram_slotsOnly (L : BinaryReportLayout) (outBaseSlot destSlot : ℕ) :
    binaryReportRunsProgram L outBaseSlot destSlot =
      binaryReportRunsProgram
        { L with maxFrames := 0, stackBase := 0, outBase := 0, height := 0, outCap := 0 }
        outBaseSlot destSlot := rfl

public theorem binaryReportRunsProgram_eq_of_slots {L L' : BinaryReportLayout} (outBaseSlot destSlot : ℕ)
    (query : L.query = L'.query) (root : L.rootSlot = L'.rootSlot) (top : L.topSlot = L'.topSlot)
    (base : L.baseSlot = L'.baseSlot) (outSlot : L.outSlot = L'.outSlot)
    (heightSlot : L.heightSlot = L'.heightSlot) :
    binaryReportRunsProgram L outBaseSlot destSlot = binaryReportRunsProgram L' outBaseSlot destSlot := by
  rw [binaryReportRunsProgram_slotsOnly L, binaryReportRunsProgram_slotsOnly L']
  cases L
  cases L'
  dsimp only at query root top base outSlot heightSlot
  subst query root top base outSlot heightSlot
  rfl

public theorem reportRunsSetup_exec {w n dest outBaseSlot destSlot : ℕ} {L : BinaryReportLayout}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (slotFits : L.outSlot < 2 ^ w)
    (endFits : L.outBase + 3 * n < 2 ^ w) (threeFits : 3 < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w L.outSlot) = some (.word (BitVec.ofNat w (L.outBase + 3 * n))))
    (outBaseSlotFits : outBaseSlot < 2 ^ w) (destSlotFits : destSlot < 2 ^ w)
    (outBaseCell : σ.memory (BitVec.ofNat w outBaseSlot) = some (.word (BitVec.ofNat w L.outBase)))
    (destCell : σ.memory (BitVec.ofNat w destSlot) = some (.word (BitVec.ofNat w dest))) :
    ∃ out : Store w, Exec tape (reportRunsSetup L outBaseSlot destSlot) σ cursor 10 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w n)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w L.outBase)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w dest)) ∧
      out.reg 5 = some (.word 1) ∧ out.memory = σ.memory := by
  obtain ⟨s1, e1, r10, m1, _⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 0 7 slotFits cell
  obtain ⟨s2, e2, r21, m2, o2⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 1 1
    outBaseSlotFits (by rw [m1]; exact outBaseCell)
  have r20 : s2.reg 0 = some (.word (BitVec.ofNat w (L.outBase + 3 * n))) := by
    rw [o2 0 (by decide) (by decide)]; exact r10
  have diff : BitVec.ofNat w (L.outBase + 3 * n) - BitVec.ofNat w L.outBase = BitVec.ofNat w (3 * n) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1
    omega
  let s3 := s2.writeWord 0 (BitVec.ofNat w (3 * n))
  have e3 : Exec tape (.prim (.wordBinary .sub 0 0 1)) s2 cursor 1 (.normal s3 cursor) := by
    have := Exec.wordBinary (tape := tape) (cursor := cursor) .sub 0 0 1
      (a := BitVec.ofNat w (L.outBase + 3 * n)) (b := BitVec.ofNat w L.outBase) (result := BitVec.ofNat w (3 * n))
      (σ := s2) r20 r21
      (by simp [evalWordBinary, diff])
    simpa [s3] using this
  let s4 := s3.writeWord 5 (BitVec.ofNat w 3)
  have e4 : Exec tape (.prim (.wordConst 5 3)) s3 cursor 1 (.normal s4 cursor) := Exec.wordConst 5 threeFits
  have nonzero : BitVec.ofNat w 3 ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt threeFits] at this
  have quotient : (BitVec.ofNat w (3 * n)).udiv (BitVec.ofNat w 3) = BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega : 3 * n < 2 ^ w),
      Nat.mod_eq_of_lt threeFits, Nat.mod_eq_of_lt (by omega : n < 2 ^ w)]
  let s5 := s4.writeWord 0 (BitVec.ofNat w n)
  have e5 : Exec tape (.prim (.wordBinary .div 0 0 5)) s4 cursor 1 (.normal s5 cursor) := by
    have := Exec.wordBinary (tape := tape) (cursor := cursor) .div 0 0 5
      (a := BitVec.ofNat w (3 * n)) (b := BitVec.ofNat w 3) (result := BitVec.ofNat w n)
      (σ := s4) (by simp [s4, s3, Store.writeWord]) (by simp [s4, Store.writeWord])
      (by simp only [evalWordBinary]; rw [ite_eq_right nonzero, quotient])
    simpa [s5] using this
  let s6 := s5.writeWord 5 (BitVec.ofNat w 1)
  have e6 : Exec tape (.prim (.wordConst 5 1)) s5 cursor 1 (.normal s6 cursor) := Exec.wordConst 5 (by omega)
  have m6 : s6.memory = σ.memory := by simp [s6, s5, s4, s3, Store.writeWord, m2, m1]
  obtain ⟨s7, e7, r72, m7, o7⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 2 2
    destSlotFits (by rw [m6]; exact destCell)
  refine ⟨s7, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 e7))))), ?_, ?_, r72, ?_, by rw [m7, m6]⟩
  · rw [o7 0 (by decide) (by decide)]; simp [s6, s5, Store.writeWord]
  · rw [o7 1 (by decide) (by decide)]; simp [s6, s5, s4, s3, Store.writeWord, r21]
  · rw [o7 5 (by decide) (by decide)]; simp [s6, Store.writeWord]

public theorem coalesceRunsSteps_le (runs : List (ℕ × ℕ)) :
    coalesceRunsSteps runs ≤ 17 * runs.length + 10 := by
  have := coalesceRuns_length runs
  unfold coalesceRunsSteps
  split <;> omega

public theorem binaryReportRunsProgram_steps
    {w depth pieceCap P rootAddress lo hi dest outBaseSlot destSlot : ℕ}
    {L : BinaryReportLayout} {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : BinaryReportSpace w L)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ L.maxFrames) (capacity : hi - lo ≤ L.outCap)
    (destFits : dest + 3 * L.outCap < 2 ^ w)
    (apart : L.outBase + 3 * L.outCap ≤ dest ∨ dest + 3 * L.outCap ≤ L.outBase)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (heightFit : L.height < 2 ^ w)
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (heightReg : σ.reg 3 = some (.word (BitVec.ofNat w L.height)))
    (outReg : σ.reg 4 = some (.word (BitVec.ofNat w L.outBase)))
    (baseCell : σ.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)))
    (rootCell : σ.memory (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (radiusCell : σ.memory (BitVec.ofNat w L.query.radius) = some (.real R))
    (xCell : σ.memory (BitVec.ofNat w L.query.queryX) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w L.query.queryY) = some (.real y))
    (outBaseSlotFits : outBaseSlot < 2 ^ w) (destSlotFits : destSlot < 2 ^ w)
    (outBaseSlotClean : outBaseSlot ∉ L.writes) (destSlotClean : destSlot ∉ L.writes)
    (outBaseCell : σ.memory (BitVec.ofNat w outBaseSlot) = some (.word (BitVec.ofNat w L.outBase)))
    (destCell : σ.memory (BitVec.ofNat w destSlot) = some (.word (BitVec.ofNat w dest)))
    (packed : RankArcPackedTreeMemory L.writes σ.memory rootAddress tree) :
    let report := binaryRankReport (cachedRankArcClassifier R x y tree) L.height lo hi
    let runs := coalesceRuns report.1
    let program := binaryReportRunsProgram L outBaseSlot destSlot
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      RunPairWords out.memory dest runs ∧
      out.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * runs.length))) ∧
      RankArcMemoryPreserved (L.writes ∪ Ico dest (dest + 3 * L.outCap)) σ.memory out.memory ∧
      k ≤ (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 91) * (2 * report.2 + 1) + 35 := by
  intro report runs program
  obtain ⟨kr, mid, runReport, _, entries, cursorCell, preserved, reportCost⟩ :=
    binaryReportProgram_steps (tape := tape) (cursor := cursor) space valid cap positive point probes
      budget capacity loFit hiFit heightFit loReg hiReg heightReg outReg baseCell rootCell radiusCell
      xCell yCell packed
  obtain ⟨rawCalls, rawSpan⟩ :=
    binaryRankReport_rawLength_bounds (cachedRankArcClassifier R x y tree) L.height lo hi
  change report.1.length ≤ report.2 at rawCalls
  change report.1.length ≤ hi - lo at rawSpan
  have outArea := space.outAreaFits
  have wordFits := space.wordFits
  have outBaseKept : mid.memory (BitVec.ofNat w outBaseSlot) = some (.word (BitVec.ofNat w L.outBase)) := by
    rw [preserved outBaseSlot outBaseSlotFits outBaseSlotClean]; exact outBaseCell
  have destKept : mid.memory (BitVec.ofNat w destSlot) = some (.word (BitVec.ofNat w dest)) := by
    rw [preserved destSlot destSlotFits destSlotClean]; exact destCell
  obtain ⟨set, setRun, c0, c1, c2, c5, setMem⟩ :=
    reportRunsSetup_exec (tape := tape) (cursor := cursor) (n := report.1.length) (dest := dest)
      space.outFits (by omega) wordFits cursorCell outBaseSlotFits destSlotFits outBaseKept destKept
  obtain ⟨out, coalesceRun, _, _, endP, encoded, frame⟩ :=
    coalesceRunsProgram_exec (tape := tape) (cursor := cursor) c0 c1 c2 c5 (by omega) (by omega)
      (by omega) (by rw [setMem]; exact entries)
  have run : Exec tape program σ cursor (kr + (10 + coalesceRunsSteps report.1)) (.normal out cursor) :=
    Exec.seqNormal runReport (Exec.seqNormal setRun coalesceRun)
  have shrink := coalesceRuns_length report.1
  refine ⟨_, out, run, ?_, encoded, endP, ?_, ?_⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · intro a aFits clean
    have notWrites : a ∉ L.writes := fun h ↦ clean (Or.inl h)
    have notDest : a ∉ Ico dest (dest + 3 * L.outCap) := fun h ↦ clean (Or.inr h)
    simp only [mem_Ico, not_and_or, not_le, not_lt] at notDest
    have outside : OutsidePositions dest (3 * (coalesceRuns report.1).length) (BitVec.ofNat w a) := by
      unfold OutsidePositions
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aFits]
      have runsEq : runs.length = (coalesceRuns report.1).length := rfl
      omega
    rw [frame _ outside, setMem]
    exact preserved a aFits notWrites
  · have steps := coalesceRunsSteps_le report.1
    have reportCost' : kr ≤ (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 82) *
        (2 * report.2 + 1) + 15 := reportCost
    have expand : (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 91) * (2 * report.2 + 1) =
        (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 82) * (2 * report.2 + 1) +
          9 * (2 * report.2 + 1) := by ring
    omega

public theorem cachedRankArcReport_exact {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right x y : ℝ) {depth height lo hi : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A) (layout : tree.isRankLayout)
    (positive : left < right) (point : x ∈ Icc left right)
    (full : ∀ r ∈ records, ∀ a ∈ Icc left right, 0 ≤ R - (a - (center r).1)^2)
    (lower : tree.block.1 ≤ lo) (upper : hi ≤ tree.block.2) (nonempty : lo < hi)
    (fits : hi - lo ≤ 2 ^ height) :
    let cache := buildRankArcCache start stop center R left right tree records
    let report := binaryRankReport (cachedRankArcClassifier R x y cache) height lo hi
    let runs := coalesceRuns report.1
    (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
      ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ lowerCircularArc R (center r).1 (center r).2 x ≤ y) ∧
    report.2 ≤ 1 + 4 * height * runs.length := by
  classical
  intro cache report runs
  let arcHeight := fun r ↦ lowerCircularArc R (center r).1 (center r).2 x
  have classify : cachedRankArcClassifier R x y cache =
      cachedRankClassifier y (buildRankQueryCache start stop arcHeight tree records) := by
    funext l h
    rw [cachedRankArcClassifier_eq, evaluateRankArcCache_eq start stop center R left right positive tree
      records full point]
  have correct := cachedRankClassifier_correct records start stop arcHeight y tree layout
  rw [← classify] at correct
  obtain ⟨positiveRuns, separated, same, calls⟩ :=
    binaryRankReport_coalesced_on correct height lo hi lower upper nonempty fits
  exact ⟨positiveRuns, separated, by simpa [rankQueryHitBit, arcHeight] using same, calls⟩

public theorem canonicalReportRuns_steps {A : Type*}
    {w fanout depth base length rootAddress lo hi dest outBaseSlot destSlot : ℕ}
    {L : BinaryReportLayout} {R left right x y : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (start stop : A → ℕ) (center : A → ℝ × ℝ) (records : Finset A)
    (fanoutPos : 0 < fanout) (nonempty : 0 < length) (capacity : length ≤ fanout ^ depth)
    (space : BinaryReportSpace w L)
    (positive : left < right) (point : x ∈ Icc left right)
    (full : ∀ r ∈ records, ∀ a ∈ Icc left right, 0 ≤ R - (a - (center r).1)^2)
    (budget : 1 + 2 * fanout * depth ≤ L.maxFrames)
    (lower : base ≤ lo) (upper : hi ≤ base + length) (proper : lo < hi)
    (heightCap : hi - lo ≤ 2 ^ L.height) (outCap : hi - lo ≤ L.outCap)
    (destFits : dest + 3 * L.outCap < 2 ^ w)
    (apart : L.outBase + 3 * L.outCap ≤ dest ∨ dest + 3 * L.outCap ≤ L.outBase)
    (hiFit : hi < 2 ^ w) (heightFit : L.height < 2 ^ w)
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (heightReg : σ.reg 3 = some (.word (BitVec.ofNat w L.height)))
    (outReg : σ.reg 4 = some (.word (BitVec.ofNat w L.outBase)))
    (baseCell : σ.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)))
    (rootCell : σ.memory (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (radiusCell : σ.memory (BitVec.ofNat w L.query.radius) = some (.real R))
    (xCell : σ.memory (BitVec.ofNat w L.query.queryX) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w L.query.queryY) = some (.real y))
    (outBaseSlotFits : outBaseSlot < 2 ^ w) (destSlotFits : destSlot < 2 ^ w)
    (outBaseSlotClean : outBaseSlot ∉ L.writes) (destSlotClean : destSlot ∉ L.writes)
    (outBaseCell : σ.memory (BitVec.ofNat w outBaseSlot) = some (.word (BitVec.ofNat w L.outBase)))
    (destCell : σ.memory (BitVec.ofNat w destSlot) = some (.word (BitVec.ofNat w dest)))
    (packed : RankArcPackedTreeMemory L.writes σ.memory rootAddress
      (buildRankArcCache start stop center R left right (canonicalRankLayout fanout depth base length) records)) :
    let cache := buildRankArcCache start stop center R left right (canonicalRankLayout fanout depth base length) records
    let runs := coalesceRuns (binaryRankReport (cachedRankArcClassifier R x y cache) L.height lo hi).1
    let program := binaryReportRunsProgram L outBaseSlot destSlot
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      RunPairWords out.memory dest runs ∧
      out.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * runs.length))) ∧
      RankArcMemoryPreserved (L.writes ∪ Ico dest (dest + 3 * L.outCap)) σ.memory out.memory ∧
      (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
        ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ lowerCircularArc R (center r).1 (center r).2 x ≤ y) ∧
      k ≤ (2 * ((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) * (1 + 2 * fanout * depth) + 2) + 91) *
        (2 * (1 + 4 * L.height * runs.length) + 1) + 35 := by
  intro cache runs program
  let tree := canonicalRankLayout fanout depth base length
  have layout := canonicalRankLayout_valid fanout depth base length fanoutPos nonempty capacity
  have probes (l h : ℕ) : rankRangeProbes RankArcCacheNode.interval l h cache ≤ 1 + 2 * fanout * depth := by
    dsimp only [cache]
    rw [rankArcCacheProbes_eq]
    have count := (rankRangeProbes_le tree layout
      (canonicalRankLayout_disjointFanout fanout depth base length fanoutPos nonempty capacity)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two l h tree.block)) _)
    simpa [tree, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using count
  have valid := buildRankArcCache_fieldsValid start stop center R left right positive tree records full
  obtain ⟨k, out, run, compiled, encoded, endP, preserved, cost⟩ :=
    binaryReportRunsProgram_steps (tape := tape) (cursor := cursor) (dest := dest) space valid
      (rankArcCacheTotalPieces_caps cache) positive point probes budget outCap destFits apart
      (by omega) hiFit heightFit loReg hiReg heightReg outReg baseCell rootCell radiusCell xCell yCell
      outBaseSlotFits destSlotFits outBaseSlotClean destSlotClean outBaseCell destCell packed
  have block := canonicalRankLayout_block fanout depth base length
  obtain ⟨positiveRuns, separated, same, calls⟩ :=
    cachedRankArcReport_exact (height := L.height) start stop center R left right x y tree records layout
      positive point full (by rw [block]; exact lower) (by rw [block]; exact upper) proper heightCap
  refine ⟨k, out, run, compiled, encoded, endP, preserved, positiveRuns, separated, same, ?_⟩
  exact cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 calls) 1)) _)

#print axioms binaryReportRunsProgram_slotsOnly
#print axioms binaryReportRunsProgram_eq_of_slots
#print axioms reportRunsSetup_exec
#print axioms binaryReportRunsProgram_steps
#print axioms cachedRankArcReport_exact
#print axioms canonicalReportRuns_steps

end BaselineAudit
