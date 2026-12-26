module

public import QueryLinearizeAudit
public import RankArcListCacheSizeAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem cachedRankArcRangeCheck_list_eq {A : Type*} (avoid : Bool) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {x : ℝ} (point : x ∈ Icc lo hi) (l h : ℕ) (query inherited : WithTop ℝ) :
    cachedRankArcRangeCheck avoid R x l h query
        (buildRankArcCacheList start stop center R lo hi tree recs) inherited =
      cachedRankArcRangeCheck avoid R x l h query
        (buildRankArcCache start stop center R lo hi tree records) inherited := by
  rw [cachedRankArcRangeCheck_eq, cachedRankArcRangeCheck_eq,
    evaluateRankArcCache_list_eq start stop center R lo hi positive tree recs records same full point]

public theorem cachedRankArcClassifier_list_eq {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) (records : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ records)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {x : ℝ} (point : x ∈ Icc lo hi) (query : ℝ) :
    cachedRankArcClassifier R x query (buildRankArcCacheList start stop center R lo hi tree recs) =
      cachedRankArcClassifier R x query (buildRankArcCache start stop center R lo hi tree records) := by
  funext l h
  rw [cachedRankArcClassifier_eq, cachedRankArcClassifier_eq,
    evaluateRankArcCache_list_eq start stop center R lo hi positive tree recs records same full point]

public theorem queryListRankArcRange_linear_steps {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (slots : RankArcQuerySlots) (n : ℕ), 1 ≤ n → ∀ (records : Finset A),
        records.card ≤ 3 * n ^ 2 →
        ∀ (recs : List A), (∀ r, r ∈ recs ↔ r ∈ records) →
        ∀ (start stop : A → ℕ) (center : A → ℝ × ℝ) (R left right : ℝ), left < right →
        (∀ r ∈ records, start r < stop r) →
        (∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) →
        ∀ (length : ℕ), 0 < length → length ≤ 2 * records.card + 1 →
        let fanout := rankArcFanout length
        let depth := rankArcDepth length
        let cache := buildRankArcCacheList start stop center R left right
          (canonicalRankLayout fanout depth 0 length) recs
        ∀ (w maxFrames rootAddress lo hi : ℕ) (x y : ℝ) (σ : Store w)
          (tape : BitTape) (cursor : ℕ) (avoid : Bool),
          RankArcQuerySpace w slots maxFrames →
          RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory →
          x ∈ Icc left right →
          σ.reg 4 = some (.word (BitVec.ofNat w rootAddress)) →
          1 + 2 * fanout * depth ≤ maxFrames →
          RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress cache →
          ∃ (steps : ℕ) (out : Store w),
            Exec tape (queryRankArcRange slots avoid) σ cursor steps (.normal out cursor) ∧
            Steps (machineStep (queryRankArcRange slots avoid).toProgram)
              tape (σ.at 0) cursor steps (out.at (queryRankArcRange slots avoid).size) cursor ∧
            RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
            out.reg 6 = some (comparisonWord w (cachedRankArcRangeCheck avoid R x lo hi y cache ⊤)) ∧
            (steps : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, Cpos, cost⟩ := canonicalRankArcQueryCost_linear (A := A) ε hε
  refine ⟨C, Cpos, ?_⟩
  intro slots n hn records hN recs same start stop center R left right positive intervals full length
    nonempty fits fanout depth cache w maxFrames rootAddress lo hi x y σ tape cursor avoid space metaData
    point root scratch packed
  let tree := canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length
  have fanoutPos := (rankArcFanout_pos length).pos
  have capacity := rankArcParameters_fit length
  have probes : rankRangeProbes RankArcCacheNode.interval lo hi cache ≤ 1 + 2 * fanout * depth := by
    dsimp only [cache]
    rw [rankArcListCacheProbes_eq]
    have count := (rankRangeProbes_le tree
      (canonicalRankLayout_valid _ _ 0 length fanoutPos nonempty capacity)
      (canonicalRankLayout_disjointFanout _ _ 0 length fanoutPos nonempty capacity)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two lo hi tree.block)) _)
    simpa [tree, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using count
  have valid := buildRankArcCacheList_fieldsValid start stop center R left right positive tree recs
    (fun r mem ↦ full r ((same r).1 mem))
  have cap := buildRankArcCacheList_pieceCap_canonical start stop center R left right positive tree
    recs records same full
  obtain ⟨steps, out, exec, run, written, result, bounded⟩ :=
    queryRankArcRange_steps (tape := tape) (cursor := cursor) avoid space metaData packed valid cap
      positive point root (probes.trans scratch)
  have value : cachedRankArcBitRangeCheck avoid R x lo hi y cache false =
      cachedRankArcRangeCheck avoid R x lo hi y cache ⊤ := by
    simpa using cachedRankArcBitRangeCheck_eq avoid R x lo hi y cache (⊤ : WithTop ℝ)
  change out.reg 6 = some (comparisonWord w (cachedRankArcBitRangeCheck avoid R x lo hi y cache false))
    at result
  rw [value] at result
  have natBound : steps ≤ (13 * Nat.clog 2 (rankArcCacheTotalPieces
      (buildRankArcCache start stop center R left right tree records) + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 :=
    bounded.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ probes) _)
  have realBound : (steps : ℝ) ≤ (((13 * Nat.clog 2 (rankArcCacheTotalPieces
      (buildRankArcCache start stop center R left right tree records) + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) := by
    exact_mod_cast natBound
  exact ⟨steps, out, exec, run, written, result, realBound.trans
    (cost n hn records hN start stop center R left right positive intervals full length nonempty fits)⟩

private theorem listReport_arith {Q h r a Cq Ch : ℝ} (ha : 1 ≤ a) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Cq * a)
    (h0 : 0 ≤ h) (hh : h ≤ Ch * a) (hr : 0 ≤ r) :
    (2 * Q + 91) * (2 * (1 + 4 * h * r) + 1) + 35 ≤
      ((2 * Cq + 91) * (3 + 8 * Ch) + 35) * (a * a) * (r + 1) := by
  have a0 : 0 ≤ a := by linarith
  have Ch0 : 0 ≤ Ch * a := h0.trans hh
  have f1 : 2 * Q + 91 ≤ (2 * Cq + 91) * a := by nlinarith
  have hr1 : 1 ≤ a * (r + 1) := by nlinarith
  have f2 : 2 * (1 + 4 * h * r) + 1 ≤ (3 + 8 * Ch) * a * (r + 1) := by
    have hr' : h * r ≤ Ch * a * r := mul_le_mul_of_nonneg_right hh hr
    have hr'' : Ch * a * r ≤ Ch * a * (r + 1) := mul_le_mul_of_nonneg_left (by linarith) Ch0
    nlinarith
  have prod := mul_le_mul f1 f2 (by nlinarith) (by nlinarith)
  have extra : (35 : ℝ) ≤ 35 * (a * a) * (r + 1) := by nlinarith
  nlinarith

public theorem listReportRuns_linear_steps {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w length rootAddress lo hi dest outBaseSlot destSlot n : ℕ}
        {L : BinaryReportLayout} {R left right x y : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
        (start stop : A → ℕ) (center : A → ℝ × ℝ) (records : Finset A) (recs : List A),
        1 ≤ n → records.card ≤ 3 * n ^ 2 →
        (∀ r, r ∈ recs ↔ r ∈ records) →
        (∀ r ∈ records, start r < stop r) →
        0 < length → length ≤ 2 * records.card + 1 →
        L.height ≤ Nat.clog 2 (6 * n ^ 2 + 1) →
        BinaryReportSpace w L →
        left < right → x ∈ Icc left right →
        (∀ r ∈ records, ∀ a ∈ Icc left right, 0 ≤ R - (a - (center r).1)^2) →
        1 + 2 * rankArcFanout length * rankArcDepth length ≤ L.maxFrames →
        hi ≤ length → lo < hi →
        hi - lo ≤ 2 ^ L.height → hi - lo ≤ L.outCap →
        dest + 3 * L.outCap < 2 ^ w →
        (L.outBase + 3 * L.outCap ≤ dest ∨ dest + 3 * L.outCap ≤ L.outBase) →
        hi < 2 ^ w → L.height < 2 ^ w →
        σ.reg 1 = some (.word (BitVec.ofNat w lo)) →
        σ.reg 2 = some (.word (BitVec.ofNat w hi)) →
        σ.reg 3 = some (.word (BitVec.ofNat w L.height)) →
        σ.reg 4 = some (.word (BitVec.ofNat w L.outBase)) →
        σ.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)) →
        σ.memory (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress)) →
        σ.memory (BitVec.ofNat w L.query.radius) = some (.real R) →
        σ.memory (BitVec.ofNat w L.query.queryX) = some (.real x) →
        σ.memory (BitVec.ofNat w L.query.queryY) = some (.real y) →
        outBaseSlot < 2 ^ w → destSlot < 2 ^ w →
        outBaseSlot ∉ L.writes → destSlot ∉ L.writes →
        σ.memory (BitVec.ofNat w outBaseSlot) = some (.word (BitVec.ofNat w L.outBase)) →
        σ.memory (BitVec.ofNat w destSlot) = some (.word (BitVec.ofNat w dest)) →
        RankArcPackedTreeMemory L.writes σ.memory rootAddress
          (buildRankArcCacheList start stop center R left right
            (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) recs) →
        let cache := buildRankArcCacheList start stop center R left right
          (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) recs
        let runs := coalesceRuns (binaryRankReport (cachedRankArcClassifier R x y cache) L.height lo hi).1
        let program := binaryReportRunsProgram L outBaseSlot destSlot
        ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
          Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
          RunPairWords out.memory dest runs ∧
          out.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * runs.length))) ∧
          RankArcMemoryPreserved (L.writes ∪ Ico dest (dest + 3 * L.outCap)) σ.memory out.memory ∧
          (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
          (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
            ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧
              lowerCircularArc R (center r).1 (center r).2 x ≤ y) ∧
          (k : ℝ) ≤ C * (n : ℝ) ^ ε * ((runs.length : ℝ) + 1) := by
  obtain ⟨Cq, Cqpos, qcost⟩ := canonicalRankArcQueryCost_linear (A := A) (ε / 2) (by positivity)
  let Ch : ℝ := 2 * 7 ^ (ε / 4) / (ε / 4) + 1
  have Chpos : 0 < Ch := by positivity
  refine ⟨(2 * Cq + 91) * (3 + 8 * Ch) + 35, by positivity, ?_⟩
  intro w length rootAddress lo hi dest outBaseSlot destSlot n L R left right x y σ tape cursor start
    stop center records recs hn hN same intervals nonempty fits heightLe space positive point full
    budget upper proper heightCap outCap destFits apart hiFit heightFit loReg hiReg heightReg outReg
    baseCell rootCell radiusCell xCell yCell outBaseSlotFits destSlotFits outBaseSlotClean
    destSlotClean outBaseCell destCell packed cache runs program
  let tree := canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length
  have fanoutPos := (rankArcFanout_pos length).pos
  have capacity := rankArcParameters_fit length
  have layout := canonicalRankLayout_valid _ _ 0 length fanoutPos nonempty capacity
  have probes (l h : ℕ) : rankRangeProbes RankArcCacheNode.interval l h cache ≤
      1 + 2 * rankArcFanout length * rankArcDepth length := by
    dsimp only [cache]
    rw [rankArcListCacheProbes_eq]
    have count := (rankRangeProbes_le tree layout
      (canonicalRankLayout_disjointFanout _ _ 0 length fanoutPos nonempty capacity)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (rankBoundaryCount_le_two l h tree.block)) _)
    simpa [tree, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using count
  have valid := buildRankArcCacheList_fieldsValid start stop center R left right positive tree recs
    (fun r mem ↦ full r ((same r).1 mem))
  have cap := buildRankArcCacheList_pieceCap_canonical start stop center R left right positive tree
    recs records same full
  obtain ⟨k, out, run, compiled, encoded, endP, preserved, cost⟩ :=
    binaryReportRunsProgram_steps (tape := tape) (cursor := cursor) (dest := dest) space valid
      cap positive point probes budget outCap destFits apart
      (by omega) hiFit heightFit loReg hiReg heightReg outReg baseCell rootCell radiusCell xCell yCell
      outBaseSlotFits destSlotFits outBaseSlotClean destSlotClean outBaseCell destCell packed

  have classify := cachedRankArcClassifier_list_eq start stop center R left right positive tree recs
    records same full point y
  have block := canonicalRankLayout_block (rankArcFanout length) (rankArcDepth length) 0 length
  have sem := cachedRankArcReport_exact (height := L.height) start stop center R left right x y tree
    records layout positive point full (by rw [block]; exact Nat.zero_le lo)
    (by rw [block]; simpa using upper) proper heightCap
  dsimp only at sem
  rw [← classify] at sem
  obtain ⟨positiveRuns, separated, sameRuns, calls⟩ := sem
  refine ⟨k, out, run, compiled, encoded, endP, preserved, positiveRuns, separated, sameRuns, ?_⟩

  have hq : (((13 * Nat.clog 2 (rankArcCacheTotalPieces
      (buildRankArcCache start stop center R left right tree records) + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) ≤ Cq * (n : ℝ) ^ (ε / 2) :=
    qcost n hn records hN start stop center R left right positive intervals full length nonempty fits
  have hh : (L.height : ℝ) ≤ Ch * (n : ℝ) ^ (ε / 2) := by
    have c := clog_six_sq_le_rpow (ε / 4) (by positivity) hn
    rw [show 2 * (ε / 4) = ε / 2 by ring] at c
    exact (Nat.cast_le.mpr heightLe).trans c
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : 1 ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow one (by positivity)
  have aa : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have arith := listReport_arith a1 (Nat.cast_nonneg _) hq (Nat.cast_nonneg _) hh
    (Nat.cast_nonneg runs.length)
  rw [aa] at arith
  have natCost := cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 calls) 1)) _)
  have costReal : (k : ℝ) ≤ (2 * (((13 * Nat.clog 2 (rankArcCacheTotalPieces
      (buildRankArcCache start stop center R left right tree records) + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) + 91) *
      (2 * (1 + 4 * (L.height : ℝ) * (runs.length : ℝ)) + 1) + 35 := by
    have := natCost
    push_cast at this ⊢
    exact_mod_cast this
  exact costReal.trans arith

#print axioms cachedRankArcRangeCheck_list_eq
#print axioms cachedRankArcClassifier_list_eq
#print axioms queryListRankArcRange_linear_steps
#print axioms listReport_arith
#print axioms listReportRuns_linear_steps

end BaselineAudit
