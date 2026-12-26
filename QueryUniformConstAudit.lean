module

public import QueryListCacheAudit

namespace BaselineAudit

open UDG.Ram Set

private theorem wholeBlockList_map {A B : Type*} (f : B → A) (recs : List B) (start stop : A → ℕ)
    (block : ℕ × ℕ) :
    wholeBlockList (recs.map f) start stop block =
      (wholeBlockList recs (start ∘ f) (stop ∘ f) block).map f := by
  unfold wholeBlockList
  rw [List.filter_map]
  rfl

private theorem childBlockList_map {A B : Type*} (f : B → A) (recs : List B) (start stop : A → ℕ)
    (parent child : ℕ × ℕ) :
    childBlockList (recs.map f) start stop parent child =
      (childBlockList recs (start ∘ f) (stop ∘ f) parent child).map f := by
  unfold childBlockList
  rw [List.filter_map]
  rfl

public theorem buildRankArcCacheList_map {A B : Type*} (f : B → A) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List B) :
    buildRankArcCacheList start stop center R lo hi tree (recs.map f) =
      buildRankArcCacheList (start ∘ f) (stop ∘ f) (center ∘ f) R lo hi tree recs := by
  induction tree generalizing recs with
  | leaf interval =>
    simp only [buildRankArcCacheList, wholeBlockList_map, List.map_map]
  | branch interval last children ih =>
    simp only [buildRankArcCacheList, wholeBlockList_map, childBlockList_map, List.map_map, ih]

private def extendFin {α : Type*} (M : ℕ) (f : Fin M → α) (d : α) (i : ℕ) : α :=
  if h : i < M then f ⟨i, h⟩ else d

private theorem extendFin_comp {α : Type*} (M : ℕ) (f : Fin M → α) (d : α) :
    extendFin M f d ∘ Fin.val = f := by
  funext i
  simp [extendFin]

private theorem extendFin_lt {α : Type*} {M i : ℕ} (f : Fin M → α) (d : α) (h : i < M) :
    extendFin M f d i = f ⟨i, h⟩ := dite_eq_left h

private theorem finCache_eq {M : ℕ} (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) :
    buildRankArcCacheList (extendFin M start 0) (extendFin M stop 0) (extendFin M center 0)
        R lo hi tree (List.range M) =
      buildRankArcCacheList start stop center R lo hi tree (List.finRange M) := by
  have range : (List.finRange M).map Fin.val = List.range M := List.map_coe_finRange_eq_range
  rw [← range, buildRankArcCacheList_map, extendFin_comp, extendFin_comp, extendFin_comp]

private theorem range_same (M : ℕ) : ∀ r, r ∈ List.range M ↔ r ∈ Finset.range M := by
  intro r
  simp

public theorem finListRankArcRange_linear_steps (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) (slots : RankArcQuerySlots) (n : ℕ), 1 ≤ n →
        (Finset.univ : Finset (Fin M)).card ≤ 3 * n ^ 2 →
        ∀ (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ) (R left right : ℝ), left < right →
        (∀ r ∈ (Finset.univ : Finset (Fin M)), start r < stop r) →
        (∀ r ∈ (Finset.univ : Finset (Fin M)), ∀ x ∈ Icc left right,
          0 ≤ R - (x - (center r).1)^2) →
        ∀ (length : ℕ), 0 < length → length ≤ 2 * (Finset.univ : Finset (Fin M)).card + 1 →
        let fanout := rankArcFanout length
        let depth := rankArcDepth length
        let cache := buildRankArcCacheList start stop center R left right
          (canonicalRankLayout fanout depth 0 length) (List.finRange M)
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
  obtain ⟨C, Cpos, h⟩ := queryListRankArcRange_linear_steps (A := ℕ) ε hε
  refine ⟨C, Cpos, ?_⟩
  intro M slots n hn hN start stop center R left right positive intervals full length nonempty fits
    fanout depth cache w maxFrames rootAddress lo hi x y σ tape cursor avoid space metaData point
    root scratch packed
  have hN' : (Finset.range M).card ≤ 3 * n ^ 2 := by simpa using hN
  have fits' : length ≤ 2 * (Finset.range M).card + 1 := by simpa using fits
  have intervals' : ∀ r ∈ Finset.range M, extendFin M start 0 r < extendFin M stop 0 r := by
    intro r mem
    have lt := Finset.mem_range.1 mem
    rw [extendFin_lt _ _ lt, extendFin_lt _ _ lt]
    exact intervals _ (Finset.mem_univ _)
  have full' : ∀ r ∈ Finset.range M, ∀ x ∈ Icc left right,
      0 ≤ R - (x - (extendFin M center 0 r).1)^2 := by
    intro r mem
    rw [extendFin_lt _ _ (Finset.mem_range.1 mem)]
    exact full _ (Finset.mem_univ _)
  have key := h slots n hn (Finset.range M) hN' (List.range M) (range_same M)
    (extendFin M start 0) (extendFin M stop 0) (extendFin M center 0) R left right positive
    intervals' full' length nonempty fits' w maxFrames rootAddress lo hi x y σ tape cursor avoid
    space metaData point root scratch (by rw [finCache_eq]; exact packed)
  simp only [finCache_eq] at key
  exact key

public theorem finListReportRuns_linear_steps (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : ℕ) {w length rootAddress lo hi dest outBaseSlot destSlot n : ℕ}
        {L : BinaryReportLayout} {R left right x y : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
        (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ),
        1 ≤ n → (Finset.univ : Finset (Fin M)).card ≤ 3 * n ^ 2 →
        (∀ r ∈ (Finset.univ : Finset (Fin M)), start r < stop r) →
        0 < length → length ≤ 2 * (Finset.univ : Finset (Fin M)).card + 1 →
        L.height ≤ Nat.clog 2 (6 * n ^ 2 + 1) →
        BinaryReportSpace w L →
        left < right → x ∈ Icc left right →
        (∀ r ∈ (Finset.univ : Finset (Fin M)), ∀ a ∈ Icc left right,
          0 ≤ R - (a - (center r).1)^2) →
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
            (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length)
            (List.finRange M)) →
        let cache := buildRankArcCacheList start stop center R left right
          (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length)
          (List.finRange M)
        let runs := coalesceRuns (binaryRankReport (cachedRankArcClassifier R x y cache) L.height lo hi).1
        let program := binaryReportRunsProgram L outBaseSlot destSlot
        ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
          Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
          RunPairWords out.memory dest runs ∧
          out.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * runs.length))) ∧
          RankArcMemoryPreserved (L.writes ∪ Ico dest (dest + 3 * L.outCap)) σ.memory out.memory ∧
          (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
          (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
            ∃ r ∈ (Finset.univ : Finset (Fin M)), (start r ≤ k ∧ k < stop r) ∧
              lowerCircularArc R (center r).1 (center r).2 x ≤ y) ∧
          (k : ℝ) ≤ C * (n : ℝ) ^ ε * ((runs.length : ℝ) + 1) := by
  obtain ⟨C, Cpos, h⟩ := listReportRuns_linear_steps (A := ℕ) ε hε
  refine ⟨C, Cpos, ?_⟩
  intro M w length rootAddress lo hi dest outBaseSlot destSlot n L R left right x y σ tape cursor
    start stop center hn hN intervals nonempty fits heightLe space positive point full budget upper
    proper heightCap outCap destFits apart hiFit heightFit loReg hiReg heightReg outReg baseCell
    rootCell radiusCell xCell yCell outBaseSlotFits destSlotFits outBaseSlotClean destSlotClean
    outBaseCell destCell packed
  have hN' : (Finset.range M).card ≤ 3 * n ^ 2 := by simpa using hN
  have fits' : length ≤ 2 * (Finset.range M).card + 1 := by simpa using fits
  have intervals' : ∀ r ∈ Finset.range M, extendFin M start 0 r < extendFin M stop 0 r := by
    intro r mem
    have lt := Finset.mem_range.1 mem
    rw [extendFin_lt _ _ lt, extendFin_lt _ _ lt]
    exact intervals _ (Finset.mem_univ _)
  have full' : ∀ r ∈ Finset.range M, ∀ a ∈ Icc left right,
      0 ≤ R - (a - (extendFin M center 0 r).1)^2 := by
    intro r mem
    rw [extendFin_lt _ _ (Finset.mem_range.1 mem)]
    exact full _ (Finset.mem_univ _)
  have key := h (tape := tape) (cursor := cursor) (extendFin M start 0) (extendFin M stop 0)
    (extendFin M center 0) (Finset.range M) (List.range M) hn hN' (range_same M) intervals' nonempty
    fits' heightLe space
    positive point full' budget upper proper heightCap outCap destFits apart hiFit heightFit loReg
    hiReg heightReg outReg baseCell rootCell radiusCell xCell yCell outBaseSlotFits destSlotFits
    outBaseSlotClean destSlotClean outBaseCell destCell (by rw [finCache_eq]; exact packed)
  simp only [finCache_eq] at key
  intro cache runs program
  obtain ⟨k, out, run, compiled, encoded, endP, preserved, positiveRuns, separated, same, cost⟩ := key
  refine ⟨k, out, run, compiled, encoded, endP, preserved, positiveRuns, separated,
    fun j ↦ (same j).trans ?_, cost⟩
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, mem, hit⟩
    have lt := Finset.mem_range.1 mem
    rw [extendFin_lt _ _ lt, extendFin_lt _ _ lt, extendFin_lt _ _ lt] at hit
    exact ⟨⟨r, lt⟩, Finset.mem_univ _, hit⟩
  · rintro ⟨r, -, hit⟩
    refine ⟨r.val, Finset.mem_range.2 r.isLt, ?_⟩
    rw [extendFin_lt _ _ r.isLt, extendFin_lt _ _ r.isLt, extendFin_lt _ _ r.isLt]
    exact hit

#print axioms buildRankArcCacheList_map
#print axioms finListRankArcRange_linear_steps
#print axioms finListReportRuns_linear_steps
#print axioms wholeBlockList_map
#print axioms childBlockList_map
#print axioms extendFin_comp
#print axioms extendFin_lt
#print axioms finCache_eq
#print axioms range_same

end BaselineAudit
