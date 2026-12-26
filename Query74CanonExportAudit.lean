module

public import Grow74QueryLoopAudit

namespace BaselineAudit
open UDG.Ram Set

private theorem clog_le_selfC (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
  exact (Nat.lt_two_pow_self).le

private theorem target74_roomC {n D len height M : ℕ} (npos : 1 ≤ n) (Dle : D ≤ n)
    (lenLe : len ≤ D) (hh : height ≤ Nat.clog 2 (6 * n ^ 2 + 1))
    (count : 2 * M ≤ n ^ 2 + 3 * n) :
    256 + 2 * (1 + 2 * rankArcFanout len * rankArcDepth len) ≤ seg n ∧
      3 * (height + 1) + 6 * len ≤ seg n ∧ M ≤ 3 * n ^ 2 ∧ height < seg n := by
  have quad := quadratic_le_seg n
  have frames := target74_frames_le len
  have hsq : (len + 2) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn2 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hClog : height ≤ 6 * n ^ 2 + 1 := hh.trans (clog_le_selfC _)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem target74_report_genericC (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) {w n len height Qb root : ℕ} {R left right x y : ℝ}
      {σ : Store w} {tape : BitTape} {cursor : ℕ}
      (start stop : Fin M → ℕ) (center : Fin M → ℝ × ℝ) (runs : List (ℕ × ℕ)),
      runs = coalesceRuns (binaryRankReport (cachedRankArcClassifier R x y
        (buildRankArcCacheList start stop center R left right
          (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
          (List.finRange M))) height 0 len).1 →
      1 ≤ n → M ≤ 3 * n ^ 2 → (∀ r, start r < stop r) → 0 < len → len ≤ 2 * M + 1 →
      height ≤ Nat.clog 2 (6 * n ^ 2 + 1) → len ≤ 2 ^ height → height < 2 ^ w →
      left < right → x ∈ Icc left right →
      (∀ r, ∀ a ∈ Icc left right, 0 ≤ R - (a - (center r).1) ^ 2) →
      256 + 2 * (1 + 2 * rankArcFanout len * rankArcDepth len) ≤ Qb →
      Qb + 3 * (height + 1) + 6 * len < 2 ^ w →
      σ.reg 1 = some (.word (BitVec.ofNat w 0)) → σ.reg 2 = some (.word (BitVec.ofNat w len)) →
      σ.reg 3 = some (.word (BitVec.ofNat w height)) →
      σ.reg 4 = some (.word (BitVec.ofNat w (Qb + 3 * (height + 1)))) →
      σ.memory (BitVec.ofNat w 146) = some (.word (BitVec.ofNat w Qb)) →
      σ.memory (BitVec.ofNat w 144) = some (.word (BitVec.ofNat w root)) →
      σ.memory (BitVec.ofNat w 130) = some (.real R) →
      σ.memory (BitVec.ofNat w 132) = some (.real x) →
      σ.memory (BitVec.ofNat w 133) = some (.real y) →
      σ.memory (BitVec.ofNat w 149) = some (.word (BitVec.ofNat w (Qb + 3 * (height + 1)))) →
      σ.memory (BitVec.ofNat w 150) =
        some (.word (BitVec.ofNat w (Qb + 3 * (height + 1) + 3 * len))) →
      RankArcPackedTreeMemory (Iio (Qb + 3 * (height + 1) + 6 * len)) σ.memory root
        (buildRankArcCacheList start stop center R left right
          (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) →
      ∃ (k : ℕ) (out : Store w),
        Exec tape (binaryReportRunsProgram (target74Layout 0 0 0 0) 149 150) σ cursor k
          (.normal out cursor) ∧
        out.reg 2 = some (.word (BitVec.ofNat w (Qb + 3 * (height + 1) + 3 * len +
          3 * runs.length))) ∧
        RunPairWords out.memory (Qb + 3 * (height + 1) + 3 * len) runs ∧
        RankArcMemoryPreserved {a | (128 ≤ a ∧ a < 149) ∨
            (256 ≤ a ∧ a < 256 + 2 * (1 + 2 * rankArcFanout len * rankArcDepth len)) ∨
            (Qb ≤ a ∧ a < Qb + 3 * (height + 1) + 6 * len)} σ.memory out.memory ∧
        ((∀ r ∈ runs, r.1 < r.2) ∧
          (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔
            0 ≤ k ∧ k < len ∧ ∃ r ∈ (Finset.univ : Finset (Fin M)),
              (start r ≤ k ∧ k < stop r) ∧ lowerCircularArc R (center r).1 (center r).2 x ≤ y) ∧
          runs.length ≤ len ∧ runs.Pairwise (fun a b ↦ a.2 < b.1)) ∧
        (k : ℝ) ≤ C * (n : ℝ) ^ ε * (runs.length + 1) := by
  obtain ⟨C, Cpos, rep⟩ := finListReportRuns_linear_steps ε hε
  refine ⟨C, Cpos, ?_⟩
  intro M w n len height Qb root R left right x y σ tape cursor start stop center runs hruns npos
    count intervals lenPos lenFit heightLe heightFit heightW positive point full low top
    r1 r2 r3 r4 c146 c144 c130 c132 c133 c149 c150 packed
  subst hruns
  have lenBound := (coalesceRuns_length _).trans
    ((binaryRankReport_rawLength_bounds (cachedRankArcClassifier R x y
      (buildRankArcCacheList start stop center R left right
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)))
      height 0 len).2.trans (Nat.sub_zero len).le)
  have space := target74_space (w := w) (mF := 1 + 2 * rankArcFanout len * rankArcDepth len)
    (qB := Qb) (h := height) (len := len) low (by omega)
  have n149 : 149 ∉ (target74Layout (1 + 2 * rankArcFanout len * rankArcDepth len) Qb height
      len).writes := fun h ↦ by
    have := target74_writes h
    omega
  have n150 : 150 ∉ (target74Layout (1 + 2 * rankArcFanout len * rankArcDepth len) Qb height
      len).writes := fun h ↦ by
    have := target74_writes h
    omega
  have packed' := packed.mono (small := (target74Layout (1 + 2 * rankArcFanout len *
      rankArcDepth len) Qb height len).writes) fun a ha ↦ by
    have := target74_writes ha
    simp only [Set.mem_Iio]
    omega
  obtain ⟨k, out, run, -, words, endP, preserved, positiveRuns, sepRuns, cover, cost⟩ :=
    rep M (w := w) (length := len) (rootAddress := root) (lo := 0) (hi := len)
      (dest := Qb + 3 * (height + 1) + 3 * len) (outBaseSlot := 149) (destSlot := 150) (n := n)
      (L := target74Layout (1 + 2 * rankArcFanout len * rankArcDepth len) Qb height len)
      (R := R) (left := left) (right := right) (x := x) (y := y) (σ := σ) (tape := tape)
      (cursor := cursor) start stop center npos (by simpa using count)
      (fun r _ ↦ intervals r) lenPos (by simpa using lenFit) heightLe space positive point
      (fun r _ ↦ full r) le_rfl le_rfl lenPos (by show len - 0 ≤ 2 ^ height; omega)
      (by show len - 0 ≤ len; omega)
      (by show Qb + 3 * (height + 1) + 3 * len + 3 * len < 2 ^ w; omega)
      (Or.inl (by show Qb + 3 * (height + 1) + 3 * len ≤ Qb + 3 * (height + 1) + 3 * len
                  exact le_rfl))
      (by omega) heightW r1 r2 r3 r4 c146 c144 c130 c132 c133
      (by omega) (by omega) n149 n150 c149 c150 packed'
  refine ⟨k, out, ?_, endP, words, RankArcMemoryPreserved.mono ?_ preserved,
    ⟨positiveRuns, cover, lenBound, sepRuns⟩, cost⟩
  · rw [binaryReportRunsProgram_eq_of_slots 149 150 (L := target74Layout 0 0 0 0) (L' := target74Layout
      (1 + 2 * rankArcFanout len * rankArcDepth len) Qb height len) rfl rfl rfl rfl rfl rfl]
    exact run
  · intro a ha
    simp only [Set.mem_setOf_eq]
    rcases ha with ha | ha
    · have := target74_writes ha
      omega
    · simp only [Set.mem_Ico, target74Layout] at ha
      omega

@[expose] public def Target74ReporterFromC {n : ℕ} (m : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (s : Fin n) (o : ℕ) (g' : Fin L.G)
    (row : Fin n → List (ℕ × ℕ)) (D height : ℕ) (C : ℝ) (ε : ℝ) : Prop :=
  ∀ m1 : Mem (wordWidth 96 n), Same cstackBase (2 ^ wordWidth 96 n) m m1 →
    m1 (BitVec.ofNat _ 130) = some (.real (target74Radius o)) →
    m1 (BitVec.ofNat _ 132) =
      some (.real (cellTransverse (offsetI74 o) (offsetJ74 o) (ctx.point s))) →
    m1 (BitVec.ofNat _ 133) =
      some (.real (cellForward (offsetI74 o) (offsetJ74 o) (ctx.point s))) →
    Holds m1 144 (regionBase n .cache) → Holds m1 146 (regionBase n .query) →
    Holds m1 149 (regionBase n .query + 3 * (height + 1)) →
    Holds m1 150 (regionBase n .query + 3 * (height + 1) +
      3 * target74Len (L.groupRecords74 g' row) D) →
    Target74Reporter m1 (target74Len (L.groupRecords74 g' row) D) height
      (regionBase n .query + 3 * (height + 1))
      (regionBase n .query + 3 * (height + 1) + 3 * target74Len (L.groupRecords74 g' row) D)
      (target74W n)
      (fun dense ↦ (∀ r ∈ dense, r.1 < r.2) ∧
        Target74DenseCover ctx.point (L.groupRecords74 g' row) D o (ctx.point s) dense ∧
        dense.length ≤ target74Len (L.groupRecords74 g' row) D ∧
        dense.Pairwise (fun a b ↦ a.2 < b.1))
      (fun dense ↦ C * (n : ℝ) ^ ε * (dense.length + 1))

public theorem target74_reporterC (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
      {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
      {row : Fin n → List (ℕ × ℕ)} {D height cb : ℕ},
      Target74Hyps m ctx L s o g' row D height cb →
      Target74ReporterFromC m ctx L s o g' row D height C ε := by
  obtain ⟨C, Cpos, gen⟩ := target74_report_genericC ε hε
  refine ⟨C, Cpos, ?_⟩
  intro n ctx L m s o g' row D height cb H m1 same1 c130 c132 c133 c144 c146 c149 c150
    tape cursor σ hσ r1 r2 r3 r4
  subst hσ
  obtain ⟨bI, -, -, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have lowSeg := low_le_seg n
  have cs : cstackBase = 256 := rfl
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(H.proper r hr).1.le.trans (H.proper r hr).2, (H.proper r hr).2⟩
  have lenLe : target74Len (L.groupRecords74 g' row) D ≤ D := target74Len_le domain
  have lenPos : 0 < target74Len (L.groupRecords74 g' row) D := denseCuts74_len_pos H.Dpos
  have lenFit : target74Len (L.groupRecords74 g' row) D ≤
      2 * (L.groupRecords74 g' row).length + 1 := denseCuts74_len_le domain
  obtain ⟨mFle, qRoom, countBound, hClog⟩ := target74_roomC H.npos H.Dle lenLe H.heightLe H.count
  have Dle := H.Dle
  have npos := H.npos
  have packed := H.cache (Iio (regionBase n .query + 3 * (height + 1) +
      6 * target74Len (L.groupRecords74 g' row) D)) (Set.disjoint_left.mpr fun a h1 h2 ↦ by
    simp only [Set.mem_Iio, Set.mem_Ico] at h1 h2
    omega)
  obtain ⟨k, out, run, endP, words, preserved, facts, cost⟩ :=
    gen (L.groupRecords74 g' row).length (σ := σ) (tape := tape) (cursor := cursor)
      (Qb := regionBase n .query) (root := regionBase n .cache) (w := wordWidth 96 n) (n := n)
      (len := target74Len (L.groupRecords74 g' row) D) (height := height)
      (R := target74Radius o) (left := (target74Slab o (ctx.point s)).1)
      (right := (target74Slab o (ctx.point s)).2)
      (x := cellTransverse (offsetI74 o) (offsetJ74 o) (ctx.point s))
      (y := cellForward (offsetI74 o) (offsetJ74 o) (ctx.point s))
      (target74Start (L.groupRecords74 g' row) D) (target74Stop (L.groupRecords74 g' row) D)
      (target74Center ctx.point (L.groupRecords74 g' row) o)
      _ rfl
      npos countBound
      (fun r ↦ denseCuts74_proper (List.getElem_mem r.isLt)
        (H.proper _ (List.getElem_mem r.isLt)).1)
      lenPos lenFit H.heightLe H.heightFit (by omega)
      (cellTransverseSlab_positive _ (offset74_distinct H.notSame))
      (cellTransverse_mem_slab _ _ _)
      (fun t a ha ↦ H.static.valid.target74_full H.notSame H.nbr row t a ha)
      (by omega) (by omega) r1 r2 r3 r4 c146 c144 c130 c132 c133 c149 c150
      (packed.congr fun a fa ha ↦ by
        simp only [Set.mem_Iio, not_lt] at ha
        exact same1 a fa (by omega) fa)
  refine ⟨k, out, _, run, endP, words, RankArcMemoryPreserved.mono ?_ preserved, facts, cost⟩
  intro a ha
  simp only [Set.mem_setOf_eq] at ha
  simp only [target74W, Set.mem_setOf_eq]
  omega

@[expose] public def Target74PostC {n : ℕ} (m m' : Mem (wordWidth 96 n)) (ctx : Section74Context n)
    (L : StaticData74 n) (s : Fin n) (o : ℕ) (g' : Fin L.G) (row : Fin n → List (ℕ × ℕ))
    (D b k : ℕ) (rows : List (List (ℕ × ℕ))) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (C ε : ℝ) (c : ℕ) : Prop :=
  ∃ runs : List (ℕ × ℕ), runs.length ≤ D ∧
    RowListBuild74 m' b k (rows ++ [runs]) ∧
    LocalRuns order ground
      (pieceTyped ctx.graph ctx.kind prev (offsetType74 (halfUnitCell (ctx.point s)) o) s) runs ∧
    Holds m' 165 (rows.length + 1) ∧
    Same 0 128 m m' ∧ Same 160 165 m m' ∧ Same 166 cstackBase m m' ∧
    Same (regionBase n .input) (b + rows.length + 1) m m' ∧
    Same (b + k + 1 + 3 * (runsBefore rows rows.length + runs.length)) (regionBase n .query) m m' ∧
    Same (regionBase n .build) (2 ^ wordWidth 96 n) m m' ∧
    Static74 m' ctx L ∧
    (∀ mutable : Set ℕ,
      Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
      RankArcPackedTreeMemory mutable m' (regionBase n .cache)
        (target74Cache ctx.point (L.groupRecords74 g' row) D o (ctx.point s))) ∧
    (c : ℝ) ≤ C * (n : ℝ) ^ ε * (runs.length + 1) + 200 * (runs.length + 1) ∧
    CanonicalRuns runs ∧ ∀ x ∈ runs, x.2 ≤ D

public theorem Target74PostC.weak {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    {ctx : Section74Context n} {L : StaticData74 n} {s : Fin n} {o : ℕ} {g' : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {D b k : ℕ} {rows : List (List (ℕ × ℕ))}
    {prev : Fin n → Set (Fin n)} {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {C ε : ℝ}
    {c : ℕ} (h : Target74PostC m m' ctx L s o g' row D b k rows prev order ground C ε c) :
    Target74Post m m' ctx L s o g' row D b k rows prev order ground C ε c := by
  obtain ⟨runs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -, -⟩ := h
  exact ⟨runs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

public theorem target74_map_canonical {cuts : Finset ℕ} {dense : List (ℕ × ℕ)}
    (positive : ∀ r ∈ dense, r.1 < r.2) (sep : dense.Pairwise (fun a b ↦ a.2 < b.1))
    (bound : ∀ r ∈ dense, r.1 < cuts.card ∧ r.2 < cuts.card) :
    CanonicalRuns (dense.map fun r ↦ (rankCutValue cuts r.1, rankCutValue cuts r.2)) := by
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact rankCutValue_lt (positive a ha) (bound a ha).2
  · rw [List.pairwise_map]
    exact sep.imp_of_mem fun ha hb h ↦ rankCutValue_lt h (bound _ hb).1

public theorem target74_map_stop_le {n : ℕ} {xs : List ((ℕ × ℕ) × Fin n)} {D : ℕ}
    {dense : List (ℕ × ℕ)} (domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D)
    (bound : ∀ r ∈ dense, r.1 < (target74Cuts xs D).card ∧ r.2 < (target74Cuts xs D).card) :
    ∀ x ∈ dense.map (fun r ↦ (rankCutValue (target74Cuts xs D) r.1,
      rankCutValue (target74Cuts xs D) r.2)), x.2 ≤ D := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact target74_rankCutValue_le domain (bound a ha).2

public theorem query74Target_coreC {C ε : ℝ} {n : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {D height cb b k : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows : List (List (ℕ × ℕ))}
    (H : Target74Hyps m ctx L s o g' row D height cb)
    (rep : Target74ReporterFromC m ctx L s o g' row D height C ε)
    (stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D) (list : RowListBuild74 m b k rows) (room : rows.length < k)
    (listLow : regionBase n .bfsWork ≤ b)
    (listRoom : b + k + 1 + 3 * (runsBefore rows rows.length + D) ≤ regionBase n .query)
    (bCell : Holds m 163 b) (kCell : Holds m 164 k) (iCell : Holds m 165 rows.length) :
    MemSpec query74Target m fun c m' ↦
      Target74PostC m m' ctx L s o g' row D b k rows prev order ground C ε c := by
  have st := H.static
  obtain ⟨bI, bT, bS, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have lowSeg := low_le_seg n
  have cs : cstackBase = 256 := rfl
  have ld : low74Dir = 192 := rfl
  have npos := H.npos
  have Dle := H.Dle
  have hs := s.isLt
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(H.proper r hr).1.le.trans (H.proper r hr).2, (H.proper r hr).2⟩
  have lenLe : target74Len (L.groupRecords74 g' row) D ≤ D := target74Len_le domain
  obtain ⟨-, qRoom, -, -⟩ := target74_roomC H.npos H.Dle lenLe H.heightLe H.count
  have cutFit := H.cutFit
  have cutLow := H.cutLow
  have dirs := st.dirs.dir
  have c225 : Holds m 225 (regionBase n .input) := dirs.2.2.2.2 .input
  have c247 : Holds m 247 (regionBase n .query) := dirs.2.2.2.2 .query
  have c249 : Holds m 249 (regionBase n .cache) := dirs.2.2.2.2 .cache
  have xC : m (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 1)) =
      some (.real (ctx.point s).1) := by
    have h0 := st.input.coords (2 * (s : ℕ)) (by omega)
    rw [inputCoord_two_mul] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 1 = regionBase n .input + 1 + 2 * (s : ℕ) by
      ring]
    exact h0
  have yC : m (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 2)) =
      some (.real (ctx.point s).2) := by
    have h0 := st.input.coords (2 * (s : ℕ) + 1) (by omega)
    rw [inputCoord_two_mul_add_one] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 2 =
      regionBase n .input + 1 + (2 * (s : ℕ) + 1) by ring]
    exact h0
  unfold query74Target

  refine MemSpec.bind (target74Setup_spec (p := ctx.point s) (i := offsetI74 o) (j := offsetJ74 o)
    (by omega) (by omega) (by omega)
    H.sCell c225 c247 c249 H.hCell H.lenCell xC yC H.iCell H.jCell) ?_
  rintro k₁ m₁ ⟨c130, c132, c133, c144, c146, c149, c150, keep₁, rfl⟩

  have same₁ : Same cstackBase (2 ^ wordWidth 96 n) m m₁ :=
    keep₁.same (Nat.zero_le _) (Or.inr (by omega))
  have r167 : Holds m₁ 167 (target74Len (L.groupRecords74 g' row) D) :=
    (keep₁.read (i := 167) (by omega) (Nat.zero_le _) (Or.inr (by omega))).trans H.lenCell
  have r168 : Holds m₁ 168 height :=
    (keep₁.read (i := 168) (by omega) (Nat.zero_le _) (Or.inr (by omega))).trans H.hCell
  have rep₁ := rep m₁ same₁ c130 c132 c133 c144 c146 c149 c150
  refine MemSpec.bind (target74Call_spec (by omega) (fun d hd ↦ by have := hd.2.2; omega)
    (by simp only [target74W, Set.mem_setOf_eq]; omega) r167 r168 c149 c150 rep₁) ?_
  rintro k₂ m₂ ⟨mo, dense, words, pres, ⟨positive, cover, denseLe, sep⟩, rfl, cost₂⟩
  have rdo : ∀ a, a < 2 ^ wordWidth 96 n → (a < 128 ∨ 160 ≤ a) →
      (a < 256 ∨ regionBase n .input ≤ a) →
      (a < regionBase n .query ∨ regionBase n .build ≤ a) →
      mo (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) := by
    intro a fa h1 h2 h3
    rw [pres a fa (by simp only [target74W, Set.mem_setOf_eq]; omega)]
    exact keep₁.read fa (Nat.zero_le _) (by omega)
  have mo150 : mo (BitVec.ofNat _ 150) = some (.word (BitVec.ofNat _
      (regionBase n .query + 3 * (height + 1) + 3 * target74Len (L.groupRecords74 g' row) D))) := by
    rw [pres 150 (by omega) (by simp only [target74W, Set.mem_setOf_eq]; omega)]
    exact c150
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)

  have bound : ∀ r ∈ dense, r.1 < (target74Cuts (L.groupRecords74 g' row) D).card ∧
      r.2 < (target74Cuts (L.groupRecords74 g' row) D).card := by
    intro r hr
    have pos := positive r hr
    have lc := target74Len_lt_card (xs := L.groupRecords74 g' row) (D := D)
    have := ((cover (r.2 - 1)).mp ⟨r, hr, by omega, by omega⟩).2.1
    omega
  have vals : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i < 2 ^ wordWidth 96 n :=
    fun i hi ↦ by have := target74_rankCutValue_le domain hi; omega
  refine MemSpec.bind (target74Expand_spec
    (dest := regionBase n .query + 3 * (height + 1) + 3 * target74Len (L.groupRecords74 g' row) D)
    (cb := cb) (K := (target74Cuts (L.groupRecords74 g' row) D).card)
    (cv := rankCutValue (target74Cuts (L.groupRecords74 g' row) D)) (runs := dense)
    (by omega) (by omega) cutFit bound vals ?_ ?_ (by cell_read [Holds]) (by cell_read [Holds])
    ?_) ?_
  · intro i hi
    show _ = _
    simp (disch := omega) only [cellUpdate_other]
    rw [rdo (cb + i) (by omega) (by omega) (by omega) (by omega)]
    exact H.cutTable i hi
  · exact runPairWords_of_same words (by tg_same) (by omega)
  · show _ = _
    simp (disch := omega) only [cellUpdate_other]
    rw [rdo 166 (by omega) (by omega) (by omega) (by omega)]
    exact H.cbCell
  rintro k₃ m₃ ⟨words₃, keep₃, same₃, cost₃⟩
  have rd3 : ∀ a, a < 2 ^ wordWidth 96 n → (a < 128 ∨ 160 ≤ a) →
      (a < 256 ∨ regionBase n .input ≤ a) →
      (a < regionBase n .query ∨ regionBase n .build ≤ a) →
      m₃ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) := by
    intro a fa h1 h2 h3
    rcases h1 with h1 | h1
    · rw [same₃ a fa (Nat.zero_le _) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
      exact rdo a fa (Or.inl h1) h2 h3
    · rw [keep₃.read fa (by omega) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
      exact rdo a fa (Or.inr h1) h2 h3
  have r150 : m₃ (BitVec.ofNat _ 150) = some (.word (BitVec.ofNat _
      (regionBase n .query + 3 * (height + 1) + 3 * target74Len (L.groupRecords74 g' row) D))) := by
    rw [same₃ 150 (by omega) (Nat.zero_le _) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact mo150
  have r151 : m₃ (BitVec.ofNat _ 151) =
      some (.word (BitVec.ofNat (wordWidth 96 n) dense.length)) := by
    rw [same₃ 151 (by omega) (Nat.zero_le _) (by omega)]
    simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
  have r163 : m₃ (BitVec.ofNat _ 163) = some (.word (BitVec.ofNat _ b)) :=
    (rd3 163 (by omega) (by omega) (by omega) (by omega)).trans bCell
  have r164 : m₃ (BitVec.ofNat _ 164) = some (.word (BitVec.ofNat _ k)) :=
    (rd3 164 (by omega) (by omega) (by omega) (by omega)).trans kCell
  have r165 : m₃ (BitVec.ofNat _ 165) = some (.word (BitVec.ofNat _ rows.length)) :=
    (rd3 165 (by omega) (by omega) (by omega) (by omega)).trans iCell
  have hRunsLen : (dense.map fun r ↦ (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.1,
      rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.2)).length = dense.length := by
    simp

  unfold target74Append
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (rowListAppend_spec_above (C := 128) (b := b) (k := k)
    (s := regionBase n .query + 3 * (height + 1) + 3 * target74Len (L.groupRecords74 g' row) D)
    (rows := rows)
    (row := dense.map fun r ↦ (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.1,
      rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.2))
    (by omega) (by omega) room (by omega) ?_ ?_ (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by rw [hRunsLen]; cell_read)) ?_
  · refine list.of_same fun a fa la ua ↦ ?_
    simp (disch := omega) only [cellUpdate_other]
    exact rd3 a fa (by omega) (by omega) (by omega)
  · exact runPairWords_of_same words₃ (by tg_same) (by omega)
  rintro k₄ m₅ ⟨list₅, -, -, -, c134, -, -, keep₅, same₅, cost₅⟩
  mlast copyWordCell_spec c134
  have fin : ∀ a, a < 2 ^ wordWidth 96 n → (a < 128 ∨ 160 ≤ a) → a ≠ 165 →
      (a < 256 ∨ regionBase n .input ≤ a) →
      (a < b + rows.length + 1 ∨ b + k + 1 + 3 * (runsBefore rows rows.length + dense.length) ≤ a) →
      (a < regionBase n .query ∨ regionBase n .build ≤ a) →
      cellUpdate m₅ 165 (.word (BitVec.ofNat _ (rows.length + 1))) (BitVec.ofNat _ a) =
        m (BitVec.ofNat _ a) := by
    intro a fa h1 h2 h3 h4 h5
    rw [cellUpdate_other _ _ fa (by omega) h2]
    rcases h1 with h1 | h1
    · rw [same₅ a fa (Nat.zero_le _) h1]
      simp (disch := omega) only [cellUpdate_other]
      exact rd3 a fa (Or.inl h1) h3 h5
    · rw [keep₅.read fa (by omega) (by omega)]
      simp (disch := omega) only [cellUpdate_other]
      exact rd3 a fa (Or.inr h1) h3 h5
  refine ⟨dense.map fun r ↦ (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.1,
      rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.2), by omega,
    list₅.of_same (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega))), ?_,
    cellUpdate_same _ _ _,
    fun a fa _ ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega),
    fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega),
    fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega),
    fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega),
    fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega),
    fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega),
    st.of_same (by omega)
      (fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun a fa la ua ↦ fin a fa (by omega) (by omega) (by omega) (by omega) (by omega)),
    ?_, ?_, ?_, ?_⟩
  · rw [st.kind_eq]
    exact st.valid.pieceTyped_offset_localRuns H.interior H.offset H.nbr stored big
      (st.valid.target74_cover H.notSame H.nbr domain positive cover)
  · intro mutable dis
    have big' := H.cache (mutable ∪ Iio (regionBase n .build))
      (Set.disjoint_union_left.mpr ⟨dis, Set.disjoint_left.mpr fun a h1 h2 ↦ by
        simp only [Set.mem_Iio, Set.mem_Ico] at h1 h2
        omega⟩)
    refine (big'.congr fun a fa ha ↦ ?_).mono Set.subset_union_left
    simp only [Set.mem_union, Set.mem_Iio, not_or, not_lt] at ha
    exact fin a fa (by omega) (by omega) (by omega) (by omega) (by omega)
  · have c2 : (k₂ : ℝ) ≤ C * (n : ℝ) ^ ε * (dense.length + 1) + 14 := cost₂
    have c3 : (k₃ : ℝ) ≤ 74 * dense.length + 3 := by exact_mod_cast cost₃
    have c4 : (k₄ : ℝ) ≤ 50 * dense.length + 71 := by
      have := cost₅
      rw [hRunsLen] at this
      exact_mod_cast this
    rw [hRunsLen]
    push_cast
    linarith
  · exact target74_map_canonical positive sep bound
  · exact target74_map_stop_le domain bound

public theorem query74Target_specC (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
      {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
      {row : Fin n → List (ℕ × ℕ)} {D height cb b k : ℕ} {prev : Fin n → Set (Fin n)}
      {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows : List (List (ℕ × ℕ))},
      Target74Hyps m ctx L s o g' row D height cb →
      (∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v)) → ground.card ≤ D →
      RowListBuild74 m b k rows → rows.length < k → regionBase n .bfsWork ≤ b →
      b + k + 1 + 3 * (runsBefore rows rows.length + D) ≤ regionBase n .query →
      Holds m 163 b → Holds m 164 k → Holds m 165 rows.length →
      MemSpec query74Target m fun c m' ↦
        Target74PostC m m' ctx L s o g' row D b k rows prev order ground C ε c := by
  obtain ⟨C, Cpos, rep⟩ := target74_reporterC ε hε
  exact ⟨C, Cpos, fun H stored big list room low lroom bC kC iC ↦
    query74Target_coreC H (rep H) stored big list room low lroom bC kC iC⟩

@[expose] public def Q3ContractC (C ε : ℝ) : Prop :=
  ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
      {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
      {row : Fin n → List (ℕ × ℕ)} {D height cb b k : ℕ} {prev : Fin n → Set (Fin n)}
      {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows : List (List (ℕ × ℕ))},
      Target74Hyps m ctx L s o g' row D height cb →
      (∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v)) → ground.card ≤ D →
      RowListBuild74 m b k rows → rows.length < k → regionBase n .bfsWork ≤ b →
      b + k + 1 + 3 * (runsBefore rows rows.length + D) ≤ regionBase n .query →
      Holds m 163 b → Holds m 164 k → Holds m 165 rows.length →
      MemSpec query74Target m fun c m' ↦
        Target74PostC m m' ctx L s o g' row D b k rows prev order ground C ε c

public theorem Q3ContractC.weak {C ε : ℝ} (h : Q3ContractC C ε) : Q3Contract C ε :=
  fun H stored big list room low lroom bC kC iC ↦
    (h H stored big list room low lroom bC kC iC).mono fun _ _ p ↦ p.weak

public theorem q3ContractC_exists (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ Q3ContractC C ε :=
  query74Target_specC ε hε

public theorem grow74QueryLoop_constantsC (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ Q3ContractC C ε ∧ CacheLinear C1 ε := by
  obtain ⟨C, Cpos, hC⟩ := query74Target_specC ε hε
  obtain ⟨C1, C1pos, hC1⟩ := cacheBuild74_linear_steps 300 ε hε
  exact ⟨C, C1, Cpos, C1pos, hC, hC1⟩

section offTargets
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5OffInvC (C ε : ℝ) (m0 : Mem (wordWidth 96 n)) (ctx : Section74Context n)
    (L : StaticData74 n) (g : Fin L.G) (o D bT kT : ℕ) (prev : Fin n → Set (Fin n))
    (order : Fin n ≃ Fin n) (ground : Finset (Fin n)) (rows0 : List (List (ℕ × ℕ)))
    (t : ℕ) (m : Mem (wordWidth 96 n)) (a : ℕ) : Prop :=
  ∃ blk : List (List (ℕ × ℕ)),
    List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
      (q5Interior L g t) blk ∧
    RowListBuild74 m bT kT (rows0 ++ blk) ∧ Holds m 165 (rows0.length + blk.length) ∧
    Same 161 165 m0 m ∧ Same 166 169 m0 m ∧ Same 170 cstackBase m0 m ∧
    Same (regionBase n .input) (bT + rows0.length + 1) m0 m ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
      (regionBase n .query) m0 m ∧
    Same (regionBase n .build) (2 ^ wordWidth 96 n) m0 m ∧
    (a : ℝ) ≤ q5RunCost C ε n blk + 163 * t

public theorem q5OffTargets_specC {C ε : ℝ} (rep : Q3ContractC C ε) {m0 : Mem (wordWidth 96 n)}
    (st : Static74 m0 ctx L) (npos : 1 ≤ n) {g g' : Fin L.G} {o : ℕ} (ho : o < 25)
    (h12 : o ≠ 12) (nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1)
    {row : Fin n → List (ℕ × ℕ)} {D cb bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    {q0 : ℝ × ℝ} (hq0 : ∀ v, L.grpOf v = g → halfUnitCell (ctx.point v) = halfUnitCell q0)
    (Dpos : 0 < D) (Dle : D ≤ n)
    (proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (cache : ∀ mutable : Set ℕ,
      Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
      RankArcPackedTreeMemory mutable m0 (regionBase n .cache)
        (target74Cache ctx.point (L.groupRecords74 g' row) D o q0))
    (cutLow : regionBase n .build ≤ cb)
    (cutFit : cb + (target74Cuts (L.groupRecords74 g' row) D).card < 2 ^ wordWidth 96 n)
    (cutTable : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      Holds m0 (cb + i) (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i))
    (list : RowListBuild74 m0 bT kT rows0) (listLow : regionBase n .bfsWork ≤ bT)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (gCell : Holds m0 171 g)
    (iCell : m0 (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m0 (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (bCell : Holds m0 163 bT) (kCell : Holds m0 164 kT) (rCell : Holds m0 165 rows0.length)
    (cbCell : Holds m0 166 cb) (lenCell : Holds m0 167 (target74Len (L.groupRecords74 g' row) D))
    (hCell : Holds m0 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec (q5TargetLoop query74Target) m0 fun k m ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m bT kT (rows0 ++ blk) ∧ Holds m 165 (rows0.length + blk.length) ∧
      Same 161 165 m0 m ∧ Same 166 169 m0 m ∧ Same 170 cstackBase m0 m ∧
      Same (regionBase n .input) (bT + rows0.length + 1) m0 m ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m0 m ∧
      Same (regionBase n .build) (2 ^ wordWidth 96 n) m0 m ∧
      (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + 49 := by
  obtain ⟨bI, bT', bS, bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
  have lenLe := denseCuts74_len_le domain
  have heightFit : target74Len (L.groupRecords74 g' row) D ≤ 2 ^ Nat.clog 2 (6 * n ^ 2 + 1) := by
    have p := Nat.le_pow_clog (b := 2) (by norm_num) (6 * n ^ 2 + 1)
    have : target74Len (L.groupRecords74 g' row) D ≤ 6 * n ^ 2 + 1 := by
      unfold target74Len target74Cuts; nlinarith
    omega
  have gsz := L.groupStart_add_groupSize_le g
  refine MemSpec.mono (q5TargetLoop_spec (ctx := ctx) (L := L) (g := g) (a0 := 0) fitW
    (Q5OffInvC C ε m0 ctx L g o D bT kT prev order ground rows0) ?_ ?_ ?_ ?_ ?_) ?_
  ·
    rintro t m a ⟨blk, -, -, -, -, -, s3, sIn, -, -, -⟩
    refine ⟨q5_static_of_same st s3 sIn (by omega), ?_⟩
    exact gCell.of_same s3 (by omega) (by omega) (by unfold cstackBase; omega)
  ·
    rintro t m m' a ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩ fr
    have sm : ∀ lo hi, (161 ≤ lo ∧ hi ≤ 169) ∨ 170 ≤ lo → Same lo hi m m' :=
      fun lo hi h i fi li ui ↦ fr i fi (by omega)
    refine ⟨blk, fa, lst.of_same (sm _ _ (Or.inr (by omega))), ?_,
      s1.trans (sm 161 165 (by omega)), s2.trans (sm 166 169 (by omega)),
      s3.trans (sm 170 cstackBase (by omega)), sIn.trans (sm _ _ (Or.inr (by omega))),
      sQ.trans (sm _ _ (Or.inr (by omega))), sB.trans (sm _ _ (Or.inr (by omega))), clk⟩
    rw [Holds, fr 165 (by omega) (by omega)]
    exact c165
  ·
    rintro t m a s ht pick ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩ c160 c169
    obtain ⟨hlt, hs, hbd⟩ := q5Pick_mem L pick
    have grp : L.grpOf s = g := by
      rw [hs]
      exact (st.valid.member_grpOf_eq_iff g _).mpr ⟨by simp, by simp; omega⟩
    have stm := q5_static_of_same st s3 sIn (by omega)
    have blkLen := fa.length_eq
    have intLt : (q5Interior L g t).length + 1 ≤ (q5Interior L g (L.groupSize g)).length := by
      have := q5Interior_length_mono L g (show t + 1 ≤ L.groupSize g by omega)
      rw [q5Interior_succ_some L g pick, List.length_append] at this
      simpa using this
    have sumLe := q5_forall₂_sum_le (fa.imp fun _ _ h ↦ ⟨h.1, h.2.1⟩)
    have rd (i v : ℕ) (h : Holds m0 i v) (li : 161 ≤ i) (ui : i < 169) (ni : i ≠ 165) :
        Holds m i v := by
      rcases Nat.lt_or_ge i 165 with c | c
      · exact h.of_same s1 (by omega) li c
      · exact h.of_same s2 (by omega) (by omega) ui
    have H : Target74Hyps m ctx L s o g' row D (Nat.clog 2 (6 * n ^ 2 + 1)) cb :=
      { static := stm, npos := npos, interior := hbd, offset := ho, notSame := h12,
        nbr := by rw [grp]; exact nbr, Dpos := Dpos, Dle := Dle, proper := proper,
        count := count, heightFit := heightFit, heightLe := le_rfl,
        cache := by
          rw [target74Cache_cell ctx.point (L.groupRecords74 g' row) D o (hq0 s grp)]
          exact q5_cache_of_same cache sB (fun a ha ↦ by
            simp only [mem_Ico] at ha; simp only [mem_Ici]; omega)
        cutLow := cutLow, cutFit := cutFit,
        cutTable := fun i hi ↦ (cutTable i hi).of_same sB (by omega) (by omega) (by omega)
        sCell := c160,
        iCell := by rw [s1.read (by omega) (by omega) (by omega)]; exact iCell
        jCell := by rw [s1.read (by omega) (by omega) (by omega)]; exact jCell
        cbCell := rd _ _ cbCell (by omega) (by omega) (by omega)
        lenCell := rd _ _ lenCell (by omega) (by omega) (by omega)
        hCell := rd _ _ hCell (by omega) (by omega) (by omega) }
    have rbEq := runsBefore_append_full rows0 blk
    have mulLe : (blk.length + 1) * D ≤ (q5Interior L g (L.groupSize g)).length * D :=
      Nat.mul_le_mul_right _ (by omega)
    refine MemSpec.mono (rep H stored big lst (by simp only [List.length_append]; omega) listLow
      (by rw [rbEq]; rw [Nat.succ_mul] at mulLe; omega) (rd _ _ bCell (by omega) (by omega) (by omega))
      (rd _ _ kCell (by omega) (by omega) (by omega))
      (by rw [List.length_append]; exact c165)) ?_
    rintro c m' ⟨runs, rl, lst', typ, c165', -, s160, s166, sIn', sQ', sB', -, -, cost, can, stops⟩
    refine ⟨⟨blk ++ [runs], ?_, by rw [← List.append_assoc]; exact lst', ?_,
      s1.trans (s160.mono (by omega) le_rfl), s2.trans (s166.mono le_rfl (by unfold cstackBase; omega)),
      s3.trans (s166.mono (by omega) le_rfl),
      sIn.trans (sIn'.mono le_rfl (by simp only [List.length_append]; omega)), ?_,
      sB.trans sB', ?_⟩, ?_⟩
    · rw [q5Interior_succ_some L g pick]
      exact List.rel_append fa (List.Forall₂.cons ⟨typ, rl, can, stops⟩ List.Forall₂.nil)
    · simp only [List.length_append, List.length_cons, List.length_nil] at c165' ⊢
      rw [show rows0.length + (blk.length + (0 + 1)) = rows0.length + blk.length + 1 by omega]
      exact c165'
    · rw [rbEq] at sQ'
      refine (sQ.mono (by simp only [List.map_append, List.sum_append]; omega) le_rfl).trans ?_
      refine sQ'.mono (by simp only [List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega) le_rfl
    · rw [q5RunCost_snoc]
      push_cast
      push_cast at cost
      linarith
    · rw [Holds, s166.read (by omega) (by omega) (by unfold cstackBase; omega)]
      exact c169
  ·
    rintro t m a ht pick ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩
    refine ⟨blk, by rw [q5Interior_succ_none L g pick]; exact fa, lst, c165, s1, s2, s3, sIn, sQ,
      sB, ?_⟩
    push_cast
    linarith
  ·
    refine ⟨[], by rw [q5Interior_zero]; exact List.Forall₂.nil, by simpa using list,
      by simpa using rCell, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      by simpa using Same.refl _ _ _, Same.refl _ _ _, by simp [q5RunCost_nil]⟩
  · rintro k m ⟨a, ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, clk⟩, hk⟩
    refine ⟨blk, fa, lst, c165, s1, s2, s3, sIn, sQ, sB, ?_⟩
    have : (k : ℝ) = (a : ℝ) + 49 := by exact_mod_cast (by omega : k = a + 49)
    rw [this]
    linarith

end offTargets

section tail
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5OffCase_specC {C ε : ℝ} (rep : Q3ContractC C ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g g' : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {o : ℕ} (ho : o < 25) (h12 : o ≠ 12)
    (nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c150 : Holds m 150 ((g' : ℕ) + 1)) (c171 : Holds m 171 g) (c173 : Holds m 173 p)
    (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec q5OffCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      ∃ s0 : Fin n, L.grpOf s0 = g ∧
      (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + 117 * L.groupSize g' +
        (78 + 350 + 101) * (L.groupRecords74 g' row).length +
        229 * (2 * (L.groupRecords74 g' row).length + 3) * (3 * Nat.clog 2 (n + 2) + 1) +
        cacheBuild74Cost 300 (target74Start (L.groupRecords74 g' row) D)
          (target74Stop (L.groupRecords74 g' row) D)
          (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
          (target74Slab o (ctx.point s0)).1 (target74Slab o (ctx.point s0)).2
          (target74Len (L.groupRecords74 g' row) D)
          (List.finRange (L.groupRecords74 g' row).length) + 1095 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  set N := (L.groupRecords74 g' row).length with hN
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ := q5RecBase_room n N count
  have listLow : regionBase n .bfsWork ≤ bT := by omega
  have listEnd := list.2.1
  have listTop : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
    have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
  obtain ⟨u, hu⟩ := st.valid.grp_surj g
  have hp' : ∀ v, L.grpOf v = g' → L.pieceOf v = p := fun v hv ↦ by
    have nbr' : L.groupNeighbour ctx.point (L.grpOf u) o = (g' : ℕ) + 1 := by rw [hu]; exact nbr
    rw [((st.valid.mem_groupNeighbour_iff nbr' v).mp hv).1]
    exact hp u hu
  have proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
    fun r hr ↦ by
      obtain ⟨hg, hm⟩ := (st.valid.mem_groupRecords74 g' row r).mp hr
      exact rowsOk r.2 (hp' r.2 hg) r.1 hm
  have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
  have cardLe : (target74Cuts (L.groupRecords74 g' row) D).card ≤ 2 * N + 2 := denseCuts74_card
  unfold q5OffCase
  mstep subConstCell_spec (a := (g' : ℕ) + 1) (k := 1) c150 (by omega) (by omega) (by omega)
    (by omega)

  have s0r (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : i ≠ 140) :
      cellUpdate m 140 (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1))) (BitVec.ofNat _ i) =
        m (BitVec.ofNat _ i) := cellUpdate_other _ _ fi (by omega) hi
  have st₀ : Static74 (cellUpdate m 140 (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ s0r i fi (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ s0r i fi (by omega)) (fun i fi li ui ↦ s0r i fi (by omega))
  have src₀ := RowList74.of_same src (m' := cellUpdate m 140
    (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1)))) (fun i fi li ui ↦ s0r i fi (by omega))
  have c140 : Holds (cellUpdate m 140 (.word (BitVec.ofNat _ ((g' : ℕ) + 1 - 1)))) 140 g' := by
    rw [Nat.add_sub_cancel]; exact cellUpdate_same _ _ _
  refine MemSpec.bind (q5Gather_spec st₀ fitW hp' src₀ srcLow (by omega) count c140
    (by rw [Holds, s0r 173 (by omega) (by omega)]; exact c173)
    (by rw [Holds, s0r 174 (by omega) (by omega)]; exact c174)) ?_
  rintro k₁ m₁ ⟨recs₁, c143₁, keep₁, st₁, -, cost₁⟩
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i) (ui : i < q5RecBase n) (hi : i ≠ 140) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inl ui)).trans (s0r i fi hi)
  have t1' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i)
      (ui : q5RecBase n + 4 * N ≤ i) : m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inr ui)).trans (s0r i fi (by omega))
  have h1 (i v : ℕ) (h : Holds m i v) (li : 159 ≤ i) (ui : i < 256) : Holds m₁ i v := by
    rw [Holds, t1 i (by omega) li (by unfold q5RecBase; omega) (by omega)]; exact h
  refine MemSpec.bind (q5OffTail1_spec st₁ fitW (query74Dense_room Dle count).2 Dle domain count
    recs₁ c143₁ (h1 _ _ c175 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨recs₂, cuts₂, c153₂, c154₂, c166₂, c167₂, sa₂, keep₂, sb₂, st₂, cost₂⟩
  have t2 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 168 ≤ i) (ui : i < regionBase n .sort) :
      m₂ (BitVec.ofNat _ i) = m₁ (BitVec.ofNat _ i) := keep₂.read fi li (Or.inl ui)
  have h2 (i v : ℕ) (h : Holds m i v) (li : 160 ≤ i) (ui : i < 256) (hi : i ≤ 165 ∨ 168 ≤ i) :
      Holds m₂ i v := by
    have := h1 i v h (by omega) ui
    rcases hi with hi | hi
    · rw [Holds, sa₂.read (by omega) (by omega) (by omega)]; exact this
    · rw [Holds, t2 i (by omega) hi (by omega)]; exact this
  have r2 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) (ui : i < 166) :
      m₂ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [sa₂.read fi li ui, t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
  refine MemSpec.bind (q5OffTail2_spec st₂ h12 nbr Dpos proper count recs₂ c153₂ c154₂
    (h2 _ _ c171 (by omega) (by omega) (by omega))
    (by rw [r2 161 (by omega) (by omega) (by omega)]; exact iCell)
    (by rw [r2 162 (by omega) (by omega) (by omega)]; exact jCell)) ?_
  rintro k₃ m₃ ⟨s0, grp0, cache₃, keep₃, same₃, st₃, cost₃⟩
  have h3 (i v : ℕ) (h : Holds m₂ i v) (li : 161 ≤ i) (ui : i < 256) (hi : i ≠ 169) :
      Holds m₃ i v := by
    rcases Nat.lt_or_ge i 169 with c | c
    · rw [Holds, same₃.read (by omega) li c]; exact h
    · rw [Holds, keep₃.read (by omega) (by omega) (Or.inl (by unfold q5RecBase; omega))]; exact h
  have hq0 : ∀ v, L.grpOf v = g → halfUnitCell (ctx.point v) = halfUnitCell (ctx.point s0) :=
    fun v hv ↦ ((st.valid.grp_spec v s0).mp (hv.trans grp0.symm)).2

  have listSame : Same bT (bT + kT + 1 + 3 * runsBefore rows0 rows0.length) m m₃ := by
    intro i fi li ui
    rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)),
      sb₂.read fi (by omega) (by omega), t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
  have cut₃ : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
      Holds m₃ (regionBase n .build + i)
        (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i) := fun i hi ↦ by
    rw [Holds, keep₃.read (by omega) (by omega) (Or.inl (by unfold q5RecBase; omega))]
    exact cuts₂ i hi
  refine MemSpec.mono (q5OffTargets_specC rep st₃ npos ho h12 nbr hq0 Dpos Dle proper count stored
    big cache₃ le_rfl (by omega) cut₃ (list.of_same (listSame.mono le_rfl le_rfl)) listLow room
    roomQ (h3 _ _ (h2 _ _ c171 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (by rw [same₃.read (by omega) (by omega) (by omega), r2 161 (by omega) (by omega) (by omega)]
        exact iCell)
    (by rw [same₃.read (by omega) (by omega) (by omega), r2 162 (by omega) (by omega) (by omega)]
        exact jCell)
    (h3 _ _ (h2 _ _ c163 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c164 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c165 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))
    (h3 _ _ c166₂ (by omega) (by omega) (by omega)) (h3 _ _ c167₂ (by omega) (by omega) (by omega))
    (h3 _ _ (h2 _ _ c168 (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨blk, fa, lst, c165₄, s1, s2, s3, sIn, sQ, sB, cost₄⟩

  have pre (i : ℕ) (fi : i < 2 ^ wordWidth 96 n)
      (hi : (161 ≤ i ∧ i < 166) ∨ (168 ≤ i ∧ i < regionBase n .sort ∧ i ≠ 169) ∨
        (regionBase n .views ≤ i ∧ i < regionBase n .build) ∨ segBase n 27 ≤ i) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rcases hi with hi | hi | hi | hi
    · rw [same₃.read fi hi.1 (by omega), r2 i fi (by omega) hi.2]
    · rcases Nat.lt_or_ge i 169 with c | c
      · rw [same₃.read fi (by omega) c, t2 i fi hi.1 hi.2.1,
          t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
      · rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)), t2 i fi hi.1 hi.2.1,
          t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
    · rw [keep₃.read fi (by omega) (Or.inl (by unfold q5RecBase; omega)),
        sb₂.read fi (by omega) (by omega), t1 i fi (by omega) (by unfold q5RecBase; omega) (by omega)]
    · rw [keep₃.read fi (by omega) (Or.inr hi), keep₂.read fi (by omega) (Or.inr (by omega)),
        t1' i fi (by omega) (by omega)]
  refine ⟨blk, fa, lst, c165₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, s0, grp0, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact pre i fi (Or.inl ⟨li, by omega⟩)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]
    exact pre i fi (Or.inr (Or.inl ⟨li, by omega, by omega⟩))
  · intro i fi li ui
    rw [s3.read fi li ui]
    exact pre i fi (Or.inr (Or.inl ⟨by omega, by unfold cstackBase at ui; omega, by omega⟩))
  · intro i fi li ui
    rw [sIn.read fi li (by omega)]
    exact pre i fi (Or.inr (Or.inl ⟨by omega, ui, by omega⟩))
  · intro i fi li ui
    rw [sIn.read fi (by omega) ui]
    exact pre i fi (Or.inr (Or.inr (Or.inl ⟨li, by omega⟩)))
  · intro i fi li ui
    rw [sQ.read fi li ui]
    have := Nat.zero_le (blk.map List.length).sum
    exact pre i fi (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · intro i fi li ui
    rw [sB.read fi (by omega) ui]
    exact pre i fi (Or.inr (Or.inr (Or.inr li)))
  · have e1 : (k₁ : ℝ) ≤ 78 * N + 117 * L.groupSize g' + 181 := by exact_mod_cast cost₁
    have e2 : (k₂ : ℝ) ≤ 229 * (2 * N + 3) * (3 * Nat.clog 2 (n + 2) + 1) + 350 * N + 460 := by
      exact_mod_cast cost₂
    have e3 := (Nat.cast_le (α := ℝ)).mpr cost₃
    push_cast at e3 ⊢
    linarith

end tail

section sameEmpty
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem q5SameCase_specC {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {g : Fin L.G} {p : Fin L.count} (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dle : D ≤ n) (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : 2 * (L.groupRecords74 g row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.grpOf v = g → LocalRuns order ground (prev v) (row v))
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS)
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length) :
    MemSpec q5SameCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground 12 s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ (blk.map fun r ↦ 50 * r.length + 131).sum + 163 * L.groupSize g +
        117 * L.groupSize g + 308 * (L.groupRecords74 g row).length +
        229 * ((L.groupRecords74 g row).length + 1) * (3 * Nat.clog 2 (n + 2) + 1) + 436 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  set N := (L.groupRecords74 g row).length with hN
  obtain ⟨room1, room2, room3, room4, room5, room6⟩ := q5RecBase_room n N count
  have listLow : regionBase n .bfsWork ≤ bT := by omega
  have listEnd := list.2.1
  have listTop : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
    have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
  have proper : ∀ r ∈ L.groupRecords74 g row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
    fun r hr ↦ by
      obtain ⟨hg, hm⟩ := (st.valid.mem_groupRecords74 g row r).mp hr
      exact rowsOk r.2 (hp r.2 hg) r.1 hm
  obtain ⟨keyRoom, digits⟩ := query74SameCell_room Dle count
  unfold q5SameCase
  mstep copyWordCell_spec (v := BitVec.ofNat _ (g : ℕ)) c171
  have s0r (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (hi : i ≠ 140) :
      cellUpdate m 140 (.word (BitVec.ofNat _ (g : ℕ))) (BitVec.ofNat _ i) =
        m (BitVec.ofNat _ i) := cellUpdate_other _ _ fi (by omega) hi
  have st₀ : Static74 (cellUpdate m 140 (.word (BitVec.ofNat _ (g : ℕ)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ s0r i fi (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ s0r i fi (by omega)) (fun i fi li ui ↦ s0r i fi (by omega))
  have src₀ := RowList74.of_same src (m' := cellUpdate m 140 (.word (BitVec.ofNat _ (g : ℕ))))
    (fun i fi li ui ↦ s0r i fi (by omega))
  refine MemSpec.bind (q5Gather_spec st₀ fitW hp src₀ srcLow (by omega) count
    (cellUpdate_same _ _ _)
    (by rw [Holds, s0r 173 (by omega) (by omega)]; exact c173)
    (by rw [Holds, s0r 174 (by omega) (by omega)]; exact c174)) ?_
  rintro k₁ m₁ ⟨recs₁, c143₁, keep₁, st₁, -, cost₁⟩
  have t1 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i) (ui : i < q5RecBase n) :
      m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inl ui)).trans (s0r i fi (by omega))
  have t1' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 159 ≤ i)
      (ui : q5RecBase n + 4 * N ≤ i) : m₁ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) :=
    (keep₁.read fi li (Or.inr ui)).trans (s0r i fi (by omega))
  refine MemSpec.bind (q5RecBaseProg_spec st₁.dirs.dir fitW (dst := 144) (scr := 152)
    (by omega) (by omega) (by omega)) ?_
  rintro k₂ m₂ ⟨c144, fr2, rfl⟩
  have recs₂ : CacheRecordWords m₂ recStart74 recStop74 (recCenter74 ctx.point) (q5RecBase n)
      (L.groupRecords74 g row) :=
    CacheRecordWords.of_same (fun i fi li ui ↦ fr2 i fi (by unfold q5RecBase at li; omega)
      (by unfold q5RecBase at li; omega)) (by omega) recs₁
  have dir₂ := st₁.dirs.dir
  obtain ⟨-, dc, -, -, db⟩ := dir₂
  refine MemSpec.bind (query74SameCellUnion_spec (C := 128) (S := regionBase n .sort)
    (ℓ := Nat.clog 2 (n + 2)) (D := D) rfl (by unfold low74Dir; omega)
    (by unfold cstackBase; omega) (by unfold q5RecBase; omega) (by omega) digits keyRoom
    (fun r hr ↦ (proper r hr).1) (fun r hr ↦ (proper r hr).2) recs₂
    (by rw [Holds, fr2 143 (by omega) (by omega) (by omega)]; exact c143₁) c144
    (show Holds _ 194 _ by rw [Holds, fr2 194 (by omega) (by omega) (by omega)]; exact dc)
    (show Holds _ 231 _ by rw [Holds, fr2 231 (by omega) (by omega) (by omega)]; exact db .sort))
    ?_
  rintro k₃ m₃ ⟨out, -, can, cover, outLe, words, c149, c150, -, -, keep₃, cost₃⟩
  have t3 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : 160 ≤ i) (ui : i < regionBase n .sort) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [keep₃.read fi li (Or.inl ui), fr2 i fi (by omega) (by omega),
      t1 i fi (by omega) (by unfold q5RecBase; omega)]
  have t3' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : regionBase n .sort + 12 * N + 6 ≤ i)
      (ui : i < regionBase n .build) : m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [keep₃.read fi (by omega) (Or.inr li), fr2 i fi (by omega) (by omega),
      t1 i fi (by omega) (by unfold q5RecBase; omega)]
  have t3'' (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (li : segBase n 27 ≤ i) :
      m₃ (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [keep₃.read fi (by omega) (Or.inr (by omega)), fr2 i fi (by omega) (by omega),
      t1' i fi (by omega) (by unfold q5RecBase; omega)]
  have h3 (i v : ℕ) (h : Holds m i v) (li : 160 ≤ i) (ui : i < 256) : Holds m₃ i v := by
    rw [Holds, t3 i (by omega) li (by omega)]; exact h
  have st₃ : Static74 m₃ ctx L := st.of_same (by omega)
    (fun i fi li ui ↦ t3 i fi (by unfold low74Dir at li; omega) (by unfold cstackBase at ui; omega))
    (fun i fi li ui ↦ t3 i fi (by omega) (by omega)) (fun i fi li ui ↦ t3 i fi (by omega) (by omega))
  have list₃ : RowListBuild74 m₃ bT kT rows0 :=
    list.of_same fun i fi li ui ↦ t3' i fi (by omega) (by omega)

  have stopLe : ∀ r ∈ out, r.2 ≤ D := by
    intro r hr
    have pos := can.1 r hr
    have mem : r.2 - 1 ∈ runSet out := ⟨r, hr, by omega, by omega⟩
    rw [cover, recRuns74_records] at mem
    obtain ⟨q, hq, -, hq2⟩ := mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    have := (proper x hx).2
    unfold recStop74 at this
    omega
  have outD : out.length ≤ D := by
    have := canonicalRuns_length_le can stopLe; omega
  have mulLe : (q5Interior L g (L.groupSize g)).length * out.length ≤
      (q5Interior L g (L.groupSize g)).length * D := Nat.mul_le_mul_left _ outD
  refine MemSpec.mono (q5CopyTargets_spec st₃ (by unfold cstackBase; omega)
    (by omega) list₃ listLow room (by omega) words (h3 _ _ c171 (by omega) (by omega)) c149 c150
    (h3 _ _ c163 (by omega) (by omega)) (h3 _ _ c164 (by omega) (by omega))
    (h3 _ _ c165 (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨lst, c165₄, s1, s2, s3, sIn, sT, cost₄⟩
  have typed : ∀ s ∈ q5Interior L g (L.groupSize g),
      Q5Row ctx prev order ground 12 s out ∧ out.length ≤ D ∧
        CanonicalRuns out ∧ ∀ x ∈ out, x.2 ≤ D := by
    intro s hs
    obtain ⟨grp, hbd⟩ := q5Interior_grp st.valid hs
    refine ⟨?_, outD, can, stopLe⟩
    unfold Q5Row LocalRuns
    rw [st.kind_offset_twelve s, st.pieceTyped_sameCell_records hbd
      (fun v hv ↦ stored v (hv.trans grp)), grp, cover, recRuns74_records]
  refine ⟨List.replicate (q5Interior L g (L.groupSize g)).length out,
    q5_forall₂_replicate typed, lst, by simpa using c165₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact t3 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]; exact t3 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s3.read fi li ui]
    exact t3 i fi (by omega) (by unfold cstackBase at ui; omega)
  · intro i fi li ui; rw [sIn.read fi li (by omega)]; exact t3 i fi (by omega) ui
  · intro i fi li ui; rw [sIn.read fi (by omega) ui]; exact t3' i fi (by omega) (by omega)
  · intro i fi li ui
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul] at li
    rw [sT.read fi (by omega) (by omega)]
    exact t3' i fi (by omega) (by omega)
  · intro i fi li ui
    rw [sT.read fi (by omega) ui]
    exact t3'' i fi li
  · have := Nat.mul_comm (q5Interior L g (L.groupSize g)).length (50 * out.length + 131)
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul]
    try rw [← hN] at cost₁ cost₃
    generalize 229 * (N + 1) * (3 * Nat.clog 2 (n + 2) + 1) = X at *
    omega

public theorem q5EmptyCase_specC {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L)
    {g : Fin L.G} {o : ℕ} (ho : o < 25) (nbr0 : L.groupNeighbour ctx.point g o = 0)
    {D bT kT : ℕ} {prev : Fin n → Set (Fin n)} {order : Fin n ≃ Fin n}
    {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (list : RowListBuild74 m bT kT rows0) (listLow : regionBase n .views ≤ bT)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query)
    (c171 : Holds m 171 g) (c163 : Holds m 163 bT) (c164 : Holds m 164 kT)
    (c165 : Holds m 165 rows0.length) :
    MemSpec q5EmptyCase m fun k m' ↦ ∃ blk : List (List (ℕ × ℕ)),
      List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
        (q5Interior L g (L.groupSize g)) blk ∧
      RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
      Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
      Same (regionBase n .input) (regionBase n .sort) m m' ∧
      Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
      Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
        (regionBase n .query) m m' ∧
      Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ (blk.map fun r ↦ 50 * r.length + 131).sum + 163 * L.groupSize g + 56 := by
  obtain ⟨bI, bTb, bS', bF, bQ, bB, bC⟩ := target74_bases n
  have fitW := segments_fit n
  have low := low_le_seg n
  have h27 : segBase n 27 = 27 * seg n := rfl
  have hV : regionBase n .views = 8 * seg n := rfl
  have hSo : regionBase n .sort = 7 * seg n := rfl
  have listEnd := list.2.1
  obtain ⟨-, -, -, -, db⟩ := st.dirs.dir
  have d231 : Holds m 231 (regionBase n .sort) := db .sort
  unfold q5EmptyCase
  mstep storeConstCell_spec (k := 0) (dst := 149)
  mstep copyWordCell_spec (v := BitVec.ofNat _ (regionBase n .sort)) (by cell_read)
  have t0 (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h1 : i ≠ 149) (h2 : i ≠ 150) :
      cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
        (.word (BitVec.ofNat _ (regionBase n .sort))) (BitVec.ofNat _ i) = m (BitVec.ofNat _ i) := by
    rw [cellUpdate_other _ _ fi (by omega) h2, cellUpdate_other _ _ fi (by omega) h1]
  have st₀ : Static74 (cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
      (.word (BitVec.ofNat _ (regionBase n .sort)))) ctx L :=
    st.of_same (by omega) (fun i fi li ui ↦ t0 i fi (by unfold low74Dir at li; omega)
      (by unfold low74Dir at li; omega))
      (fun i fi li ui ↦ t0 i fi (by omega) (by omega)) (fun i fi li ui ↦ t0 i fi (by omega) (by omega))
  have h0 (i v : ℕ) (h : Holds m i v) (li : 151 ≤ i) (ui : i < 256) :
      Holds (cellUpdate (cellUpdate m 149 (.word (BitVec.ofNat _ 0))) 150
        (.word (BitVec.ofNat _ (regionBase n .sort)))) i v := by
    rw [Holds, t0 i (by omega) (by omega) (by omega)]; exact h
  refine MemSpec.mono (q5CopyTargets_spec (out := []) (U := regionBase n .sort) st₀
    (by unfold cstackBase; omega)
    (by simp; omega) (list.of_same fun i fi li ui ↦ t0 i fi (by omega) (by omega))
    (by omega) room (by simpa using roomQ) trivial (h0 _ _ c171 (by omega) (by omega))
    (by q5_read) (by q5_read) (h0 _ _ c163 (by omega) (by omega)) (h0 _ _ c164 (by omega) (by omega))
    (h0 _ _ c165 (by omega) (by omega))) ?_
  rintro k m' ⟨lst, c165', s1, s2, s3, sIn, sT, cost⟩
  have typed : ∀ s ∈ q5Interior L g (L.groupSize g),
      Q5Row ctx prev order ground o s [] ∧ ([] : List (ℕ × ℕ)).length ≤ D ∧
        CanonicalRuns ([] : List (ℕ × ℕ)) ∧ ∀ x ∈ ([] : List (ℕ × ℕ)), x.2 ≤ D := by
    intro s hs
    obtain ⟨grp, hbd⟩ := q5Interior_grp st.valid hs
    refine ⟨?_, by simp, by simp [CanonicalRuns], by simp⟩
    unfold Q5Row LocalRuns
    rw [st.pieceTyped_offset_zero prev hbd ho (by rw [grp]; exact nbr0), runSet_nil]
    simp
  refine ⟨List.replicate (q5Interior L g (L.groupSize g)).length [],
    q5_forall₂_replicate typed, lst, by simpa using c165', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i fi li ui; rw [s1.read fi li ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s2.read fi (by omega) ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [s3.read fi li ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [sIn.read fi li (by omega)]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui; rw [sIn.read fi (by omega) ui]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_nil,
      Nat.mul_zero, Nat.add_zero] at li
    rw [sT.read fi (by simp; omega) (by omega)]; exact t0 i fi (by omega) (by omega)
  · intro i fi li ui
    rw [sT.read fi (by simp; omega) ui]; exact t0 i fi (by omega) (by omega)
  · simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at cost
    simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, List.length_nil, Nat.mul_zero,
      Nat.zero_add]
    omega

end sameEmpty

section step
variable {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

@[expose] public def Q5StepPostC (C ε B : ℝ) (m m' : Mem (wordWidth 96 n))
    (ctx : Section74Context n) (L : StaticData74 n) (g : Fin L.G) (o D bT kT : ℕ)
    (prev : Fin n → Set (Fin n)) (order : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (rows0 : List (List (ℕ × ℕ))) (k : ℕ) : Prop :=
  ∃ blk : List (List (ℕ × ℕ)),
    List.Forall₂ (fun s r ↦ Q5Row ctx prev order ground o s r ∧ r.length ≤ D ∧
        CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ D)
      (q5Interior L g (L.groupSize g)) blk ∧
    RowListBuild74 m' bT kT (rows0 ++ blk) ∧ Holds m' 165 (rows0.length + blk.length) ∧
    Same 161 165 m m' ∧ Same 168 169 m m' ∧ Same 170 cstackBase m m' ∧
    Same (regionBase n .input) (regionBase n .sort) m m' ∧
    Same (regionBase n .views) (bT + rows0.length + 1) m m' ∧
    Same (bT + kT + 1 + 3 * (runsBefore rows0 rows0.length + (blk.map List.length).sum))
      (regionBase n .query) m m' ∧
    Same (segBase n 27) (2 ^ wordWidth 96 n) m m' ∧
    (k : ℝ) ≤ q5RunCost C ε n blk + 163 * L.groupSize g + B

public theorem q5Cases_specC {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (npos : 1 ≤ n) {g : Fin L.G} {p : Fin L.count}
    (hp : ∀ v, L.grpOf v = g → L.pieceOf v = p) {o : ℕ} (ho : o < 25)
    {row : Fin n → List (ℕ × ℕ)} {D bS bT kT : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows0 : List (List (ℕ × ℕ))}
    (Dpos : 0 < D) (Dle : D ≤ n)
    (rowsOk : ∀ v, L.pieceOf v = p → ∀ r ∈ row v, r.1 < r.2 ∧ r.2 ≤ D)
    (count : ∀ g' : Fin L.G, (∀ v, L.grpOf v = g' → L.pieceOf v = p) →
      2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (stored : ∀ v, L.pieceOf v = p → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D)
    (src : RowList74 m bS (L.pieceRows74 p row)) (srcLow : regionBase n .views ≤ bS)
    (srcBelow : bS + rowListCells (L.pieceRows74 p row) ≤ bT)
    (list : RowListBuild74 m bT kT rows0)
    (room : rows0.length + (q5Interior L g (L.groupSize g)).length ≤ kT)
    (roomQ : bT + kT + 1 + 3 * (runsBefore rows0 rows0.length +
      (q5Interior L g (L.groupSize g)).length * D) ≤ regionBase n .query)
    (c154 : m (BitVec.ofNat (wordWidth 96 n) 154) = some (comparisonWord (wordWidth 96 n)
        (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12)))
    (c150 : Holds m 150 (L.groupNeighbour ctx.point g o))
    (c171 : Holds m 171 g) (c173 : Holds m 173 p) (c174 : Holds m 174 bS) (c175 : Holds m 175 D)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ)))
    (c163 : Holds m 163 bT) (c164 : Holds m 164 kT) (c165 : Holds m 165 rows0.length)
    (c168 : Holds m 168 (Nat.clog 2 (6 * n ^ 2 + 1))) :
    MemSpec (iteCell 154 (iteCell 150 q5EmptyCase q5OffCase) q5SameCase) m fun k m' ↦
      Q5StepPostC C ε (q5SrcCost C1 ε L ctx.point row g o + 8) m m' ctx L g o D bT kT prev order
        ground rows0 k := by
  have fitW := segments_fit n
  have low := low_le_seg n
  have hV : regionBase n .views = 8 * seg n := rfl
  have nR : (0 : ℝ) ≤ (n : ℝ) ^ ε := by positivity
  have gzle : L.groupSize g ≤ n := by have := L.groupStart_add_groupSize_le g; omega
  have roomQ0 : bT + kT + 1 + 3 * runsBefore rows0 rows0.length ≤ regionBase n .query := by
    have := Nat.zero_le ((q5Interior L g (L.groupSize g)).length * D); omega
  have intLe := q5RunCost_ge (ε := ε) Cpos n
  have lg : (0 : ℝ) ≤ 3 * (Nat.clog 2 (n + 2) : ℝ) + 1 := by positivity
  by_cases h12 : o = 12
  ·
    subst h12
    have hw : (BitVec.ofNat (wordWidth 96 n) 12 == BitVec.ofNat (wordWidth 96 n) 12) = true := by
      simp
    rw [hw] at c154
    refine MemSpec.iteCell_nonzero (v := 1) (by simpa [comparisonWord] using c154)
      (one_ne_zero_word (by omega)) (MemSpec.mono (q5SameCase_specC st hp Dle rowsOk (count g hp)
        (fun v hv ↦ stored v (hp v hv)) src srcLow srcBelow list room roomQ c171 c173 c174 c163
        c164 c165) ?_)
    rintro k m' ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost⟩
    refine ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, ?_⟩
    have e1 := intLe blk
    have hc : ((k + 3 : ℕ) : ℝ) ≤ (((blk.map fun r ↦ 50 * r.length + 131).sum : ℕ) : ℝ) +
        163 * L.groupSize g + 117 * L.groupSize g + 308 * (L.groupRecords74 g row).length +
        229 * ((L.groupRecords74 g row).length + 1) * (3 * Nat.clog 2 (n + 2) + 1) + 439 := by
      exact_mod_cast (by omega : k + 3 ≤ _)
    have r3 : 229 * (((L.groupRecords74 g row).length : ℝ) + 1) *
        (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) ≤
        229 * (2 * ((L.groupRecords74 g row).length : ℝ) + 3) *
          (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) := by nlinarith
    have c1 : 0 ≤ C1 * (n : ℝ) ^ ε * (((L.groupRecords74 g row).length : ℝ) + 1) := by positivity
    unfold q5SrcCost
    rw [if_pos rfl]
    unfold q5RecTerm
    push_cast at hc e1 ⊢
    linarith
  · have hw : (BitVec.ofNat (wordWidth 96 n) o == BitVec.ofNat (wordWidth 96 n) 12) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact h12 this
    rw [hw] at c154
    refine MemSpec.iteCell_zero (by simpa [comparisonWord] using c154) ?_
    by_cases h0 : L.groupNeighbour ctx.point g o = 0
    ·
      rw [h0] at c150
      refine MemSpec.iteCell_zero (by simpa using c150) (MemSpec.mono (q5EmptyCase_specC
        (prev := prev) (order := order) (ground := ground) (D := D) st ho h0 list
        (by omega) room roomQ0 c171 c163 c164 c165) ?_)
      rintro k m' ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, cost⟩
      refine ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, ?_⟩
      have e1 := intLe blk
      have hc : ((k + 4 + 4 : ℕ) : ℝ) ≤ (((blk.map fun r ↦ 50 * r.length + 131).sum : ℕ) : ℝ) +
          163 * L.groupSize g + 64 := by
        exact_mod_cast (by omega : k + 4 + 4 ≤ _)
      unfold q5SrcCost
      rw [if_neg h12, dif_pos h0]
      push_cast at hc e1 ⊢
      linarith
    ·
      have hle := StaticData74.groupNeighbour_le (L := L) ctx.point g o
      obtain ⟨-, -, gN⟩ := st.sizes
      set g' : Fin L.G := ⟨L.groupNeighbour ctx.point g o - 1, by omega⟩ with hg'
      have nbr : L.groupNeighbour ctx.point g o = (g' : ℕ) + 1 := by simp [hg']; omega
      have nz : BitVec.ofNat (wordWidth 96 n) (L.groupNeighbour ctx.point g o) ≠ 0 :=
        ofNat_word_ne_zero (by omega) (by omega)
      obtain ⟨u, hu⟩ := st.valid.grp_surj g
      have hp' : ∀ v, L.grpOf v = g' → L.pieceOf v = p := fun v hv ↦ by
        have nbr' : L.groupNeighbour ctx.point (L.grpOf u) o = (g' : ℕ) + 1 := by
          rw [hu]; exact nbr
        rw [((st.valid.mem_groupNeighbour_iff nbr' v).mp hv).1]
        exact hp u hu
      refine MemSpec.iteCell_nonzero c150 nz
        (MemSpec.mono (q5OffCase_specC rep st npos hp ho h12 nbr Dpos Dle rowsOk (count g' hp')
          (fun v hv ↦ stored v (hp' v hv)) big src srcLow srcBelow list room roomQ
          (by rw [← nbr]; exact c150) c171 c173 c174 c175 iCell jCell c163 c164 c165 c168) ?_)
      rintro k m' ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, s0, grp0, cost⟩
      refine ⟨blk, fa, lst, c165', s1, s2, s3, sIn, sV, sQ, sB, ?_⟩

      have proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D :=
        fun r hr ↦ by
          obtain ⟨hg, hm⟩ := (st.valid.mem_groupRecords74 g' row r).mp hr
          exact rowsOk r.2 (hp' r.2 hg) r.1 hm
      have domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
        fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
      have nbr0 : L.groupNeighbour ctx.point (L.grpOf s0) o = (g' : ℕ) + 1 := by
        rw [grp0]; exact nbr
      have cnt := count g' hp'
      have hM : (L.groupRecords74 g' row).length ≤ 3 * n ^ 2 := by nlinarith
      have cb := lin (L.groupRecords74 g' row).length n npos hM
        (target74Start (L.groupRecords74 g' row) D) (target74Stop (L.groupRecords74 g' row) D)
        (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
        (target74Slab o (ctx.point s0)).1 (target74Slab o (ctx.point s0)).2
        (cellTransverseSlab_positive _ (offset74_distinct h12))
        (fun t ↦ denseCuts74_proper (List.getElem_mem t.isLt)
          (proper _ (List.getElem_mem t.isLt)).1)
        (fun t a ha ↦ st.valid.target74_full h12 nbr0 row t a ha)
        (target74Len (L.groupRecords74 g' row) D) (denseCuts74_len_pos Dpos)
        (denseCuts74_len_le domain)
      have hsrc : q5SrcCost C1 ε L ctx.point row g o =
          q5RecTerm C1 ε n (L.groupRecords74 g' row).length (L.groupSize g') := by
        unfold q5SrcCost
        rw [if_neg h12, dif_neg h0]
      rw [hsrc]
      unfold q5RecTerm
      push_cast at cost cb ⊢
      linarith

end step

#print axioms target74_reporterC
#print axioms Target74PostC.weak
#print axioms target74_map_canonical
#print axioms target74_map_stop_le
#print axioms query74Target_coreC
#print axioms query74Target_specC
#print axioms Q3ContractC.weak
#print axioms q3ContractC_exists
#print axioms grow74QueryLoop_constantsC
#print axioms q5OffTargets_specC
#print axioms q5OffCase_specC
#print axioms q5SameCase_specC
#print axioms q5EmptyCase_specC
#print axioms q5Cases_specC

end BaselineAudit
