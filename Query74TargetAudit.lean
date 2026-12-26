module

public import QueryUniformConstAudit
public import Query74RouteLogicAudit
public import Query74RecordsDenseAudit
public import RowList74Audit
public import GridCoordinateRamAudit
public import CellOffsetSlabAudit
public import LowerCircularArcAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def offsetI74 (o : ℕ) : ℤ := ((o / 5 : ℕ) : ℤ) - 2

@[expose] public def offsetJ74 (o : ℕ) : ℤ := ((o % 5 : ℕ) : ℤ) - 2

public theorem gridOffsetCell_eq_offset74 (cell : ℤ × ℤ) (o : ℕ) :
    gridOffsetCell cell o = (cell.1 + offsetI74 o, cell.2 + offsetJ74 o) := by
  unfold gridOffsetCell offsetI74 offsetJ74
  exact Prod.ext (by simp only; ring) (by simp only; ring)

public theorem offset74_distinct {o : ℕ} (h12 : o ≠ 12) :
    offsetI74 o ≠ 0 ∨ offsetJ74 o ≠ 0 := by
  unfold offsetI74 offsetJ74
  by_cases a : ((o / 5 : ℕ) : ℤ) - 2 = 0
  · right
    intro b
    omega
  · exact Or.inl a

section target
variable {n : ℕ} (point : Fin n → ℝ × ℝ) (xs : List ((ℕ × ℕ) × Fin n)) (D o : ℕ) (q : ℝ × ℝ)

@[expose] public def target74Cuts : Finset ℕ := denseCuts74 recStart74 recStop74 xs D

@[expose] public def target74Len : ℕ := rankCutIndex (target74Cuts xs D) D

@[expose] public def target74Start (t : Fin xs.length) : ℕ :=
  rankCutIndex (target74Cuts xs D) (recStart74 xs[t])

@[expose] public def target74Stop (t : Fin xs.length) : ℕ :=
  rankCutIndex (target74Cuts xs D) (recStop74 xs[t])

@[expose] public def target74Center (t : Fin xs.length) : ℝ × ℝ :=
  (cellTransverse (offsetI74 o) (offsetJ74 o) (point xs[t].2),
    cellForward (offsetI74 o) (offsetJ74 o) (point xs[t].2))

@[expose] public def target74Radius : ℝ := ((offsetI74 o : ℤ) : ℝ) ^ 2 + ((offsetJ74 o : ℤ) : ℝ) ^ 2

@[expose] public noncomputable def target74Slab : ℝ × ℝ :=
  cellTransverseSlab (offsetI74 o) (offsetJ74 o) (halfUnitCell q)

@[expose] public noncomputable def target74Cache :
    RankThresholdTree RankArcCacheNode (rankArcDepth (target74Len xs D)) :=
  buildRankArcCacheList (target74Start xs D) (target74Stop xs D) (target74Center point xs o)
    (target74Radius o) (target74Slab o q).1 (target74Slab o q).2
    (canonicalRankLayout (rankArcFanout (target74Len xs D)) (rankArcDepth (target74Len xs D)) 0
      (target74Len xs D)) (List.finRange xs.length)

end target

section cuts
variable {n : ℕ} {xs : List ((ℕ × ℕ) × Fin n)} {D : ℕ}

public theorem target74Cuts_le (domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D)
    {c : ℕ} (hc : c ∈ target74Cuts xs D) : c ≤ D := by
  obtain ⟨i, hi, rfl⟩ := mem_denseCuts74_iff_key.mp hc
  exact denseKey74_le domain hi

public theorem target74Len_lt_card : target74Len xs D < (target74Cuts xs D).card :=
  rankCutIndex_lt_card denseCuts74_terminal

public theorem target74Len_le (domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D) :
    target74Len xs D ≤ D := by
  have sub : target74Cuts xs D ⊆ Finset.range (D + 1) := fun c hc ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (target74Cuts_le domain hc))
  have card := Finset.card_le_card sub
  have lt := target74Len_lt_card (xs := xs) (D := D)
  simp only [Finset.card_range] at card
  omega

public theorem target74_rankCutValue_le (domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D)
    {i : ℕ} (hi : i < (target74Cuts xs D).card) : rankCutValue (target74Cuts xs D) i ≤ D :=
  target74Cuts_le domain (rankCutValue_mem_index hi).1

end cuts

section geometry
variable {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}

public theorem StaticData74.Valid.target74_offset (h : L.Valid point Δ) {s : Fin n} {o : ℕ}
    {g' : Fin L.G} (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1)
    {row : Fin n → List (ℕ × ℕ)} {r : (ℕ × ℕ) × Fin n} (hr : r ∈ L.groupRecords74 g' row) :
    halfUnitCell (point r.2) =
      ((halfUnitCell (point s)).1 + offsetI74 o, (halfUnitCell (point s)).2 + offsetJ74 o) := by
  have hv := ((h.mem_groupRecords74 g' row r).mp hr).1
  rw [((h.mem_groupNeighbour_iff hg r.2).mp hv).2, gridOffsetCell_eq_offset74]

public theorem StaticData74.Valid.target74_full (h : L.Valid point Δ) {s : Fin n} {o : ℕ}
    (h12 : o ≠ 12) {g' : Fin L.G}
    (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1) (row : Fin n → List (ℕ × ℕ))
    (t : Fin (L.groupRecords74 g' row).length) (a : ℝ)
    (ha : a ∈ Icc (target74Slab o (point s)).1 (target74Slab o (point s)).2) :
    0 ≤ target74Radius o - (a - (target74Center point (L.groupRecords74 g' row) o t).1) ^ 2 :=
  (cellTransverseSlab_radicand (h.target74_offset hg (List.getElem_mem t.isLt))
    (offset74_distinct h12) ha).le

public theorem StaticData74.Valid.target74_cover (h : L.Valid point Δ) {s : Fin n} {o : ℕ}
    (h12 : o ≠ 12) {g' : Fin L.G}
    (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1) {row : Fin n → List (ℕ × ℕ)}
    {D : ℕ}
    (domain : ∀ r ∈ L.groupRecords74 g' row, recStart74 r ≤ D ∧ recStop74 r ≤ D)
    {dense : List (ℕ × ℕ)} (positive : ∀ r ∈ dense, r.1 < r.2)
    (same : ∀ k, (∃ r ∈ dense, r.1 ≤ k ∧ k < r.2) ↔ 0 ≤ k ∧ k < target74Len (L.groupRecords74 g' row) D ∧
      ∃ t ∈ (Finset.univ : Finset (Fin (L.groupRecords74 g' row).length)),
        (target74Start (L.groupRecords74 g' row) D t ≤ k ∧
          k < target74Stop (L.groupRecords74 g' row) D t) ∧
        lowerCircularArc (target74Radius o) (target74Center point (L.groupRecords74 g' row) o t).1
          (target74Center point (L.groupRecords74 g' row) o t).2
          (cellTransverse (offsetI74 o) (offsetJ74 o) (point s)) ≤
            cellForward (offsetI74 o) (offsetJ74 o) (point s)) (k : ℕ) :
    (∃ r ∈ dense.map (fun r ↦ (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.1,
        rankCutValue (target74Cuts (L.groupRecords74 g' row) D) r.2)), r.1 ≤ k ∧ k < r.2) ↔
      0 ≤ k ∧ k < D ∧ ∃ r ∈ L.groupRecords74 g' row, (recStart74 r ≤ k ∧ k < recStop74 r) ∧
        squaredSeparation (recCenter74 point r) (point s) ≤ 1 := by
  set xs := L.groupRecords74 g' row with hxs
  set cuts := target74Cuts xs D with hcuts
  have zero : 0 ∈ cuts := denseCuts74_zero
  have term : D ∈ cuts := denseCuts74_terminal
  have lenCard : target74Len xs D < cuts.card := target74Len_lt_card
  have stopLe (r : ℕ × ℕ) (hr : r ∈ dense) : r.2 ≤ target74Len xs D := by
    have pos := positive r hr
    have := ((same (r.2 - 1)).mp ⟨r, hr, by omega, by omega⟩).2.1
    omega
  have expand (r : ℕ × ℕ) (hr : r ∈ dense) :
      (rankCutValue cuts r.1, rankCutValue cuts r.2) = expandRankRun cuts 0 D r := by
    have b2 : r.2 < cuts.card := (stopLe r hr).trans_lt lenCard
    have le := target74_rankCutValue_le domain b2
    unfold expandRankRun
    rw [max_eq_right (Nat.zero_le _), min_eq_right le]
  have memIff (r : ℕ × ℕ) (hr : r ∈ dense) :
      (rankCutValue cuts r.1 ≤ k ∧ k < rankCutValue cuts r.2) ↔
        0 ≤ k ∧ k < D ∧ r.1 ≤ compressedRank cuts zero k ∧ compressedRank cuts zero k < r.2 := by
    have b2 : r.2 < cuts.card := (stopLe r hr).trans_lt lenCard
    have b1 : r.1 < cuts.card := (positive r hr).trans b2
    have m := expandRankRun_mem (k := k) (lo := 0) (hi := D) zero b1 b2
    rw [← expand r hr] at m
    exact m
  have recIff (t : Fin xs.length) :
      (target74Start xs D t ≤ compressedRank cuts zero k ∧
          compressedRank cuts zero k < target74Stop xs D t) ↔
        (recStart74 xs[t] ≤ k ∧ k < recStop74 xs[t]) := by
    obtain ⟨sm, tm⟩ := denseCuts74_allCuts (start := recStart74) (stop := recStop74) (D := D)
      (List.getElem_mem t.isLt)
    exact compressedRank_fragment_iff zero sm tm
  have arcIff (t : Fin xs.length) :
      lowerCircularArc (target74Radius o) (target74Center point xs o t).1
          (target74Center point xs o t).2
          (cellTransverse (offsetI74 o) (offsetJ74 o) (point s)) ≤
            cellForward (offsetI74 o) (offsetJ74 o) (point s) ↔
        squaredSeparation (recCenter74 point xs[t]) (point s) ≤ 1 :=
    (cellOffset_lowerCircularArc_iff (h.target74_offset hg (List.getElem_mem t.isLt))
      (offset74_distinct h12)).symm
  constructor
  · rintro ⟨q, hq, a, b⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨_, kD, l, u⟩ := (memIff r hr).mp ⟨a, b⟩
    obtain ⟨-, -, t, -, ht, arc⟩ := (same (compressedRank cuts zero k)).mp ⟨r, hr, l, u⟩
    exact ⟨Nat.zero_le _, kD, xs[t], List.getElem_mem t.isLt, (recIff t).mp ht, (arcIff t).mp arc⟩
  · rintro ⟨-, kD, r, hr, hk, close⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    let t : Fin xs.length := ⟨j, hj⟩
    have cr : compressedRank cuts zero k < target74Len xs D :=
      (compressedRank_range zero term).mpr ⟨k, kD, rfl⟩
    obtain ⟨q, hq, l, u⟩ := (same (compressedRank cuts zero k)).mpr
      ⟨Nat.zero_le _, cr, t, Finset.mem_univ _, (recIff t).mpr hk, (arcIff t).mpr close⟩
    exact ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, ((memIff q hq).mpr ⟨Nat.zero_le _, kD, l, u⟩)⟩

end geometry

public theorem target74_frames_le (len : ℕ) :
    1 + 2 * rankArcFanout len * rankArcDepth len ≤ 1 + 8 * (len + 2) ^ 2 := by
  set c := Nat.clog 2 (len + 2) with hc
  have cpos : 0 < c := Nat.clog_pos (by norm_num) (by omega)
  have powLt : 2 ^ (c - 1) < len + 2 := by
    have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (show 1 < len + 2 by omega)
    simpa [hc, Nat.pred_eq_sub_one] using this
  have sq : Nat.sqrt c ≤ c := Nat.sqrt_le_self c
  have fan : rankArcFanout len ≤ 4 * (len + 2) := by
    unfold rankArcFanout rankArcHeightLimit
    rw [← hc]
    calc 2 ^ (Nat.sqrt c + 1) ≤ 2 ^ (c - 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 4 * 2 ^ (c - 1) := by rw [pow_add]; ring
      _ ≤ 4 * (len + 2) := by omega
  have cle : c ≤ len + 1 := by
    rw [hc]
    apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
    have := Nat.lt_two_pow_self (n := len + 1)
    omega
  have dep : rankArcDepth len ≤ len + 2 := by
    have := rankArcDepth_le_heightLimit len
    unfold rankArcHeightLimit at this
    rw [← hc] at this
    omega
  have := Nat.mul_le_mul fan dep
  nlinarith

macro "tg_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "tg_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

@[expose] public def loadRealReg (dst : Register) (slot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 slot)) (.prim (.load .real dst 7))

@[expose] public def storeRealReg (src : Register) (slot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 slot)) (.prim (.store 7 src))

public theorem loadRealReg_exec {w slot : ℕ} {x : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (dst : Register) (fits : slot < 2 ^ w) (cell : σ.memory (BitVec.ofNat w slot) = some (.real x)) :
    ∃ out : Store w, Exec tape (loadRealReg dst slot) σ cursor 2 (.normal out cursor) ∧
      out.reg dst = some (.real x) ∧ out.memory = σ.memory ∧
      ∀ r : Register, r ≠ dst → r ≠ 7 → out.reg r = σ.reg r := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w slot)
  have e1 : Exec tape (.prim (.wordConst 7 slot)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 fits
  have e2 : Exec tape (.prim (.load .real dst 7)) s1 cursor 1
      (.normal (s1.writeRegisterValue dst (.real x)) cursor) :=
    Exec.loadRealValue dst 7 (addr := BitVec.ofNat w slot) (by simp [s1]) (by simpa [s1] using cell)
  refine ⟨_, Exec.seqNormal e1 e2, by simp [Store.writeRegisterValue], rfl, ?_⟩
  intro r h1 h2
  simp [Store.writeRegisterValue, s1, Store.writeWord, h1, h2]

public theorem storeRealReg_exec {w slot : ℕ} {x : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (src : Register) (live : src ≠ 7) (fits : slot < 2 ^ w) (reg : σ.reg src = some (.real x)) :
    ∃ out : Store w, Exec tape (storeRealReg src slot) σ cursor 2 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory slot (.real x) ∧
      ∀ r : Register, r ≠ 7 → out.reg r = σ.reg r := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w slot)
  have e1 : Exec tape (.prim (.wordConst 7 slot)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 fits
  have e2 := Exec.storeRealValue (σ := s1) (tape := tape) (cursor := cursor) 7 src
    (pointer := BitVec.ofNat w slot) (value := x) (by simp [s1])
    (by simpa [s1, Store.writeWord, live] using reg)
  refine ⟨_, Exec.seqNormal e1 e2, ?_, ?_⟩
  · funext i
    simp [Store.writeRealCell, cellUpdate, s1]
  · intro r h
    simp [Store.writeRealCell, s1, Store.writeWord, h]

@[expose] public def projectQuery74 : Stmt :=
  .seq (loadRealReg 0 132) (.seq (loadRealReg 1 133) (.seq (loadRealReg 2 161)
  (.seq (loadRealReg 3 162) (.seq projectCellOffset (.seq (storeRealReg 4 132)
  (.seq (storeRealReg 5 133) (storeRealReg 6 130)))))))

public theorem projectQuery74_spec {w : ℕ} {m : Mem w} {p : ℝ × ℝ} {i j : ℤ}
    (fits : 162 < 2 ^ w)
    (xCell : m (BitVec.ofNat w 132) = some (.real p.1))
    (yCell : m (BitVec.ofNat w 133) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ))) :
    MemSpec projectQuery74 m (Writes 23
      (cellUpdate (cellUpdate (cellUpdate m 132 (.real (cellTransverse i j p))) 133
        (.real (cellForward i j p))) 130 (.real ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s0, e0, r0, m0, o0⟩ := loadRealReg_exec (slot := 132) (tape := tape) (cursor := cursor) 0 (by omega) xCell
  obtain ⟨s1, e1, r1, m1, o1⟩ := loadRealReg_exec (σ := s0) (slot := 133) (tape := tape) (cursor := cursor) 1
    (by omega) (by rw [m0]; exact yCell)
  obtain ⟨s2, e2, r2, m2, o2⟩ := loadRealReg_exec (σ := s1) (slot := 161) (tape := tape) (cursor := cursor) 2
    (by omega) (by rw [m1, m0]; exact iCell)
  obtain ⟨s3, e3, r3, m3, o3⟩ := loadRealReg_exec (σ := s2) (slot := 162) (tape := tape) (cursor := cursor) 3
    (by omega) (by rw [m2, m1, m0]; exact jCell)
  have q0 : s3.reg 0 = some (.real p.1) := by
    rw [o3 0 (by decide) (by decide), o2 0 (by decide) (by decide), o1 0 (by decide) (by decide)]
    exact r0
  have q1 : s3.reg 1 = some (.real p.2) := by
    rw [o3 1 (by decide) (by decide), o2 1 (by decide) (by decide)]
    exact r1
  have q2 : s3.reg 2 = some (.real (i : ℝ)) := by
    rw [o3 2 (by decide) (by decide)]
    exact r2
  obtain ⟨s4, e4, -, r44, r45, r46, -, -, -, -, m4⟩ :=
    projectCellOffset_steps (σ := s3) (tape := tape) (cursor := cursor) (p := p) q0 q1 q2 r3
  obtain ⟨s5, e5, m5, o5⟩ := storeRealReg_exec (σ := s4) (tape := tape) (cursor := cursor) 4
    (by decide) (show 132 < 2 ^ w by omega) r44
  obtain ⟨s6, e6, m6, o6⟩ := storeRealReg_exec (σ := s5) (tape := tape) (cursor := cursor) 5
    (by decide) (show 133 < 2 ^ w by omega) (by rw [o5 5 (by decide)]; exact r45)
  obtain ⟨s7, e7, m7, -⟩ := storeRealReg_exec (σ := s6) (tape := tape) (cursor := cursor) 6
    (by decide) (show 130 < 2 ^ w by omega)
    (by rw [o6 6 (by decide), o5 6 (by decide)]; exact r46)
  refine ⟨s7, Exec.seqNormal e0 (Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3
    (Exec.seqNormal e4 (Exec.seqNormal e5 (Exec.seqNormal e6 e7)))))), ?_⟩
  rw [m7, m6, m5, m4, m3, m2, m1, m0]

@[expose] public def target74Setup : Stmt :=
  .seq (bumpCell 151 225 160 2)
  (.seq (derefRealCell 151 1 132)
  (.seq (derefRealCell 151 2 133)
  (.seq projectQuery74
  (.seq (copyWordCell 249 144)
  (.seq (copyWordCell 247 146)
  (.seq (bumpCell 149 247 168 3)
  (.seq (addConstCell 149 149 3) (bumpCell 150 149 167 3))))))))

public theorem target74Setup_spec {w sv inB qB cB h len : ℕ} {m : Mem w} {p : ℝ × ℝ} {i j : ℤ}
    (fits : 256 < 2 ^ w) (inLow : 256 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (sCell : Holds m 160 sv) (inCell : Holds m 225 inB) (qCell : Holds m 247 qB)
    (cCell : Holds m 249 cB) (hCell : Holds m 168 h) (lCell : Holds m 167 len)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ))) :
    MemSpec target74Setup m fun k m' ↦
      m' (BitVec.ofNat w 130) = some (.real ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) ∧
      m' (BitVec.ofNat w 132) = some (.real (cellTransverse i j p)) ∧
      m' (BitVec.ofNat w 133) = some (.real (cellForward i j p)) ∧
      Holds m' 144 cB ∧ Holds m' 146 qB ∧ Holds m' 149 (qB + 3 * (h + 1)) ∧
      Holds m' 150 (qB + 3 * (h + 1) + 3 * len) ∧ Keeps 0 130 152 m m' ∧ k = 80 := by
  unfold target74Setup
  mstep bumpCell_spec (mult := 2) inCell sCell
  mstep derefRealCell_spec (p := inB + 2 * sv) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := inB + 2 * sv) (by cell_read) (by cell_read)
  mstep projectQuery74_spec (p := p) (by omega) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read [Holds], by cell_read [Holds], ?_, ?_, ?_, rfl⟩
  · cell_read [Holds, show qB + 3 * h + 3 = qB + 3 * (h + 1) by ring]
  · cell_read [Holds, show qB + 3 * h + 3 = qB + 3 * (h + 1) by ring]
  · tg_keeps

@[expose] public def target74Slots : RankArcQuerySlots :=
  { queryBounds := 128, radius := 130, queryX := 132, queryY := 133, frame := 134, stack := 256 }

@[expose] public def target74Layout (maxFrames stackBase height outCap : ℕ) : BinaryReportLayout :=
  { query := target74Slots, rootSlot := 144, topSlot := 145, baseSlot := 146, outSlot := 147,
    heightSlot := 148, maxFrames := maxFrames, stackBase := stackBase,
    outBase := stackBase + 3 * (height + 1), height := height, outCap := outCap }

public theorem target74_writes {mF qB h len a : ℕ} (ha : a ∈ (target74Layout mF qB h len).writes) :
    (a = 128 ∨ a = 129 ∨ a = 131 ∨ (134 ≤ a ∧ a < 137) ∨ a = 145 ∨ a = 147 ∨ a = 148) ∨
      (256 ≤ a ∧ a < 256 + 2 * mF) ∨
      (qB ≤ a ∧ a < qB + 3 * (h + 1) + 3 * len) := by
  simp only [BinaryReportLayout.writes, BinaryReportLayout.headers, BinaryReportLayout.stackArea,
    BinaryReportLayout.outArea, RankArcQuerySlots.mutable, RankArcQuerySlots.stackArea,
    RankArcQuerySlots.frameArea, target74Layout, target74Slots, Set.mem_union, Set.mem_Ico,
    Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at ha
  omega

public theorem target74_space {w mF qB h len : ℕ} (low : 256 + 2 * mF ≤ qB)
    (fit : qB + 3 * (h + 1) + 3 * len < 2 ^ w) :
    BinaryReportSpace w (target74Layout mF qB h len) := by
  have nw : ∀ a, a ∈ (target74Layout mF qB h len).writes →
      (a = 128 ∨ a = 129 ∨ a = 131 ∨ (134 ≤ a ∧ a < 137) ∨ a = 145 ∨ a = 147 ∨ a = 148) ∨
        (256 ≤ a ∧ a < 256 + 2 * mF) ∨
        (qB ≤ a ∧ a < qB + 3 * (h + 1) + 3 * len) := fun a ha ↦ target74_writes ha
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  all_goals try simp only [target74Layout, target74Slots, BinaryReportLayout.headers,
    BinaryReportLayout.stackArea, BinaryReportLayout.outArea, RankArcQuerySlots.mutable,
    RankArcQuerySlots.stackArea, RankArcQuerySlots.frameArea]
  all_goals first
    | omega
    | decide
    | (rw [Set.disjoint_left]; intro a h1 h2
       simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff] at h1 h2; omega)
    | (simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]; omega)
    | (intro a ha
       simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
       simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff]; omega)
    | (intro a ha hw
       simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
       have := nw a hw
       omega)

@[expose] public def Target74Reporter {w : ℕ} (m : Mem w) (len height outBase dest : ℕ)
    (W : Set ℕ) (F : List (ℕ × ℕ) → Prop) (B : List (ℕ × ℕ) → ℝ) : Prop :=
  ∀ (tape : BitTape) (cursor : ℕ) (σ : Store w), σ.memory = m →
    σ.reg 1 = some (.word (BitVec.ofNat w 0)) → σ.reg 2 = some (.word (BitVec.ofNat w len)) →
    σ.reg 3 = some (.word (BitVec.ofNat w height)) →
    σ.reg 4 = some (.word (BitVec.ofNat w outBase)) →
    ∃ (k : ℕ) (out : Store w) (dense : List (ℕ × ℕ)),
      Exec tape (binaryReportRunsProgram (target74Layout 0 0 0 0) 149 150) σ cursor k
        (.normal out cursor) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * dense.length))) ∧
      RunPairWords out.memory dest dense ∧ RankArcMemoryPreserved W m out.memory ∧ F dense ∧
      (k : ℝ) ≤ B dense

@[expose] public def target74Call : Stmt :=
  .seq (loadRankArcControl 2 0 167)
  (.seq (loadRankArcControl 3 0 168)
  (.seq (loadRankArcControl 4 0 149)
  (.seq (.prim (.wordConst 1 0))
  (.seq (binaryReportRunsProgram (target74Layout 0 0 0 0) 149 150)
  (.seq (loadRankArcControl 0 7 150)
  (.seq (.prim (.wordBinary .sub 2 2 0))
  (.seq (.prim (.wordConst 5 3))
  (.seq (.prim (.wordBinary .div 2 2 5)) (storeRankArcControl 2 7 151)))))))))

public theorem target74Call_spec {w len height outBase dest : ℕ}
    {W : Set ℕ} {F : List (ℕ × ℕ) → Prop} {B : List (ℕ × ℕ) → ℝ} {m : Mem w}
    (fits : 256 < 2 ^ w) (endFits : ∀ d, F d → dest + 3 * d.length < 2 ^ w) (destOut : 150 ∉ W)
    (lenCell : Holds m 167 len) (hCell : Holds m 168 height) (oCell : Holds m 149 outBase)
    (dCell : Holds m 150 dest) (rep : Target74Reporter m len height outBase dest W F B) :
    MemSpec target74Call m fun k m' ↦ ∃ (mo : Mem w) (dense : List (ℕ × ℕ)),
      RunPairWords mo dest dense ∧ RankArcMemoryPreserved W m mo ∧ F dense ∧
      m' = cellUpdate mo 151 (.word (BitVec.ofNat w dense.length)) ∧ (k : ℝ) ≤ B dense + 14 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨s1, e1, r12, m1, o1⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 2 0 (show 167 < 2 ^ w by omega) lenCell
  obtain ⟨s2, e2, r23, m2, o2⟩ := loadRankArcControl_exec (σ := s1) (tape := tape)
    (cursor := cursor) 3 0 (show 168 < 2 ^ w by omega) (by rw [m1]; exact hCell)
  obtain ⟨s3, e3, r34, m3, o3⟩ := loadRankArcControl_exec (σ := s2) (tape := tape)
    (cursor := cursor) 4 0 (show 149 < 2 ^ w by omega) (by rw [m2, m1]; exact oCell)
  let s4 := s3.writeWord 1 (BitVec.ofNat w 0)
  have e4 : Exec tape (.prim (.wordConst 1 0)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordConst 1 (by omega)
  have q1 : s4.reg 1 = some (.word (BitVec.ofNat w 0)) := by simp [s4]
  have q2 : s4.reg 2 = some (.word (BitVec.ofNat w len)) := by
    rw [Store.writeWord_reg_other _ _ (by decide), o3 2 (by decide) (by decide),
      o2 2 (by decide) (by decide)]
    exact r12
  have q3 : s4.reg 3 = some (.word (BitVec.ofNat w height)) := by
    rw [Store.writeWord_reg_other _ _ (by decide), o3 3 (by decide) (by decide)]
    exact r23
  have q4 : s4.reg 4 = some (.word (BitVec.ofNat w outBase)) := by
    rw [Store.writeWord_reg_other _ _ (by decide)]
    exact r34
  have mem4 : s4.memory = σ.memory := by simp [s4, m3, m2, m1]
  obtain ⟨k, s5, dense, e5, r52, words, pres, facts, cost⟩ := rep tape cursor s4 mem4 q1 q2 q3 q4
  have endFits := endFits dense facts
  have c150 : s5.memory (BitVec.ofNat w 150) = some (.word (BitVec.ofNat w dest)) := by
    rw [pres 150 (by omega) destOut]
    exact dCell
  obtain ⟨s6, e6, r60, m6, o6⟩ := loadRankArcControl_exec (σ := s5) (tape := tape)
    (cursor := cursor) 0 7 (show 150 < 2 ^ w by omega) c150
  have r62 : s6.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * dense.length))) := by
    rw [o6 2 (by decide) (by decide)]
    exact r52
  have diff : BitVec.ofNat w (dest + 3 * dense.length) - BitVec.ofNat w dest =
      BitVec.ofNat w (3 * dense.length) := by
    rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1
    omega
  let s7 := s6.writeWord 2 (BitVec.ofNat w (3 * dense.length))
  have e7 : Exec tape (.prim (.wordBinary .sub 2 2 0)) s6 cursor 1 (.normal s7 cursor) := by
    have := Exec.wordBinary (tape := tape) (cursor := cursor) .sub 2 2 0
      (a := BitVec.ofNat w (dest + 3 * dense.length)) (b := BitVec.ofNat w dest)
      (result := BitVec.ofNat w (3 * dense.length)) (σ := s6) r62 r60
      (by simp [evalWordBinary, diff])
    simpa [s7] using this
  let s8 := s7.writeWord 5 (BitVec.ofNat w 3)
  have e8 : Exec tape (.prim (.wordConst 5 3)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.wordConst 5 (by omega)
  have nonzero : BitVec.ofNat w 3 ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt (show 3 < 2 ^ w by omega)] at this
  have quotient : (BitVec.ofNat w (3 * dense.length)).udiv (BitVec.ofNat w 3) =
      BitVec.ofNat w dense.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (show 3 * dense.length < 2 ^ w by omega),
      Nat.mod_eq_of_lt (show 3 < 2 ^ w by omega),
      Nat.mod_eq_of_lt (show dense.length < 2 ^ w by omega)]
  let s9 := s8.writeWord 2 (BitVec.ofNat w dense.length)
  have e9 : Exec tape (.prim (.wordBinary .div 2 2 5)) s8 cursor 1 (.normal s9 cursor) := by
    have := Exec.wordBinary (tape := tape) (cursor := cursor) .div 2 2 5
      (a := BitVec.ofNat w (3 * dense.length)) (b := BitVec.ofNat w 3)
      (result := BitVec.ofNat w dense.length) (σ := s8) (by simp [s8, s7, Store.writeWord])
      (by simp [s8, Store.writeWord])
      (by simp only [evalWordBinary]; rw [ite_eq_right nonzero, quotient])
    simpa [s9] using this
  obtain ⟨s10, e10, m10, -⟩ := storeRankArcControl_exec (σ := s9) (tape := tape)
    (cursor := cursor) 2 7 (value := BitVec.ofNat w dense.length) (by decide)
    (show 151 < 2 ^ w by omega) (by simp [s9])
  refine ⟨2 + (2 + (2 + (1 + (k + (2 + (1 + (1 + (1 + 2)))))))), s10,
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
      (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
        (Exec.seqNormal e9 e10)))))))), s5.memory, dense, words, pres, facts, ?_, ?_⟩
  · rw [m10]
    funext a
    simp [cellUpdate, s9, s8, s7, m6]
  · push_cast
    linarith

@[expose] public def target74ExpandBody : Stmt :=
  .seq (derefWordCell 152 0 155) (.seq (bumpCell 156 166 155 1) (.seq (derefWordCell 156 0 157)
  (.seq (storeWordDeref 157 152 0) (.seq (derefWordCell 152 1 155) (.seq (bumpCell 156 166 155 1)
  (.seq (derefWordCell 156 0 157) (.seq (storeWordDeref 157 152 1)
  (.seq (addConstCell 152 152 3) (subConstCell 153 153 1)))))))))

@[expose] public def target74Expand : Stmt := whileCell 153 target74ExpandBody

public theorem target74Expand_spec {w dest cb K : ℕ} {cv : ℕ → ℕ} {runs : List (ℕ × ℕ)}
    {m : Mem w}
    (ctrl : 167 ≤ dest) (above : dest + 3 * runs.length ≤ cb) (fit : cb + K < 2 ^ w)
    (bound : ∀ r ∈ runs, r.1 < K ∧ r.2 < K) (vals : ∀ i < K, cv i < 2 ^ w)
    (table : ∀ i < K, Holds m (cb + i) (cv i)) (words : RunPairWords m dest runs)
    (pCell : Holds m 152 dest) (cCell : Holds m 153 runs.length) (bCell : Holds m 166 cb) :
    MemSpec target74Expand m fun k m' ↦
      RunPairWords m' dest (runs.map fun r ↦ (cv r.1, cv r.2)) ∧
      Keeps 158 dest (dest + 3 * runs.length) m m' ∧ Same 0 152 m m' ∧
      k ≤ 74 * runs.length + 3 := by
  have vals0 := runPairWords_iff.mp words
  refine MemSpec.mono (MemSpec.countdown_const (c := 70)
    (fun i m' ↦ i ≤ runs.length ∧
      m' (BitVec.ofNat w 153) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w 152) = some (.word (BitVec.ofNat w (dest + 3 * (runs.length - i)))) ∧
      (∀ j (hj : j < runs.length), j < runs.length - i →
        m' (BitVec.ofNat w (dest + 3 * j)) = some (.word (BitVec.ofNat w (cv runs[j].1))) ∧
        m' (BitVec.ofNat w (dest + 3 * j + 1)) = some (.word (BitVec.ofNat w (cv runs[j].2)))) ∧
      Keeps 158 dest (dest + 3 * (runs.length - i)) m m' ∧ Same 0 152 m m')
    (by omega) ?_ ?_ (N := runs.length) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, done, f, same⟩
    have hj : runs.length - (i + 1) < runs.length := by omega
    obtain ⟨-, -, v0, v1⟩ := vals0 _ hj
    obtain ⟨a1, a2⟩ := bound _ (List.getElem_mem hj)
    have rd0 : m₁ (BitVec.ofNat w (dest + 3 * (runs.length - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w runs[runs.length - (i + 1)].1)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (by omega)]
      exact v0
    have rd1 : m₁ (BitVec.ofNat w (dest + 3 * (runs.length - (i + 1)) + 1)) =
        some (.word (BitVec.ofNat w runs[runs.length - (i + 1)].2)) := by
      rw [f.read (by omega) (by omega) (by omega)]
      exact v1
    have rcb : m₁ (BitVec.ofNat w 166) = some (.word (BitVec.ofNat w cb)) := by
      rw [f.read (by omega) (by omega) (by omega)]
      exact bCell
    have t0 : m₁ (BitVec.ofNat w (cb + runs[runs.length - (i + 1)].1)) =
        some (.word (BitVec.ofNat w (cv runs[runs.length - (i + 1)].1))) := by
      rw [f.read (by omega) (by omega) (by omega)]
      exact table _ a1
    have t1 : m₁ (BitVec.ofNat w (cb + runs[runs.length - (i + 1)].2)) =
        some (.word (BitVec.ofNat w (cv runs[runs.length - (i + 1)].2))) := by
      rw [f.read (by omega) (by omega) (by omega)]
      exact table _ a2
    have va1 := vals _ a1
    have va2 := vals _ a2
    unfold target74ExpandBody
    mstep derefWordCell_spec (p := dest + 3 * (runs.length - (i + 1))) hp rd0
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := cb + 1 * runs[runs.length - (i + 1)].1) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := dest + 3 * (runs.length - (i + 1))) (by cell_read)
      (by cell_read)
    mstep derefWordCell_spec (p := dest + 3 * (runs.length - (i + 1))) (by cell_read)
      (by cell_read)
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := cb + 1 * runs[runs.length - (i + 1)].2) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := dest + 3 * (runs.length - (i + 1))) (by cell_read)
      (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read [Nat.add_sub_cancel], ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show dest + 3 * (runs.length - (i + 1)) + 3 = dest + 3 * (runs.length - i) by
        omega]
    · intro j hj' hlt
      by_cases hjd : j = runs.length - (i + 1)
      · subst hjd
        exact ⟨by cell_read, by cell_read⟩
      · obtain ⟨d0, d1⟩ := done j hj' (by omega)
        exact ⟨by cell_read, by cell_read⟩
    · have f' := f.mono (c' := 158) (lo' := dest) (hi' := dest + 3 * (runs.length - i)) le_rfl
        le_rfl (by omega)
      tg_keeps
    · tg_same
  · refine ⟨le_rfl, cCell, by simpa using pCell, fun j _ hj ↦ by omega, ?_, Same.refl _ _ _⟩
    simpa using Keeps.refl 158 dest dest m
  · rintro k m' ⟨⟨-, -, -, done, f, same⟩, hk⟩
    refine ⟨runPairWords_iff.mpr fun j hj ↦ ?_, by simpa using f, same, by omega⟩
    simp only [List.length_map] at hj
    obtain ⟨a1, a2⟩ := bound _ (List.getElem_mem hj)
    obtain ⟨d0, d1⟩ := done j hj (by omega)
    simp only [List.getElem_map]
    exact ⟨vals _ a1, vals _ a2, d0, d1⟩

@[expose] public def target74Append : Stmt :=
  .seq (copyWordCell 163 132) (.seq (copyWordCell 164 133) (.seq (copyWordCell 165 134)
  (.seq (copyWordCell 150 135) (.seq (copyWordCell 151 136)
  (.seq (rowListAppend 128) (copyWordCell 134 165))))))

@[expose] public def query74Target : Stmt :=
  .seq target74Setup (.seq target74Call (.seq (copyWordCell 150 152)
  (.seq (copyWordCell 151 153) (.seq target74Expand target74Append))))

public theorem target74_bases (n : ℕ) :
    regionBase n .input = seg n ∧ regionBase n .table = 2 * seg n ∧
      regionBase n .staticData = 3 * seg n ∧ regionBase n .bfsWork = 4 * seg n ∧
      regionBase n .query = 23 * seg n ∧ regionBase n .build = 24 * seg n ∧
      regionBase n .cache = 25 * seg n := by
  simp [regionBase, segBase, Region74.index]

@[expose] public def target74W (n : ℕ) : Set ℕ :=
  {a | (128 ≤ a ∧ a < 149) ∨ (256 ≤ a ∧ a < regionBase n .input) ∨
    (regionBase n .query ≤ a ∧ a < regionBase n .build)}

@[expose] public def Target74DenseCover {n : ℕ} (point : Fin n → ℝ × ℝ)
    (xs : List ((ℕ × ℕ) × Fin n)) (D o : ℕ) (q : ℝ × ℝ) (dense : List (ℕ × ℕ)) : Prop :=
  ∀ k, (∃ r ∈ dense, r.1 ≤ k ∧ k < r.2) ↔ 0 ≤ k ∧ k < target74Len xs D ∧
    ∃ t ∈ (Finset.univ : Finset (Fin xs.length)),
      (target74Start xs D t ≤ k ∧ k < target74Stop xs D t) ∧
      lowerCircularArc (target74Radius o) (target74Center point xs o t).1
        (target74Center point xs o t).2 (cellTransverse (offsetI74 o) (offsetJ74 o) q) ≤
          cellForward (offsetI74 o) (offsetJ74 o) q

public structure Target74Hyps {n : ℕ} (m : Mem (wordWidth 96 n)) (ctx : Section74Context n)
    (L : StaticData74 n) (s : Fin n) (o : ℕ) (g' : Fin L.G) (row : Fin n → List (ℕ × ℕ))
    (D height cb : ℕ) : Prop where
  static : Static74 m ctx L
  npos : 1 ≤ n
  interior : s ∉ L.bd
  offset : o < 25
  notSame : o ≠ 12
  nbr : L.groupNeighbour ctx.point (L.grpOf s) o = (g' : ℕ) + 1
  Dpos : 0 < D
  Dle : D ≤ n
  proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D
  count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n
  heightFit : target74Len (L.groupRecords74 g' row) D ≤ 2 ^ height
  heightLe : height ≤ Nat.clog 2 (6 * n ^ 2 + 1)
  cache : ∀ mutable : Set ℕ,
    Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
    RankArcPackedTreeMemory mutable m (regionBase n .cache)
      (target74Cache ctx.point (L.groupRecords74 g' row) D o (ctx.point s))
  cutLow : regionBase n .build ≤ cb
  cutFit : cb + (target74Cuts (L.groupRecords74 g' row) D).card < 2 ^ wordWidth 96 n
  cutTable : ∀ i < (target74Cuts (L.groupRecords74 g' row) D).card,
    Holds m (cb + i) (rankCutValue (target74Cuts (L.groupRecords74 g' row) D) i)
  sCell : Holds m 160 s
  iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ))
  jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ))
  cbCell : Holds m 166 cb
  lenCell : Holds m 167 (target74Len (L.groupRecords74 g' row) D)
  hCell : Holds m 168 height

@[expose] public def Target74ReporterFrom {n : ℕ} (m : Mem (wordWidth 96 n))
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
        dense.length ≤ target74Len (L.groupRecords74 g' row) D)
      (fun dense ↦ C * (n : ℝ) ^ ε * (dense.length + 1))

private theorem clog_le_self' (x : ℕ) : Nat.clog 2 x ≤ x := by
  apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
  exact (Nat.lt_two_pow_self).le

private theorem target74_room {n D len height M : ℕ} (npos : 1 ≤ n) (Dle : D ≤ n)
    (lenLe : len ≤ D) (hh : height ≤ Nat.clog 2 (6 * n ^ 2 + 1))
    (count : 2 * M ≤ n ^ 2 + 3 * n) :
    256 + 2 * (1 + 2 * rankArcFanout len * rankArcDepth len) ≤ seg n ∧
      3 * (height + 1) + 6 * len ≤ seg n ∧ M ≤ 3 * n ^ 2 ∧ height < seg n := by
  have quad := quadratic_le_seg n
  have frames := target74_frames_le len
  have hsq : (len + 2) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn2 : n ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hClog : height ≤ 6 * n ^ 2 + 1 := hh.trans (clog_le_self' _)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem target74_report_generic (ε : ℝ) (hε : 0 < ε) :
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
          runs.length ≤ len) ∧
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
  obtain ⟨k, out, run, -, words, endP, preserved, positiveRuns, -, cover, cost⟩ :=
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
    ⟨positiveRuns, cover, lenBound⟩, cost⟩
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

public theorem target74_reporter (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
      {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
      {row : Fin n → List (ℕ × ℕ)} {D height cb : ℕ},
      Target74Hyps m ctx L s o g' row D height cb →
      Target74ReporterFrom m ctx L s o g' row D height C ε := by
  obtain ⟨C, Cpos, gen⟩ := target74_report_generic ε hε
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
  obtain ⟨mFle, qRoom, countBound, hClog⟩ := target74_room H.npos H.Dle lenLe H.heightLe H.count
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

@[expose] public def Target74Post {n : ℕ} (m m' : Mem (wordWidth 96 n)) (ctx : Section74Context n)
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
    (c : ℝ) ≤ C * (n : ℝ) ^ ε * (runs.length + 1) + 200 * (runs.length + 1)

public theorem query74Target_core {C ε : ℝ} {n : ℕ} {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {s : Fin n} {o : ℕ} {g' : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {D height cb b k : ℕ} {prev : Fin n → Set (Fin n)}
    {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {rows : List (List (ℕ × ℕ))}
    (H : Target74Hyps m ctx L s o g' row D height cb)
    (rep : Target74ReporterFrom m ctx L s o g' row D height C ε)
    (stored : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    (big : ground.card ≤ D) (list : RowListBuild74 m b k rows) (room : rows.length < k)
    (listLow : regionBase n .bfsWork ≤ b)
    (listRoom : b + k + 1 + 3 * (runsBefore rows rows.length + D) ≤ regionBase n .query)
    (bCell : Holds m 163 b) (kCell : Holds m 164 k) (iCell : Holds m 165 rows.length) :
    MemSpec query74Target m fun c m' ↦
      Target74Post m m' ctx L s o g' row D b k rows prev order ground C ε c := by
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
  obtain ⟨-, qRoom, -, -⟩ := target74_room H.npos H.Dle lenLe H.heightLe H.count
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
  rintro k₂ m₂ ⟨mo, dense, words, pres, ⟨positive, cover, denseLe⟩, rfl, cost₂⟩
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
    ?_, ?_⟩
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

public theorem query74Target_spec (ε : ℝ) (hε : 0 < ε) :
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
        Target74Post m m' ctx L s o g' row D b k rows prev order ground C ε c := by
  obtain ⟨C, Cpos, rep⟩ := target74_reporter ε hε
  exact ⟨C, Cpos, fun H stored big list room low lroom bC kC iC ↦
    query74Target_core H (rep H) stored big list room low lroom bC kC iC⟩

#print axioms gridOffsetCell_eq_offset74
#print axioms offset74_distinct
#print axioms target74Cuts_le
#print axioms target74Len_lt_card
#print axioms target74Len_le
#print axioms target74_rankCutValue_le
#print axioms StaticData74.Valid.target74_offset
#print axioms StaticData74.Valid.target74_full
#print axioms StaticData74.Valid.target74_cover
#print axioms target74_frames_le
#print axioms loadRealReg_exec
#print axioms storeRealReg_exec
#print axioms projectQuery74_spec
#print axioms target74Setup_spec
#print axioms target74_writes
#print axioms target74_space
#print axioms target74Call_spec
#print axioms target74Expand_spec
#print axioms target74_bases
#print axioms clog_le_self'
#print axioms target74_room
#print axioms target74_report_generic
#print axioms target74_reporter
#print axioms query74Target_core
#print axioms query74Target_spec

end BaselineAudit
