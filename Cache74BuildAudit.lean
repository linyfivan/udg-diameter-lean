module

public import Cache74CostAudit
public import Cache74DownAudit
public import Cache74ParamsAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def cacheBuildPre : Stmt :=
  .seq (storeConstCell 32 15)
  (.seq (wordOpCells .div 16 195 15)
  (.seq (bumpCell 1 248 16 4) (copyWordCell 154 0)))

@[expose] public def cacheBuildMid : Stmt :=
  .seq (copyWordCell 249 150)
  (.seq (copyWordCell 1 151)
  (.seq (copyWordCell 6 155)
  (.seq (copyWordCell 7 156)
  (.seq (bumpCell 101 249 7 13)
  (.seq (bumpCell 102 1 16 4)
  (.seq (bumpCell 130 102 16 8)
  (.seq (bumpCell 131 130 16 4) (bumpCell 129 131 16 8))))))))

@[expose] public def cacheBuildPost : Stmt :=
  .seq (copyRealCell 132 96)
  (.seq (copyRealCell 133 97)
  (.seq (copyWordCell 156 145)
  (.seq (copyWordCell 150 146)
  (.seq (copyWordCell 101 118)
  (.seq (storeConstCell 32 15)
  (.seq (wordOpCells .div 16 195 15)
  (.seq (bumpCell 108 150 195 1)
  (.seq (bumpCell 109 108 16 1)
  (.seq (bumpCell 104 109 16 2)
  (.seq (bumpCell 105 104 16 4)
  (.seq (bumpCell 106 105 16 8) (bumpCell 107 106 16 1))))))))))))

@[expose] public def cacheBuild74 : Stmt :=
  .seq cacheBuildPre (.seq (cacheParams74 0) (.seq cacheBuildMid
    (.seq cacheDown74 (.seq cacheBuildPost (cacheUp74 145 96 128)))))

public theorem cacheBuild74_widen {w c lo hi : ℕ} {m m' : Mem w} (h : Keeps c 0 0 m m') :
    Keeps c lo hi m m' :=
  fun i fi ci _ ↦ h i fi ci (Or.inr (Nat.zero_le i))

public theorem cacheBuild74_take_sum_le {α : Type*} (l : List α) (f : α → ℕ) (i : ℕ) :
    ((l.take i).map f).sum ≤ (l.map f).sum := by
  have h := List.take_append_drop i l
  conv_rhs => rw [← h]
  rw [List.map_append, List.sum_append]
  omega

public theorem cacheDownCost_sum {A : Type*} (start stop : A → ℕ) (l : List (RankRouteNode A)) :
    (l.map (cacheDownCost start stop)).sum =
      (l.map (cacheDownNodeCost start stop)).sum + 70 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    have : cacheDownCost start stop x = cacheDownNodeCost start stop x + 70 := rfl
    omega

public theorem cacheBuild74_seg_div (n : ℕ) : seg n = 32 * (seg n / 32) := by
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have dvd : 32 ∣ seg n := by
    rw [seg_eq, ← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num]
    exact Nat.pow_dvd_pow 2 (by omega)
  exact (Nat.mul_div_cancel' dvd).symm

public theorem rankArcFanout_pow_depth_le {len : ℕ} (pos : 0 < len) :
    rankArcFanout len ^ rankArcDepth len ≤ rankArcFanout len * len := by
  have b1 := rankArcFanout_pos len
  rcases Nat.eq_zero_or_pos (rankArcDepth len) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · obtain ⟨e, he⟩ : ∃ e, rankArcDepth len = e + 1 := ⟨rankArcDepth len - 1, by omega⟩
    have lt : rankArcFanout len ^ e < len := by
      by_contra h
      have := (Nat.clog_le_iff_le_pow b1).mpr (show len ≤ rankArcFanout len ^ e by omega)
      unfold rankArcDepth at he
      omega
    rw [he, pow_succ]
    calc rankArcFanout len ^ e * rankArcFanout len ≤ len * rankArcFanout len :=
          Nat.mul_le_mul_right _ lt.le
      _ = rankArcFanout len * len := Nat.mul_comm _ _

public theorem cacheBuild74_word {n M len : ℕ} (count : 2 * M ≤ n ^ 2 + 3 * n)
    (lenFit : len ≤ 2 * M + 1) (lenPos : 0 < len) :
    4 * (len + 2) ^ 2 < 2 ^ wordWidth 96 n ∧
      len + rankArcFanout len ^ rankArcDepth len < 2 ^ wordWidth 96 n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have cpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ Nat.clog 2 (n + 2) := ⟨_, rfl⟩
  have P2 : 2 ≤ P := by omega
  have hW : P ^ 88 ≤ 2 ^ wordWidth 96 n := by
    have := segments_fit n
    rw [seg_eq, ← hP] at this
    omega
  have sqP : (n + 2) ^ 2 ≤ P ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have lenP : len + 2 ≤ P ^ 2 := by omega
  have P4 : 4 ≤ P ^ 2 := by nlinarith
  have big : P ^ 6 < P ^ 88 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have e6 : P ^ 6 = P ^ 2 * (P ^ 2 * P ^ 2) := by ring
  constructor
  · have h1 : (len + 2) ^ 2 ≤ P ^ 2 * P ^ 2 := by
      rw [pow_two (len + 2)]; exact Nat.mul_le_mul lenP lenP
    have h2 : 4 * (P ^ 2 * P ^ 2) ≤ P ^ 2 * (P ^ 2 * P ^ 2) := Nat.mul_le_mul_right _ P4
    omega
  · have clogLe : Nat.clog 2 (len + 2) ≤ 2 * Nat.clog 2 (n + 2) :=
      (Nat.clog_le_iff_le_pow (by norm_num)).mpr (by rw [pow_mul', ← hP]; omega)
    have bLe : rankArcFanout len ≤ 2 * P ^ 2 := by
      have sq := Nat.sqrt_le_self (Nat.clog 2 (len + 2))
      unfold rankArcFanout rankArcHeightLimit
      calc 2 ^ (Nat.sqrt (Nat.clog 2 (len + 2)) + 1) ≤ 2 ^ (2 * Nat.clog 2 (n + 2) + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 * P ^ 2 := by rw [hP, pow_succ, pow_mul']; ring
    have pd := rankArcFanout_pow_depth_le lenPos
    have h1 : rankArcFanout len * len ≤ (2 * P ^ 2) * P ^ 2 :=
      Nat.mul_le_mul bLe (by omega)
    have h2 : 4 * (P ^ 2 * P ^ 2) ≤ P ^ 2 * (P ^ 2 * P ^ 2) := Nat.mul_le_mul_right _ P4
    have h3 : P ^ 2 ≤ P ^ 2 * P ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
    have e2 : 2 * P ^ 2 * P ^ 2 = 2 * (P ^ 2 * P ^ 2) := by ring
    omega

public theorem cacheBuildPre_spec {w S B len : ℕ} {m : Mem w} (wide : 256 < 2 ^ w)
    (sLt : S < 2 ^ w)
    (c195 : m (BitVec.ofNat w 195) = some (.word (BitVec.ofNat w S)))
    (c248 : m (BitVec.ofNat w 248) = some (.word (BitVec.ofNat w B)))
    (c154 : m (BitVec.ofNat w 154) = some (.word (BitVec.ofNat w len))) :
    MemSpec cacheBuildPre m fun k m' ↦
      m' (BitVec.ofNat w 0) = some (.word (BitVec.ofNat w len)) ∧
      m' (BitVec.ofNat w 1) = some (.word (BitVec.ofNat w (B + 4 * (S / 32)))) ∧
      m' (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w (S / 32))) ∧
      Keeps 17 0 0 m m' ∧ k = 25 := by
  unfold cacheBuildPre
  mstep storeConstCell_spec (k := 32) (dst := 15) (m := m)
  mstep wordOpCells_spec (op := .div) (dst := 16) (a := BitVec.ofNat w S)
    (b := BitVec.ofNat w 32) (r := BitVec.ofNat w (S / 32)) (by cell_read) (by cell_read)
    (eval_div_ofNat sLt (by omega) (by norm_num))
  mstep bumpCell_spec (dst := 1) (mult := 4) (a := B) (b := S / 32) (by cell_read)
    (by cell_read)
  mlast copyWordCell_spec (dst := 0) (v := BitVec.ofNat w len) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read,
    fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other], by omega⟩

public theorem cacheBuildMid_spec {w tab d T U C : ℕ} {m : Mem w} (wide : 256 < 2 ^ w)
    (c1 : m (BitVec.ofNat w 1) = some (.word (BitVec.ofNat w tab)))
    (c6 : m (BitVec.ofNat w 6) = some (.word (BitVec.ofNat w d)))
    (c7 : m (BitVec.ofNat w 7) = some (.word (BitVec.ofNat w T)))
    (c16 : m (BitVec.ofNat w 16) = some (.word (BitVec.ofNat w U)))
    (c249 : m (BitVec.ofNat w 249) = some (.word (BitVec.ofNat w C))) :
    MemSpec cacheBuildMid m fun k m' ↦
      m' (BitVec.ofNat w 150) = some (.word (BitVec.ofNat w C)) ∧
      m' (BitVec.ofNat w 151) = some (.word (BitVec.ofNat w tab)) ∧
      m' (BitVec.ofNat w 155) = some (.word (BitVec.ofNat w d)) ∧
      m' (BitVec.ofNat w 156) = some (.word (BitVec.ofNat w T)) ∧
      m' (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w (C + 13 * T))) ∧
      m' (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w (tab + 4 * U))) ∧
      m' (BitVec.ofNat w 130) = some (.word (BitVec.ofNat w (tab + 4 * U + 8 * U))) ∧
      m' (BitVec.ofNat w 131) = some (.word (BitVec.ofNat w (tab + 4 * U + 8 * U + 4 * U))) ∧
      m' (BitVec.ofNat w 129) =
        some (.word (BitVec.ofNat w (tab + 4 * U + 8 * U + 4 * U + 8 * U))) ∧
      Same 132 135 m m' ∧ Same 152 155 m m' ∧ Keeps 157 0 0 m m' ∧ k = 88 := by
  unfold cacheBuildMid
  mstep copyWordCell_spec (dst := 150) (v := BitVec.ofNat w C) (by cell_read)
  mstep copyWordCell_spec (dst := 151) (v := BitVec.ofNat w tab) (by cell_read)
  mstep copyWordCell_spec (dst := 155) (v := BitVec.ofNat w d) (by cell_read)
  mstep copyWordCell_spec (dst := 156) (v := BitVec.ofNat w T) (by cell_read)
  mstep bumpCell_spec (dst := 101) (mult := 13) (a := C) (b := T) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 102) (mult := 4) (a := tab) (b := U) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 130) (mult := 8) (a := tab + 4 * U) (b := U) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 131) (mult := 4) (a := tab + 4 * U + 8 * U) (b := U)
    (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 129) (mult := 8) (a := tab + 4 * U + 8 * U + 4 * U) (b := U)
    (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read,
    fun i fi li ui ↦ by simp (disch := omega) only [cellUpdate_other],
    fun i fi li ui ↦ by simp (disch := omega) only [cellUpdate_other],
    fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other], by omega⟩

public theorem cacheBuildPost_spec {w C T t0 S : ℕ} {lo R : ℝ} {m : Mem w} (wide : 256 < 2 ^ w)
    (sLt : S < 2 ^ w)
    (c132 : m (BitVec.ofNat w 132) = some (.real lo))
    (c133 : m (BitVec.ofNat w 133) = some (.real R))
    (c156 : m (BitVec.ofNat w 156) = some (.word (BitVec.ofNat w T)))
    (c150 : m (BitVec.ofNat w 150) = some (.word (BitVec.ofNat w C)))
    (c101 : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w t0)))
    (c195 : m (BitVec.ofNat w 195) = some (.word (BitVec.ofNat w S))) :
    MemSpec cacheBuildPost m fun k m' ↦
      m' (BitVec.ofNat w 96) = some (.real lo) ∧
      m' (BitVec.ofNat w 97) = some (.real R) ∧
      m' (BitVec.ofNat w 145) = some (.word (BitVec.ofNat w T)) ∧
      m' (BitVec.ofNat w 146) = some (.word (BitVec.ofNat w C)) ∧
      m' (BitVec.ofNat w 118) = some (.word (BitVec.ofNat w t0)) ∧
      m' (BitVec.ofNat w 108) = some (.word (BitVec.ofNat w (C + S))) ∧
      m' (BitVec.ofNat w 109) = some (.word (BitVec.ofNat w (C + S + S / 32))) ∧
      m' (BitVec.ofNat w 104) =
        some (.word (BitVec.ofNat w (C + S + S / 32 + 2 * (S / 32)))) ∧
      m' (BitVec.ofNat w 105) =
        some (.word (BitVec.ofNat w (C + S + S / 32 + 2 * (S / 32) + 4 * (S / 32)))) ∧
      m' (BitVec.ofNat w 106) = some (.word (BitVec.ofNat w
        (C + S + S / 32 + 2 * (S / 32) + 4 * (S / 32) + 8 * (S / 32)))) ∧
      m' (BitVec.ofNat w 107) = some (.word (BitVec.ofNat w
        (C + S + S / 32 + 2 * (S / 32) + 4 * (S / 32) + 8 * (S / 32) + S / 32))) ∧
      Keeps 147 0 0 m m' ∧ k = 89 := by
  unfold cacheBuildPost
  mstep copyRealCell_spec (dst := 96) (x := lo) c132
  mstep copyRealCell_spec (dst := 97) (x := R) (by cell_read)
  mstep copyWordCell_spec (dst := 145) (v := BitVec.ofNat w T) (by cell_read)
  mstep copyWordCell_spec (dst := 146) (v := BitVec.ofNat w C) (by cell_read)
  mstep copyWordCell_spec (dst := 118) (v := BitVec.ofNat w t0) (by cell_read)
  mstep storeConstCell_spec (k := 32) (dst := 15)
  mstep wordOpCells_spec (op := .div) (dst := 16) (a := BitVec.ofNat w S)
    (b := BitVec.ofNat w 32) (r := BitVec.ofNat w (S / 32)) (by cell_read) (by cell_read)
    (eval_div_ofNat sLt (by omega) (by norm_num))
  mstep bumpCell_spec (dst := 108) (mult := 1) (a := C) (b := S) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 109) (mult := 1) (a := C + 1 * S) (b := S / 32) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 104) (mult := 2) (a := C + 1 * S + 1 * (S / 32)) (b := S / 32)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 105) (mult := 4)
    (a := C + 1 * S + 1 * (S / 32) + 2 * (S / 32)) (b := S / 32) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 106) (mult := 8)
    (a := C + 1 * S + 1 * (S / 32) + 2 * (S / 32) + 4 * (S / 32)) (b := S / 32)
    (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 107) (mult := 1)
    (a := C + 1 * S + 1 * (S / 32) + 2 * (S / 32) + 4 * (S / 32) + 8 * (S / 32)) (b := S / 32)
    (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    fun i fi ci _ ↦ by simp (disch := omega) only [cellUpdate_other], by omega⟩

@[expose] public noncomputable def cacheBuildVb {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (S : List (RankRouteNode A)) (dataBase k : ℕ) : ℕ :=
  dataBase + ((S.take k).map (cacheDownData start stop center R left right)).sum +
    3 * ((S[k]?.map fun x ↦ arcFieldPieceCount (x.value start stop center R left right).own).getD 0)

public theorem cacheBuildVb_of {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ}
    {R left right : ℝ} {S : List (RankRouteNode A)} {dataBase k : ℕ} {x : RankRouteNode A}
    (hx : S[k]? = some x) :
    cacheBuildVb start stop center R left right S dataBase k =
      dataBase + ((S.take k).map (cacheDownData start stop center R left right)).sum +
        3 * arcFieldPieceCount (x.value start stop center R left right).own := by
  simp [cacheBuildVb, hx]

public theorem cacheBuild74_upInput {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {S : List (RankRouteNode A)} {nb dataBase : ℕ}
    (above : nb + 13 * S.length ≤ dataBase)
    (blocks : ∀ x ∈ S, x.tree.block.1 < 2 ^ w ∧ x.tree.block.2 < 2 ^ w)
    (done : ∀ j x, S[j]? = some x →
      CacheDownDone m start stop center R left right nb (nb + 13 * j)
        (dataBase + ((S.take j).map (cacheDownData start stop center R left right)).sum)
        (bfsFirstChild (rankRouteKids start stop) S j) x) :
    ∀ k x, S[k]? = some x →
      UpNodeInput m start stop center R left right S nb
        (dataBase + (S.map (cacheDownData start stop center R left right)).sum)
        (cacheBuildVb start stop center R left right S dataBase k) k x := by
  intro k x hx
  obtain ⟨c0, c1, c2, c3, packed, ptrs⟩ := done k x hx
  have step := sum_take_step (cacheDownData start stop center R left right) hx
  have le := cacheBuild74_take_sum_le S (cacheDownData start stop center R left right) (k + 1)
  have hd : cacheDownData start stop center R left right x =
      3 * arcFieldPieceCount (x.value start stop center R left right).own +
        x.childCount start stop := rfl
  have vbEq := cacheBuildVb_of (start := start) (stop := stop) (center := center) (R := R)
    (left := left) (right := right) (dataBase := dataBase) hx
  obtain ⟨b1, b2⟩ := blocks x (List.mem_of_getElem? hx)
  refine ⟨b1, b2, c0, c1, c2, by rw [vbEq]; exact c3, by rw [vbEq]; omega, by rw [vbEq]; omega,
    fun j hj ↦ by rw [vbEq]; exact ptrs j hj, ⟨_, _, packed, by omega, by omega, fun p hp ↦ ?_⟩⟩
  have hc : arcFieldPieceCount (x.value start stop center R left right).own = p.length := by
    rw [hp]; rfl
  omega

public theorem cacheBuild74_layout {n M len recBase : ℕ} {start stop : Fin M → ℕ}
    {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    (count : 2 * M ≤ n ^ 2 + 3 * n) (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1)
    (proper : ∀ i, start i < stop i ∧ stop i ≤ len) (positive : left < right)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (recLow : 256 ≤ recBase)
    (recBelow : recBase + 4 * M ≤ regionBase n .build + 4 * (seg n / 32)) :
    CacheDownLayout (wordWidth 96 n) start stop center R left right (List.finRange M)
      (rankArcFanout len) (rankArcDepth len) len
      (regionBase n .build + 4 * (seg n / 32)) recBase
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32) +
        4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32) +
        4 * (seg n / 32) + 8 * (seg n / 32))
      (regionBase n .cache) (regionBase n .cache + 13 * rankArcNodeTotal len) := by
  have hB : regionBase n .build = 24 * seg n := rfl
  have hC : regionBase n .cache = 25 * seg n := rfl
  have fit := segments_fit n
  have segDiv := cacheBuild74_seg_div n
  have quad := quadratic_le_seg n
  have cc := cacheCells_le_seg n
  have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  obtain ⟨-, lenW⟩ := cacheBuild74_word count lenFit lenPos
  have hlen : (List.finRange M).length = M := List.length_finRange
  have proper' : ∀ i, start i < stop i := fun i ↦ (proper i).1
  obtain ⟨f1, f2, f3, f4, f5⟩ := cache74_build_fits (m := M) count lenFit le_rfl
  have bPos : 0 < rankArcFanout len := (Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)
  have capacity := rankArcParameters_fit len
  have entries := rankArcFlat_entries_le start stop bPos lenPos capacity (List.finRange M)
    (fun r _ ↦ proper' r)
  rw [hlen] at entries
  have hT := rankArcFlatNodes_length_eq_total start stop (List.finRange M) lenPos
  have hdata : ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).map (cacheDownData start stop center R left right)).sum + 1 ≤
      3 * rankArcCacheTotalPieces (buildRankArcCacheList start stop center R left right
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) +
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length :=
    cacheDown74_data_le start stop center R left right _ _
  have hnodes : (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).length = rankArcCacheNodeCount (buildRankArcCacheList start stop center R
        left right (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
        (List.finRange M)) :=
    rankRouteFlat_length_eq_nodeCount start stop center R left right _ _
  obtain ⟨-, -, -, -, cellsP, cells16, -, -, -⟩ := rankArcListCache74_size start stop center R
    left right positive proper' full lenPos lenFit count
  have e2 : 4 * M * (1 + 2 * rankArcFanout len * rankArcDepth len) =
      4 * (M * (1 + 2 * rankArcFanout len * rankArcDepth len)) := by ring
  have e4 : Nat.clog 2 M * (9 * 2 ^ Nat.clog 2 M) = 9 * Nat.clog 2 M * 2 ^ Nat.clog 2 M := by
    ring
  refine ⟨positive, fun r _ ↦ full r, bPos, lenPos, capacity, by omega, by omega, recLow,
    by rw [hlen]; omega, by omega, by rw [hlen]; omega, by rw [hlen, e4]; omega,
    by rw [hlen]; omega, by omega, by rw [hlen]; omega, lenW, by omega,
    fun r _ ↦ ⟨by have := proper r; omega, by have := proper r; omega⟩⟩

public theorem cacheBuild74_spec {n Δ M len recBase : ℕ} {m : Mem (wordWidth 96 n)}
    {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    (count : 2 * M ≤ n ^ 2 + 3 * n) (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1)
    (proper : ∀ i, start i < stop i ∧ stop i ≤ len) (positive : left < right)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (dir : Dir74 m n Δ) (recLow : cstackBase ≤ recBase)
    (recBelow : recBase + 4 * M ≤ regionBase n .build + seg n / 8)
    (recCell : m (BitVec.ofNat (wordWidth 96 n) 152) =
      some (.word (BitVec.ofNat (wordWidth 96 n) recBase)))
    (countCell : m (BitVec.ofNat (wordWidth 96 n) 153) =
      some (.word (BitVec.ofNat (wordWidth 96 n) M)))
    (lenCell : m (BitVec.ofNat (wordWidth 96 n) 154) =
      some (.word (BitVec.ofNat (wordWidth 96 n) len)))
    (leftCell : m (BitVec.ofNat (wordWidth 96 n) 132) = some (.real left))
    (radiusCell : m (BitVec.ofNat (wordWidth 96 n) 133) = some (.real R))
    (rightCell : m (BitVec.ofNat (wordWidth 96 n) 134) = some (.real right))
    (records : CacheRecordWords m start stop center recBase (List.finRange M)) :
    MemSpec cacheBuild74 m fun k m' ↦
      (∀ mutable : Set ℕ,
        Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
        RankArcPackedTreeMemory mutable m' (regionBase n .cache)
          (buildRankArcCacheList start stop center R left right
            (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
            (List.finRange M))) ∧
      Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) m m' ∧ Same 160 256 m m' ∧
      k ≤ cacheBuild74Cost 300 start stop center R left right len (List.finRange M) := by
  have hB : regionBase n .build = 24 * seg n := rfl
  have hC : regionBase n .cache = 25 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have fit := segments_fit n
  have segDiv := cacheBuild74_seg_div n
  have quad := quadratic_le_seg n
  have cc := cacheCells_le_seg n
  have hsq : (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 := by ring
  have rl : 256 ≤ recBase := recLow
  have wide : 256 < 2 ^ wordWidth 96 n := by omega
  have segLt : seg n < 2 ^ wordWidth 96 n := by omega
  obtain ⟨wide4, lenW⟩ := cacheBuild74_word count lenFit lenPos
  have proper' : ∀ i, start i < stop i := fun i ↦ (proper i).1
  obtain ⟨-, -, -, -, cellsP, cells16, -, -, -⟩ := rankArcListCache74_size start stop center R
    left right positive proper' full lenPos lenFit count
  have capU := rankArcExplicitCap_le_mergeUnit count
  obtain ⟨f1, -, -, -, -⟩ := cache74_build_fits (m := M) count lenFit le_rfl
  have hT := rankArcFlatNodes_length_eq_total start stop (List.finRange M) lenPos
  have hdata : ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).map (cacheDownData start stop center R left right)).sum + 1 ≤
      3 * rankArcCacheTotalPieces (buildRankArcCacheList start stop center R left right
        (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)) +
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length :=
    cacheDown74_data_le start stop center R left right _ _
  have hnodes : (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).length = rankArcCacheNodeCount (buildRankArcCacheList start stop center R
        left right (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
        (List.finRange M)) :=
    rankRouteFlat_length_eq_nodeCount start stop center R left right _ _
  have lay := cacheBuild74_layout count lenPos lenFit proper positive full rl
    (show recBase + 4 * M ≤ regionBase n .build + 4 * (seg n / 32) by omega)
  have tabBelow := lay.tabBelow
  obtain ⟨dn, dcl, ds, dd, db⟩ := dir
  have c195 : m (BitVec.ofNat (wordWidth 96 n) 195) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (seg n))) := ds
  have c248 : m (BitVec.ofNat (wordWidth 96 n) 248) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (regionBase n .build))) := db .build
  have c249 : m (BitVec.ofNat (wordWidth 96 n) 249) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (regionBase n .cache))) := db .cache
  obtain ⟨-, -, -, depthW, -, totalW⟩ := cacheParams74_values_lt wide4 lenPos
  unfold cacheBuild74

  refine MemSpec.bind (cacheBuildPre_spec wide segLt c195 c248 lenCell) ?_
  rintro k₁ m₁ ⟨a0, a1, a16, fr₁, hk₁⟩

  refine MemSpec.bind (cacheParams74_spec (C := 0)
    (tab := regionBase n .build + 4 * (seg n / 32)) wide4 lenPos (by omega) (by omega) a0 a1) ?_
  rintro k₂ m₂ ⟨-, -, -, -, p6, p7, ptab, pS, pK, hk₂⟩
  have p6' : m₂ (BitVec.ofNat (wordWidth 96 n) 6) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (rankArcDepth len))) := p6
  have p7' : m₂ (BitVec.ofNat (wordWidth 96 n) 7) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (rankArcNodeTotal len))) := p7
  have fr₂ : Keeps 17 (regionBase n .build + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1) m m₂ :=
    (cacheBuild74_widen fr₁).trans (pK.mono (by omega) le_rfl le_rfl)
  have rd₂ : ∀ i, i < 2 ^ wordWidth 96 n → 17 ≤ i →
      i < regionBase n .build + 4 * (seg n / 32) ∨
        regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1 ≤ i →
      m₂ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i fi li wi ↦ fr₂.read fi (by omega) wi

  refine MemSpec.bind (cacheBuildMid_spec wide
    ((pS.read (i := 1) (by omega) (by omega) (by omega)).trans a1) p6' p7'
    ((pK.read (i := 16) (by omega) (by omega) (Or.inl (by omega))).trans a16)
    ((rd₂ 249 (by omega) (by omega) (Or.inl (by omega))).trans c249)) ?_
  rintro k₃ m₃ ⟨b150, b151, b155, b156, b101, b102, b130, b131, b129, s132, s152, fr₃, hk₃⟩
  have fr₁₃ : Keeps 157 (regionBase n .build + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1) m m₃ :=
    (fr₂.mono (by omega) le_rfl le_rfl).trans (cacheBuild74_widen fr₃)
  have rd₃ : ∀ i, i < 2 ^ wordWidth 96 n → 157 ≤ i →
      i < regionBase n .build + 4 * (seg n / 32) ∨
        regionBase n .build + 4 * (seg n / 32) + rankArcDepth len + 1 ≤ i →
      m₃ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) :=
    fun i fi li wi ↦ fr₁₃.read fi li wi
  have rdLow : ∀ i, i < 2 ^ wordWidth 96 n → 17 ≤ i → i < 157 → i ≠ 150 → i ≠ 151 →
      i ≠ 155 → i ≠ 156 → i ≠ 101 → i ≠ 102 → i ≠ 129 → i ≠ 130 → i ≠ 131 →
      (132 ≤ i ∧ i < 135 ∨ 152 ≤ i ∧ i < 155) →
      m₃ (BitVec.ofNat (wordWidth 96 n) i) = m (BitVec.ofNat (wordWidth 96 n) i) := by
    intro i fi li ui _ _ _ _ _ _ _ _ _ hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [s132.read fi h1 h2, rd₂ i fi (by omega) (Or.inl (by omega))]
    · rw [s152.read fi h1 h2, rd₂ i fi (by omega) (Or.inl (by omega))]
  have records₃ : CacheRecordWords m₃ start stop center recBase (List.finRange M) :=
    CacheRecordWords.of_same (fr₁₃.same (by omega) (Or.inl (by rw [List.length_finRange]; omega)))
      (by rw [List.length_finRange]; omega) records
  have hlen : (List.finRange M).length = M := List.length_finRange
  have cells : CacheDownCells m₃ (rankArcFanout len) (rankArcDepth len) len
      (regionBase n .build + 4 * (seg n / 32)) recBase (List.finRange M).length
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32) +
        4 * (seg n / 32))
      (regionBase n .build + 4 * (seg n / 32) + 4 * (seg n / 32) + 8 * (seg n / 32) +
        4 * (seg n / 32) + 8 * (seg n / 32))
      (regionBase n .cache) (regionBase n .cache + 13 * rankArcNodeTotal len) left R right := by
    refine ⟨b150, b151, ?_, ?_, ?_, b155, ?_, b101, b102, b129, b130, b131, ?_, ?_, ?_, ?_⟩
    · rw [rdLow 152 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨le_rfl, by omega⟩)]
      exact recCell
    · rw [hlen, rdLow 153 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)]
      exact countCell
    · rw [rdLow 154 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr ⟨by omega, by omega⟩)]
      exact lenCell
    · rw [hT]; exact b156
    · rw [rdLow 132 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨le_rfl, by omega⟩)]
      exact leftCell
    · rw [rdLow 133 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)]
      exact radiusCell
    · rw [rdLow 134 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl ⟨by omega, by omega⟩)]
      exact rightCell
    · intro j hj
      have := ptab j hj
      rw [fr₃.read (by omega) (by omega) (Or.inr (Nat.zero_le _))]
      exact this

  refine MemSpec.bind (cacheDown74_spec lay cells records₃) ?_
  rintro k₄ m₄ ⟨done₄, d101, -, s150, s129, s160, keep₄, hk₄⟩
  have c195₄ : m₄ (BitVec.ofNat (wordWidth 96 n) 195) =
      some (.word (BitVec.ofNat (wordWidth 96 n) (seg n))) := by
    rw [s160.read (by omega) (by omega) (by omega),
      rd₃ 195 (by omega) (by omega) (Or.inl (by omega))]
    exact c195

  refine MemSpec.bind (cacheBuildPost_spec wide segLt
    ((s129.read (i := 132) (by omega) (by omega) (by omega)).trans
      (cells.leftCell))
    ((s129.read (i := 133) (by omega) (by omega) (by omega)).trans cells.radiusCell)
    ((s150.read (i := 156) (by omega) (by omega) (by omega)).trans b156)
    ((s150.read (i := 150) (by omega) (by omega) (by omega)).trans b150) d101 c195₄) ?_
  rintro k₅ m₅ ⟨u96, u97, u145, u146, u118, u108, u109, u104, u105, u106, u107, fr₅, hk₅⟩

  have done₅ : ∀ j x, (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M))[j]? = some x →
      CacheDownDone m₅ start stop center R left right (regionBase n .cache)
        (regionBase n .cache + 13 * j)
        (regionBase n .cache + 13 * rankArcNodeTotal len +
          (((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
            (List.finRange M)).take j).map (cacheDownData start stop center R left right)).sum)
        (bfsFirstChild (rankRouteKids start stop) (rankArcFlatNodes start stop (rankArcFanout len)
          (rankArcDepth len) len (List.finRange M)) j) x := by
    intro j x hx
    have jLt := (List.getElem?_eq_some_iff.mp hx).1
    have step := sum_take_step (cacheDownData start stop center R left right) hx
    have le := cacheBuild74_take_sum_le (rankArcFlatNodes start stop (rankArcFanout len)
      (rankArcDepth len) len (List.finRange M)) (cacheDownData start stop center R left right)
      (j + 1)
    exact (done₄ j x hx).of_same (fr₅.same (by omega) (Or.inr (Nat.zero_le _)))
      (fr₅.same (by omega) (Or.inr (Nat.zero_le _))) (by omega) (by omega)
  have blocks : ∀ x ∈ rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M), x.tree.block.1 < 2 ^ wordWidth 96 n ∧
        x.tree.block.2 < 2 ^ wordWidth 96 n := by
    intro x mem
    obtain ⟨lo, size, -, -, within, -, -, eq⟩ := cacheDown74_shape start stop lay.fanoutPos lenPos
      lay.capacity (List.finRange M) x mem
    rw [eq, canonicalRankLayout_block]
    dsimp only
    omega
  have input := cacheBuild74_upInput (m := m₅) (nb := regionBase n .cache)
    (dataBase := regionBase n .cache + 13 * rankArcNodeTotal len) (by omega) blocks done₅

  have space : FoldSpace (wordWidth 96 n) 96 128 (regionBase n .cache + seg n)
      (regionBase n .cache + seg n + seg n / 32)
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32) + seg n / 32)
      (4 * (seg n / 32)) (seg n / 32) :=
    ⟨by norm_num, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  have control : FoldControl m₅ 96 left R (regionBase n .cache + seg n)
      (regionBase n .cache + seg n + seg n / 32)
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32))
      (regionBase n .cache + seg n + seg n / 32 + 2 * (seg n / 32) + 4 * (seg n / 32) +
        8 * (seg n / 32) + seg n / 32) :=
    ⟨u96, u97, u104, u105, u106, u107, u108, u109⟩
  have u145' : m₅ (BitVec.ofNat (wordWidth 96 n) 145) = some (.word (BitVec.ofNat
      (wordWidth 96 n) (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length)) := by
    rw [hT]; exact u145
  refine MemSpec.mono (cacheUp74_canonical_spec (G := 145) (H := 96) (W := 128) (n := n)
    (vb := cacheBuildVb start stop center R left right (rankArcFlatNodes start stop
      (rankArcFanout len) (rankArcDepth len) len (List.finRange M))
      (regionBase n .cache + 13 * rankArcNodeTotal len))
    space (by norm_num) (by norm_num) (by norm_num) (by omega) positive proper' full lenPos lenFit
    count capU (by omega) (by omega) (by omega) control u145' u146 u118 input) ?_
  rintro k₆ m₆ ⟨T', t0T, TLe, -, packed, keep₆, -, -, -, -, -, -, hk₆⟩

  have frA : Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) m m₃ :=
    fr₁₃.mono (by omega) (by omega) (by omega)
  have frB : Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) m₃ m₄ :=
    keep₄.mono le_rfl (by omega) (by omega)
  have frC : Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) m₄ m₅ :=
    (cacheBuild74_widen fr₅).mono (by omega) le_rfl le_rfl
  have frD : Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) m₅ m₆ :=
    keep₆.mono (by omega) (by omega) (by omega)
  have frAll := ((frA.trans frB).trans frC).trans frD
  refine ⟨fun mutable disj ↦ packed mutable (disj.mono_right
      (Set.Ico_subset_Ico le_rfl (by omega))), frAll,
    frAll.same le_rfl (Or.inl (by omega)), ?_⟩
  have dsum := cacheDownCost_sum start stop (rankArcFlatNodes start stop (rankArcFanout len)
    (rankArcDepth len) len (List.finRange M))
  unfold cacheBuild74Cost cacheParams74Cost
  omega

public theorem cacheBuild74_linear (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n Δ M len recBase : ℕ} {m : Mem (wordWidth 96 n)}
      {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ},
      1 ≤ n → 2 * M ≤ n ^ 2 + 3 * n → 0 < len → len ≤ 2 * M + 1 →
      (∀ i, start i < stop i ∧ stop i ≤ len) → left < right →
      (∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2) →
      Dir74 m n Δ → cstackBase ≤ recBase →
      recBase + 4 * M ≤ regionBase n .build + seg n / 8 →
      m (BitVec.ofNat (wordWidth 96 n) 152) =
        some (.word (BitVec.ofNat (wordWidth 96 n) recBase)) →
      m (BitVec.ofNat (wordWidth 96 n) 153) = some (.word (BitVec.ofNat (wordWidth 96 n) M)) →
      m (BitVec.ofNat (wordWidth 96 n) 154) = some (.word (BitVec.ofNat (wordWidth 96 n) len)) →
      m (BitVec.ofNat (wordWidth 96 n) 132) = some (.real left) →
      m (BitVec.ofNat (wordWidth 96 n) 133) = some (.real R) →
      m (BitVec.ofNat (wordWidth 96 n) 134) = some (.real right) →
      CacheRecordWords m start stop center recBase (List.finRange M) →
      MemSpec cacheBuild74 m fun k m' ↦
        (∀ mutable : Set ℕ,
          Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
          RankArcPackedTreeMemory mutable m' (regionBase n .cache)
            (buildRankArcCacheList start stop center R left right
              (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
              (List.finRange M))) ∧
        Keeps 160 (regionBase n .build + seg n / 8) (segBase n 27) m m' ∧ Same 160 256 m m' ∧
        (k : ℝ) ≤ C * (n : ℝ) ^ ε * ((M : ℝ) + 1) := by
  obtain ⟨C, Cpos, hC⟩ := cacheBuild74_linear_steps 300 ε hε
  refine ⟨C, Cpos, ?_⟩
  intro n Δ M len recBase m start stop center R left right hn count lenPos lenFit proper positive
    full dir recLow recBelow c152 c153 c154 c132 c133 c134 records
  have hM : M ≤ 3 * n ^ 2 := by nlinarith
  refine MemSpec.mono (cacheBuild74_spec count lenPos lenFit proper positive full dir recLow
    recBelow c152 c153 c154 c132 c133 c134 records) ?_
  rintro k m' ⟨packed, keeps, same, hk⟩
  refine ⟨packed, keeps, same, ?_⟩
  have bound := hC M n hn hM start stop center R left right positive (fun i ↦ (proper i).1) full
    len lenPos lenFit
  calc (k : ℝ) ≤ (cacheBuild74Cost 300 start stop center R left right len (List.finRange M) : ℝ) :=
        by exact_mod_cast hk
    _ ≤ _ := bound

#print axioms cacheBuild74_widen
#print axioms cacheBuild74_take_sum_le
#print axioms cacheDownCost_sum
#print axioms cacheBuild74_seg_div
#print axioms rankArcFanout_pow_depth_le
#print axioms cacheBuild74_word
#print axioms cacheBuildPre_spec
#print axioms cacheBuildMid_spec
#print axioms cacheBuildPost_spec
#print axioms cacheBuildVb_of
#print axioms cacheBuild74_upInput
#print axioms cacheBuild74_layout
#print axioms cacheBuild74_spec
#print axioms cacheBuild74_linear

end BaselineAudit
