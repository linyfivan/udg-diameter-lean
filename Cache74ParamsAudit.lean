module

public import Cache74OwnAudit
public import MemSpecLayoutAudit
public import RankArcFlatLayoutAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def rankArcNodeSum (b len e : ℕ) : ℕ :=
  ∑ j ∈ Finset.range e, ((len - 1) / b ^ j + 1)

@[expose] public def rankArcNodeTotal (len : ℕ) : ℕ :=
  rankArcNodeSum (rankArcFanout len) len (rankArcDepth len) + 1

private theorem chunk_sum {u t W len : ℕ} (hu : 0 < u) (ht : 0 < t) (hW : W = u * t)
    (hl : 0 < len) :
    ∑ i ∈ Finset.range ((len - 1) / W + 1), ((min W (len - i * W) - 1) / u + 1) =
      (len - 1) / u + 1 := by
  have Wpos : 0 < W := hW ▸ Nat.mul_pos hu ht
  have lo : (len - 1) / W * W ≤ len - 1 := Nat.div_mul_le_self (len - 1) W
  have dm := Nat.div_add_mod (len - 1) W
  have md := Nat.mod_lt (len - 1) Wpos
  generalize hq : (len - 1) / W = q at lo dm ⊢
  have qW : W * q = q * W := Nat.mul_comm _ _
  have hi : len - 1 < q * W + W := by omega
  have full : (W - 1) / u + 1 = t := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have e1 : W - 1 = (u - 1) + s * u := by
      have : W = s * u + u := by rw [hW]; ring
      omega
    rw [e1, Nat.add_mul_div_right _ _ hu, Nat.div_eq_of_lt (by omega)]
    omega
  rw [Finset.sum_range_succ]
  have mid : ∀ i ∈ Finset.range q, (min W (len - i * W) - 1) / u + 1 = t := by
    intro i hi'
    have le : (i + 1) * W ≤ q * W := Nat.mul_le_mul_right _ (Finset.mem_range.mp hi')
    rw [Nat.add_mul, Nat.one_mul] at le
    have e1 : min W (len - i * W) = W := by omega
    rw [e1, full]
  rw [Finset.sum_congr rfl mid, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have last : min W (len - q * W) = len - q * W := by omega
  rw [last]
  have key : len - 1 = (len - q * W - 1) + (q * t) * u := by
    have : q * W = (q * t) * u := by rw [hW]; ring
    omega
  have : (len - 1) / u = (len - q * W - 1) / u + q * t := by
    rw [key, Nat.add_mul_div_right _ _ hu]
  omega

private theorem canonical_layerNodes {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {b : ℕ} (hb : 0 < b) :
    ∀ (d base len : ℕ) (recs : List A), 0 < len → len ≤ b ^ d → ∀ ℓ ≤ d,
      rankArcLayerSum (fun _ ↦ 1) ℓ
        (buildRankArcCacheList start stop center R lo hi (canonicalRankLayout b d base len) recs) =
        (len - 1) / b ^ (d - ℓ) + 1 := by
  intro d
  induction d with
  | zero =>
    intro base len recs pos fit ℓ hℓ
    obtain rfl : ℓ = 0 := by omega
    have : len = 1 := by simp at fit; omega
    subst this
    show 1 = _
    simp
  | succ d ih =>
    intro base len recs pos fit ℓ hℓ
    have Wpos : 0 < b ^ d := pow_pos hb d
    cases ℓ with
    | zero =>
      show 1 = _
      rw [Nat.sub_zero, Nat.div_eq_of_lt (by omega)]
    | succ ℓ =>
      have child : ∀ i : Fin ((len - 1) / b ^ d + 1), 0 < min (b ^ d) (len - i.val * b ^ d) := by
        intro i
        have le : i.val * b ^ d ≤ (len - 1) / b ^ d * b ^ d :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
        have := Nat.div_mul_le_self (len - 1) (b ^ d)
        omega
      simp only [canonicalRankLayout, buildRankArcCacheList, rankArcLayerSum]
      rw [Nat.add_sub_add_right]
      rw [Finset.sum_congr rfl (g := fun i : Fin ((len - 1) / b ^ d + 1) ↦
        (min (b ^ d) (len - i.val * b ^ d) - 1) / b ^ (d - ℓ) + 1)
        fun i _ ↦ ih _ _ _ (child i) (min_le_left _ _) ℓ (by omega)]
      exact (Fin.sum_univ_eq_sum_range
        (fun k ↦ (min (b ^ d) (len - k * b ^ d) - 1) / b ^ (d - ℓ) + 1) _).trans
        (chunk_sum (pow_pos hb _) (pow_pos hb ℓ)
          (by rw [← pow_add]; congr 1; omega) pos)

private theorem canonical_nodeCount {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {b D len : ℕ} (hb : 0 < b) (pos : 0 < len) (fit : len ≤ b ^ D)
    (recs : List A) :
    rankArcCacheNodeCount (buildRankArcCacheList start stop center R lo hi
      (canonicalRankLayout b D 0 len) recs) = rankArcNodeSum b len D + 1 := by
  unfold rankArcCacheNodeCount rankArcNodeSum
  rw [Finset.sum_congr (s₁ := Finset.range (D + 1)) rfl
    (g := fun ℓ ↦ (len - 1) / b ^ (D - ℓ) + 1)
    fun ℓ hℓ ↦ canonical_layerNodes start stop center R lo hi hb D 0 len recs pos fit ℓ
      (by simp at hℓ; omega)]
  have reflect := Finset.sum_range_reflect (fun j ↦ (len - 1) / b ^ j + 1) (D + 1)
  simp only [Nat.add_sub_cancel] at reflect
  rw [reflect, Finset.sum_range_succ, Nat.div_eq_of_lt (by omega : len - 1 < b ^ D)]

public theorem rankArcNodeTotal_eq_nodeCount {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (recs : List A) {len : ℕ} (pos : 0 < len) :
    rankArcCacheNodeCount (buildRankArcCacheList start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) recs) =
      rankArcNodeTotal len :=
  canonical_nodeCount start stop center R lo hi
    ((Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)) pos (rankArcParameters_fit len) recs

public theorem rankArcFlatNodes_length_eq_total {A : Type*} (start stop : A → ℕ)
    (recs : List A) {len : ℕ} (pos : 0 < len) :
    (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len recs).length =
      rankArcNodeTotal len := by
  unfold rankArcFlatNodes
  rw [rankRouteFlat_length_eq_nodeCount start stop (fun _ ↦ (0, 0)) 0 0 1]
  exact rankArcNodeTotal_eq_nodeCount start stop _ 0 0 1 recs pos

public theorem rankArcNodeTotal_le {len : ℕ} (pos : 0 < len) :
    rankArcNodeTotal len ≤ (rankArcDepth len + 1) * len := by
  rw [← rankArcNodeTotal_eq_nodeCount (A := Unit) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (0, 0)) 0 0 1
    [] pos]
  exact buildRankArcCacheList_nodeCount_le _ _ _ 0 0 1 [] pos

private theorem rankArcNodeSum_le {b len e : ℕ} (pos : 0 < len) :
    rankArcNodeSum b len e ≤ e * len := by
  unfold rankArcNodeSum
  calc ∑ j ∈ Finset.range e, ((len - 1) / b ^ j + 1)
      ≤ ∑ _j ∈ Finset.range e, len :=
        Finset.sum_le_sum fun j _ ↦ by have := Nat.div_le_self (len - 1) (b ^ j); omega
    _ = e * len := by simp

private theorem params_bounds {w len : ℕ} (wide : 4 * (len + 2) ^ 2 < 2 ^ w) :
    1 < w ∧ Nat.clog 2 (len + 2) ≤ len + 1 ∧ rankArcHeightLimit len ≤ len + 2 ∧
    rankArcFanout len ≤ 4 * len + 10 ∧ rankArcHeightLimit len < w ∧
    (∀ e ≤ rankArcDepth len, rankArcFanout len ^ e ≤ len * (4 * len + 10) + 1) ∧
    Nat.clog 2 (len + 2) * Nat.clog 2 (len + 2) < 2 ^ w ∧
    len * (4 * len + 10) + 1 < 2 ^ w ∧ (len + 2) * (len + 2) < 2 ^ w ∧
    4 * len + 10 < 2 ^ w := by
  have sq : 4 * (len + 2) ^ 2 = 4 * (len * len) + 16 * len + 16 := by ring
  have sq2 : (len + 2) * (len + 2) = len * len + 4 * len + 4 := by ring
  have prod : len * (4 * len + 10) = 4 * (len * len) + 10 * len := by ring
  have w1 : 1 < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have cle : Nat.clog 2 (len + 2) ≤ len + 1 := by
    apply Nat.clog_le_of_le_pow
    have : len + 1 < 2 ^ (len + 1) := Nat.lt_two_pow_self
    omega
  have Hle : rankArcHeightLimit len ≤ Nat.clog 2 (len + 2) + 1 := by
    unfold rankArcHeightLimit
    have := Nat.sqrt_le_self (Nat.clog 2 (len + 2))
    omega
  have ble : rankArcFanout len ≤ 4 * len + 10 := by
    unfold rankArcFanout
    have h1 : 2 ^ rankArcHeightLimit len ≤ 2 ^ (Nat.clog 2 (len + 2) + 1) :=
      Nat.pow_le_pow_right (by norm_num) Hle
    have h2 := two_pow_clog_le_succ (len + 2)
    rw [pow_succ] at h1
    omega
  have Hw : rankArcHeightLimit len < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ rankArcHeightLimit len := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ rankArcHeightLimit len = rankArcFanout len := rfl
    omega
  have b1 := rankArcFanout_pos len
  refine ⟨w1, cle, by omega, ble, Hw, ?_, ?_, by omega, by omega, by omega⟩
  · intro e he
    cases e with
    | zero => simp
    | succ e =>
      have lt : rankArcFanout len ^ e < len := by
        by_contra h
        have := (Nat.clog_le_iff_le_pow b1).mpr (by omega : len ≤ rankArcFanout len ^ e)
        unfold rankArcDepth at he
        omega
      rw [pow_succ]
      have := Nat.mul_le_mul lt.le ble
      omega
  · have := Nat.mul_le_mul cle cle
    have sq3 : (len + 1) * (len + 1) = len * len + 2 * len + 1 := by ring
    omega

public theorem cacheParams74_values_lt {w len : ℕ} (wide : 4 * (len + 2) ^ 2 < 2 ^ w)
    (pos : 0 < len) :
    Nat.clog 2 (len + 2) < 2 ^ w ∧ rankArcHeightLimit len < w ∧ rankArcFanout len < 2 ^ w ∧
      rankArcDepth len < w ∧ (∀ j ≤ rankArcDepth len, rankArcFanout len ^ j < 2 ^ w) ∧
      rankArcNodeTotal len < 2 ^ w := by
  obtain ⟨w1, cle, Hle, ble, Hw, pfit, -, big, sq, lin⟩ := params_bounds wide
  have DH := rankArcDepth_le_heightLimit len
  have sum := rankArcNodeSum_le (b := rankArcFanout len) (e := rankArcDepth len) pos
  have : rankArcDepth len * len ≤ (len + 2) * (len + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : (len + 2) * (len + 2) = (len + 2) * (len + 1) + (len + 2) := by ring
  refine ⟨by omega, Hw, by omega, by omega, fun j hj ↦ lt_of_le_of_lt (pfit j hj) big, ?_⟩
  unfold rankArcNodeTotal
  omega

@[expose] public def wordOpCells (op : WordBinaryOp) (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary op 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem wordOpCells_spec {w : ℕ} {op : WordBinaryOp} {dst aSlot bSlot : ℕ}
    {a b r : BitVec w} {m : Mem w}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word a))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word b))
    (eval : evalWordBinary op (.word a) (.word b) = some (.word r))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (wordOpCells op dst aSlot bSlot) m (Writes 7 (cellUpdate m dst (.word r))) :=
  .of_exec fun tape cursor σ hσ ↦ by
    subst hσ
    obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
      (cursor := cursor) 0 7 aFits aCell
    obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot)
      (tape := tape) (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
    let s3 := s2.writeWord 0 r
    have e3 : Exec tape (.prim (.wordBinary op 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
      Exec.wordBinary op 0 0 1 (by rw [f2 0 (by decide) (by decide)]; exact r0) r1 eval
    obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
      (cursor := cursor) (value := r) 0 7 (by decide) dstFits (by simp [s3])
    refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
    rw [m4]
    funext i
    simp [cellUpdate, s3, m2, m1]

public theorem eval_le_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .le (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a ≤ b then 1 else 0))) := by
  simp only [evalWordBinary, comparisonWord, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  by_cases h : a ≤ b <;> simp [h]

public theorem eval_lt_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a < b then 1 else 0))) := by
  simp only [evalWordBinary, comparisonWord, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]
  by_cases h : a < b <;> simp [h]

public theorem eval_div_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (pos : 0 < b) :
    evalWordBinary .div (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a / b))) := by
  have ne := ofNat_word_ne_zero pos hb
  simp only [evalWordBinary, ne, ite_false, Option.some.injEq, Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat w a) / (BitVec.ofNat w b)).toNat = _
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self a b) ha)]

public theorem eval_shiftLeft_one {w H : ℕ} (hH : H < w) (fit : 2 ^ H < 2 ^ w)
    (two : 2 < 2 ^ w) :
    evalWordBinary .shiftLeft (.word (BitVec.ofNat w 1)) (.word (BitVec.ofNat w H)) =
      some (.word (BitVec.ofNat w (2 ^ H))) := by
  have wLt : w < 2 ^ w := Nat.lt_two_pow_self
  have oneFits : 1 < 2 ^ w := by
    have : 2 ^ 0 < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this
  have hv : (BitVec.ofNat w H).toNat = H := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [evalWordBinary, hv, hH, ↓reduceIte, Option.some.injEq, Value.word.injEq]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt oneFits, Nat.shiftLeft_eq, Nat.mod_eq_of_lt fit,
    Nat.mod_eq_of_lt two]

@[expose] public def clogCell (dst src : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 src)
    (.seq (.prim (.wordConst 5 1)) (.seq wordClogProgram (storeRankArcControl 1 7 dst)))

public theorem clogCell_spec {w dst src n : ℕ} {m : Mem w} (width : 1 < w) (positive : 0 < n)
    (nFit : n < 2 ^ w) (cell : m (BitVec.ofNat w src) = some (.word (BitVec.ofNat w n)))
    (srcFits : src < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (clogCell dst src) m
      (Writes (4 * Nat.clog 2 n + 8) (cellUpdate m dst (.word (BitVec.ofNat w (Nat.clog 2 n))))) :=
  .of_exec fun tape cursor σ hσ ↦ by
    subst hσ
    have oneFits : 1 < 2 ^ w := by omega
    obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (slot := src) (tape := tape)
      (cursor := cursor) 0 7 srcFits cell
    let s2 := s1.writeWord 5 (BitVec.ofNat w 1)
    have e2 : Exec tape (.prim (.wordConst 5 1)) s1 cursor 1 (.normal s2 cursor) :=
      Exec.wordConst 5 oneFits
    obtain ⟨s3, e3, -, r1, -, m3⟩ := wordClogProgram_exec (σ := s2) (tape := tape)
      (cursor := cursor) width positive nFit (by simpa [s2, Store.writeWord] using r0)
      (by simp only [s2, Store.writeWord_reg_same]; rfl)
    obtain ⟨s4, e4, m4, -⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
      (cursor := cursor) 1 7 (by decide) dstFits r1
    have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4))
    refine ⟨s4, by rwa [show 2 + (1 + (4 * Nat.clog 2 n + 3 + 2)) = 4 * Nat.clog 2 n + 8 by omega]
      at run, ?_⟩
    rw [m4, m3]
    funext i
    simp [cellUpdate, s2, m1]

local macro "frame_close" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact Same.refl _ _ _
  | exact Keeps.refl _ _ _ _
  | refine Same.update ?_ (by omega) (by omega)
  | refine Keeps.update ?_ (by omega) (by omega))))

@[expose] public def paramsSqrtBody (C : ℕ) : Stmt :=
  .seq (mulCells (C + 9) (C + 8) (C + 8))
  (.seq (wordOpCells .le (C + 10) (C + 9) (C + 2))
  (.seq (bumpCell (C + 3) (C + 3) (C + 10) 1) (subConstCell (C + 8) (C + 8) 1)))

@[expose] public def paramsHead (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 9) C 2)
  (.seq (clogCell (C + 2) (C + 9))
  (.seq (storeConstCell 0 (C + 3))
  (.seq (copyWordCell (C + 2) (C + 8))
  (.seq (whileCell (C + 8) (paramsSqrtBody C))
  (.seq (addConstCell (C + 4) (C + 3) 1)
  (.seq (storeConstCell 1 (C + 11)) (wordOpCells .shiftLeft (C + 5) (C + 11) (C + 4))))))))

@[expose] public def paramsStep (C : ℕ) : Stmt :=
  .seq (wordOpCells .div (C + 9) (C + 14) (C + 12))
  (.seq (bumpCell (C + 7) (C + 7) (C + 9) 1)
  (.seq (addConstCell (C + 7) (C + 7) 1)
  (.seq (mulCells (C + 12) (C + 12) (C + 5))
  (.seq (addConstCell (C + 6) (C + 6) 1)
  (.seq (addConstCell (C + 13) (C + 13) 1)
  (.seq (storeWordDeref (C + 12) (C + 13) 0) (subConstCell (C + 8) (C + 8) 1)))))))

@[expose] public def paramsDepthBody (C : ℕ) : Stmt :=
  .seq (wordOpCells .lt (C + 10) (C + 12) C)
    (iteCell (C + 10) (subConstCell (C + 8) (C + 8) 1) (paramsStep C))

@[expose] public def paramsDepth (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 6))
  (.seq (storeConstCell 1 (C + 7))
  (.seq (storeConstCell 1 (C + 12))
  (.seq (copyWordCell (C + 1) (C + 13))
  (.seq (subConstCell (C + 14) C 1)
  (.seq (storeWordDeref (C + 12) (C + 13) 0)
  (.seq (copyWordCell (C + 4) (C + 8)) (whileCell (C + 8) (paramsDepthBody C))))))))

@[expose] public def cacheParams74 (C : ℕ) : Stmt := .seq (paramsHead C) (paramsDepth C)

public theorem paramsHead_spec {w C tab len : ℕ} {m : Mem w}
    (wide : 4 * (len + 2) ^ 2 < 2 ^ w) (ctrl : C + 15 ≤ tab)
    (tabFit : tab + rankArcDepth len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len))) :
    MemSpec (paramsHead C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (Nat.clog 2 (len + 2)))) ∧
      m' (BitVec.ofNat w (C + 3)) =
        some (.word (BitVec.ofNat w (Nat.sqrt (Nat.clog 2 (len + 2))))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (rankArcHeightLimit len))) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (rankArcFanout len))) ∧
      Same 0 (C + 2) m m' ∧ Keeps (C + 15) tab (tab + rankArcDepth len + 1) m m' ∧
      k ≤ 36 * Nat.clog 2 (len + 2) + 40 := by
  obtain ⟨w1, cle, -, ble, Hw, -, csq, -, -, lin⟩ := params_bounds wide
  have two : 2 < 2 ^ w := by omega
  have fC : C + 15 < 2 ^ w := by omega
  have bFit : 2 ^ rankArcHeightLimit len < 2 ^ w := by
    have : 2 ^ rankArcHeightLimit len = rankArcFanout len := rfl
    omega
  unfold rankArcHeightLimit at Hw bFit
  unfold rankArcFanout rankArcHeightLimit
  unfold paramsHead
  mstep addConstCell_spec lenCell
  mstep clogCell_spec (n := len + 2) w1 (by omega) (by omega) (by cell_read)
  generalize Nat.clog 2 (len + 2) = c at cle csq Hw bFit ⊢
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (MemSpec.countdown_const (c := 28) (N := c)
    (fun i m' ↦ i ≤ c ∧ m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (Nat.sqrt c - i))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w c)) ∧
      Same 0 (C + 2) m m' ∧ Keeps (C + 15) tab (tab + rankArcDepth len + 1) m m')
    (by omega) ?_ ?_ ?_) ?_
  · rintro i m' ⟨hi, hcnt, -⟩
    exact ⟨by omega, hcnt⟩
  · rintro i m₂ ⟨hi, hcnt, hh, hcc, hS, hK⟩
    unfold paramsSqrtBody
    have sqFit : (i + 1) * (i + 1) < 2 ^ w := lt_of_le_of_lt (Nat.mul_le_mul hi hi) csq
    mstep mulCells_spec hcnt hcnt
    mstep wordOpCells_spec (by cell_read) (by cell_read) (eval_le_ofNat sqFit (by omega))
    mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
    mlast subConstCell_spec (by cell_read)
    have step : Nat.sqrt c - (i + 1) + 1 * (if (i + 1) * (i + 1) ≤ c then 1 else 0) =
        Nat.sqrt c - i := by
      by_cases h : (i + 1) * (i + 1) ≤ c
      · have := Nat.le_sqrt.mpr h
        simp only [h, ↓reduceIte]
        omega
      · have : ¬ (i + 1 ≤ Nat.sqrt c) := fun h' ↦ h (Nat.le_sqrt.mp h')
        simp only [h, ↓reduceIte]
        omega
    refine ⟨⟨by omega, by cell_read, ?_, by cell_read, ?_, ?_⟩, by omega⟩
    · rw [← step]
      cell_read
    · frame_close
    · frame_close
  · refine ⟨le_rfl, by cell_read, ?_, by cell_read, ?_, ?_⟩
    · rw [show Nat.sqrt c - c = 0 by have := Nat.sqrt_le_self c; omega]
      cell_read
    · frame_close
    · frame_close
  · rintro k₁ m₂ ⟨⟨-, -, hh, hcc, hS, hK⟩, hk⟩
    simp only [Nat.sub_zero] at hh
    mstep addConstCell_spec hh
    mstep storeConstCell_spec
    mlast wordOpCells_spec (by cell_read) (by cell_read) (eval_shiftLeft_one Hw bFit two)
    refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, ?_, ?_, by omega⟩
    · frame_close
    · frame_close

public theorem paramsDepth_spec {w C tab len : ℕ} {m : Mem w}
    (wide : 4 * (len + 2) ^ 2 < 2 ^ w) (lenPos : 0 < len) (ctrl : C + 15 ≤ tab)
    (tabFit : tab + rankArcDepth len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (tabCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w tab)))
    (hCell : m (BitVec.ofNat w (C + 4)) =
      some (.word (BitVec.ofNat w (rankArcHeightLimit len))))
    (bCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (rankArcFanout len)))) :
    MemSpec (paramsDepth C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (rankArcDepth len))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (rankArcNodeTotal len))) ∧
      (∀ j ≤ rankArcDepth len, m' (BitVec.ofNat w (tab + j)) =
        some (.word (BitVec.ofNat w (rankArcFanout len ^ j)))) ∧
      Same 0 (C + 6) m m' ∧ Keeps (C + 15) tab (tab + rankArcDepth len + 1) m m' ∧
      k ≤ 67 * rankArcHeightLimit len + 33 := by
  obtain ⟨w1, -, Hle, ble, Hw, pfit, -, big, -, lin⟩ := params_bounds wide
  have DH := rankArcDepth_le_heightLimit len
  have b1 := rankArcFanout_pos len
  have clogIff : ∀ e, rankArcDepth len ≤ e ↔ len ≤ rankArcFanout len ^ e :=
    fun e ↦ Nat.clog_le_iff_le_pow b1
  have two : 2 < 2 ^ w := by omega
  have fC : C + 15 < 2 ^ w := by omega
  have lenFit : len < 2 ^ w := by omega
  have HFit : rankArcHeightLimit len < 2 ^ w := lt_trans Hw Nat.lt_two_pow_self
  unfold rankArcNodeTotal
  generalize rankArcFanout len = b at bCell ble pfit b1 clogIff ⊢
  generalize rankArcDepth len = D at tabFit DH pfit clogIff ⊢
  generalize rankArcHeightLimit len = H at hCell Hle Hw DH HFit ⊢
  have bpos : 0 < b := by omega
  unfold paramsDepth
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by cell_read)
  mstep subConstCell_spec (by cell_read)
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 63) (N := H)
    (fun i m' ↦ i ≤ H ∧ m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (min (H - i) D))) ∧
      m' (BitVec.ofNat w (C + 7)) =
        some (.word (BitVec.ofNat w (rankArcNodeSum b len (min (H - i) D) + 1))) ∧
      m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w (b ^ min (H - i) D))) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (tab + min (H - i) D))) ∧
      m' (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w (len - 1))) ∧
      (∀ j ≤ min (H - i) D, m' (BitVec.ofNat w (tab + j)) =
        some (.word (BitVec.ofNat w (b ^ j)))) ∧
      Same 0 (C + 6) m m' ∧ Keeps (C + 15) tab (tab + D + 1) m m')
    (by omega) ?_ ?_ ?_) ?_
  · rintro i m' ⟨hi, hcnt, -⟩
    exact ⟨by omega, hcnt⟩
  · rintro i m₂ ⟨hi, hcnt, hd, htot, hp, hq, hl1, htab, hS, hK⟩
    have hlen : m₂ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)) :=
      (hS.read (i := C) (by omega) (by omega) (by omega)).trans lenCell
    have hbc : m₂ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w b)) :=
      (hS.read (i := C + 5) (by omega) (by omega) (by omega)).trans bCell
    generalize he : min (H - (i + 1)) D = e at hd htot hp hq htab
    have eD : e ≤ D := by omega
    have pF : b ^ e < 2 ^ w := lt_of_le_of_lt (pfit e eD) big
    have pPos : 0 < b ^ e := pow_pos bpos e
    unfold paramsDepthBody
    by_cases hlt : b ^ e < len
    · have eD' : e < D := by
        by_contra h
        have := (clogIff e).mp (by omega)
        omega
      have e' : min (H - i) D = e + 1 := by omega
      have ev : evalWordBinary .lt (.word (BitVec.ofNat w (b ^ e))) (.word (BitVec.ofNat w len)) =
          some (.word (BitVec.ofNat w 1)) := by
        rw [eval_lt_ofNat pF lenFit]; simp only [hlt, ↓reduceIte]
      mstep wordOpCells_spec hp hlen ev
      refine MemSpec.iteCell_nonzero (by cell_read) (ofNat_word_ne_zero one_pos (by omega)) ?_
      unfold paramsStep
      mstep wordOpCells_spec (by cell_read) (by cell_read)
        (eval_div_ofNat (a := len - 1) (by omega) pF pPos)
      mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
      mstep addConstCell_spec (by cell_read)
      mstep mulCells_spec (by cell_read) (by cell_read)
      mstep addConstCell_spec (by cell_read)
      mstep addConstCell_spec (by cell_read)
      mstep storeWordDeref_spec (by cell_read) (by cell_read)
      mlast subConstCell_spec (by cell_read)
      rw [e']
      have tot : rankArcNodeSum b len (e + 1) + 1 =
          rankArcNodeSum b len e + 1 + 1 * ((len - 1) / b ^ e) + 1 := by
        unfold rankArcNodeSum
        rw [Finset.sum_range_succ]
        ring
      refine ⟨⟨by omega, by cell_read, by cell_read, ?_, ?_, ?_, by cell_read, ?_, ?_, ?_⟩,
        by omega⟩
      · rw [tot]
        cell_read
      · rw [pow_succ]
        cell_read
      · rw [← Nat.add_assoc]
        cell_read
      · intro j hj
        rcases Nat.lt_or_ge j (e + 1) with hj' | hj'
        · have := htab j (by omega)
          cell_read
        · obtain rfl : j = e + 1 := by omega
          rw [show tab + (e + 1) = tab + e + 1 + 0 by omega, pow_succ]
          cell_read
      · frame_close
      · frame_close
    · have eD' : D ≤ e := (clogIff e).mpr (by omega)
      have e' : min (H - i) D = e := by omega
      have ev : evalWordBinary .lt (.word (BitVec.ofNat w (b ^ e))) (.word (BitVec.ofNat w len)) =
          some (.word (BitVec.ofNat w 0)) := by
        rw [eval_lt_ofNat pF lenFit]; simp only [hlt, ↓reduceIte]
      mstep wordOpCells_spec hp hlen ev
      refine MemSpec.iteCell_zero (by cell_read) ?_
      mlast subConstCell_spec (by cell_read)
      rw [e']
      refine ⟨⟨by omega, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
        by cell_read, ?_, ?_, ?_⟩, by omega⟩
      · intro j hj
        have := htab j hj
        cell_read
      · frame_close
      · frame_close
  · have e0 : min (H - H) D = 0 := by omega
    rw [e0]
    refine ⟨le_rfl, by cell_read, by cell_read, ?_, ?_, ?_, by cell_read, ?_, ?_, ?_⟩
    · simp only [rankArcNodeSum, Finset.range_zero, Finset.sum_empty, Nat.zero_add]
      cell_read
    · rw [pow_zero]
      cell_read
    · rw [Nat.add_zero]
      cell_read
    · intro j hj
      obtain rfl : j = 0 := by omega
      rw [pow_zero]
      cell_read
    · frame_close
    · frame_close
  · rintro k m₃ ⟨⟨-, -, hd, htot, -, -, -, htab, hS, hK⟩, hk⟩
    have e0 : min (H - 0) D = D := by omega
    rw [e0] at hd htot htab
    exact ⟨hd, htot, htab, hS, hK, by omega⟩

public theorem cacheParams74_spec {w C tab len : ℕ} {m : Mem w}
    (wide : 4 * (len + 2) ^ 2 < 2 ^ w) (lenPos : 0 < len) (ctrl : C + 15 ≤ tab)
    (tabFit : tab + rankArcDepth len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (tabCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w tab))) :
    MemSpec (cacheParams74 C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (Nat.clog 2 (len + 2)))) ∧
      m' (BitVec.ofNat w (C + 3)) =
        some (.word (BitVec.ofNat w (Nat.sqrt (Nat.clog 2 (len + 2))))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (rankArcHeightLimit len))) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (rankArcFanout len))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (rankArcDepth len))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (rankArcNodeTotal len))) ∧
      (∀ j ≤ rankArcDepth len, m' (BitVec.ofNat w (tab + j)) =
        some (.word (BitVec.ofNat w (rankArcFanout len ^ j)))) ∧
      Same 0 (C + 2) m m' ∧ Keeps (C + 15) tab (tab + rankArcDepth len + 1) m m' ∧
      k ≤ 36 * Nat.clog 2 (len + 2) + 67 * rankArcHeightLimit len + 73 := by
  have fC : C + 15 < 2 ^ w := by omega
  refine MemSpec.bind (paramsHead_spec wide ctrl tabFit lenCell) ?_
  rintro k₁ m₁ ⟨c2, c3, c4, c5, hS, hK, hk⟩
  refine MemSpec.mono (paramsDepth_spec wide lenPos ctrl tabFit
    ((hS.read (i := C) (by omega) (by omega) (by omega)).trans lenCell)
    ((hS.read (i := C + 1) (by omega) (by omega) (by omega)).trans tabCell) c4 c5) ?_
  rintro k₂ m₂ ⟨d6, d7, dt, hS', hK', hk'⟩
  refine ⟨(hS'.read (by omega) (by omega) (by omega)).trans c2,
    (hS'.read (by omega) (by omega) (by omega)).trans c3,
    (hS'.read (by omega) (by omega) (by omega)).trans c4,
    (hS'.read (by omega) (by omega) (by omega)).trans c5, d6, d7, dt,
    hS.trans (hS'.mono le_rfl (by omega)), hK.trans hK', by omega⟩

public theorem cacheParams74_same_dir {w C tab D : ℕ} {m m' : Mem w} (ctrl : C + 15 ≤ 160)
    (tabLow : 256 ≤ tab) (frame : Keeps (C + 15) tab (tab + D + 1) m m') : Same 160 256 m m' :=
  frame.same ctrl (Or.inl tabLow)

#print axioms rankArcNodeTotal_eq_nodeCount
#print axioms rankArcFlatNodes_length_eq_total
#print axioms rankArcNodeTotal_le
#print axioms cacheParams74_values_lt
#print axioms wordOpCells_spec
#print axioms eval_le_ofNat
#print axioms eval_lt_ofNat
#print axioms eval_div_ofNat
#print axioms eval_shiftLeft_one
#print axioms clogCell_spec
#print axioms paramsHead_spec
#print axioms paramsDepth_spec
#print axioms cacheParams74_spec
#print axioms cacheParams74_same_dir

end BaselineAudit
