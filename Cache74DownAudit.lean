module

public import Cache74NodeDownAudit
public import RankArcFlatLayoutAudit

namespace BaselineAudit
open UDG.Ram Set

private theorem take_sum_le_take {α : Type*} (l : List α) (f : α → ℕ) {i j : ℕ} (le : i ≤ j) :
    ((l.take i).map f).sum ≤ ((l.take j).map f).sum := by
  have h := List.take_append_drop i (l.take j)
  simp only [List.take_take, Nat.min_eq_left le] at h
  rw [← h, List.map_append, List.sum_append]
  omega

private theorem take_sum_le_sum {α : Type*} (l : List α) (f : α → ℕ) (i : ℕ) :
    ((l.take i).map f).sum ≤ (l.map f).sum := by
  have h := List.take_append_drop i l
  conv_rhs => rw [← h]
  rw [List.map_append, List.sum_append]
  omega

private theorem exists_step (f : ℕ → ℕ) {k : ℕ} (h0 : f 0 ≤ k) :
    ∀ N, k < f N → ∃ p < N, f p ≤ k ∧ k < f (p + 1)
  | 0, h => absurd h (by omega)
  | N + 1, h => by
    by_cases hN : k < f N
    · obtain ⟨p, hp, h1, h2⟩ := exists_step f h0 N hN
      exact ⟨p, by omega, h1, h2⟩
    · exact ⟨N, by omega, by omega, h⟩

private theorem sum_le_linear {α : Type*} (l : List α) (F f g h : α → ℕ) (a b c e : ℕ)
    (le : ∀ x ∈ l, F x ≤ a * f x + b * g x + c * h x + e) :
    (l.map F).sum ≤ a * (l.map f).sum + b * (l.map g).sum + c * (l.map h).sum + e * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := le x (by simp)
    have h2 := ih (fun y hy ↦ le y (by simp [hy]))
    rw [mul_add, mul_add, mul_add, mul_add, mul_one]
    omega

public theorem cacheDown74_firstChild_mono {α : Type*} (kids : α → List α) (S : List α) {i j : ℕ}
    (le : i ≤ j) : bfsFirstChild kids S i ≤ bfsFirstChild kids S j := by
  unfold bfsFirstChild
  have := take_sum_le_take S (fun x ↦ (kids x).length) le
  omega

section flat
variable {A : Type*} (start stop : A → ℕ)

public theorem cacheDown74_firstChild_length {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A) :
    bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs)
      (rankRouteFlat start stop tree recs).length = (rankRouteFlat start stop tree recs).length := by
  unfold bfsFirstChild
  rw [List.take_of_length_le le_rfl]
  exact rankRouteFlat_length start stop tree recs

public theorem cacheDown74_lt_firstChild {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A) {k : ℕ} (hk : k < (rankRouteFlat start stop tree recs).length) :
    k < bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs) k := by
  rcases Nat.eq_zero_or_pos k with rfl | kpos
  · rw [bfsFirstChild_zero]; omega
  have h0 : bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs) 0 ≤ k := by
    rw [bfsFirstChild_zero]; omega
  have hN : k < bfsFirstChild (rankRouteKids start stop) (rankRouteFlat start stop tree recs)
      (rankRouteFlat start stop tree recs).length := by
    rw [cacheDown74_firstChild_length]; exact hk
  obtain ⟨p, hp, h1, h2⟩ := exists_step _ h0 _ hN
  obtain ⟨x, hx⟩ : ∃ x, (rankRouteFlat start stop tree recs)[p]? = some x :=
    ⟨_, List.getElem?_eq_getElem hp⟩
  have succ := bfsFirstChild_succ (rankRouteKids start stop) hx
  have inner : 0 < x.childCount start stop := by
    show 0 < (rankRouteKids start stop x).length
    omega
  have plt := rankRouteFlat_lt_firstChild start stop tree recs hx inner
  have mono := cacheDown74_firstChild_mono (rankRouteKids start stop)
    (rankRouteFlat start stop tree recs) (show p + 1 ≤ k by omega)
  omega

public theorem cacheDown74_shape {fanout depth len : ℕ} (fanoutPos : 0 < fanout)
    (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth) (recs : List A) :
    ∀ x ∈ rankArcFlatNodes start stop fanout depth len recs, ∃ lo size : ℕ,
      0 < size ∧ size ≤ fanout ^ x.height ∧ lo + size ≤ len ∧ x.height ≤ depth ∧
      x.entries.Sublist recs ∧ x.tree = canonicalRankLayout fanout x.height lo size := by
  refine bfsForest_invariant _ (fun x : RankRouteNode A ↦ ∃ lo size : ℕ,
      0 < size ∧ size ≤ fanout ^ x.height ∧ lo + size ≤ len ∧ x.height ≤ depth ∧
      x.entries.Sublist recs ∧ x.tree = canonicalRankLayout fanout x.height lo size) ?_ _ _ ?_
  · rintro ⟨h, tree, es⟩ ⟨lo, size, pos, fit, within, hd, sub, eq⟩ y mem
    dsimp only at eq fit within hd sub
    subst eq
    cases h with
    | zero => simp [canonicalRankLayout, rankRouteKids] at mem
    | succ h =>
      rw [rankRouteKids_canonical] at mem
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
      have widthPos : 0 < fanout ^ h := pow_pos fanoutPos _
      have before : i.val * fanout ^ h < size := by
        have le := (Nat.le_div_iff_mul_le widthPos).mp (Nat.le_of_lt_succ i.isLt)
        omega
      have mr := min_le_right (fanout ^ h) (size - i.val * fanout ^ h)
      exact ⟨_, _, lt_min widthPos (by omega), min_le_left _ _, by omega,
        by first | omega | (dsimp only; omega), (List.filter_sublist).trans sub, rfl⟩
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨0, len, nonempty, capacity, by omega, le_rfl, List.Sublist.refl _, rfl⟩

public theorem cacheDown74_childCount (fanout h lo size : ℕ) (es : List A) :
    RankRouteNode.childCount start stop ⟨h, canonicalRankLayout fanout h lo size, es⟩ =
      nodeDownCount h size (fanout ^ (h - 1)) := by
  cases h with
  | zero => simp [RankRouteNode.childCount, canonicalRankLayout, rankRouteKids, nodeDownCount]
  | succ h => simp [RankRouteNode.childCount, rankRouteKids_canonical, nodeDownCount]

public theorem cacheDown74_child (fanout h lo size : ℕ) (es : List A) {c : ℕ}
    (hc : c < nodeDownCount h size (fanout ^ (h - 1))) :
    ∃ y, (rankRouteKids start stop ⟨h, canonicalRankLayout fanout h lo size, es⟩)[c]? = some y ∧
      y.tree.block = nodeDownChildBlock lo size (fanout ^ (h - 1)) c ∧
      y.entries = nodeDownChildList start stop es lo size (fanout ^ (h - 1)) c ∧
      y.height = h - 1 := by
  cases h with
  | zero => simp [nodeDownCount] at hc
  | succ h =>
    simp only [nodeDownCount_succ, Nat.add_sub_cancel] at hc ⊢
    refine ⟨⟨h, canonicalRankLayout fanout h (lo + c * fanout ^ h)
        (min (fanout ^ h) (size - c * fanout ^ h)),
      childBlockList es start stop (lo, lo + size) (lo + c * fanout ^ h,
        lo + c * fanout ^ h + min (fanout ^ h) (size - c * fanout ^ h))⟩, ?_, ?_, rfl, rfl⟩
    · rw [rankRouteKids_canonical, List.getElem?_map,
        List.getElem?_eq_getElem (by simpa using hc)]
      simp only [Option.map_some, List.getElem_finRange]
      rfl
    · exact canonicalRankLayout_block _ _ _ _

end flat

@[expose] public noncomputable def cacheDownData {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (x : RankRouteNode A) : ℕ :=
  3 * arcFieldPieceCount (x.value start stop center R left right).own + x.childCount start stop

@[expose] public def cacheDownCost {A : Type*} (start stop : A → ℕ) (x : RankRouteNode A) : ℕ :=
  750 * ((x.ownCount start stop + 1) * (Nat.clog 2 (x.ownCount start stop) + 1)) +
    150 * (x.entries.length * (x.childCount start stop + 1)) +
    150 * (x.childCount start stop + 1) + 70

@[expose] public def CacheDownPending {w : ℕ} {A : Type*} (m : Mem w) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (hdr q : ℕ) (x : RankRouteNode A) : Prop :=
  m (BitVec.ofNat w hdr) = some (.word (BitVec.ofNat w x.tree.block.1)) ∧
  m (BitVec.ofNat w (hdr + 1)) = some (.word (BitVec.ofNat w x.tree.block.2)) ∧
  m (BitVec.ofNat w (hdr + 7)) = some (.word (BitVec.ofNat w q)) ∧
  m (BitVec.ofNat w (hdr + 8)) = some (.word (BitVec.ofNat w x.entries.length)) ∧
  m (BitVec.ofNat w (hdr + 9)) = some (.word (BitVec.ofNat w x.height)) ∧
  CacheRecordWords m start stop center q x.entries

@[expose] public def CacheDownDone {w : ℕ} {A : Type*} (m : Mem w) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (nodesBase hdr t fc : ℕ) (x : RankRouteNode A) :
    Prop :=
  m (BitVec.ofNat w hdr) = some (.word (BitVec.ofNat w x.tree.block.1)) ∧
  m (BitVec.ofNat w (hdr + 1)) = some (.word (BitVec.ofNat w x.tree.block.2)) ∧
  m (BitVec.ofNat w (hdr + 2)) = some (.word (BitVec.ofNat w (x.childCount start stop))) ∧
  m (BitVec.ofNat w (hdr + 3)) = some (.word (BitVec.ofNat w
    (t + 3 * arcFieldPieceCount (x.value start stop center R left right).own))) ∧
  RankArcPackedFieldMemory (hdr + 4) t
    (t + arcFieldPieceCount (x.value start stop center R left right).own)
    (x.value start stop center R left right).own m ∧
  ∀ c < x.childCount start stop,
    m (BitVec.ofNat w (t + 3 * arcFieldPieceCount (x.value start stop center R left right).own +
      c)) = some (.word (BitVec.ofNat w (nodesBase + 13 * (fc + c))))

public theorem CacheDownPending.of_same {w : ℕ} {A : Type*} {m m' : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {hdr q : ℕ} {x : RankRouteNode A}
    (h : CacheDownPending m start stop center hdr q x) (sH : Same hdr (hdr + 10) m m')
    (sQ : Same q (q + 4 * x.entries.length) m m') (fitH : hdr + 10 ≤ 2 ^ w)
    (fitQ : q + 4 * x.entries.length ≤ 2 ^ w) :
    CacheDownPending m' start stop center hdr q x := by
  obtain ⟨c0, c1, c7, c8, c9, rec⟩ := h
  unfold CacheDownPending
  refine ⟨?_, ?_, ?_, ?_, ?_, CacheRecordWords.of_same sQ fitQ rec⟩
  · rw [sH.read (by omega) le_rfl (by omega)]; exact c0
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c1
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c7
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c8
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c9

public theorem CacheDownDone.of_same {w : ℕ} {A : Type*} {m m' : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {nodesBase hdr t fc : ℕ} {x : RankRouteNode A}
    (h : CacheDownDone m start stop center R left right nodesBase hdr t fc x)
    (sH : Same hdr (hdr + 7) m m')
    (sD : Same t (t + cacheDownData start stop center R left right x) m m')
    (fitH : hdr + 7 ≤ 2 ^ w) (fitD : t + cacheDownData start stop center R left right x ≤ 2 ^ w) :
    CacheDownDone m' start stop center R left right nodesBase hdr t fc x := by
  obtain ⟨c0, c1, c2, c3, packed, ptrs⟩ := h
  have hd : cacheDownData start stop center R left right x =
      3 * arcFieldPieceCount (x.value start stop center R left right).own +
        x.childCount start stop := rfl
  unfold CacheDownDone
  refine ⟨?_, ?_, ?_, ?_, packed.of_same (sH.mono (by omega) (by omega))
    (sD.mono le_rfl (by omega)) (sD.mono (by omega) (by omega)), ?_⟩
  · rw [sH.read (by omega) le_rfl (by omega)]; exact c0
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c1
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c2
  · rw [sH.read (by omega) (by omega) (by omega)]; exact c3
  · intro c hc
    rw [sD.read (by omega) (by omega) (by omega)]
    exact ptrs c hc

@[expose] public def cacheDownWidth : Stmt :=
  iteCell 99 (storeConstCell 1 100)
    (.seq (bumpCell 159 151 99 1) (.seq (subConstCell 159 159 1) (derefWordCell 159 0 100)))

@[expose] public def cacheDownLoad : Stmt :=
  .seq (copyWordCell 157 96)
  (.seq (derefWordCell 157 7 97)
  (.seq (derefWordCell 157 8 98)
  (.seq (derefWordCell 157 9 99) cacheDownWidth)))

@[expose] public def cacheDownAdvance : Stmt :=
  .seq (addConstCell 157 157 13) (subConstCell 158 158 1)

@[expose] public def cacheDownBody : Stmt :=
  .seq cacheDownLoad (.seq cacheNodeDown74 cacheDownAdvance)

@[expose] public def cacheDownSetup : Stmt :=
  .seq (storeConstCell 0 159)
  (.seq (storeWordDeref 159 150 0)
  (.seq (storeWordDeref 154 150 1)
  (.seq (storeWordDeref 152 150 7)
  (.seq (storeWordDeref 153 150 8)
  (.seq (storeWordDeref 155 150 9)
  (.seq (addConstCell 103 150 13)
  (.seq (copyWordCell 150 157) (copyWordCell 156 158))))))))

@[expose] public def cacheDown74 : Stmt :=
  .seq cacheDownSetup (whileCell 158 cacheDownBody)

private theorem cacheDownWidth_spec {w tab lev wv : ℕ} {m : Mem w} (wide : 256 < 2 ^ w)
    (c99 : m (BitVec.ofNat w 99) = some (.word (BitVec.ofNat w lev)))
    (c151 : m (BitVec.ofNat w 151) = some (.word (BitVec.ofNat w tab)))
    (levFit : lev < 2 ^ w) (tabLow : 256 ≤ tab) (tabFit : tab + lev < 2 ^ w)
    (leaf : lev = 0 → wv = 1)
    (inner : lev ≠ 0 → m (BitVec.ofNat w (tab + (lev - 1))) = some (.word (BitVec.ofNat w wv))) :
    MemSpec cacheDownWidth m fun k m' ↦
      m' (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w wv)) ∧
      (∀ x, x < 2 ^ w → x ≠ 100 → x ≠ 159 → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧
      k ≤ 24 := by
  unfold cacheDownWidth
  by_cases h0 : lev = 0
  · subst h0
    rw [leaf rfl]
    refine MemSpec.iteCell_zero c99 ?_
    mlast storeConstCell_spec (k := 1) (dst := 100) (m := m)
    refine ⟨by cell_read, fun x fx h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other],
      by omega⟩
  · refine MemSpec.iteCell_nonzero c99 (ofNat_word_ne_zero (by omega) levFit) ?_
    have hw := inner h0
    mstep bumpCell_spec (mult := 1) c151 c99
    mstep subConstCell_spec (k := 1) (a := tab + 1 * lev) (by cell_read)
    mlast derefWordCell_spec (off := 0) (p := tab + 1 * lev - 1) (v := BitVec.ofNat w wv)
      (by cell_read) (by rw [show tab + 1 * lev - 1 + 0 = tab + (lev - 1) by omega]; cell_read)
    refine ⟨by cell_read, fun x fx h1 h2 ↦ by simp (disch := omega) only [cellUpdate_other],
      by omega⟩

private theorem cacheDownLoad_spec {w a tab q n lev wv : ℕ} {m : Mem w}
    (wide : 256 < 2 ^ w) (aLow : 256 ≤ a) (aFit : a + 9 < 2 ^ w) (tabLow : 256 ≤ tab)
    (levFit : lev < 2 ^ w) (tabFit : tab + lev < 2 ^ w)
    (c157 : m (BitVec.ofNat w 157) = some (.word (BitVec.ofNat w a)))
    (c151 : m (BitVec.ofNat w 151) = some (.word (BitVec.ofNat w tab)))
    (h7 : m (BitVec.ofNat w (a + 7)) = some (.word (BitVec.ofNat w q)))
    (h8 : m (BitVec.ofNat w (a + 8)) = some (.word (BitVec.ofNat w n)))
    (h9 : m (BitVec.ofNat w (a + 9)) = some (.word (BitVec.ofNat w lev)))
    (leaf : lev = 0 → wv = 1)
    (inner : lev ≠ 0 → m (BitVec.ofNat w (tab + (lev - 1))) = some (.word (BitVec.ofNat w wv))) :
    MemSpec cacheDownLoad m fun k m' ↦
      m' (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a)) ∧
      m' (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w q)) ∧
      m' (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w n)) ∧
      m' (BitVec.ofNat w 99) = some (.word (BitVec.ofNat w lev)) ∧
      m' (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w wv)) ∧
      (∀ x, x < 2 ^ w → (x < 96 ∨ 100 < x) → x ≠ 159 →
        m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧ k ≤ 49 := by
  unfold cacheDownLoad
  mstep copyWordCell_spec (v := BitVec.ofNat w a) c157
  mstep derefWordCell_spec (off := 7) (p := a) (v := BitVec.ofNat w q) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 8) (p := a) (v := BitVec.ofNat w n) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 9) (p := a) (v := BitVec.ofNat w lev) (by cell_read)
    (by cell_read)
  refine MemSpec.mono (cacheDownWidth_spec (tab := tab) (lev := lev) (wv := wv) wide
    (by cell_read) (by cell_read) levFit tabLow tabFit leaf ?_) ?_
  · intro h0
    have := inner h0
    cell_read
  · rintro k m' ⟨c100, fr, hk⟩
    refine ⟨?_, ?_, ?_, ?_, c100, ?_, by omega⟩
    · rw [fr _ (by omega) (by omega) (by omega)]; cell_read
    · rw [fr _ (by omega) (by omega) (by omega)]; cell_read
    · rw [fr _ (by omega) (by omega) (by omega)]; cell_read
    · rw [fr _ (by omega) (by omega) (by omega)]; cell_read
    · intro x fx hx h159
      rw [fr x fx (by omega) h159]
      simp (disch := omega) only [cellUpdate_other]

private theorem cacheDownAdvance_spec {w a i : ℕ} {m : Mem w} (wide : 256 < 2 ^ w)
    (c157 : m (BitVec.ofNat w 157) = some (.word (BitVec.ofNat w a)))
    (c158 : m (BitVec.ofNat w 158) = some (.word (BitVec.ofNat w (i + 1)))) :
    MemSpec cacheDownAdvance m fun k m' ↦
      m' (BitVec.ofNat w 157) = some (.word (BitVec.ofNat w (a + 13))) ∧
      m' (BitVec.ofNat w 158) = some (.word (BitVec.ofNat w i)) ∧
      (∀ x, x < 2 ^ w → x ≠ 157 → x ≠ 158 → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧
      k = 12 := by
  unfold cacheDownAdvance
  mstep addConstCell_spec (k := 13) c157
  mlast subConstCell_spec (k := 1) (a := i + 1) (by cell_read)
  refine ⟨by cell_read, by cell_read [Nat.add_sub_cancel], fun x fx h1 h2 ↦ ?_, rfl⟩
  simp (disch := omega) only [cellUpdate_other]

public structure CacheDownLayout {A : Type*} (w : ℕ) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (recs : List A)
    (fanout depth len tab recBase rt0 lensBase envBase srcBase nodesBase dataBase : ℕ) : Prop where
  positive : left < right
  full : ∀ r ∈ recs, ∀ y ∈ Icc left right, 0 ≤ R - (y - (center r).1) ^ 2
  fanoutPos : 0 < fanout
  lenPos : 0 < len
  capacity : len ≤ fanout ^ depth
  tabLow : 256 ≤ tab
  tabBelow : tab + depth + 1 ≤ rt0
  recLow : 256 ≤ recBase
  recBelow : recBase + 4 * recs.length ≤ rt0
  routeCap : rt0 + 4 * ((rankArcFlatNodes start stop fanout depth len recs).map
    fun x ↦ x.entries.length).sum ≤ lensBase
  lensBelow : lensBase + (Nat.clog 2 recs.length + 1) * 2 ^ Nat.clog 2 recs.length ≤ envBase
  srcAbove : envBase + Nat.clog 2 recs.length * (9 * 2 ^ Nat.clog 2 recs.length) +
    3 * 2 ^ Nat.clog 2 recs.length ≤ srcBase
  srcBelow : srcBase + 2 * recs.length ≤ nodesBase
  nodesBelow : nodesBase + 13 * (rankArcFlatNodes start stop fanout depth len recs).length ≤
    dataBase
  dataFit : dataBase + ((rankArcFlatNodes start stop fanout depth len recs).map
    (cacheDownData start stop center R left right)).sum + 4 * recs.length < 2 ^ w
  lenFit : len + fanout ^ depth < 2 ^ w
  depthFit : depth < 2 ^ w
  recFits : ∀ r ∈ recs, start r < 2 ^ w ∧ stop r < 2 ^ w

public structure CacheDownCells {w : ℕ} (m : Mem w) (fanout depth len tab recBase count total rt0
    lensBase envBase srcBase nodesBase dataBase : ℕ) (left R right : ℝ) : Prop where
  nodesCell : m (BitVec.ofNat w 150) = some (.word (BitVec.ofNat w nodesBase))
  tabCell : m (BitVec.ofNat w 151) = some (.word (BitVec.ofNat w tab))
  recCell : m (BitVec.ofNat w 152) = some (.word (BitVec.ofNat w recBase))
  countCell : m (BitVec.ofNat w 153) = some (.word (BitVec.ofNat w count))
  lenCell : m (BitVec.ofNat w 154) = some (.word (BitVec.ofNat w len))
  depthCell : m (BitVec.ofNat w 155) = some (.word (BitVec.ofNat w depth))
  totalCell : m (BitVec.ofNat w 156) = some (.word (BitVec.ofNat w total))
  dataCell : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w dataBase))
  routeCell : m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rt0))
  srcCell : m (BitVec.ofNat w 129) = some (.word (BitVec.ofNat w srcBase))
  lensCell : m (BitVec.ofNat w 130) = some (.word (BitVec.ofNat w lensBase))
  envCell : m (BitVec.ofNat w 131) = some (.word (BitVec.ofNat w envBase))
  leftCell : m (BitVec.ofNat w 132) = some (.real left)
  radiusCell : m (BitVec.ofNat w 133) = some (.real R)
  rightCell : m (BitVec.ofNat w 134) = some (.real right)
  table : ∀ j ≤ depth, m (BitVec.ofNat w (tab + j)) = some (.word (BitVec.ofNat w (fanout ^ j)))

private theorem word_eq {w x a b : ℕ} {m : Mem w}
    (h : m (BitVec.ofNat w x) = some (.word (BitVec.ofNat w a))) (e : a = b) :
    m (BitVec.ofNat w x) = some (.word (BitVec.ofNat w b)) := e ▸ h

private theorem entryPrefix_slice {α : Type*} {S : List α} (g : α → ℕ) {f0 L : ℕ} {off : ℕ → ℕ}
    (off0 : off 0 = 0)
    (rows : ∀ c < L, ∃ y, S[f0 + c]? = some y ∧ off (c + 1) = off c + g y) :
    ∀ c ≤ L, ((S.take (f0 + c)).map g).sum = ((S.take f0).map g).sum + off c
  | 0, _ => by simp [off0]
  | c + 1, hc => by
    obtain ⟨y, hy, ho⟩ := rows c (by omega)
    have step := sum_take_step g hy
    have ih := entryPrefix_slice g off0 rows c (by omega)
    rw [← Nat.add_assoc, step, ih, ho]
    omega

@[reducible] private def DownInv {w : ℕ} {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R left right : ℝ) (recs : List A) (F : List (RankRouteNode A)) (nodesBase dataBase rt0 : ℕ)
    (m₀ : Mem w) (k : ℕ) (m : Mem w) : Prop :=
  k ≤ F.length ∧
  m (BitVec.ofNat w 157) = some (.word (BitVec.ofNat w (nodesBase + 13 * k))) ∧
  m (BitVec.ofNat w 158) = some (.word (BitVec.ofNat w (F.length - k))) ∧
  m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w
    (dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum))) ∧
  m (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w
    (nodesBase + 13 * bfsFirstChild (rankRouteKids start stop) F k))) ∧
  Same 150 157 m₀ m ∧ Same 129 135 m₀ m ∧
  Keeps 160 rt0 (dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum)
    m₀ m ∧
  (∀ j < k, ∀ x, F[j]? = some x → CacheDownDone m start stop center R left right nodesBase
    (nodesBase + 13 * j)
    (dataBase + ((F.take j).map (cacheDownData start stop center R left right)).sum)
    (bfsFirstChild (rankRouteKids start stop) F j) x) ∧
  ∃ rt : ℕ, ∃ q : ℕ → ℕ, m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rt)) ∧ rt0 ≤ rt ∧
    rt + 4 * recs.length = rt0 + 4 * ((F.take (bfsFirstChild (rankRouteKids start stop) F k)).map
      fun x ↦ x.entries.length).sum ∧
    ∀ j x, k ≤ j → j < bfsFirstChild (rankRouteKids start stop) F k → F[j]? = some x →
      256 ≤ q j ∧ q j + 4 * x.entries.length ≤ rt ∧
      CacheDownPending m start stop center (nodesBase + 13 * j) (q j) x

private theorem downDone_next {w : ℕ} {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ}
    {R left right : ℝ} {F : List (RankRouteNode A)} {nodesBase dataBase k : ℕ}
    {x : RankRouteNode A} {m m' : Mem w} (at_k : F[k]? = some x)
    (fits : dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum ≤ 2 ^ w)
    (nodesFit : nodesBase + 13 * k ≤ dataBase)
    (old : ∀ j < k, ∀ y, F[j]? = some y → CacheDownDone m start stop center R left right nodesBase
      (nodesBase + 13 * j)
      (dataBase + ((F.take j).map (cacheDownData start stop center R left right)).sum)
      (bfsFirstChild (rankRouteKids start stop) F j) y)
    (sameNodes : Same nodesBase (nodesBase + 13 * k) m m')
    (sameData : Same dataBase
      (dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum) m m')
    (cur : CacheDownDone m' start stop center R left right nodesBase (nodesBase + 13 * k)
      (dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum)
      (bfsFirstChild (rankRouteKids start stop) F k) x) :
    ∀ j < k + 1, ∀ y, F[j]? = some y → CacheDownDone m' start stop center R left right nodesBase
      (nodesBase + 13 * j)
      (dataBase + ((F.take j).map (cacheDownData start stop center R left right)).sum)
      (bfsFirstChild (rankRouteKids start stop) F j) y := by
  intro j hj y hy
  by_cases hjk : j < k
  · have dj := sum_take_step (cacheDownData start stop center R left right) hy
    have mono := take_sum_le_take F (cacheDownData start stop center R left right)
      (show j + 1 ≤ k by omega)
    exact (old j hjk y hy).of_same (sameNodes.mono (by omega) (by omega))
      (sameData.mono (by omega) (by omega)) (by omega) (by omega)
  · have e : j = k := by omega
    subst e
    rw [at_k] at hy
    obtain rfl := Option.some.inj hy
    exact cur

private theorem cacheDownSetup_spec {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {recs : List A}
    {fanout depth len tab recBase rt0 lensBase envBase srcBase nodesBase dataBase : ℕ} {m : Mem w}
    (lay : CacheDownLayout w start stop center R left right recs fanout depth len tab recBase rt0
      lensBase envBase srcBase nodesBase dataBase)
    (cells : CacheDownCells m fanout depth len tab recBase recs.length
      (rankArcFlatNodes start stop fanout depth len recs).length rt0 lensBase envBase srcBase
      nodesBase dataBase left R right)
    (records : CacheRecordWords m start stop center recBase recs) :
    MemSpec cacheDownSetup m fun k m' ↦
      DownInv start stop center R left right recs (rankArcFlatNodes start stop fanout depth len recs)
        nodesBase dataBase rt0 m 0 m' ∧ k = 52 := by
  have routeCap := lay.routeCap
  have nodesBelow := lay.nodesBelow
  have dataFit := lay.dataFit
  have tabBelow := lay.tabBelow
  have tabLow := lay.tabLow
  have lensBelow := lay.lensBelow
  have srcAbove := lay.srcAbove
  have srcBelow := lay.srcBelow
  have recLow := lay.recLow
  have recBelow := lay.recBelow
  have head : (rankArcFlatNodes start stop fanout depth len recs)[0]? =
      some ⟨depth, canonicalRankLayout fanout depth 0 len, recs⟩ :=
    rankRouteFlat_head start stop _ recs
  have Tpos : 0 < (rankArcFlatNodes start stop fanout depth len recs).length :=
    (List.getElem?_eq_some_iff.mp head).1
  have wide : 256 < 2 ^ w := by omega
  have hb := canonicalRankLayout_block fanout depth 0 len
  have e1 := sum_take_step (fun x : RankRouteNode A ↦ x.entries.length) head
  simp only [Nat.zero_add, List.take_zero, List.map_nil, List.sum_nil] at e1
  obtain ⟨n150, n151, n152, n153, n154, n155, n156, n101, n102, n129, n130, n131, n132, n133,
    n134, -⟩ := cells
  unfold cacheDownSetup
  mstep storeConstCell_spec (k := 0) (dst := 159) (m := m)
  mstep storeWordDeref_spec (off := 0) (p := nodesBase) (v := BitVec.ofNat w 0) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := nodesBase) (v := BitVec.ofNat w len) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 7) (p := nodesBase) (v := BitVec.ofNat w recBase)
    (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 8) (p := nodesBase) (v := BitVec.ofNat w recs.length)
    (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 9) (p := nodesBase) (v := BitVec.ofNat w depth)
    (by cell_read) (by cell_read)
  mstep addConstCell_spec (k := 13) (a := nodesBase) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w nodesBase) (by cell_read)
  mlast copyWordCell_spec
    (v := BitVec.ofNat w (rankArcFlatNodes start stop fanout depth len recs).length) (by cell_read)
  refine ⟨⟨Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
    rt0, fun _ ↦ recBase, by cell_read, le_rfl, ?_, ?_⟩, rfl⟩
  · simp only [Nat.mul_zero, Nat.add_zero]; cell_read
  · simp only [Nat.sub_zero]; cell_read
  · simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero]; cell_read
  · rw [bfsFirstChild_zero]; cell_read [Nat.mul_one]
  · exact fun i fi li ui ↦ by simp (disch := omega) only [cellUpdate_other]
  · exact fun i fi li ui ↦ by simp (disch := omega) only [cellUpdate_other]
  · intro i fi li hw
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero] at hw
    simp (disch := omega) only [cellUpdate_other]
  · rw [bfsFirstChild_zero, e1]
  · intro j y hj0 hj1 hy
    rw [bfsFirstChild_zero] at hj1
    have j0 : j = 0 := by omega
    subst j0
    rw [head] at hy
    obtain rfl := Option.some.inj hy
    refine ⟨recLow, recBelow, ?_⟩
    unfold CacheDownPending
    simp only [Nat.mul_zero, Nat.add_zero]
    refine ⟨word_eq (a := 0) (by cell_read) (by simp [hb]),
      word_eq (a := len) (by cell_read) (by simp [hb]), by cell_read, by cell_read, by cell_read,
      CacheRecordWords.of_same (fun i fi li ui ↦ by simp (disch := omega) only [cellUpdate_other])
        (by omega) records⟩

private theorem cacheDownBody_step {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {recs : List A}
    {fanout depth len tab recBase rt0 lensBase envBase srcBase nodesBase dataBase : ℕ}
    {F : List (RankRouteNode A)} {m₀ m : Mem w} {k : ℕ} {x : RankRouteNode A}
    (lay : CacheDownLayout w start stop center R left right recs fanout depth len tab recBase rt0
      lensBase envBase srcBase nodesBase dataBase)
    (cells : CacheDownCells m₀ fanout depth len tab recBase recs.length F.length rt0 lensBase
      envBase srcBase nodesBase dataBase left R right)
    (hF : F = rankArcFlatNodes start stop fanout depth len recs)
    (inv : DownInv start stop center R left right recs F nodesBase dataBase rt0 m₀ k m)
    (at_k : F[k]? = some x) :
    MemSpec cacheDownBody m fun c m' ↦
      DownInv start stop center R left right recs F nodesBase dataBase rt0 m₀ (k + 1) m' ∧
      c + 4 ≤ cacheDownCost start stop x := by
  obtain ⟨-, c157, c158, c101, c103, s150, s129, keep0, done, rt, q, c102, rtLow, hrt, pend⟩ := inv
  have routeCap : rt0 + 4 * (F.map fun x ↦ x.entries.length).sum ≤ lensBase := by
    rw [hF]; exact lay.routeCap
  have nodesBelow : nodesBase + 13 * F.length ≤ dataBase := by rw [hF]; exact lay.nodesBelow
  have dataFit : dataBase + (F.map (cacheDownData start stop center R left right)).sum +
      4 * recs.length < 2 ^ w := by rw [hF]; exact lay.dataFit
  have tabBelow := lay.tabBelow
  have tabLow := lay.tabLow
  have lensBelow := lay.lensBelow
  have srcAbove := lay.srcAbove
  have srcBelow := lay.srcBelow
  have lenFit := lay.lenFit
  have depthFit := lay.depthFit
  have kLt : k < F.length := (List.getElem?_eq_some_iff.mp at_k).1
  have kfc : k < bfsFirstChild (rankRouteKids start stop) F k := by
    rw [hF] at kLt ⊢; exact cacheDown74_lt_firstChild start stop _ recs kLt
  have fcLen : bfsFirstChild (rankRouteKids start stop) F F.length = F.length := by
    rw [hF]; exact cacheDown74_firstChild_length start stop _ recs
  have fcMono := cacheDown74_firstChild_mono (rankRouteKids start stop) F
    (show k + 1 ≤ F.length by omega)
  have slice : ∀ c < x.childCount start stop,
      F[bfsFirstChild (rankRouteKids start stop) F k + c]? = (rankRouteKids start stop x)[c]? := by
    intro c hc
    rw [hF] at at_k ⊢
    exact rankRouteFlat_child start stop _ recs at_k hc
  have mem : x ∈ rankArcFlatNodes start stop fanout depth len recs := by
    rw [← hF]; exact List.mem_of_getElem? at_k
  obtain ⟨lo, size, pos, fit, within, hd, sub, eq⟩ :=
    cacheDown74_shape start stop lay.fanoutPos lay.lenPos lay.capacity recs x mem
  obtain ⟨qLow, qTop, p0, p1, p7, p8, p9, prec⟩ := pend k x le_rfl kfc at_k
  have succ := bfsFirstChild_succ (rankRouteKids start stop) at_k
  have dstep := sum_take_step (cacheDownData start stop center R left right) at_k
  have dTot := take_sum_le_sum F (cacheDownData start stop center R left right) (k + 1)
  obtain ⟨h, tree, es⟩ := x
  change tree = canonicalRankLayout fanout h lo size at eq
  change size ≤ fanout ^ h at fit
  change h ≤ depth at hd
  change es.Sublist recs at sub
  change q k + 4 * es.length ≤ rt at qTop
  change m (BitVec.ofNat w (nodesBase + 13 * k + 8)) =
    some (.word (BitVec.ofNat w es.length)) at p8
  change m (BitVec.ofNat w (nodesBase + 13 * k + 9)) = some (.word (BitVec.ofNat w h)) at p9
  change CacheRecordWords m start stop center (q k) es at prec
  subst eq
  have hblock := canonicalRankLayout_block fanout h lo size
  have hcc := cacheDown74_childCount start stop fanout h lo size es
  have hown : (RankRouteNode.value start stop center R left right
      ⟨h, canonicalRankLayout fanout h lo size, es⟩).own =
      nodeDownOwnField start stop center es R left right lo size :=
    nodeDownOwnField_canonical start stop center R left right fanout h lo size es
  have hdata : cacheDownData start stop center R left right
      ⟨h, canonicalRankLayout fanout h lo size, es⟩ =
      3 * arcFieldPieceCount (nodeDownOwnField start stop center es R left right lo size) +
        nodeDownCount h size (fanout ^ (h - 1)) := by
    unfold cacheDownData; rw [hown, hcc]
  have hoc : RankRouteNode.ownCount start stop ⟨h, canonicalRankLayout fanout h lo size, es⟩ =
      (wholeBlockList es start stop (lo, lo + size)).length := by
    show (wholeBlockList es start stop (canonicalRankLayout fanout h lo size).block).length = _
    rw [hblock]
  rw [show (rankRouteKids start stop ⟨h, canonicalRankLayout fanout h lo size, es⟩).length =
    nodeDownCount h size (fanout ^ (h - 1)) from hcc] at succ
  rw [hdata] at dstep
  have rowsE : ∀ c < nodeDownCount h size (fanout ^ (h - 1)), ∃ y : RankRouteNode A,
      F[bfsFirstChild (rankRouteKids start stop) F k + c]? = some y ∧
      nodeDownOffset start stop es lo size (fanout ^ (h - 1)) (c + 1) =
        nodeDownOffset start stop es lo size (fanout ^ (h - 1)) c + y.entries.length := by
    intro c hc
    obtain ⟨y, hy, -, hent, -⟩ := cacheDown74_child start stop fanout h lo size es hc
    refine ⟨y, by rw [slice c (by rw [hcc]; exact hc), hy], ?_⟩
    rw [nodeDownOffset_succ, hent]
  have ePre := entryPrefix_slice (fun x : RankRouteNode A ↦ x.entries.length)
    (nodeDownOffset_zero start stop es lo size (fanout ^ (h - 1))) rowsE _ le_rfl
  have eTot := take_sum_le_sum F (fun x : RankRouteNode A ↦ x.entries.length)
    (bfsFirstChild (rankRouteKids start stop) F k + nodeDownCount h size (fanout ^ (h - 1)))
  have widthPos : 0 < fanout ^ (h - 1) := pow_pos lay.fanoutPos _
  have widthLe : fanout ^ (h - 1) ≤ fanout ^ depth :=
    Nat.pow_le_pow_right lay.fanoutPos (by omega)
  have esLe : es.length ≤ recs.length := sub.length_le
  have wholeLe : (wholeBlockList es start stop (lo, lo + size)).length ≤ es.length :=
    List.length_filter_le _ _
  have hDle : Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length ≤
      Nat.clog 2 recs.length := Nat.clog_mono_right _ (by omega)
  have hNle : 2 ^ Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length ≤
      2 ^ Nat.clog 2 recs.length := Nat.pow_le_pow_right (by norm_num) hDle
  have mul1 : (Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length + 1) *
      2 ^ Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length ≤
      (Nat.clog 2 recs.length + 1) * 2 ^ Nat.clog 2 recs.length :=
    Nat.mul_le_mul (by omega) hNle
  have mul2 : Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length *
      (9 * 2 ^ Nat.clog 2 (wholeBlockList es start stop (lo, lo + size)).length) ≤
      Nat.clog 2 recs.length * (9 * 2 ^ Nat.clog 2 recs.length) :=
    Nat.mul_le_mul hDle (by omega)
  have wide : 256 < 2 ^ w := by omega
  have hw0 : h = 0 → fanout ^ (h - 1) = 1 := by intro h0; rw [h0]; simp
  refine MemSpec.bind (cacheDownLoad_spec (a := nodesBase + 13 * k) (tab := tab) (q := q k)
    (n := es.length) (lev := h) (wv := fanout ^ (h - 1)) wide (by omega) (by omega) tabLow
    (by omega) (by omega) c157 ((s150.read (by omega) (by omega) (by omega)).trans cells.tabCell)
    p7 p8 p9 hw0 ?_) ?_
  · intro h0
    exact (keep0.read (by omega) (by omega) (Or.inl (by omega))).trans
      (cells.table (h - 1) (by omega))
  rintro k₁ m₁ ⟨l96, l97, l98, l99, l100, fl, hk1⟩
  have r101 := (fl 101 (by omega) (by omega) (by omega)).trans c101
  have r102 := (fl 102 (by omega) (by omega) (by omega)).trans c102
  have r103 := (fl 103 (by omega) (by omega) (by omega)).trans c103
  have r129 := (fl 129 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.srcCell)
  have r130 := (fl 130 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.lensCell)
  have r131 := (fl 131 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.envCell)
  have r132 := (fl 132 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.leftCell)
  have r133 := (fl 133 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.radiusCell)
  have r134 := (fl 134 (by omega) (by omega) (by omega)).trans
    ((s129.read (by omega) (by omega) (by omega)).trans cells.rightCell)
  have hdrLo : m₁ (BitVec.ofNat w (nodesBase + 13 * k)) = some (.word (BitVec.ofNat w lo)) :=
    (fl _ (by omega) (by omega) (by omega)).trans (word_eq p0 (by simp [hblock]))
  have hdrHi : m₁ (BitVec.ofNat w (nodesBase + 13 * k + 1)) =
      some (.word (BitVec.ofNat w (lo + size))) :=
    (fl _ (by omega) (by omega) (by omega)).trans (word_eq p1 (by simp [hblock]))
  have records₁ : CacheRecordWords m₁ start stop center (q k) es :=
    CacheRecordWords.of_same (fun i fi li ui ↦ fl i fi (by omega) (by omega)) (by omega) prec
  refine MemSpec.bind (cacheNodeDown74_spec (recs := es) (a := nodesBase + 13 * k)
    (recBase := q k) (level := h) (width := fanout ^ (h - 1))
    (t := dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum)
    (rt := rt) (kb := nodesBase + 13 * bfsFirstChild (rankRouteKids start stop) F k)
    (lo := lo) (len := size) (S := srcBase) (Lbase := lensBase) (base := envBase)
    rfl rfl lay.positive (fun r hr ↦ lay.full r (sub.subset hr)) pos widthPos qLow qTop
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun r hr ↦ lay.recFits r (sub.subset hr))
    ⟨l96, l97, l98, l99, l100, r101, r102, r103, r129, r130, r131, r132, r133, r134⟩
    hdrLo hdrHi records₁) ?_
  rintro k₂ m₂ ⟨packed, -, d0, d1, d2, d3, d101, d102, d103, rows, -, s129', -, keep, -, sS, sK,
    sT, hk2⟩
  have e157 : m₂ (BitVec.ofNat w 157) = some (.word (BitVec.ofNat w (nodesBase + 13 * k))) :=
    (keep.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((fl _ (by omega) (by omega) (by omega)).trans c157)
  have e158 : m₂ (BitVec.ofNat w 158) =
      some (.word (BitVec.ofNat w (F.length - (k + 1) + 1))) :=
    (keep.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((fl _ (by omega) (by omega) (by omega)).trans (word_eq c158 (by omega)))
  refine MemSpec.mono (cacheDownAdvance_spec (a := nodesBase + 13 * k)
    (i := F.length - (k + 1)) wide e157 e158) ?_
  rintro k₃ m₃ ⟨a157, a158, fa, rfl⟩
  have frHi : ∀ i, i < 2 ^ w → 160 ≤ i → m₃ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    fun i fi li ↦ fa i fi (by omega) (by omega)
  have through : ∀ i, i < 2 ^ w → 160 ≤ i → m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) →
      m₃ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i fi li e ↦ (frHi i fi li).trans (e.trans (fl i fi (by omega) (by omega)))
  have cur : CacheDownDone m₃ start stop center R left right nodesBase (nodesBase + 13 * k)
      (dataBase + ((F.take k).map (cacheDownData start stop center R left right)).sum)
      (bfsFirstChild (rankRouteKids start stop) F k)
      ⟨h, canonicalRankLayout fanout h lo size, es⟩ := by
    unfold CacheDownDone
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (frHi _ (by omega) (by omega)).trans (word_eq d0 (by simp [hblock]))
    · exact (frHi _ (by omega) (by omega)).trans (word_eq d1 (by simp [hblock]))
    · exact (frHi _ (by omega) (by omega)).trans (word_eq d2 hcc.symm)
    · rw [hown]; exact (frHi _ (by omega) (by omega)).trans d3
    · rw [hown]
      exact packed.of_same (fun i fi li ui ↦ frHi i fi (by omega))
        (fun i fi li ui ↦ frHi i fi (by omega)) (fun i fi li ui ↦ frHi i fi (by omega))
    · intro c hc
      rw [hcc] at hc
      obtain ⟨-, -, -, -, -, cv, -⟩ := rows c hc
      rw [hown]
      exact (frHi _ (by omega) (by omega)).trans (word_eq cv (by ring))
  refine ⟨⟨by omega, word_eq a157 (by ring), a158, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (fa 101 (by omega) (by omega) (by omega)).trans (word_eq d101 (by omega))
  · exact (fa 103 (by omega) (by omega) (by omega)).trans (word_eq d103 (by omega))
  · exact s150.trans fun i fi li ui ↦ (fa i fi (by omega) (by omega)).trans
      ((keep.read fi (by omega) (Or.inl (by omega))).trans (fl i fi (by omega) (by omega)))
  · exact s129.trans fun i fi li ui ↦ (fa i fi (by omega) (by omega)).trans
      ((s129'.read fi li ui).trans (fl i fi (by omega) (by omega)))
  · exact (keep0.mono le_rfl le_rfl (by omega)).trans fun i fi li hi ↦
      through i fi li (keep.read fi (by omega) (by omega))
  · exact downDone_next at_k (by omega) (by omega) done
      (fun i fi li ui ↦ through i fi (by omega) (sS.read fi (by omega) (by omega)))
      (fun i fi li ui ↦ through i fi (by omega) (sT.read fi (by omega) (by omega))) cur
  · refine ⟨rt + 4 * nodeDownOffset start stop es lo size (fanout ^ (h - 1))
        (nodeDownCount h size (fanout ^ (h - 1))),
      fun j ↦ if j < bfsFirstChild (rankRouteKids start stop) F k then q j else
        rt + 4 * nodeDownOffset start stop es lo size (fanout ^ (h - 1))
          (j - bfsFirstChild (rankRouteKids start stop) F k),
      (fa 102 (by omega) (by omega) (by omega)).trans d102, by omega, ?_, ?_⟩
    · rw [succ, ePre]; omega
    · intro j y hj1 hj2 hy
      rw [succ] at hj2
      by_cases hjf : j < bfsFirstChild (rankRouteKids start stop) F k
      · simp only [hjf, ↓reduceIte]
        obtain ⟨ql, qt, pd⟩ := pend j y (by omega) hjf hy
        refine ⟨ql, by omega, pd.of_same
          (fun i fi li ui ↦ through i fi (by omega) (sK.read fi (by omega) (by omega)))
          (fun i fi li ui ↦ through i fi (by omega) (keep.read fi (by omega) (Or.inl (by omega))))
          (by omega) (by omega)⟩
      · simp only [hjf, ↓reduceIte]
        have hc : j - bfsFirstChild (rankRouteKids start stop) F k <
            nodeDownCount h size (fanout ^ (h - 1)) := by omega
        obtain ⟨y', hy', blk, ent, ht⟩ := cacheDown74_child start stop fanout h lo size es hc
        have sl := slice (j - bfsFirstChild (rankRouteKids start stop) F k) (by rw [hcc]; exact hc)
        rw [show bfsFirstChild (rankRouteKids start stop) F k +
          (j - bfsFirstChild (rankRouteKids start stop) F k) = j by omega, hy, hy'] at sl
        obtain rfl := Option.some.inj sl
        obtain ⟨r0, r1, r7, r8, r9, -, rrec⟩ := rows _ hc
        have hs := nodeDownOffset_succ start stop es lo size (fanout ^ (h - 1))
          (j - bfsFirstChild (rankRouteKids start stop) F k)
        have hm := nodeDownOffset_mono start stop es lo size (fanout ^ (h - 1))
          (show j - bfsFirstChild (rankRouteKids start stop) F k + 1 ≤
            nodeDownCount h size (fanout ^ (h - 1)) by omega)
        have ja : nodesBase + 13 * j = nodesBase + 13 * bfsFirstChild (rankRouteKids start stop) F k
            + 13 * (j - bfsFirstChild (rankRouteKids start stop) F k) := by omega
        refine ⟨by omega, by rw [ent]; omega, ?_⟩
        unfold CacheDownPending
        rw [ja, blk, ent, ht]
        refine ⟨(frHi _ (by omega) (by omega)).trans r0, (frHi _ (by omega) (by omega)).trans r1,
          (frHi _ (by omega) (by omega)).trans r7, (frHi _ (by omega) (by omega)).trans r8,
          (frHi _ (by omega) (by omega)).trans r9,
          CacheRecordWords.of_same (fun i fi li ui ↦ frHi i fi (by omega)) (by omega) rrec⟩
  · unfold cacheDownCost
    rw [hoc, hcc]
    try dsimp only
    omega

public theorem cacheDown74_spec {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R left right : ℝ} {recs : List A}
    {fanout depth len tab recBase rt0 lensBase envBase srcBase nodesBase dataBase : ℕ} {m : Mem w}
    (lay : CacheDownLayout w start stop center R left right recs fanout depth len tab recBase rt0
      lensBase envBase srcBase nodesBase dataBase)
    (cells : CacheDownCells m fanout depth len tab recBase recs.length
      (rankArcFlatNodes start stop fanout depth len recs).length rt0 lensBase envBase srcBase
      nodesBase dataBase left R right)
    (records : CacheRecordWords m start stop center recBase recs) :
    MemSpec cacheDown74 m fun k m' ↦
      (∀ j x, (rankArcFlatNodes start stop fanout depth len recs)[j]? = some x →
        CacheDownDone m' start stop center R left right nodesBase (nodesBase + 13 * j)
          (dataBase + (((rankArcFlatNodes start stop fanout depth len recs).take j).map
            (cacheDownData start stop center R left right)).sum)
          (bfsFirstChild (rankRouteKids start stop)
            (rankArcFlatNodes start stop fanout depth len recs) j) x) ∧
      m' (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w (dataBase +
        ((rankArcFlatNodes start stop fanout depth len recs).map
          (cacheDownData start stop center R left right)).sum))) ∧
      (∃ rt, m' (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rt)) ∧
        rt + 4 * recs.length = rt0 + 4 * ((rankArcFlatNodes start stop fanout depth len recs).map
          fun x ↦ x.entries.length).sum) ∧
      Same 150 157 m m' ∧ Same 129 135 m m' ∧ Same 160 256 m m' ∧
      Keeps 160 rt0 (dataBase + ((rankArcFlatNodes start stop fanout depth len recs).map
        (cacheDownData start stop center R left right)).sum) m m' ∧
      k ≤ ((rankArcFlatNodes start stop fanout depth len recs).map
        (cacheDownCost start stop)).sum + 55 := by
  have nodesBelow := lay.nodesBelow
  have dataFit := lay.dataFit
  have tabBelow := lay.tabBelow
  have tabLow := lay.tabLow
  have routeCap := lay.routeCap
  have lensBelow := lay.lensBelow
  have srcAbove := lay.srcAbove
  have srcBelow := lay.srcBelow
  have wide : 256 < 2 ^ w := by omega
  have tLt : (rankArcFlatNodes start stop fanout depth len recs).length < 2 ^ w := by omega
  unfold cacheDown74
  refine MemSpec.bind (cacheDownSetup_spec lay cells records) ?_
  rintro k₁ m₁ ⟨inv0, rfl⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (DownInv start stop center R left right recs (rankArcFlatNodes start stop fanout depth len recs)
      nodesBase dataBase rt0 m)
    (fun g ↦ (rankArcFlatNodes start stop fanout depth len recs).length - g)
    (fun g ↦ (((rankArcFlatNodes start stop fanout depth len recs).drop g).map
      (cacheDownCost start stop)).sum) (by omega) ?_ ?_ inv0) ?_
  · rintro g m' ⟨-, -, c158, -⟩
    exact ⟨_, c158⟩
  · intro g m' v ig hv hnz
    have c158 := ig.2.2.1
    have glt : g < (rankArcFlatNodes start stop fanout depth len recs).length := by
      by_contra hge
      apply hnz
      rw [c158] at hv
      have hv' := Value.word.inj (Option.some.inj hv)
      rw [← hv', show (rankArcFlatNodes start stop fanout depth len recs).length - g = 0 by omega]
      rfl
    obtain ⟨x, hx⟩ : ∃ x, (rankArcFlatNodes start stop fanout depth len recs)[g]? = some x :=
      ⟨_, List.getElem?_eq_getElem glt⟩
    refine MemSpec.mono (cacheDownBody_step lay cells rfl ig hx) ?_
    rintro c m'' ⟨ig', hc⟩
    have := sum_drop_step (cacheDownCost start stop) hx
    refine ⟨g + 1, ig', ?_, ?_⟩
    · omega
    · omega
  · rintro c m' ⟨g', ig', z, hc⟩
    obtain ⟨gle, -, c158, c101, -, s150, s129, keepF, doneF, rt, q, c102, -, hrt, -⟩ := ig'
    have gEq : g' = (rankArcFlatNodes start stop fanout depth len recs).length := by
      by_contra hne
      rw [c158] at z
      exact ofNat_word_ne_zero (show 0 < (rankArcFlatNodes start stop fanout depth len
        recs).length - g' by omega) (by omega) (Value.word.inj (Option.some.inj z))
    subst gEq
    have tk : (rankArcFlatNodes start stop fanout depth len recs).take
        (rankArcFlatNodes start stop fanout depth len recs).length =
        rankArcFlatNodes start stop fanout depth len recs := List.take_of_length_le le_rfl
    have fcLen : bfsFirstChild (rankRouteKids start stop)
        (rankArcFlatNodes start stop fanout depth len recs)
        (rankArcFlatNodes start stop fanout depth len recs).length =
        (rankArcFlatNodes start stop fanout depth len recs).length :=
      cacheDown74_firstChild_length start stop _ recs
    rw [tk] at c101 keepF
    rw [fcLen, tk] at hrt
    simp only [List.drop_zero] at hc
    exact ⟨fun j x hx ↦ doneF j (List.getElem?_eq_some_iff.mp hx).1 x hx, c101, ⟨rt, c102, hrt⟩,
      s150, s129, keepF.same le_rfl (Or.inl (by omega)), keepF, by omega⟩

public theorem cacheDown74_data_le {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R left right : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ((rankRouteFlat start stop tree recs).map (cacheDownData start stop center R left right)).sum +
        1 ≤
      3 * rankArcCacheTotalPieces (buildRankArcCacheList start stop center R left right tree recs) +
        (rankRouteFlat start stop tree recs).length := by
  have lin := sum_le_linear (rankRouteFlat start stop tree recs)
    (cacheDownData start stop center R left right)
    (fun x ↦ (x.value start stop center R left right).pieceCount)
    (RankRouteNode.childCount start stop) (fun _ ↦ 0) 3 1 0 0 (fun x _ ↦ by
      unfold cacheDownData RankArcCacheNode.pieceCount
      omega)
  have tot := rankRouteFlat_totalPieces start stop center R left right tree recs
  have len := rankRouteFlat_length start stop tree recs
  omega

public theorem cacheDown74_cost_le {A : Type*} (start stop : A → ℕ) {fanout depth len : ℕ}
    (fanoutPos : 0 < fanout) (nonempty : 0 < len) (capacity : len ≤ fanout ^ depth)
    (recs : List A) (positive : ∀ r ∈ recs, start r < stop r) :
    ((rankArcFlatNodes start stop fanout depth len recs).map (cacheDownCost start stop)).sum ≤
      150 * ((1 + fanout) * (recs.length * (1 + 2 * fanout * depth))) +
      750 * (Nat.clog 2 recs.length + 1) * (recs.length * (1 + 2 * fanout * depth) +
        (rankArcFlatNodes start stop fanout depth len recs).length) +
      370 * (rankArcFlatNodes start stop fanout depth len recs).length := by
  have lin := sum_le_linear (rankArcFlatNodes start stop fanout depth len recs)
    (cacheDownCost start stop) (fun x ↦ x.ownCount start stop + 1)
    (fun x ↦ x.entries.length * (1 + x.childCount start stop))
    (fun x ↦ x.childCount start stop + 1) (750 * (Nat.clog 2 recs.length + 1)) 150 150 70 ?_
  · have own := rankArcFlat_ownCount_le start stop fanoutPos nonempty capacity recs positive
    have scan := rankArcFlat_scan_le start stop fanoutPos nonempty capacity recs positive
    have cc : ((rankArcFlatNodes start stop fanout depth len recs).map
        fun x ↦ x.childCount start stop + 1).sum + 1 =
        2 * (rankArcFlatNodes start stop fanout depth len recs).length :=
      rankRouteFlat_childCount_sum start stop _ recs
    have m1 := Nat.mul_le_mul_left (750 * (Nat.clog 2 recs.length + 1)) own
    have m2 := Nat.mul_le_mul_left 150 scan
    omega
  · intro x mem
    obtain ⟨-, -, -, -, -, -, sub, -⟩ :=
      cacheDown74_shape start stop fanoutPos nonempty capacity recs x mem
    have oc : x.ownCount start stop ≤ recs.length :=
      (x.ownCount_le start stop).trans sub.length_le
    have hD : Nat.clog 2 (x.ownCount start stop) ≤ Nat.clog 2 recs.length :=
      Nat.clog_mono_right _ oc
    have pm : (x.ownCount start stop + 1) * (Nat.clog 2 (x.ownCount start stop) + 1) ≤
        (Nat.clog 2 recs.length + 1) * (x.ownCount start stop + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    have pm' : 750 * ((x.ownCount start stop + 1) * (Nat.clog 2 (x.ownCount start stop) + 1)) ≤
        750 * (Nat.clog 2 recs.length + 1) * (x.ownCount start stop + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 750 pm
    have e1 : x.entries.length * (x.childCount start stop + 1) =
        x.entries.length * (1 + x.childCount start stop) := by ring
    unfold cacheDownCost
    rw [e1]
    omega

#print axioms cacheDown74_firstChild_mono
#print axioms cacheDown74_firstChild_length
#print axioms cacheDown74_lt_firstChild
#print axioms cacheDown74_shape
#print axioms cacheDown74_childCount
#print axioms cacheDown74_child
#print axioms CacheDownPending.of_same
#print axioms CacheDownDone.of_same
#print axioms cacheDown74_spec
#print axioms cacheDown74_data_le
#print axioms cacheDown74_cost_le

end BaselineAudit
