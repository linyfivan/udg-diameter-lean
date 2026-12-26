module

public import Cache74RouteAudit
public import CanonicalRankLayoutAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def nodeDownChildBlock (lo len width i : ℕ) : ℕ × ℕ :=
  (lo + i * width, lo + i * width + min width (len - i * width))

@[expose] public def nodeDownCount (level len width : ℕ) : ℕ :=
  if level = 0 then 0 else (len - 1) / width + 1

@[expose] public def nodeDownChildList {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width i : ℕ) : List A :=
  childBlockList recs start stop (lo, lo + len) (nodeDownChildBlock lo len width i)

@[expose] public def nodeDownOffset {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width i : ℕ) : ℕ :=
  ((List.range i).map fun j ↦ (nodeDownChildList start stop recs lo len width j).length).sum

@[expose] public noncomputable def nodeDownOwnField {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (recs : List A) (R left right : ℝ) (lo len : ℕ) :
    Option (List (ℝ × (ℝ × ℝ))) :=
  ownArcFieldList ((wholeBlockList recs start stop (lo, lo + len)).map center) R left right

public theorem nodeDownChildList_eq {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width i : ℕ) :
    childBlockList recs start stop (lo, lo + len) (nodeDownChildBlock lo len width i) =
      nodeDownChildList start stop recs lo len width i := rfl

public theorem nodeDownChildList_length_le {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width i : ℕ) : (nodeDownChildList start stop recs lo len width i).length ≤ recs.length :=
  List.length_filter_le _ _

public theorem nodeDownOffset_zero {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width : ℕ) : nodeDownOffset start stop recs lo len width 0 = 0 := by
  simp [nodeDownOffset]

public theorem nodeDownOffset_succ {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width i : ℕ) :
    nodeDownOffset start stop recs lo len width (i + 1) =
      nodeDownOffset start stop recs lo len width i +
        (nodeDownChildList start stop recs lo len width i).length := by
  simp [nodeDownOffset, List.range_succ]

public theorem nodeDownOffset_mono {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width : ℕ) {i j : ℕ} (le : i ≤ j) :
    nodeDownOffset start stop recs lo len width i ≤ nodeDownOffset start stop recs lo len width j := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => rw [nodeDownOffset_succ]; omega

public theorem nodeDownOffset_le {A : Type*} (start stop : A → ℕ) (recs : List A)
    (lo len width i : ℕ) : nodeDownOffset start stop recs lo len width i ≤ i * recs.length := by
  induction i with
  | zero => simp [nodeDownOffset_zero]
  | succ i ih =>
    rw [nodeDownOffset_succ, Nat.succ_mul]
    have := nodeDownChildList_length_le start stop recs lo len width i
    omega

public theorem nodeDown_mul_lt {len width i : ℕ} (lenPos : 0 < len)
    (hi : i < (len - 1) / width + 1) : i * width < len := by
  have h1 : i ≤ (len - 1) / width := by omega
  have h2 : i * width ≤ (len - 1) / width * width := Nat.mul_le_mul_right _ h1
  have h3 : (len - 1) / width * width ≤ len - 1 := Nat.div_mul_le_self _ _
  omega

public theorem canonicalRankLayout_succ_children (fanout depth base len : ℕ) :
    ∃ children : Fin ((len - 1) / fanout ^ depth + 1) → RankThresholdTree (ℕ × ℕ) depth,
      canonicalRankLayout fanout (depth + 1) base len =
        .branch (base, base + len) ((len - 1) / fanout ^ depth) children ∧
      ∀ i, (children i).block = nodeDownChildBlock base len (fanout ^ depth) i.val :=
  ⟨fun i ↦ canonicalRankLayout fanout depth (base + i.val * fanout ^ depth)
      (min (fanout ^ depth) (len - i.val * fanout ^ depth)), rfl,
    fun i ↦ by rw [canonicalRankLayout_block]; rfl⟩

public theorem nodeDownCount_succ (depth len width : ℕ) :
    nodeDownCount (depth + 1) len width = (len - 1) / width + 1 := by
  simp [nodeDownCount]

public theorem nodeDownCount_zero (len width : ℕ) : nodeDownCount 0 len width = 0 := by
  simp [nodeDownCount]

public theorem nodeDownChildList_of_block {A : Type*} {depth : ℕ} (start stop : A → ℕ)
    (recs : List A) (lo len width i : ℕ) (child : RankThresholdTree (ℕ × ℕ) depth)
    (block : child.block = nodeDownChildBlock lo len width i) :
    childBlockList recs start stop (lo, lo + len) child.block =
      nodeDownChildList start stop recs lo len width i := by
  rw [block]; rfl

public theorem nodeDownOwnField_canonical {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (fanout depth base len : ℕ) (recs : List A) :
    (buildRankArcCacheList start stop center R left right
      (canonicalRankLayout fanout depth base len) recs).rootValue.own =
      nodeDownOwnField start stop center recs R left right base len := by
  cases depth <;> rfl

@[expose] public def NodeDownChildren {w : ℕ} {A : Type*} (m : Mem w) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (recs : List A) (lo len width lev kb vb rt d : ℕ) : Prop :=
  ∀ j < d,
    m (BitVec.ofNat w (kb + 13 * j)) =
      some (.word (BitVec.ofNat w (nodeDownChildBlock lo len width j).1)) ∧
    m (BitVec.ofNat w (kb + 13 * j + 1)) =
      some (.word (BitVec.ofNat w (nodeDownChildBlock lo len width j).2)) ∧
    m (BitVec.ofNat w (kb + 13 * j + 7)) =
      some (.word (BitVec.ofNat w (rt + 4 * nodeDownOffset start stop recs lo len width j))) ∧
    m (BitVec.ofNat w (kb + 13 * j + 8)) =
      some (.word (BitVec.ofNat w (nodeDownChildList start stop recs lo len width j).length)) ∧
    m (BitVec.ofNat w (kb + 13 * j + 9)) = some (.word (BitVec.ofNat w lev)) ∧
    m (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (kb + 13 * j))) ∧
    CacheRecordWords m start stop center (rt + 4 * nodeDownOffset start stop recs lo len width j)
      (nodeDownChildList start stop recs lo len width j)

public theorem NodeDownChildren.of_same {w : ℕ} {A : Type*} {m m' : Mem w}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {recs : List A} {lo len width lev kb vb rt d : ℕ}
    (rows : NodeDownChildren m start stop center recs lo len width lev kb vb rt d)
    (sR : Same rt (rt + 4 * nodeDownOffset start stop recs lo len width d) m m')
    (sK : Same kb (kb + 13 * d) m m') (sV : Same vb (vb + d) m m')
    (fitsR : rt + 4 * nodeDownOffset start stop recs lo len width d ≤ 2 ^ w)
    (fitsK : kb + 13 * d < 2 ^ w) (fitsV : vb + d < 2 ^ w) :
    NodeDownChildren m' start stop center recs lo len width lev kb vb rt d := by
  intro j hj
  obtain ⟨c0, c1, c7, c8, c9, cv, rec⟩ := rows j hj
  have hs := nodeDownOffset_succ start stop recs lo len width j
  have hm := nodeDownOffset_mono start stop recs lo len width (show j + 1 ≤ d by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sK.read (by omega) (by omega) (by omega)]; exact c0
  · rw [sK.read (by omega) (by omega) (by omega)]; exact c1
  · rw [sK.read (by omega) (by omega) (by omega)]; exact c7
  · rw [sK.read (by omega) (by omega) (by omega)]; exact c8
  · rw [sK.read (by omega) (by omega) (by omega)]; exact c9
  · rw [sV.read (by omega) (by omega) (by omega)]; exact cv
  · exact CacheRecordWords.of_same (sR.mono (by omega) (by omega)) (by omega) rec

public theorem NodeDownChildren.snoc {w : ℕ} {A : Type*} {m : Mem w}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {recs : List A} {lo len width lev kb vb rt d : ℕ}
    (rows : NodeDownChildren m start stop center recs lo len width lev kb vb rt d)
    (c0 : m (BitVec.ofNat w (kb + 13 * d)) =
      some (.word (BitVec.ofNat w (nodeDownChildBlock lo len width d).1)))
    (c1 : m (BitVec.ofNat w (kb + 13 * d + 1)) =
      some (.word (BitVec.ofNat w (nodeDownChildBlock lo len width d).2)))
    (c7 : m (BitVec.ofNat w (kb + 13 * d + 7)) =
      some (.word (BitVec.ofNat w (rt + 4 * nodeDownOffset start stop recs lo len width d))))
    (c8 : m (BitVec.ofNat w (kb + 13 * d + 8)) =
      some (.word (BitVec.ofNat w (nodeDownChildList start stop recs lo len width d).length)))
    (c9 : m (BitVec.ofNat w (kb + 13 * d + 9)) = some (.word (BitVec.ofNat w lev)))
    (cv : m (BitVec.ofNat w (vb + d)) = some (.word (BitVec.ofNat w (kb + 13 * d))))
    (rec : CacheRecordWords m start stop center
      (rt + 4 * nodeDownOffset start stop recs lo len width d)
      (nodeDownChildList start stop recs lo len width d)) :
    NodeDownChildren m start stop center recs lo len width lev kb vb rt (d + 1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact rows j hj
  · exact ⟨c0, c1, c7, c8, c9, cv, rec⟩

@[expose] public def ndDivCells (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary .div 0 0 1)) (storeRankArcControl 0 7 dst)))

@[expose] public def nodeDownOwnPrep : Stmt :=
  .seq (derefWordCell 96 0 104)
  (.seq (derefWordCell 96 1 105)
  (.seq (copyWordCell 98 0)
  (.seq (copyWordCell 97 1)
  (.seq (copyWordCell 129 8)
  (.seq (copyWordCell 104 10) (copyWordCell 105 11))))))

@[expose] public def nodeDownOwnMid : Stmt :=
  .seq (copyWordCell 9 128) (.seq (addConstCell 135 96 4) (copyWordCell 101 136))

@[expose] public def nodeDownOwn : Stmt :=
  .seq nodeDownOwnPrep
  (.seq (cacheOwnScan 0)
  (.seq nodeDownOwnMid
  (.seq (cacheOwn74 128) (copyWordCell 137 101))))

@[expose] public def nodeDownLeaf : Stmt :=
  .seq (storeConstCell 0 106) (.seq (storeWordDeref 106 96 2) (storeWordDeref 101 96 3))

@[expose] public def nodeDownChi : Stmt :=
  .seq (bumpCell 111 109 100 1)
  (.seq (routeLtCells 112 111 105) (iteCell 112 (copyWordCell 105 110) (copyWordCell 111 110)))

@[expose] public def nodeDownRows : Stmt :=
  .seq (storeWordDeref 109 103 0)
  (.seq (storeWordDeref 110 103 1)
  (.seq (storeWordDeref 103 113 0)
  (.seq (copyWordCell 98 0)
  (.seq (copyWordCell 97 1)
  (.seq (copyWordCell 102 9)
  (.seq (copyWordCell 104 11)
  (.seq (copyWordCell 105 12)
  (.seq (copyWordCell 109 13) (copyWordCell 110 14)))))))))

@[expose] public def nodeDownAfter : Stmt :=
  .seq (storeWordDeref 102 103 7)
  (.seq (storeWordDeref 10 103 8)
  (.seq (storeWordDeref 107 103 9)
  (.seq (copyWordCell 9 102)
  (.seq (addConstCell 103 103 13)
  (.seq (addConstCell 113 113 1)
  (.seq (copyWordCell 111 109) (subConstCell 108 108 1)))))))

@[expose] public def nodeDownChild : Stmt :=
  .seq nodeDownChi (.seq nodeDownRows (.seq (cacheRouteScan 0) nodeDownAfter))

@[expose] public def nodeDownBranch : Stmt :=
  .seq (subCells 106 105 104)
  (.seq (subConstCell 106 106 1)
  (.seq (ndDivCells 106 106 100)
  (.seq (addConstCell 106 106 1)
  (.seq (storeWordDeref 106 96 2)
  (.seq (storeWordDeref 101 96 3)
  (.seq (copyWordCell 101 113)
  (.seq (bumpCell 101 101 106 1)
  (.seq (copyWordCell 106 108)
  (.seq (copyWordCell 104 109)
  (.seq (subConstCell 107 99 1) (whileCell 108 nodeDownChild)))))))))))

@[expose] public def cacheNodeDown74 : Stmt :=
  .seq nodeDownOwn (iteCell 99 nodeDownLeaf nodeDownBranch)

public theorem ndDivCells_spec {w dst aSlot bSlot a b : ℕ} {m : Mem w}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w) (bPos : 0 < b) (bLt : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (ndDivCells dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a / b))))) :=
  .of_exec fun tape cursor σ hσ ↦ by
    subst hσ
    obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
      (cursor := cursor) 0 7 aFits aCell
    obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
      (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
    have hb : BitVec.ofNat w b ≠ 0 := ofNat_word_ne_zero bPos bLt
    have hq : (BitVec.ofNat w a).udiv (BitVec.ofNat w b) = BitVec.ofNat w (a / b) := by
      change BitVec.ofNat w a / BitVec.ofNat w b = _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt bLt,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) aLt)]
    let s3 := s2.writeWord 0 (BitVec.ofNat w (a / b))
    have e3 : Exec tape (.prim (.wordBinary .div 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
      Exec.wordBinary .div 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w b)
        (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
        (by simp only [evalWordBinary, hb, hq, ↓reduceIte])
    obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
      (cursor := cursor) (value := BitVec.ofNat w (a / b)) 0 7 (by decide) dstFits (by simp [s3])
    refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
    rw [m4]
    funext i
    simp [cellUpdate, s3, m2, m1]

private theorem word_cell_congr {w x a b : ℕ} {m : Mem w}
    (h : m (BitVec.ofNat w x) = some (.word (BitVec.ofNat w a))) (e : a = b) :
    m (BitVec.ofNat w x) = some (.word (BitVec.ofNat w b)) := e ▸ h

private theorem nodeDownOwnPrep_spec {w a recBase n S lo hi : ℕ} {m : Mem w}
    (wide : 256 < 2 ^ w) (aLow : 256 ≤ a) (aFit : a + 1 < 2 ^ w)
    (c96 : m (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a)))
    (c97 : m (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w n)))
    (c129 : m (BitVec.ofNat w 129) = some (.word (BitVec.ofNat w S)))
    (hdrLo : m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)))
    (hdrHi : m (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w hi))) :
    MemSpec nodeDownOwnPrep m fun k m' ↦
      m' (BitVec.ofNat w 0) = some (.word (BitVec.ofNat w n)) ∧
      m' (BitVec.ofNat w (0 + 1)) = some (.word (BitVec.ofNat w recBase)) ∧
      m' (BitVec.ofNat w (0 + 8)) = some (.word (BitVec.ofNat w S)) ∧
      m' (BitVec.ofNat w (0 + 10)) = some (.word (BitVec.ofNat w lo)) ∧
      m' (BitVec.ofNat w (0 + 11)) = some (.word (BitVec.ofNat w hi)) ∧
      m' (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)) ∧
      m' (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w hi)) ∧
      Keeps 12 104 106 m m' ∧ k = 34 := by
  unfold nodeDownOwnPrep
  mstep derefWordCell_spec (off := 0) (v := BitVec.ofNat w lo) c96 (by simpa using hdrLo)
  mstep derefWordCell_spec (off := 1) (p := a) (v := BitVec.ofNat w hi) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w n) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w recBase) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w S) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w lo) (by cell_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w hi) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, ?_, rfl⟩
  repeat' (first
    | exact Keeps.refl _ _ _ _
    | refine Keeps.update ?_ (by omega) (by omega))

private theorem nodeDownOwnMid_spec {w cnt a t : ℕ} {m : Mem w}
    (wide : 256 < 2 ^ w)
    (c9 : m (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w cnt)))
    (c96 : m (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a)))
    (c101 : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w t))) :
    MemSpec nodeDownOwnMid m fun k m' ↦
      m' (BitVec.ofNat w 128) = some (.word (BitVec.ofNat w cnt)) ∧
      m' (BitVec.ofNat w (128 + 7)) = some (.word (BitVec.ofNat w (a + 4))) ∧
      m' (BitVec.ofNat w (128 + 8)) = some (.word (BitVec.ofNat w t)) ∧
      (∀ x, x < 2 ^ w → x ≠ 128 → x ≠ 135 → x ≠ 136 →
        m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧ k = 14 := by
  unfold nodeDownOwnMid
  mstep copyWordCell_spec c9
  mstep addConstCell_spec (k := 4) (a := a) (by cell_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w t) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, ?_, rfl⟩
  intro x fx h1 h2 h3
  simp (disch := omega) only [cellUpdate_other]

private theorem nodeDownChi_spec {w lo len width d : ℕ} {m : Mem w}
    (dw : d * width ≤ len) (hiFit : lo + len + width < 2 ^ w) (wide : 256 < 2 ^ w)
    (c109 : m (BitVec.ofNat w 109) = some (.word (BitVec.ofNat w (lo + d * width))))
    (c100 : m (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w width)))
    (c105 : m (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len)))) :
    MemSpec nodeDownChi m fun k m' ↦
      m' (BitVec.ofNat w 110) =
        some (.word (BitVec.ofNat w (nodeDownChildBlock lo len width d).2)) ∧
      m' (BitVec.ofNat w 111) = some (.word (BitVec.ofNat w (lo + d * width + width))) ∧
      Keeps 0 110 113 m m' ∧ k ≤ 23 := by
  unfold nodeDownChi
  mstep bumpCell_spec (mult := 1) c109 c100
  mstep routeLtCells_spec (a := lo + d * width + width) (b := lo + len) (by cell_read)
    (by cell_read) (by omega) (by omega)
  by_cases hlt : lo + d * width + width < lo + len
  · have hv : (nodeDownChildBlock lo len width d).2 = lo + d * width + width := by
      simp only [nodeDownChildBlock]; omega
    simp only [hlt, ↓reduceIte]
    refine MemSpec.iteCell_nonzero (v := 1) (by cell_read) (one_ne_zero_word (by omega)) ?_
      (by omega)
    mlast copyWordCell_spec (v := BitVec.ofNat w (lo + d * width + 1 * width)) (by cell_read)
    refine ⟨?_, by cell_read, ?_, by omega⟩
    · rw [hv]; cell_read
    · repeat' (first
        | exact Keeps.refl _ _ _ _
        | refine Keeps.update ?_ (by omega) (by omega))
  · have hv : (nodeDownChildBlock lo len width d).2 = lo + len := by
      simp only [nodeDownChildBlock]; omega
    simp only [hlt, ↓reduceIte]
    refine MemSpec.iteCell_zero (by cell_read) ?_ (by omega)
    mlast copyWordCell_spec (v := BitVec.ofNat w (lo + len)) (by cell_read)
    refine ⟨?_, by cell_read, ?_, by omega⟩
    · rw [hv]; cell_read
    · repeat' (first
        | exact Keeps.refl _ _ _ _
        | refine Keeps.update ?_ (by omega) (by omega))

private theorem nodeDownRows_spec {w recBase n rtc kbc vbc clo chi lo hi : ℕ} {m : Mem w}
    (low : 256 ≤ kbc) (order : kbc + 1 < vbc) (vbFit : vbc < 2 ^ w)
    (c97 : m (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w n)))
    (c102 : m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rtc)))
    (c103 : m (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w kbc)))
    (c104 : m (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)))
    (c105 : m (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w hi)))
    (c109 : m (BitVec.ofNat w 109) = some (.word (BitVec.ofNat w clo)))
    (c110 : m (BitVec.ofNat w 110) = some (.word (BitVec.ofNat w chi)))
    (c113 : m (BitVec.ofNat w 113) = some (.word (BitVec.ofNat w vbc))) :
    MemSpec nodeDownRows m fun k m' ↦
      m' (BitVec.ofNat w kbc) = some (.word (BitVec.ofNat w clo)) ∧
      m' (BitVec.ofNat w (kbc + 1)) = some (.word (BitVec.ofNat w chi)) ∧
      m' (BitVec.ofNat w vbc) = some (.word (BitVec.ofNat w kbc)) ∧
      m' (BitVec.ofNat w 0) = some (.word (BitVec.ofNat w n)) ∧
      m' (BitVec.ofNat w (0 + 1)) = some (.word (BitVec.ofNat w recBase)) ∧
      m' (BitVec.ofNat w (0 + 9)) = some (.word (BitVec.ofNat w rtc)) ∧
      m' (BitVec.ofNat w (0 + 11)) = some (.word (BitVec.ofNat w lo)) ∧
      m' (BitVec.ofNat w (0 + 12)) = some (.word (BitVec.ofNat w hi)) ∧
      m' (BitVec.ofNat w (0 + 13)) = some (.word (BitVec.ofNat w clo)) ∧
      m' (BitVec.ofNat w (0 + 14)) = some (.word (BitVec.ofNat w chi)) ∧
      (∀ x, x < 2 ^ w → 15 ≤ x → x ≠ kbc → x ≠ kbc + 1 → x ≠ vbc →
        m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧ k = 49 := by
  unfold nodeDownRows
  mstep storeWordDeref_spec (off := 0) (p := kbc) c109 c103
  mstep storeWordDeref_spec (off := 1) (p := kbc) (v := BitVec.ofNat w chi) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := vbc) (v := BitVec.ofNat w kbc) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w n) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w recBase) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w rtc) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w lo) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w hi) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w clo) (by cell_read)
  mlast copyWordCell_spec (v := BitVec.ofNat w chi) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, ?_, rfl⟩
  intro x fx h15 h1 h2 h3
  simp (disch := omega) only [cellUpdate_other]

private theorem nodeDownAfter_spec {w kbc out nk lev vbc top tmp i : ℕ} {m : Mem w}
    (low : 256 ≤ kbc) (kbFit : kbc + 13 < 2 ^ w)
    (c102 : m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w out)))
    (c10 : m (BitVec.ofNat w 10) = some (.word (BitVec.ofNat w nk)))
    (c107 : m (BitVec.ofNat w 107) = some (.word (BitVec.ofNat w lev)))
    (c103 : m (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w kbc)))
    (c9 : m (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w top)))
    (c113 : m (BitVec.ofNat w 113) = some (.word (BitVec.ofNat w vbc)))
    (c111 : m (BitVec.ofNat w 111) = some (.word (BitVec.ofNat w tmp)))
    (c108 : m (BitVec.ofNat w 108) = some (.word (BitVec.ofNat w (i + 1)))) :
    MemSpec nodeDownAfter m fun k m' ↦
      m' (BitVec.ofNat w (kbc + 7)) = some (.word (BitVec.ofNat w out)) ∧
      m' (BitVec.ofNat w (kbc + 8)) = some (.word (BitVec.ofNat w nk)) ∧
      m' (BitVec.ofNat w (kbc + 9)) = some (.word (BitVec.ofNat w lev)) ∧
      m' (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w top)) ∧
      m' (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w (kbc + 13))) ∧
      m' (BitVec.ofNat w 113) = some (.word (BitVec.ofNat w (vbc + 1))) ∧
      m' (BitVec.ofNat w 109) = some (.word (BitVec.ofNat w tmp)) ∧
      m' (BitVec.ofNat w 108) = some (.word (BitVec.ofNat w i)) ∧
      (∀ x, x < 2 ^ w → x ≠ kbc + 7 → x ≠ kbc + 8 → x ≠ kbc + 9 → x ≠ 102 → x ≠ 103 →
        x ≠ 113 → x ≠ 109 → x ≠ 108 → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧
      k = 47 := by
  unfold nodeDownAfter
  mstep storeWordDeref_spec (off := 7) (p := kbc) c102 c103
  mstep storeWordDeref_spec (off := 8) (p := kbc) (v := BitVec.ofNat w nk) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 9) (p := kbc) (v := BitVec.ofNat w lev) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w top) (by cell_read)
  mstep addConstCell_spec (k := 13) (a := kbc) (by cell_read)
  mstep addConstCell_spec (k := 1) (a := vbc) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w tmp) (by cell_read)
  mlast subConstCell_spec (k := 1) (a := i + 1) (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read [Nat.add_sub_cancel], ?_, rfl⟩
  intro x fx h1 h2 h3 h4 h5 h6 h7 h8
  simp (disch := omega) only [cellUpdate_other]

@[reducible] private def NdInv {w : ℕ} {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (recs : List A) (lo len width lev kb vb rt L : ℕ) (m₀ : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  ∃ d, d + i = L ∧
    m (BitVec.ofNat w 108) = some (.word (BitVec.ofNat w i)) ∧
    m (BitVec.ofNat w 109) = some (.word (BitVec.ofNat w (lo + d * width))) ∧
    m (BitVec.ofNat w 113) = some (.word (BitVec.ofNat w (vb + d))) ∧
    m (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w (kb + 13 * d))) ∧
    m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w
      (rt + 4 * nodeDownOffset start stop recs lo len width d))) ∧
    NodeDownChildren m start stop center recs lo len width lev kb vb rt d ∧
    Same 15 102 m₀ m ∧ Same 104 108 m₀ m ∧ Keeps 114 rt (vb + d) m₀ m ∧
    Same (rt + 4 * nodeDownOffset start stop recs lo len width d) kb m₀ m ∧
    Same (kb + 13 * d) vb m₀ m

private theorem nodeDownChild_step {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {recBase lo len width lev kb vb rt L i : ℕ}
    {m₀ m₁ : Mem w}
    (widthPos : 0 < width) (lenPos : 0 < len) (hL : L = (len - 1) / width + 1)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ rt)
    (routeBelow : rt + 4 * nodeDownOffset start stop recs lo len width L ≤ kb)
    (kidsBelow : kb + 13 * L ≤ vb) (ptrFit : vb + L < 2 ^ w)
    (routeFit : kb + 4 * recs.length < 2 ^ w) (hiFit : lo + len + width < 2 ^ w)
    (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (c97 : m₀ (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m₀ (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w recs.length)))
    (c100 : m₀ (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w width)))
    (c104 : m₀ (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)))
    (c105 : m₀ (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len))))
    (c107 : m₀ (BitVec.ofNat w 107) = some (.word (BitVec.ofNat w lev)))
    (records : CacheRecordWords m₀ start stop center recBase recs)
    (inv : NdInv start stop center recs lo len width lev kb vb rt L m₀ (i + 1) m₁) :
    MemSpec nodeDownChild m₁ fun k m' ↦
      NdInv start stop center recs lo len width lev kb vb rt L m₀ i m' ∧
        k ≤ 145 * recs.length + 140 := by
  obtain ⟨d, hd, c108, c109, c113, c103, c102, rows, sLow, sMid, keep, sRoute, sKids⟩ := inv
  have dL : d < L := by omega
  have dw : d * width < len := nodeDown_mul_lt lenPos (by omega)
  have offS := nodeDownOffset_succ start stop recs lo len width d
  have offM := nodeDownOffset_mono start stop recs lo len width (show d + 1 ≤ L by omega)
  have lenLe := nodeDownChildList_length_le start stop recs lo len width d
  have hmul : (d + 1) * width = d * width + width := by ring
  have e97 : m₁ (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)) :=
    (sLow.read (by omega) (by omega) (by omega)).trans c97
  have e98 : m₁ (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w recs.length)) :=
    (sLow.read (by omega) (by omega) (by omega)).trans c98
  have e100 : m₁ (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w width)) :=
    (sLow.read (by omega) (by omega) (by omega)).trans c100
  have e104 : m₁ (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)) :=
    (sMid.read (by omega) (by omega) (by omega)).trans c104
  have e105 : m₁ (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len))) :=
    (sMid.read (by omega) (by omega) (by omega)).trans c105
  have e107 : m₁ (BitVec.ofNat w 107) = some (.word (BitVec.ofNat w lev)) :=
    (sMid.read (by omega) (by omega) (by omega)).trans c107
  have recs₁ : CacheRecordWords m₁ start stop center recBase recs :=
    CacheRecordWords.of_same (keep.same (by omega) (Or.inl (by omega))) (by omega) records
  unfold nodeDownChild
  refine MemSpec.bind (nodeDownChi_spec dw.le hiFit (by omega) c109 e100 e105) ?_
  rintro k₁ m₂ ⟨c110, c111, keep2, hk1⟩
  have r2 : ∀ x, x < 2 ^ w → (x < 110 ∨ 113 ≤ x) →
      m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) :=
    fun x fx hx ↦ keep2.read fx (Nat.zero_le _) hx
  refine MemSpec.bind (nodeDownRows_spec (kbc := kb + 13 * d) (vbc := vb + d) (by omega)
    (by omega) (by omega)
    ((r2 _ (by omega) (by omega)).trans e97) ((r2 _ (by omega) (by omega)).trans e98)
    ((r2 _ (by omega) (by omega)).trans c102) ((r2 _ (by omega) (by omega)).trans c103)
    ((r2 _ (by omega) (by omega)).trans e104) ((r2 _ (by omega) (by omega)).trans e105)
    ((r2 _ (by omega) (by omega)).trans c109) c110
    ((r2 _ (by omega) (by omega)).trans c113)) ?_
  rintro k₂ m₃ ⟨h0, h1, hv, q0, q1, q9, q11, q12, q13, q14, fr3, rfl⟩
  refine MemSpec.bind (cacheRouteScan_spec (C := 0) (base := recBase)
    (out := rt + 4 * nodeDownOffset start stop recs lo len width d) (parent := (lo, lo + len))
    (child := nodeDownChildBlock lo len width d) (recs := recs) (center := center)
    (by omega) (by omega) (by omega) (show lo < 2 ^ w by omega)
    (show lo + len < 2 ^ w by omega) (show lo + d * width < 2 ^ w by omega)
    (show lo + d * width + min width (len - d * width) < 2 ^ w by omega)
    recFits q0 q1 q9 q11 q12 q13 q14
    (CacheRecordWords.of_same (fun x fx lx ux ↦
      (fr3 x fx (by omega) (by omega) (by omega) (by omega)).trans (r2 x fx (by omega)))
      (by omega) recs₁)) ?_
  rintro k₃ m₄ ⟨out4, c9, c10, -, -, -, -, keep4, -, hk3⟩
  rw [nodeDownChildList_eq] at out4 c9 c10 keep4
  have r4 : ∀ x, x < 2 ^ w → 15 ≤ x →
      (x < rt + 4 * nodeDownOffset start stop recs lo len width d ∨
        rt + 4 * nodeDownOffset start stop recs lo len width d +
          4 * (nodeDownChildList start stop recs lo len width d).length ≤ x) →
      m₄ (BitVec.ofNat w x) = m₃ (BitVec.ofNat w x) :=
    fun x fx lx hx ↦ keep4.read fx (by omega) hx
  have g102 : m₄ (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w
      (rt + 4 * nodeDownOffset start stop recs lo len width d))) :=
    (r4 _ (by omega) (by omega) (Or.inl (by omega))).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((r2 _ (by omega) (by omega)).trans c102))
  have g103 : m₄ (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w (kb + 13 * d))) :=
    (r4 _ (by omega) (by omega) (Or.inl (by omega))).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((r2 _ (by omega) (by omega)).trans c103))
  have g107 : m₄ (BitVec.ofNat w 107) = some (.word (BitVec.ofNat w lev)) :=
    (r4 _ (by omega) (by omega) (Or.inl (by omega))).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((r2 _ (by omega) (by omega)).trans e107))
  have g113 : m₄ (BitVec.ofNat w 113) = some (.word (BitVec.ofNat w (vb + d))) :=
    (r4 _ (by omega) (by omega) (Or.inl (by omega))).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((r2 _ (by omega) (by omega)).trans c113))
  have g111 : m₄ (BitVec.ofNat w 111) = some (.word (BitVec.ofNat w (lo + d * width + width))) :=
    (r4 _ (by omega) (by omega) (Or.inl (by omega))).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans c111)
  have g108 : m₄ (BitVec.ofNat w 108) = some (.word (BitVec.ofNat w (i + 1))) :=
    (r4 _ (by omega) (by omega) (Or.inl (by omega))).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((r2 _ (by omega) (by omega)).trans c108))
  refine MemSpec.mono (nodeDownAfter_spec (kbc := kb + 13 * d) (vbc := vb + d) (i := i)
    (by omega) (by omega) g102 c10 g107 g103 c9 g113 g111 g108) ?_
  rintro k₄ m' ⟨a7, a8, a9, a102, a103, a113, a109, a108, fr5, rfl⟩
  have frame : ∀ x, x < 2 ^ w → 15 ≤ x → x ≠ 102 → x ≠ 103 → (x < 108 ∨ 114 ≤ x) →
      (x < rt + 4 * nodeDownOffset start stop recs lo len width d ∨
        rt + 4 * nodeDownOffset start stop recs lo len width d +
          4 * (nodeDownChildList start stop recs lo len width d).length ≤ x) →
      (x < kb + 13 * d ∨ kb + 13 * d + 13 ≤ x) → x ≠ vb + d →
      m' (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := by
    intro x fx h15 h102 h103 hmid hout hkid hvb
    rw [fr5 x fx (by omega) (by omega) (by omega) h102 h103 (by omega) (by omega) (by omega),
      r4 x fx h15 hout, fr3 x fx h15 (by omega) (by omega) hvb, r2 x fx (by omega)]
  refine ⟨⟨d + 1, by omega, a108, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · exact word_cell_congr a109 (by omega)
  · exact word_cell_congr a113 (by omega)
  · exact word_cell_congr a103 (by omega)
  · exact word_cell_congr a102 (by omega)
  · refine NodeDownChildren.snoc (rows.of_same ?_ ?_ ?_ (by omega) (by omega) (by omega))
      ?_ ?_ a7 a8 a9 ?_ ?_
    · exact fun x fx lx ux ↦
        frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact fun x fx lx ux ↦
        frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact fun x fx lx ux ↦
        frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact (fr5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans ((r4 _ (by omega) (by omega) (Or.inr (by omega))).trans h0)
    · exact (fr5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans ((r4 _ (by omega) (by omega) (Or.inr (by omega))).trans h1)
    · exact (fr5 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)).trans ((r4 _ (by omega) (by omega) (Or.inr (by omega))).trans hv)
    · exact CacheRecordWords.of_same (fun x fx lx ux ↦ fr5 x fx (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)) (by omega) out4
  · exact sLow.trans fun x fx lx ux ↦
      frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact sMid.trans fun x fx lx ux ↦
      frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun x fx cx wx ↦ (frame x fx (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)).trans (keep x fx cx (by omega))
  · exact (sRoute.mono (by omega) le_rfl).trans fun x fx lx ux ↦
      frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (sKids.mono (by omega) le_rfl).trans fun x fx lx ux ↦
      frame x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem nodeDownLoop_spec {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {recBase lo len width lev kb vb rt L : ℕ}
    {m₀ : Mem w}
    (widthPos : 0 < width) (lenPos : 0 < len) (hL : L = (len - 1) / width + 1)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ rt)
    (routeBelow : rt + 4 * nodeDownOffset start stop recs lo len width L ≤ kb)
    (kidsBelow : kb + 13 * L ≤ vb) (ptrFit : vb + L < 2 ^ w)
    (routeFit : kb + 4 * recs.length < 2 ^ w) (hiFit : lo + len + width < 2 ^ w)
    (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (c97 : m₀ (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m₀ (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w recs.length)))
    (c100 : m₀ (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w width)))
    (c102 : m₀ (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rt)))
    (c103 : m₀ (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w kb)))
    (c104 : m₀ (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)))
    (c105 : m₀ (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len))))
    (c107 : m₀ (BitVec.ofNat w 107) = some (.word (BitVec.ofNat w lev)))
    (c108 : m₀ (BitVec.ofNat w 108) = some (.word (BitVec.ofNat w L)))
    (c109 : m₀ (BitVec.ofNat w 109) = some (.word (BitVec.ofNat w lo)))
    (c113 : m₀ (BitVec.ofNat w 113) = some (.word (BitVec.ofNat w vb)))
    (records : CacheRecordWords m₀ start stop center recBase recs) :
    MemSpec (whileCell 108 nodeDownChild) m₀ fun k m' ↦
      NdInv start stop center recs lo len width lev kb vb rt L m₀ 0 m' ∧
        k ≤ (145 * recs.length + 144) * L + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 145 * recs.length + 140)
    (NdInv start stop center recs lo len width lev kb vb rt L m₀) (by omega) ?_ ?_ (N := L) ?_) ?_
  · rintro i m ⟨d, hd, c, -⟩
    exact ⟨by omega, c⟩
  · intro i m hinv
    exact nodeDownChild_step widthPos lenPos hL recLow recBelow routeBelow kidsBelow ptrFit
      routeFit hiFit recFits c97 c98 c100 c104 c105 c107 records hinv
  · refine ⟨0, by omega, c108, ?_, ?_, ?_, ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
      Same.refl _ _ _, Same.refl _ _ _, Keeps.refl _ _ _ _, Same.refl _ _ _, Same.refl _ _ _⟩
    · exact word_cell_congr c109 (by simp)
    · exact word_cell_congr c113 (by simp)
    · exact word_cell_congr c103 (by simp)
    · exact word_cell_congr c102 (by simp [nodeDownOffset_zero])
  · rintro k m' ⟨hinv, hk⟩
    have : (145 * recs.length + 140 + 4) * L = (145 * recs.length + 144) * L := by ring
    exact ⟨hinv, by omega⟩

private theorem nodeDownChildren_spec {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {a recBase level width vb rt kb lo len : ℕ}
    {m : Mem w}
    (lenPos : 0 < len) (widthPos : 0 < width)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ rt)
    (routeBelow : rt + 4 * nodeDownOffset start stop recs lo len width
      (nodeDownCount level len width) ≤ a)
    (kidsAbove : a + 13 ≤ kb) (kidsBelow : kb + 13 * nodeDownCount level len width ≤ vb)
    (ptrFit : vb + nodeDownCount level len width < 2 ^ w)
    (routeFit : kb + 4 * recs.length < 2 ^ w) (hiFit : lo + len + width < 2 ^ w)
    (levelFit : level < 2 ^ w) (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (c96 : m (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a)))
    (c97 : m (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w recs.length)))
    (c99 : m (BitVec.ofNat w 99) = some (.word (BitVec.ofNat w level)))
    (c100 : m (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w width)))
    (c101 : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w vb)))
    (c102 : m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rt)))
    (c103 : m (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w kb)))
    (c104 : m (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)))
    (c105 : m (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len))))
    (records : CacheRecordWords m start stop center recBase recs) :
    MemSpec (iteCell 99 nodeDownLeaf nodeDownBranch) m fun k m' ↦
      m' (BitVec.ofNat w (a + 2)) =
        some (.word (BitVec.ofNat w (nodeDownCount level len width))) ∧
      m' (BitVec.ofNat w (a + 3)) = some (.word (BitVec.ofNat w vb)) ∧
      m' (BitVec.ofNat w 101) =
        some (.word (BitVec.ofNat w (vb + nodeDownCount level len width))) ∧
      m' (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w
        (rt + 4 * nodeDownOffset start stop recs lo len width (nodeDownCount level len width)))) ∧
      m' (BitVec.ofNat w 103) =
        some (.word (BitVec.ofNat w (kb + 13 * nodeDownCount level len width))) ∧
      NodeDownChildren m' start stop center recs lo len width (level - 1) kb vb rt
        (nodeDownCount level len width) ∧
      Same 15 101 m m' ∧ Keeps 114 rt (vb + nodeDownCount level len width) m m' ∧
      Same (rt + 4 * nodeDownOffset start stop recs lo len width
        (nodeDownCount level len width)) (a + 2) m m' ∧
      Same (a + 4) kb m m' ∧ Same (kb + 13 * nodeDownCount level len width) vb m m' ∧
      k ≤ 145 * (recs.length * nodeDownCount level len width) +
        144 * nodeDownCount level len width + 75 := by
  have wide : 256 < 2 ^ w := by omega
  by_cases hlev : level = 0
  · subst hlev
    have hL : nodeDownCount 0 len width = 0 := nodeDownCount_zero len width
    rw [hL] at ptrFit kidsBelow routeBelow ⊢
    rw [nodeDownOffset_zero] at routeBelow ⊢
    refine MemSpec.iteCell_zero (by exact c99) ?_ (by omega)
    unfold nodeDownLeaf
    mstep storeConstCell_spec (k := 0) (dst := 106)
    mstep storeWordDeref_spec (off := 2) (p := a) (v := BitVec.ofNat w 0) (by cell_read)
      (by cell_read)
    mlast storeWordDeref_spec (off := 3) (p := a) (v := BitVec.ofNat w vb) (by cell_read)
      (by cell_read)
    refine ⟨by cell_read, by cell_read, by cell_read, ?_, ?_,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), ?_, ?_, ?_, ?_, ?_, by omega⟩
    · simp only [mul_zero, add_zero]; cell_read
    · simp only [mul_zero, add_zero]; cell_read
    · repeat' (first
        | exact Same.refl _ _ _
        | refine Same.update ?_ (by omega) (by omega))
    · repeat' (first
        | exact Keeps.refl _ _ _ _
        | refine Keeps.update ?_ (by omega) (by omega))
    · repeat' (first
        | exact Same.refl _ _ _
        | refine Same.update ?_ (by omega) (by omega))
    · repeat' (first
        | exact Same.refl _ _ _
        | refine Same.update ?_ (by omega) (by omega))
    · repeat' (first
        | exact Same.refl _ _ _
        | refine Same.update ?_ (by omega) (by omega))
  · have hL : nodeDownCount level len width = (len - 1) / width + 1 := by
      simp [nodeDownCount, hlev]
    obtain ⟨L, hL'⟩ : ∃ L, (len - 1) / width + 1 = L := ⟨_, rfl⟩
    rw [hL, hL'] at ptrFit kidsBelow routeBelow ⊢
    have Lle : L ≤ len := by
      rw [← hL']
      have := Nat.div_le_self (len - 1) width
      omega
    refine MemSpec.iteCell_nonzero c99 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hlev) levelFit) ?_
      (by omega)
    unfold nodeDownBranch
    mstep subCells_spec (a := lo + len) (b := lo) (by cell_read) (by cell_read)
    mstep subConstCell_spec (k := 1) (a := len) (by cell_read [Nat.add_sub_cancel_left])
    mstep ndDivCells_spec (a := len - 1) (b := width) (by cell_read) (by cell_read) (by omega)
      widthPos (by omega)
    mstep addConstCell_spec (k := 1) (a := (len - 1) / width) (by cell_read)
    mstep storeWordDeref_spec (off := 2) (p := a) (v := BitVec.ofNat w L) (by cell_read [hL'])
      (by cell_read)
    mstep storeWordDeref_spec (off := 3) (p := a) (v := BitVec.ofNat w vb) (by cell_read)
      (by cell_read)
    mstep copyWordCell_spec (v := BitVec.ofNat w vb) (by cell_read)
    mstep bumpCell_spec (mult := 1) (a := vb) (b := L) (by cell_read) (by cell_read [hL'])
    mstep copyWordCell_spec (v := BitVec.ofNat w L) (by cell_read [hL'])
    mstep copyWordCell_spec (v := BitVec.ofNat w lo) (by cell_read)
    mstep subConstCell_spec (k := 1) (a := level) (by cell_read)
    refine MemSpec.mono (nodeDownLoop_spec (L := L) (lev := level - 1) (kb := kb) (vb := vb)
      (rt := rt) widthPos lenPos hL'.symm recLow recBelow (by omega) kidsBelow ptrFit routeFit
      hiFit recFits (by cell_read) (by cell_read) (by cell_read) (by cell_read)
      (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
      (by cell_read)
      (CacheRecordWords.of_same (fun x fx lx ux ↦ by simp (disch := omega) only [cellUpdate_other])
        (by omega) records)) ?_
    rintro k m' ⟨⟨d, hd, -, -, c113', c103', c102', rows, sLow, sMid, keep, sRoute, sKids⟩, hk⟩
    obtain rfl : L = d := by omega
    refine ⟨?_, ?_, ?_, c102', c103', rows, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sRoute.read (by omega) (by omega) (by omega)]; cell_read
    · rw [sRoute.read (by omega) (by omega) (by omega)]; cell_read
    · rw [sLow.read (by omega) (by omega) (by omega)]; cell_read
    · exact fun x fx lx ux ↦ (sLow x fx (by omega) (by omega)).trans
        (by simp (disch := omega) only [cellUpdate_other])
    · exact fun x fx cx wx ↦ (keep x fx cx wx).trans
        (by simp (disch := omega) only [cellUpdate_other])
    · exact fun x fx lx ux ↦ (sRoute x fx (by omega) (by omega)).trans
        (by simp (disch := omega) only [cellUpdate_other])
    · exact fun x fx lx ux ↦ (sRoute x fx (by omega) (by omega)).trans
        (by simp (disch := omega) only [cellUpdate_other])
    · exact fun x fx lx ux ↦ (sKids x fx (by omega) (by omega)).trans
        (by simp (disch := omega) only [cellUpdate_other])
    · have : (145 * recs.length + 144) * L = 145 * (recs.length * L) + 144 * L := by ring
      omega

private theorem nodeDownOwn_spec {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {a recBase t lo len S Lbase base D N : ℕ}
    {left R right : ℝ} {m : Mem w}
    (hD : Nat.clog 2 (wholeBlockList recs start stop (lo, lo + len)).length = D)
    (hN : 2 ^ D = N) (positive : left < right)
    (full : ∀ x ∈ recs, ∀ y ∈ Icc left right, 0 ≤ R - (y - (center x).1) ^ 2)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (srcAbove : base + D * (9 * N) + 3 * N ≤ S)
    (srcBelow : S + 2 * recs.length ≤ a) (descBelow : a + 7 ≤ t)
    (fits : t + 3 * recs.length < 2 ^ w) (hiFit : lo + len < 2 ^ w)
    (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (c96 : m (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a)))
    (c97 : m (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase)))
    (c98 : m (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w recs.length)))
    (c101 : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w t)))
    (c129 : m (BitVec.ofNat w 129) = some (.word (BitVec.ofNat w S)))
    (c130 : m (BitVec.ofNat w 130) = some (.word (BitVec.ofNat w Lbase)))
    (c131 : m (BitVec.ofNat w 131) = some (.word (BitVec.ofNat w base)))
    (c132 : m (BitVec.ofNat w 132) = some (.real left))
    (c133 : m (BitVec.ofNat w 133) = some (.real R))
    (c134 : m (BitVec.ofNat w 134) = some (.real right))
    (hdrLo : m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)))
    (hdrHi : m (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w (lo + len))))
    (records : CacheRecordWords m start stop center recBase recs) :
    MemSpec nodeDownOwn m fun k m' ↦
      RankArcPackedFieldMemory (a + 4) t
        (t + arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len))
        (nodeDownOwnField start stop center recs R left right lo len) m' ∧
      arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len) ≤
        (wholeBlockList recs start stop (lo, lo + len)).length ∧
      m' (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w (t + 3 *
        arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len)))) ∧
      m' (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)) ∧
      m' (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len))) ∧
      Same 96 101 m m' ∧ Same 102 104 m m' ∧ Same 129 135 m m' ∧
      Keeps 150 Lbase (t + 3 *
        arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len)) m m' ∧
      Same (S + 2 * (wholeBlockList recs start stop (lo, lo + len)).length) (a + 4) m m' ∧
      Same (a + 7) t m m' ∧
      k ≤ 98 * recs.length +
        750 * (((wholeBlockList recs start stop (lo, lo + len)).length + 1) * (D + 1)) + 58 := by
  have wide : 256 < 2 ^ w := by omega
  have hmn : (wholeBlockList recs start stop (lo, lo + len)).length ≤ recs.length :=
    List.length_filter_le _ _
  have hlen : ((wholeBlockList recs start stop (lo, lo + len)).map center).length =
      (wholeBlockList recs start stop (lo, lo + len)).length := List.length_map _
  unfold nodeDownOwn
  refine MemSpec.bind (nodeDownOwnPrep_spec (hi := lo + len) wide (by omega) (by omega) c96 c97 c98
    c129 hdrLo hdrHi) ?_
  rintro k₁ m₁ ⟨p0, p1, p8, p10, p11, p104, p105, keep1, rfl⟩
  refine MemSpec.bind (cacheOwnScan_spec (C := 0) (base := recBase) (S := S) (recs := recs)
    (block := (lo, lo + len)) (center := center) (by omega) (by omega) (by omega)
    (show lo < 2 ^ w by omega) (show lo + len < 2 ^ w by omega) recFits p0 p1 p8 p10 p11
    (CacheRecordWords.of_same (keep1.same (by omega) (Or.inr (by omega))) (by omega) records)) ?_
  rintro k₂ m₂ ⟨src, -, c9, -, -, keep2, -, hk2⟩
  have b1 : ∀ x, x < 2 ^ w → 12 ≤ x → (x < 104 ∨ 106 ≤ x) →
      (x < S ∨ S + 2 * (wholeBlockList recs start stop (lo, lo + len)).length ≤ x) →
      m₂ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x fx h12 h104 hS ↦ (keep2.read fx (by omega) hS).trans (keep1.read fx h12 h104)
  refine MemSpec.bind (nodeDownOwnMid_spec (a := a) (t := t) wide c9
    ((b1 _ (by omega) (by omega) (by omega) (by omega)).trans c96)
    ((b1 _ (by omega) (by omega) (by omega) (by omega)).trans c101)) ?_
  rintro k₃ m₃ ⟨q128, q135, q136, fr3, rfl⟩
  have b3 : ∀ x, x < 2 ^ w → 12 ≤ x → (x < 104 ∨ 106 ≤ x) →
      (x < S ∨ S + 2 * (wholeBlockList recs start stop (lo, lo + len)).length ≤ x) →
      x ≠ 128 → x ≠ 135 → x ≠ 136 → m₃ (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x fx h12 h104 hS h1 h2 h3 ↦ (fr3 x fx h1 h2 h3).trans (b1 x fx h12 h104 hS)
  have fullC : ∀ c ∈ (wholeBlockList recs start stop (lo, lo + len)).map center,
      ∀ y ∈ Icc left right, 0 ≤ R - (y - c.1) ^ 2 := by
    intro c hc y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    simp only [wholeBlockList, List.mem_filter] at hx
    exact full x hx.1 y hy
  refine MemSpec.bind (cacheOwn74_spec (O := 128) (S := S) (Lbase := Lbase) (base := base)
    (p := a + 4) (dE := t) (lo := left) (R := R) (hi := right)
    (centers := (wholeBlockList recs start stop (lo, lo + len)).map center)
    (by rw [hlen]; exact hD) hN positive fullC (by norm_num) (by omega) lensBelow srcAbove
    (by omega) (by omega) (by omega)
    ⟨by rw [hlen]; exact q128,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c129,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c130,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c131,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c132,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c133,
      (b3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans c134,
      q135, q136⟩
    (SrcCenters.of_same_two (fun x fx lx ux ↦ fr3 x fx (by omega) (by omega) (by omega))
      (by omega) src)) ?_
  rintro k₄ m₄ ⟨packed, c137, hK, keep4, same4, sameS4, sameT4, hk4⟩
  have hown : ownArcFieldList ((wholeBlockList recs start stop (lo, lo + len)).map center)
      R left right = nodeDownOwnField start stop center recs R left right lo len := rfl
  rw [hown] at packed c137 hK keep4
  rw [hlen] at hK hk4
  have r104 : m₄ (BitVec.ofNat w 104) = some (.word (BitVec.ofNat w lo)) :=
    (same4.read (by omega) (by omega) (by omega)).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega)).trans
        ((keep2.read (by omega) (by omega) (Or.inl (by omega))).trans p104))
  have r105 : m₄ (BitVec.ofNat w 105) = some (.word (BitVec.ofNat w (lo + len))) :=
    (same4.read (by omega) (by omega) (by omega)).trans
      ((fr3 _ (by omega) (by omega) (by omega) (by omega)).trans
        ((keep2.read (by omega) (by omega) (Or.inl (by omega))).trans p105))
  mlast copyWordCell_spec (src := 137) (dst := 101) c137
  refine ⟨RankArcPackedFieldMemory.of_same packed
      (Same.update (Same.refl _ _ _) (by omega) (by omega))
      (Same.update (Same.refl _ _ _) (by omega) (by omega))
      (Same.update (Same.refl _ _ _) (by omega) (by omega)),
    hK, by cell_read, by cell_read, by cell_read, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · exact fun x fx lx ux ↦ (cellUpdate_other _ _ fx (by omega) (by omega)).trans
      ((same4.read fx (by omega) (by omega)).trans
        (b3 x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact fun x fx lx ux ↦ (cellUpdate_other _ _ fx (by omega) (by omega)).trans
      ((same4.read fx (by omega) (by omega)).trans
        (b3 x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact fun x fx lx ux ↦ (cellUpdate_other _ _ fx (by omega) (by omega)).trans
      ((same4.read fx (by omega) (by omega)).trans
        (b3 x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact fun x fx cx wx ↦ (cellUpdate_other _ _ fx (by omega) (by omega)).trans
      ((keep4.read fx (by omega) wx).trans
        (b3 x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact fun x fx lx ux ↦ (cellUpdate_other _ _ fx (by omega) (by omega)).trans
      ((sameS4.read fx (by omega) (by omega)).trans
        (b3 x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  · exact fun x fx lx ux ↦ (cellUpdate_other _ _ fx (by omega) (by omega)).trans
      ((sameT4.read fx (by omega) (by omega)).trans
        (b3 x fx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))

public structure NodeDownCells {w : ℕ} (m : Mem w) (a recBase count level width t rt kb S Lbase
    base : ℕ) (left R right : ℝ) : Prop where
  hdrCell : m (BitVec.ofNat w 96) = some (.word (BitVec.ofNat w a))
  recCell : m (BitVec.ofNat w 97) = some (.word (BitVec.ofNat w recBase))
  countCell : m (BitVec.ofNat w 98) = some (.word (BitVec.ofNat w count))
  levelCell : m (BitVec.ofNat w 99) = some (.word (BitVec.ofNat w level))
  widthCell : m (BitVec.ofNat w 100) = some (.word (BitVec.ofNat w width))
  topCell : m (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w t))
  routeCell : m (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w rt))
  kidsCell : m (BitVec.ofNat w 103) = some (.word (BitVec.ofNat w kb))
  srcCell : m (BitVec.ofNat w 129) = some (.word (BitVec.ofNat w S))
  lensCell : m (BitVec.ofNat w 130) = some (.word (BitVec.ofNat w Lbase))
  baseCell : m (BitVec.ofNat w 131) = some (.word (BitVec.ofNat w base))
  leftCell : m (BitVec.ofNat w 132) = some (.real left)
  radiusCell : m (BitVec.ofNat w 133) = some (.real R)
  rightCell : m (BitVec.ofNat w 134) = some (.real right)

public theorem cacheNodeDown74_spec {w : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A}
    {a recBase level width t rt kb lo len S Lbase base D N : ℕ} {left R right : ℝ} {m : Mem w}
    (hD : Nat.clog 2 (wholeBlockList recs start stop (lo, lo + len)).length = D)
    (hN : 2 ^ D = N) (positive : left < right)
    (full : ∀ x ∈ recs, ∀ y ∈ Icc left right, 0 ≤ R - (y - (center x).1) ^ 2)
    (lenPos : 0 < len) (widthPos : 0 < width)
    (recLow : 256 ≤ recBase) (recBelow : recBase + 4 * recs.length ≤ rt)
    (routeBelow : rt + 4 * nodeDownOffset start stop recs lo len width
      (nodeDownCount level len width) ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base) (srcAbove : base + D * (9 * N) + 3 * N ≤ S)
    (srcBelow : S + 2 * recs.length ≤ a) (kidsAbove : a + 13 ≤ kb)
    (kidsBelow : kb + 13 * nodeDownCount level len width ≤ t)
    (fits : t + 4 * recs.length + nodeDownCount level len width < 2 ^ w)
    (hiFit : lo + len + width < 2 ^ w) (levelFit : level < 2 ^ w)
    (recFits : ∀ x ∈ recs, start x < 2 ^ w ∧ stop x < 2 ^ w)
    (cells : NodeDownCells m a recBase recs.length level width t rt kb S Lbase base left R right)
    (hdrLo : m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)))
    (hdrHi : m (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w (lo + len))))
    (records : CacheRecordWords m start stop center recBase recs) :
    MemSpec cacheNodeDown74 m fun k m' ↦
      RankArcPackedFieldMemory (a + 4) t
        (t + arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len))
        (nodeDownOwnField start stop center recs R left right lo len) m' ∧
      arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len) ≤
        (wholeBlockList recs start stop (lo, lo + len)).length ∧
      m' (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)) ∧
      m' (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w (lo + len))) ∧
      m' (BitVec.ofNat w (a + 2)) =
        some (.word (BitVec.ofNat w (nodeDownCount level len width))) ∧
      m' (BitVec.ofNat w (a + 3)) = some (.word (BitVec.ofNat w (t + 3 *
        arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len)))) ∧
      m' (BitVec.ofNat w 101) = some (.word (BitVec.ofNat w (t + 3 *
        arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len) +
          nodeDownCount level len width))) ∧
      m' (BitVec.ofNat w 102) = some (.word (BitVec.ofNat w
        (rt + 4 * nodeDownOffset start stop recs lo len width (nodeDownCount level len width)))) ∧
      m' (BitVec.ofNat w 103) =
        some (.word (BitVec.ofNat w (kb + 13 * nodeDownCount level len width))) ∧
      NodeDownChildren m' start stop center recs lo len width (level - 1) kb
        (t + 3 * arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len))
        rt (nodeDownCount level len width) ∧
      Same 96 101 m m' ∧ Same 129 135 m m' ∧ Same 160 256 m m' ∧
      Keeps 150 rt (t + 3 *
        arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len) +
          nodeDownCount level len width) m m' ∧
      Same (rt + 4 * nodeDownOffset start stop recs lo len width
        (nodeDownCount level len width)) Lbase m m' ∧
      Same (S + 2 * (wholeBlockList recs start stop (lo, lo + len)).length) (a + 2) m m' ∧
      Same (a + 7) kb m m' ∧ Same (kb + 13 * nodeDownCount level len width) t m m' ∧
      k ≤ 750 * (((wholeBlockList recs start stop (lo, lo + len)).length + 1) * (D + 1)) +
        150 * (recs.length * (nodeDownCount level len width + 1)) +
        150 * (nodeDownCount level len width + 1) := by
  have hmn : (wholeBlockList recs start stop (lo, lo + len)).length ≤ recs.length :=
    List.length_filter_le _ _
  unfold cacheNodeDown74
  refine MemSpec.bind (nodeDownOwn_spec hD hN positive full recLow (by omega) lensBelow srcAbove
    srcBelow (by omega) (by omega) (by omega) recFits cells.hdrCell cells.recCell cells.countCell
    cells.topCell cells.srcCell cells.lensCell cells.baseCell cells.leftCell cells.radiusCell
    cells.rightCell hdrLo hdrHi records) ?_
  rintro k₁ m₁ ⟨packed, hK, o101, o104, o105, oS96, oS102, oS129, oKeep, oSrc, oHdr, hk1⟩
  refine MemSpec.mono (nodeDownChildren_spec (a := a) (level := level)
    (vb := t + 3 * arcFieldPieceCount (nodeDownOwnField start stop center recs R left right lo len))
    (rt := rt) (kb := kb) lenPos widthPos recLow recBelow (by omega) kidsAbove (by omega)
    (by omega) (by omega) hiFit levelFit recFits
    ((oS96.read (by omega) (by omega) (by omega)).trans cells.hdrCell)
    ((oS96.read (by omega) (by omega) (by omega)).trans cells.recCell)
    ((oS96.read (by omega) (by omega) (by omega)).trans cells.countCell)
    ((oS96.read (by omega) (by omega) (by omega)).trans cells.levelCell)
    ((oS96.read (by omega) (by omega) (by omega)).trans cells.widthCell) o101
    ((oS102.read (by omega) (by omega) (by omega)).trans cells.routeCell)
    ((oS102.read (by omega) (by omega) (by omega)).trans cells.kidsCell) o104 o105
    (CacheRecordWords.of_same (oKeep.same (by omega) (Or.inl (by omega))) (by omega) records)) ?_
  rintro k₂ m' ⟨d2, d3, d101, d102, d103, rows, cLow, cKeep, cRoute, cOwn, cKids, hk2⟩
  refine ⟨packed.of_same (cOwn.mono (by omega) (by omega)) (cKids.mono (by omega) (by omega))
      (cKids.mono (by omega) (by omega)), hK,
    (cRoute.read (by omega) (by omega) (by omega)).trans
      ((oSrc.read (by omega) (by omega) (by omega)).trans hdrLo),
    (cRoute.read (by omega) (by omega) (by omega)).trans
      ((oSrc.read (by omega) (by omega) (by omega)).trans hdrHi),
    d2, d3, d101, d102, d103, rows,
    oS96.trans (cLow.mono (by omega) le_rfl),
    oS129.trans (cKeep.same (by omega) (Or.inl (by omega))),
    (oKeep.same (by omega) (Or.inl (by omega))).trans (cKeep.same (by omega) (Or.inl (by omega))),
    (oKeep.mono le_rfl (by omega) (by omega)).trans (cKeep.mono (by omega) le_rfl le_rfl),
    (oKeep.same (by omega) (Or.inl le_rfl)).trans (cRoute.mono le_rfl (by omega)),
    (oSrc.mono le_rfl (by omega)).trans (cRoute.mono (by omega) le_rfl),
    (oHdr.mono le_rfl (by omega)).trans (cOwn.mono (by omega) le_rfl),
    (oHdr.mono (by omega) le_rfl).trans (cKids.mono le_rfl (by omega)), ?_⟩
  have e1 : recs.length * (nodeDownCount level len width + 1) =
      recs.length * nodeDownCount level len width + recs.length := by ring
  omega

#print axioms nodeDownChildList_eq
#print axioms nodeDownChildList_length_le
#print axioms nodeDownOffset_zero
#print axioms nodeDownOffset_succ
#print axioms nodeDownOffset_mono
#print axioms nodeDownOffset_le
#print axioms nodeDown_mul_lt
#print axioms canonicalRankLayout_succ_children
#print axioms nodeDownCount_succ
#print axioms nodeDownCount_zero
#print axioms nodeDownChildList_of_block
#print axioms nodeDownOwnField_canonical
#print axioms NodeDownChildren.of_same
#print axioms NodeDownChildren.snoc
#print axioms ndDivCells_spec
#print axioms cacheNodeDown74_spec

end BaselineAudit
