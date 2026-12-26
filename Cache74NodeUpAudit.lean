module

public import Cache74FoldAudit
public import Cache74OwnAudit
public import RankArcListCacheSizeAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def NodeFieldMemory {w : ℕ} (m : Mem w) (d base top : ℕ) (R lo hi : ℝ)
    (f : Option (List (ℝ × (ℝ × ℝ)))) : Prop :=
  ∃ e c, RankArcPackedFieldMemory d e c f m ∧ base ≤ e ∧ base ≤ c ∧
    ∀ p, f = some p → e + p.length ≤ top ∧ c + 2 * p.length ≤ top ∧
      ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi p

public structure NodeUpLow {w : ℕ} (H W : ℕ) (m m' : Mem w) : Prop where
  low : Same 0 (H + 2) m m'
  bases : Same (H + 8) (H + 14) m m'
  node : Same (H + 21) (H + 22) m m'
  gap : Same (H + 32) W m m'

public theorem NodeUpLow.refl {w H W : ℕ} (m : Mem w) : NodeUpLow H W m m :=
  ⟨Same.refl _ _ m, Same.refl _ _ m, Same.refl _ _ m, Same.refl _ _ m⟩

public theorem NodeUpLow.trans {w H W : ℕ} {m₁ m₂ m₃ : Mem w} (h₁ : NodeUpLow H W m₁ m₂)
    (h₂ : NodeUpLow H W m₂ m₃) : NodeUpLow H W m₁ m₃ :=
  ⟨h₁.low.trans h₂.low, h₁.bases.trans h₂.bases, h₁.node.trans h₂.node, h₁.gap.trans h₂.gap⟩

public theorem NodeUpLow.of_foldFrame {w H W ae oc outCap : ℕ} {m m' : Mem w}
    (order : H + 22 ≤ W) (h : FoldFrame H W ae oc outCap m m') : NodeUpLow H W m m' :=
  ⟨h.low, h.bases, h.gap.mono le_rfl (by omega), h.gap.mono (by omega) le_rfl⟩

public theorem FoldControl.of_nodeLow {w H W ae ac se sc oe oc : ℕ} {lo R : ℝ} {m m' : Mem w}
    (control : FoldControl m H lo R ae ac se sc oe oc) (fits : H + 14 < 2 ^ w)
    (low : NodeUpLow H W m m') : FoldControl m' H lo R ae ac se sc oe oc := by
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [low.low.read (by omega) (by omega) (by omega)]; exact c0
  · rw [low.low.read (by omega) (by omega) (by omega)]; exact c1
  · rw [low.bases.read (by omega) (by omega) (by omega)]; exact c8
  · rw [low.bases.read (by omega) (by omega) (by omega)]; exact c9
  · rw [low.bases.read (by omega) (by omega) (by omega)]; exact c10
  · rw [low.bases.read (by omega) (by omega) (by omega)]; exact c11
  · rw [low.bases.read (by omega) (by omega) (by omega)]; exact c12
  · rw [low.bases.read (by omega) (by omega) (by omega)]; exact c13

private theorem nodePc_some (p : List (ℝ × (ℝ × ℝ))) : arcFieldPieceCount (some p) = p.length :=
  rfl

private theorem nodePc_none : arcFieldPieceCount none = 0 := rfl

private theorem same_nil {w a : ℕ} {m m' : Mem w} : Same a (a + 0) m m' :=
  fun _ _ li ui ↦ absurd ui (by omega)

public theorem NodeFieldMemory.frame {w d base top : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m m' : Mem w}
    (h : NodeFieldMemory m d base top R lo hi f) (sameD : Same d (d + 3) m m')
    (sameW : Same base top m m') : NodeFieldMemory m' d base top R lo hi f := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := h
  refine ⟨e, c, ?_, he, hc, arrays⟩
  cases f with
  | none => exact packed.of_same sameD same_nil same_nil
  | some p =>
    obtain ⟨h1, h2, -⟩ := arrays p rfl
    exact packed.of_same sameD (sameW.mono he h1) (sameW.mono hc h2)

public theorem NodeFieldMemory.mono_top {w d base top top' : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (h : NodeFieldMemory m d base top R lo hi f) (le : top ≤ top') :
    NodeFieldMemory m d base top' R lo hi f := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := h
  refine ⟨e, c, packed, he, hc, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, valid⟩ := arrays p hp
  exact ⟨by omega, by omega, valid⟩

public theorem NodeFieldMemory.toFold {w d base top base' top' : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (h : NodeFieldMemory m d base top R lo hi f) (dAbove : base' ≤ d) (dBelow : d + 3 ≤ top')
    (baseLe : base' ≤ base) (topLe : top ≤ top') : FoldChildMemory m base' top' d R lo hi f := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := h
  refine ⟨dAbove, dBelow, e, c, packed, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, g, valid⟩ := arrays p hp
  exact ⟨by omega, by omega, by omega, by omega, g, valid⟩

public theorem FoldChildMemory.widen {w base top base' top' d : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (h : FoldChildMemory m base top d R lo hi f) (baseLe : base' ≤ base) (topLe : top ≤ top') :
    FoldChildMemory m base' top' d R lo hi f := by
  obtain ⟨dAbove, dBelow, e, c, packed, arrays⟩ := h
  refine ⟨by omega, by omega, e, c, packed, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, valid⟩ := arrays p hp
  exact ⟨by omega, by omega, by omega, by omega, valid⟩

public theorem nodeUp_mergeMin_none (R lo : ℝ) (f : Option (List (ℝ × (ℝ × ℝ)))) :
    mergeArcFieldMin R lo f none = f := by
  cases f <;> rfl

@[expose] public def rankArcChildCovers :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → List (Option (List (ℝ × (ℝ × ℝ))))
  | _, .leaf _ => []
  | _, .branch _ last children => (List.finRange (last + 1)).map fun i ↦ (children i).rootValue.cover

@[expose] public def rankArcChildHits :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → List (Option (List (ℝ × (ℝ × ℝ))))
  | _, .leaf _ => []
  | _, .branch _ last children => (List.finRange (last + 1)).map fun i ↦ (children i).rootValue.hit

public theorem rankArcChildHits_length {depth : ℕ} (t : RankThresholdTree RankArcCacheNode depth) :
    (rankArcChildHits t).length = (rankArcChildCovers t).length := by
  cases t <;> simp [rankArcChildHits, rankArcChildCovers]

public theorem buildRankArcCacheList_nodeUp {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A) :
    (buildRankArcCacheList start stop center R lo hi tree recs).rootValue.cover =
      mergeArcFieldMin R lo (buildRankArcCacheList start stop center R lo hi tree recs).rootValue.own
        (foldArcChildMax R lo (rankArcChildCovers (buildRankArcCacheList start stop center R lo hi
          tree recs))) ∧
    (buildRankArcCacheList start stop center R lo hi tree recs).rootValue.hit =
      mergeArcFieldMin R lo (buildRankArcCacheList start stop center R lo hi tree recs).rootValue.own
        (foldArcChildMin R lo (rankArcChildHits (buildRankArcCacheList start stop center R lo hi
          tree recs))) := by
  cases tree with
  | leaf interval =>
    exact ⟨(nodeUp_mergeMin_none R lo _).symm, (nodeUp_mergeMin_none R lo _).symm⟩
  | branch interval last children => exact ⟨rfl, rfl⟩

public theorem rankArcCoverAcc_eq_take (R lo : ℝ) {depth last : ℕ} (node : RankArcCacheNode)
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) (k : ℕ) :
    rankArcCoverAcc R lo children k =
      foldArcChildMax R lo ((rankArcChildCovers (.branch node last children)).take k) := rfl

public theorem rankArcHitAcc_eq_take (R lo : ℝ) {depth last : ℕ} (node : RankArcCacheNode)
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) (k : ℕ) :
    rankArcHitAcc R lo children k =
      foldArcChildMin R lo ((rankArcChildHits (.branch node last children)).take k) := rfl

@[expose] public def nodeUpHeader (H : ℕ) : Stmt :=
  .seq (derefWordCell (H + 21) 2 (H + 18)) (derefWordCell (H + 21) 3 (H + 19))

@[expose] public def nodeUpLeaf (H : ℕ) : Stmt :=
  .seq (addConstCell (H + 23) (H + 21) 4)
  (.seq (addConstCell (H + 24) (H + 21) 7)
  (.seq (addConstCell (H + 25) (H + 21) 10) (ownLeafCopy (H + 23))))

@[expose] public def nodeCopyOwn (H off : ℕ) : Stmt :=
  .seq (addConstCell (H + 23) (H + 21) 4)
  (.seq (addConstCell (H + 24) (H + 21) off) (copyArcFieldDescriptor (H + 23) (H + 24) (H + 25)))

@[expose] public def nodeStoreAcc (H off : ℕ) : Stmt :=
  .seq (copyWordCell (H + 14) (H + 23))
  (.seq (copyWordCell (H + 22) (H + 24))
  (.seq (bumpCell (H + 25) (H + 22) (H + 14) 1)
  (.seq (copyWordCell (H + 12) (H + 26))
  (.seq (copyWordCell (H + 13) (H + 27))
  (.seq (addConstCell (H + 28) (H + 21) off)
  (.seq (storeArcField (H + 23)) (bumpCell (H + 22) (H + 25) (H + 14) 2)))))))

@[expose] public def nodeMergeOwn (H W : ℕ) : Stmt :=
  .seq (derefWordCell (H + 21) 5 (H + 3))
  (.seq (derefWordCell (H + 21) 6 (H + 4))
  (.seq (copyWordCell (H + 14) (H + 5))
  (.seq (copyWordCell (H + 12) (H + 6))
  (.seq (copyWordCell (H + 13) (H + 7)) (cbPairMerge true H W)))))

@[expose] public def nodeFinish (H W off : ℕ) : Stmt :=
  iteCell (H + 20) (nodeCopyOwn H off)
    (.seq (derefWordCell (H + 21) 4 (H + 2))
      (iteCell (H + 2) (nodeStoreAcc H off) (.seq (nodeMergeOwn H W) (nodeStoreAcc H off))))

@[expose] public def nodeUpBranch (H W : ℕ) : Stmt :=
  .seq (cbFoldMax H W 7)
  (.seq (nodeFinish H W 7)
  (.seq (nodeUpHeader H)
  (.seq (cbFoldMin H W 10) (nodeFinish H W 10))))

@[expose] public def cacheNodeUp (H W : ℕ) : Stmt :=
  .seq (nodeUpHeader H) (iteCell (H + 18) (nodeUpLeaf H) (nodeUpBranch H W))

public theorem nodeUpHeader_spec {w H a L vb : ℕ} {m : Mem w}
    (order : H + 22 ≤ a) (fits : a + 3 < 2 ^ w)
    (aCell : m (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (countCell : m (BitVec.ofNat w (a + 2)) = some (.word (BitVec.ofNat w L)))
    (vbCell : m (BitVec.ofNat w (a + 3)) = some (.word (BitVec.ofNat w vb))) :
    MemSpec (nodeUpHeader H) m fun k m' ↦
      m' (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w L)) ∧
      m' (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)) ∧
      Keeps 0 (H + 18) (H + 20) m m' ∧ k = 14 := by
  unfold nodeUpHeader
  mstep derefWordCell_spec aCell countCell
  mlast derefWordCell_spec (p := a) (off := 3) (by cell_read) (by cell_read)
  refine ⟨by cell_read, by cell_read, ?_, rfl⟩
  exact Keeps.update (Keeps.cellUpdate _ _ (by omega) (Or.inr ⟨by omega, by omega⟩)) (by omega)
    (Or.inr ⟨by omega, by omega⟩)

public theorem nodeCopyOwn_spec {w H off a t : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (order : H + 29 ≤ a) (offLow : 7 ≤ off) (offHigh : off ≤ 10) (hdrBelow : a + 13 ≤ t)
    (fits : t < 2 ^ w)
    (aCell : m (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (ownMem : NodeFieldMemory m (a + 4) (a + 13) t R lo hi f) :
    MemSpec (nodeCopyOwn H off) m fun k m' ↦
      NodeFieldMemory m' (a + off) (a + 13) t R lo hi f ∧
      Keeps (H + 28) (a + off) (a + off + 3) m m' ∧ Same 0 (H + 23) m m' ∧ k = 54 := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := ownMem
  unfold nodeCopyOwn
  mstep addConstCell_spec (k := 4) aCell
  mstep addConstCell_spec (k := off) (by cell_read)
  refine MemSpec.mono (copyArcFieldDescriptor_packed (S := H + 23) (P := H + 24) (D := H + 25)
    (s := a + 4) (p := a + off) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by cell_read) (by cell_read)
    (packed.congr fun x hx fx ↦ by
      simp only [rankArcPackedFieldAddresses, Set.mem_union, Set.mem_Ico] at hx
      cell_read)) ?_
  rintro k m' ⟨packed', keep, same, rfl⟩
  refine ⟨⟨e, c, packed', he, hc, arrays⟩, fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_, rfl⟩
  · cell_read [keep.read]
  · cell_read [same.read]

public theorem nodeStoreAcc_spec {w H off a t ae ac : ℕ} {R lo hi : ℝ}
    {r : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (order : H + 32 ≤ a) (offLow : 7 ≤ off) (offHigh : off ≤ 10) (hdrBelow : a + 13 ≤ t)
    (dataRoom : t + 3 * r.length ≤ ae) (aeac : ae ≤ ac) (fits : ac + 2 * r.length < 2 ^ w)
    (aCell : m (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (tCell : m (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)))
    (aeCell : m (BitVec.ofNat w (H + 12)) = some (.word (BitVec.ofNat w ae)))
    (acCell : m (BitVec.ofNat w (H + 13)) = some (.word (BitVec.ofNat w ac)))
    (acc : FoldAccMemory m H ae ac R lo hi (some r)) :
    MemSpec (nodeStoreAcc H off) m fun k m' ↦
      NodeFieldMemory m' (a + off) (a + 13) (t + 3 * r.length) R lo hi (some r) ∧
      m' (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w (t + 3 * r.length))) ∧
      Keeps (H + 32) (a + off) (t + 3 * r.length) m m' ∧ Same (a + off + 3) t m m' ∧
      Same 0 (H + 22) m m' ∧ k ≤ 96 * r.length + 94 := by
  obtain ⟨-, countCell, words, valid⟩ := acc
  have n1 : H + 23 + 1 = H + 24 := rfl
  have n2 : H + 23 + 2 = H + 25 := rfl
  have n3 : H + 23 + 3 = H + 26 := rfl
  have n4 : H + 23 + 4 = H + 27 := rfl
  have n5 : H + 23 + 5 = H + 28 := rfl
  unfold nodeStoreAcc
  mstep copyWordCell_spec countCell
  mstep copyWordCell_spec (src := H + 22) (by cell_read)
  mstep bumpCell_spec (mult := 1) (aSlot := H + 22) (bSlot := H + 14) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (src := H + 12) (by cell_read)
  mstep copyWordCell_spec (src := H + 13) (by cell_read)
  mstep addConstCell_spec (k := off) (aSlot := H + 21) (by cell_read)
  refine MemSpec.bind (storeArcField_spec_down (F := H + 23) (p := a + off) (dE := t)
    (dC := t + r.length) (sE := ae) (sC := ac) (pieces := r) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by cell_read) (by cell_read [n1])
    (by cell_read [n2]) (by cell_read [n3]) (by cell_read [n4]) (by cell_read [n5])
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) words)) ?_
  rintro k₁ m₁ ⟨packed, keep, sameP, -, sameLow, cost⟩
  mlast bumpCell_spec (mult := 2) (aSlot := H + 25) (bSlot := H + 14) (a := t + r.length)
    (b := r.length) (by cell_read [sameLow.read]) (by cell_read [sameLow.read])
  have len : t + r.length + 2 * r.length = t + 3 * r.length := by omega
  refine ⟨⟨t, t + r.length, ?_, by omega, by omega, fun p hp ↦ ?_⟩, ?_, fun i fi ci wi ↦ ?_,
    fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, by omega⟩
  · exact packed.of_same (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
      (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
      (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
  · cases hp
    exact ⟨by omega, by omega, valid⟩
  · rw [cellUpdate_same, len]
  · cell_read [keep.read]
  · cell_read [sameP.read]
  · cell_read [sameLow.read]

public theorem nodeMergeOwn_spec {w H W a e c ae ac se sc oe oc scrCap outCap : ℕ}
    {R lo hi : ℝ} {q p : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (hdrAbove : W + 17 ≤ a) (eAbove : a + 13 ≤ e) (cAbove : a + 13 ≤ c)
    (eBelow : e + q.length ≤ ae) (cBelow : c + 2 * q.length ≤ ae)
    (accRoom : p.length ≤ outCap) (room : 2 * (q.length + p.length) ≤ scrCap)
    (resultRoom : (coalesceArcEnds (mergeLowerEnvelopeLists true R lo q p)).length ≤ outCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (aCell : m (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (ownCount : m (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w q.length)))
    (desc : ArcFieldDescriptorMemory (a + 4) q.length e c m)
    (ownWords : ArcRecordWords m e c q)
    (ownValid : ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi q)
    (acc : FoldAccMemory m H ae ac R lo hi (some p)) :
    MemSpec (nodeMergeOwn H W) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi (some (coalesceArcEnds (mergeLowerEnvelopeLists true R lo q p))) ∧
      (coalesceArcEnds (mergeLowerEnvelopeLists true R lo q p)).length ≤ 2 * (q.length + p.length) ∧
      Keeps (W + 17) ae (oc + 2 * outCap) m m' ∧ Same 0 (H + 2) m m' ∧
      Same (H + 8) (H + 14) m m' ∧ Same (H + 18) W m m' ∧
      k ≤ 494 * (q.length + p.length) + 124 := by
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := space
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  obtain ⟨flag, count, words, g, gValid⟩ := acc
  obtain ⟨f, fValid⟩ := ownValid
  obtain ⟨cap, d0, d1, d2⟩ := desc
  unfold nodeMergeOwn
  mstep derefWordCell_spec (p := a) (off := 5) aCell
    (by rw [show a + 5 = a + 4 + 1 by omega]; exact d1)
  mstep derefWordCell_spec (p := a) (off := 6) (by cell_read)
    (by rw [show a + 6 = a + 4 + 2 by omega]; cell_read)
  mstep copyWordCell_spec (src := H + 14) (by cell_read)
  mstep copyWordCell_spec (src := H + 12) (by cell_read)
  mstep copyWordCell_spec (src := H + 13) (by cell_read)
  refine MemSpec.mono (cbPairMerge_spec (wantMin := true) (aE := e) (aC := c) (bE := ae) (bC := ac)
    (A := q) (B := p) (by omega) workBelow accOrdered accBelow scrOrdered scrBelow outOrdered fits
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) room
    resultRoom positive fValid gValid (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) ownWords)
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) words)) ?_
  rintro k m' ⟨words', count', valid', -, size, keep, same, gap, cost⟩
  refine ⟨⟨by cell_read [gap.read], count', words', _, valid'⟩, size, fun i fi ci wi ↦ ?_,
    fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, by omega⟩
  · cell_read [keep.read]
  · cell_read [same.read]
  · cell_read [same.read]
  · cell_read [gap.read]

public theorem nodeFinish_spec {w H W off a t ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {own agg : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (positive : lo < hi) (offLow : 7 ≤ off) (offHigh : off ≤ 10)
    (hdrAbove : W + 17 ≤ a) (hdrBelow : a + 13 ≤ t)
    (accRoom : arcFieldPieceCount agg ≤ outCap)
    (scrRoom : 2 * (arcFieldPieceCount own + arcFieldPieceCount agg) ≤ scrCap)
    (outRoom : arcFieldPieceCount (mergeArcFieldMin R lo own agg) ≤ outCap)
    (dataRoom : t + 3 * arcFieldPieceCount (mergeArcFieldMin R lo own agg) ≤ ae)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (aCell : m (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (tCell : m (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)))
    (ownMem : NodeFieldMemory m (a + 4) (a + 13) t R lo hi own)
    (accMem : FoldAccMemory m H ae ac R lo hi agg) :
    MemSpec (nodeFinish H W off) m fun k m' ↦ ∃ t', t ≤ t' ∧
      t' ≤ t + 3 * arcFieldPieceCount (mergeArcFieldMin R lo own agg) ∧
      m' (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t')) ∧
      NodeFieldMemory m' (a + off) (a + 13) t' R lo hi (mergeArcFieldMin R lo own agg) ∧
      Keeps (W + 17) (a + off) (oc + 2 * outCap) m m' ∧ Same (a + off + 3) t m m' ∧
      NodeUpLow H W m m' ∧
      k ≤ 700 * (arcFieldPieceCount own + arcFieldPieceCount agg) + 300 := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  have c12 := control.aeCell
  have c13 := control.acCell
  have ownMem' := ownMem
  obtain ⟨e, c, packed, he, hc, arrays⟩ := ownMem'
  unfold nodeFinish
  cases agg with
  | none =>
    rw [nodeUp_mergeMin_none] at outRoom dataRoom ⊢
    refine MemSpec.iteCell_zero (by exact accMem) ?_ (by omega)
    refine MemSpec.mono (nodeCopyOwn_spec (off := off) (by omega) offLow offHigh hdrBelow
      (by omega) aCell ownMem) ?_
    rintro k m' ⟨field', keep, same, rfl⟩
    refine ⟨t, le_rfl, by omega, by cell_read [same.read, keep.read], field',
      fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_,
      ⟨fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_⟩,
      by omega⟩
    · cell_read [keep.read]
    · cell_read [keep.read]
    · cell_read [same.read]
    · cell_read [same.read]
    · cell_read [same.read]
    · cell_read [keep.read]
  | some p =>
    have flag : m (BitVec.ofNat w (H + 20)) = some (.word (BitVec.ofNat w 1)) := accMem.1
    have pRoom : p.length ≤ outCap := accRoom
    refine MemSpec.iteCell_nonzero flag (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
    mstep derefWordCell_spec (p := a) (off := 4) aCell packed.descriptorCells.countCell
    have accMem1 : FoldAccMemory (cellUpdate m (H + 2) (.word (BitVec.ofNat w
        (arcFieldPieceCount own)))) H ae ac R lo hi (some p) := by
      obtain ⟨f1, f2, f3, f4⟩ := accMem
      exact ⟨by cell_read, by cell_read, ArcRecordWords.congr (fun s hs ↦ by
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) f3, f4⟩
    cases own with
    | none =>
      have res : mergeArcFieldMin R lo none (some p) = some p := rfl
      rw [res] at outRoom dataRoom ⊢
      rw [nodePc_some] at dataRoom
      refine MemSpec.iteCell_zero (by cell_read) ?_ (by omega)
      refine MemSpec.mono (nodeStoreAcc_spec (off := off) (by omega) offLow offHigh hdrBelow
        dataRoom (by omega) (by omega) (by cell_read) (by cell_read)
        (by cell_read) (by cell_read) accMem1) ?_
      rintro k m' ⟨field', top', keep, sameP, sameLow, cost⟩
      refine ⟨t + 3 * p.length, by omega, by rw [nodePc_some], top', field',
        fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_,
        ⟨fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_⟩, ?_⟩
      · cell_read [keep.read]
      · cell_read [sameP.read]
      · cell_read [sameLow.read]
      · cell_read [sameLow.read]
      · cell_read [sameLow.read]
      · cell_read [keep.read]
      · rw [nodePc_none, nodePc_some]
        omega
    | some q =>
      obtain ⟨-, qWords, -, -⟩ := packed.records
      obtain ⟨eBelow, cBelow, gq, qValid⟩ := arrays q rfl
      have qne : q ≠ [] := by
        rintro rfl
        exact positive.ne qValid
      have qpos : 0 < q.length := List.length_pos_of_ne_nil qne
      have res : mergeArcFieldMin R lo (some q) (some p) =
          some (coalesceArcEnds (mergeLowerEnvelopeLists true R lo q p)) := rfl
      rw [res] at outRoom dataRoom ⊢
      rw [nodePc_some] at outRoom dataRoom
      rw [nodePc_some, nodePc_some] at scrRoom
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w q.length) (by cell_read)
        (ofNat_word_ne_zero qpos (by omega)) ?_ (by omega)
      refine MemSpec.bind (nodeMergeOwn_spec (q := q) (p := p) space positive hdrAbove he hc
        (by omega) (by omega) pRoom scrRoom outRoom (control.of_nodeLow (W := W) (by omega)
          ⟨Same.update (Same.refl _ _ _) (by omega) (Or.inr (by omega)),
            Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)),
            Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)),
            Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega))⟩)
        (by cell_read) (by cell_read)
        (by
          obtain ⟨cap, d0, d1, d2⟩ := packed.descriptorCells
          exact ⟨cap, by cell_read, by cell_read, by cell_read⟩)
        (ArcRecordWords.congr (fun s hs ↦ by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) qWords) ⟨gq, qValid⟩ accMem1) ?_
      rintro k₁ m₁ ⟨acc1, size1, keep1, low1, bases1, gap1, cost1⟩
      refine MemSpec.mono (nodeStoreAcc_spec (off := off) (by omega) offLow offHigh hdrBelow
        dataRoom (by omega) (by omega) (by cell_read [gap1.read]) (by cell_read [gap1.read])
        (by cell_read [bases1.read]) (by cell_read [bases1.read]) acc1) ?_
      rintro k m' ⟨field', top', keep, sameP, sameLow, cost⟩
      refine ⟨t + 3 * (coalesceArcEnds (mergeLowerEnvelopeLists true R lo q p)).length, by omega,
        le_rfl, top', field',
        fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_,
        ⟨fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_⟩, ?_⟩
      · cell_read [keep.read, keep1.read]
      · cell_read [sameP.read, keep1.read]
      · cell_read [sameLow.read, low1.read]
      · cell_read [sameLow.read, bases1.read]
      · cell_read [sameLow.read, gap1.read]
      · cell_read [keep.read, gap1.read]
      · rw [nodePc_some, nodePc_some]
        omega

public theorem cacheNodeUp_spec {w H W a t vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {own : Option (List (ℝ × (ℝ × ℝ)))} {fsC fsH : List (Option (List (ℝ × (ℝ × ℝ))))}
    {addr : ℕ → ℕ} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (positive : lo < hi) (hdrAbove : W + 17 ≤ a) (hdrBelow : a + 13 ≤ t)
    (sameLength : fsH.length = fsC.length)
    (ptrAbove : a + 13 ≤ vb) (ptrBelow : vb + fsC.length ≤ t)
    (coverAccRoom : ∀ j ≤ fsC.length,
      arcFieldPieceCount (foldArcChildMax R lo (fsC.take j)) ≤ outCap)
    (coverScrRoom : ∀ j < fsC.length, 2 * (arcFieldPieceCount (foldArcChildMax R lo (fsC.take j)) +
      arcFieldPieceCount (fsC.getD j none)) ≤ scrCap)
    (hitAccRoom : ∀ j ≤ fsH.length,
      arcFieldPieceCount (foldArcChildMin R lo (fsH.take j)) ≤ outCap)
    (hitScrRoom : ∀ j < fsH.length, 2 * (arcFieldPieceCount (foldArcChildMin R lo (fsH.take j)) +
      arcFieldPieceCount (fsH.getD j none)) ≤ scrCap)
    (coverMergeRoom : 2 * (arcFieldPieceCount own +
      arcFieldPieceCount (foldArcChildMax R lo fsC)) ≤ scrCap)
    (hitMergeRoom : 2 * (arcFieldPieceCount own +
      arcFieldPieceCount (foldArcChildMin R lo fsH)) ≤ scrCap)
    (coverOut : arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) ≤ outCap)
    (hitOut : arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH)) ≤ outCap)
    (dataRoom : t + 3 * (arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) +
      arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH))) ≤ ae)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (aCell : m (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w a)))
    (tCell : m (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)))
    (countCell : m (BitVec.ofNat w (a + 2)) = some (.word (BitVec.ofNat w fsC.length)))
    (vbCell : m (BitVec.ofNat w (a + 3)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fsC.length,
      m (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (coverKids : ∀ j < fsC.length,
      FoldChildMemory m (a + 13) t (addr j + 7) R lo hi (fsC.getD j none))
    (hitKids : ∀ j < fsC.length,
      FoldChildMemory m (a + 13) t (addr j + 10) R lo hi (fsH.getD j none))
    (ownMem : NodeFieldMemory m (a + 4) (a + 13) t R lo hi own) :
    MemSpec (cacheNodeUp H W) m fun k m' ↦ ∃ t', t ≤ t' ∧
      t' ≤ t + 3 * (arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) +
        arcFieldPieceCount (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH))) ∧
      m' (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t')) ∧
      NodeFieldMemory m' (a + 4) (a + 13) t' R lo hi own ∧
      NodeFieldMemory m' (a + 7) (a + 13) t' R lo hi
        (mergeArcFieldMin R lo own (foldArcChildMax R lo fsC)) ∧
      NodeFieldMemory m' (a + 10) (a + 13) t' R lo hi
        (mergeArcFieldMin R lo own (foldArcChildMin R lo fsH)) ∧
      Keeps (W + 17) (a + 7) (oc + 2 * outCap) m m' ∧ Same (a + 13) t m m' ∧
      NodeUpLow H W m m' ∧
      k ≤ foldPrefixCost (foldArcChildMax R lo) fsC + foldPrefixCost (foldArcChildMin R lo) fsH +
        700 * (2 * arcFieldPieceCount own + arcFieldPieceCount (foldArcChildMax R lo fsC) +
          arcFieldPieceCount (foldArcChildMin R lo fsH)) + 360 * (fsC.length + 1) + 700 := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  have aeT : t ≤ ae := by omega
  unfold cacheNodeUp
  refine MemSpec.bind (nodeUpHeader_spec (by omega) (by omega) aCell countCell vbCell) ?_
  rintro k₁ m₁ ⟨c18, c19, keep1, rfl⟩
  have frame1 : FoldFrame H W ae oc outCap m m₁ :=
    ⟨fun i fi ci wi ↦ keep1.read fi (Nat.zero_le _) (Or.inr (by omega)),
      keep1.same (Nat.zero_le _) (Or.inl (by omega)), keep1.same (Nat.zero_le _) (Or.inl (by omega)),
      keep1.same (Nat.zero_le _) (Or.inr (by omega))⟩
  have win1 : Same (a + 4) t m m₁ := keep1.same (Nat.zero_le _) (Or.inr (by omega))
  by_cases hL : fsC = []
  ·
    have hH : fsH = [] := List.eq_nil_of_length_eq_zero (by rw [sameLength, hL]; rfl)
    subst hL hH
    have coverEq : mergeArcFieldMin R lo own (foldArcChildMax R lo []) = own :=
      nodeUp_mergeMin_none R lo own
    have hitEq : mergeArcFieldMin R lo own (foldArcChildMin R lo []) = own :=
      nodeUp_mergeMin_none R lo own
    rw [coverEq, hitEq]
    refine MemSpec.iteCell_zero (by exact c18) ?_ (by omega)
    obtain ⟨e, c, packed, he, hc, arrays⟩ := ownMem
    have n1 : H + 23 + 1 = H + 24 := rfl
    have n2 : H + 23 + 2 = H + 25 := rfl
    unfold nodeUpLeaf
    mstep addConstCell_spec (k := 4) (aSlot := H + 21) (by cell_read [keep1.read])
    mstep addConstCell_spec (k := 7) (aSlot := H + 21) (by cell_read [keep1.read])
    mstep addConstCell_spec (k := 10) (aSlot := H + 21) (by cell_read [keep1.read])
    refine MemSpec.mono (ownLeafCopy_spec (C := H + 23) (s := a + 4) (p1 := a + 7) (p2 := a + 10)
      (e := e) (c := c) (field := own) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by cell_read) (by cell_read [n1]) (by cell_read [n2])
      (packed.congr fun x hx fx ↦ by
        simp only [rankArcPackedFieldAddresses, Set.mem_union, Set.mem_Ico] at hx
        cell_read [keep1.read])) ?_
    rintro k m' ⟨own', cover', hit', keep, same, rfl⟩
    refine ⟨t, le_rfl, by omega, by cell_read [same.read, keep1.read],
      ⟨e, c, own', he, hc, arrays⟩, ⟨e, c, cover', he, hc, arrays⟩, ⟨e, c, hit', he, hc, arrays⟩,
      fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_,
      ⟨fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_⟩,
      by omega⟩
    · cell_read [keep.read, keep1.read]
    · cell_read [keep.read, keep1.read]
    · cell_read [same.read, keep1.read]
    · cell_read [same.read, keep1.read]
    · cell_read [same.read, keep1.read]
    · cell_read [keep.read, keep1.read]
  ·
    have Lpos : 0 < fsC.length := List.length_pos_of_ne_nil hL
    refine MemSpec.iteCell_nonzero c18 (ofNat_word_ne_zero Lpos (by omega)) ?_ (by omega)
    unfold nodeUpBranch

    refine MemSpec.bind (cbFoldMax_spec (off := 7) (vb := vb) (addr := addr) space positive hL
      (by omega) (by omega) coverAccRoom coverScrRoom (control.frame (by omega) frame1) c18 c19
      (fun j hj ↦ by
        rw [keep1.read (by omega) (Nat.zero_le _) (Or.inr (by omega))]; exact ptrs j hj)
      (fun j hj ↦ ((coverKids j hj).frame (win1.mono (by omega) le_rfl)).widen (by omega) aeT)) ?_
    rintro k₂ m₂ ⟨acc2, frame2, cost2⟩
    have win2 : Same (a + 4) t m m₂ :=
      win1.trans (frame2.keeps.same (by omega) (Or.inl (by omega)))
    have low2 : NodeUpLow H W m m₂ :=
      (NodeUpLow.of_foldFrame (by omega) frame1).trans (NodeUpLow.of_foldFrame (by omega) frame2)
    have aggCRoom : arcFieldPieceCount (foldArcChildMax R lo fsC) ≤ outCap := by
      have := coverAccRoom fsC.length le_rfl
      rwa [List.take_length] at this

    refine MemSpec.bind (nodeFinish_spec (off := 7) space ctrl positive (by omega) (by omega)
      hdrAbove hdrBelow aggCRoom coverMergeRoom coverOut (by omega)
      (control.of_nodeLow (by omega) low2) (by cell_read [low2.node.read])
      (by cell_read [frame2.gap.read, keep1.read])
      (ownMem.frame (win2.mono le_rfl (by omega)) (win2.mono (by omega) le_rfl)) acc2) ?_
    rintro k₃ m₃ ⟨t₁, ht1, ht1', c22, cover3, keep3, same3, low3, cost3⟩
    have low3' : NodeUpLow H W m m₃ := low2.trans low3

    refine MemSpec.bind (nodeUpHeader_spec (a := a) (vb := vb) (L := fsH.length) (by omega)
      (by omega)
      (by cell_read [low3'.node.read])
      (by rw [sameLength]; cell_read [keep3.read, frame2.keeps.read, keep1.read])
      (by cell_read [keep3.read, frame2.keeps.read, keep1.read])) ?_
    rintro k₄ m₄ ⟨c18', c19', keep4, rfl⟩
    have frame4 : FoldFrame H W ae oc outCap m₃ m₄ :=
      ⟨fun i fi ci wi ↦ keep4.read fi (Nat.zero_le _) (Or.inr (by omega)),
        keep4.same (Nat.zero_le _) (Or.inl (by omega)),
        keep4.same (Nat.zero_le _) (Or.inl (by omega)),
        keep4.same (Nat.zero_le _) (Or.inr (by omega))⟩
    have low4 : NodeUpLow H W m m₄ := low3'.trans (NodeUpLow.of_foldFrame (by omega) frame4)
    have win4 : Same (a + 13) t m m₄ :=
      (win2.mono (by omega) le_rfl).trans ((same3.mono (by omega) le_rfl).trans
        (keep4.same (Nat.zero_le _) (Or.inr (by omega))))

    refine MemSpec.bind (cbFoldMin_spec (off := 10) (vb := vb) (addr := addr) space positive
      (by omega) (by omega) hitAccRoom hitScrRoom (control.of_nodeLow (by omega) low4) c18' c19'
      (fun j hj ↦ by rw [win4.read (by omega) (by omega) (by omega)]; exact ptrs j (by omega))
      (fun j hj ↦ ((hitKids j (by omega)).frame win4).widen (by omega) aeT)) ?_
    rintro k₅ m₅ ⟨acc5, frame5, cost5⟩
    have low5 : NodeUpLow H W m m₅ := low4.trans (NodeUpLow.of_foldFrame (by omega) frame5)
    have win5 : Same (a + 13) t m m₅ :=
      win4.trans (frame5.keeps.same (by omega) (Or.inl (by omega)))
    have desc5 : Same (a + 4) (a + 4 + 3) m m₅ :=
      (win2.mono le_rfl (by omega)).trans ((keep3.same (by omega) (Or.inl (by omega))).trans
        ((keep4.same (Nat.zero_le _) (Or.inr (by omega))).trans
          (frame5.keeps.same (by omega) (Or.inl (by omega)))))
    have aggHRoom : arcFieldPieceCount (foldArcChildMin R lo fsH) ≤ outCap := by
      have := hitAccRoom fsH.length le_rfl
      rwa [List.take_length] at this

    refine MemSpec.mono (nodeFinish_spec (off := 10) (t := t₁) space ctrl positive (by omega)
      (by omega) hdrAbove (by omega) aggHRoom hitMergeRoom hitOut (by omega)
      (control.of_nodeLow (by omega) low5) (by cell_read [low5.node.read])
      (by cell_read [frame5.gap.read, keep4.read])
      ((ownMem.frame desc5 win5).mono_top ht1) acc5) ?_
    rintro k₆ m₆ ⟨t₂, ht2, ht2', c22', hit6, keep6, same6, low6, cost6⟩
    have cover6 := (cover3.frame (m' := m₆)
      ((keep4.same (Nat.zero_le _) (Or.inr (by omega))).trans
        ((frame5.keeps.same (by omega) (Or.inl (by omega))).trans
          (keep6.same (by omega) (Or.inl (by omega)))))
      ((keep4.same (Nat.zero_le _) (Or.inr (by omega))).trans
        ((frame5.keeps.same (by omega) (Or.inl (by omega))).trans
          (same6.mono (by omega) le_rfl)))).mono_top ht2
    refine ⟨t₂, by omega, by omega, c22',
      (ownMem.frame (desc5.trans (keep6.same (by omega) (Or.inl (by omega))))
        (win5.trans (same6.mono (by omega) (by omega)))).mono_top (by omega),
      cover6, hit6, fun i fi ci wi ↦ ?_, win5.trans (same6.mono (by omega) (by omega)),
      low5.trans low6, by omega⟩
    cell_read [keep6.read, frame5.keeps.read, keep4.read, keep3.read, frame2.keeps.read,
      keep1.read]

#print axioms NodeUpLow.refl
#print axioms NodeUpLow.trans
#print axioms NodeUpLow.of_foldFrame
#print axioms FoldControl.of_nodeLow
#print axioms NodeFieldMemory.frame
#print axioms NodeFieldMemory.mono_top
#print axioms NodeFieldMemory.toFold
#print axioms FoldChildMemory.widen
#print axioms nodeUp_mergeMin_none
#print axioms rankArcChildHits_length
#print axioms buildRankArcCacheList_nodeUp
#print axioms rankArcCoverAcc_eq_take
#print axioms rankArcHitAcc_eq_take
#print axioms nodeUpHeader_spec
#print axioms nodeCopyOwn_spec
#print axioms nodeStoreAcc_spec
#print axioms nodeMergeOwn_spec
#print axioms nodeFinish_spec
#print axioms cacheNodeUp_spec

end BaselineAudit
