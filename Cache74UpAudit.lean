module

public import Cache74NodeUpAudit
public import RankArcFlatLayoutAudit
public import RankArcPackedTreeMemoryAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def cacheUpHead (G H : ℕ) : Stmt :=
  .seq (subConstCell G G 1) (.seq (subConstCell (G + 1) (G + 1) 13) (copyWordCell (G + 1) (H + 21)))

@[expose] public def cacheUpBody (G H W : ℕ) : Stmt :=
  .seq (cacheUpHead G H) (cacheNodeUp H W)

@[expose] public def cacheUp74 (G H W : ℕ) : Stmt :=
  .seq (bumpCell (G + 1) (G + 1) G 13) (whileCell G (cacheUpBody G H W))

section semantics
variable {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ)

@[expose] public noncomputable def upCoverFields (x : RankRouteNode A) :
    List (Option (List (ℝ × (ℝ × ℝ)))) :=
  (rankRouteKids start stop x).map fun y ↦ (y.value start stop center R lo hi).cover

@[expose] public noncomputable def upHitFields (x : RankRouteNode A) :
    List (Option (List (ℝ × (ℝ × ℝ)))) :=
  (rankRouteKids start stop x).map fun y ↦ (y.value start stop center R lo hi).hit

@[expose] public noncomputable def upDataWeight (x : RankRouteNode A) : ℕ :=
  arcFieldPieceCount (x.value start stop center R lo hi).cover +
    arcFieldPieceCount (x.value start stop center R lo hi).hit

public theorem upCoverFields_length (x : RankRouteNode A) :
    (upCoverFields start stop center R lo hi x).length = x.childCount start stop := by
  simp [upCoverFields, RankRouteNode.childCount]

public theorem upHitFields_length (x : RankRouteNode A) :
    (upHitFields start stop center R lo hi x).length = x.childCount start stop := by
  simp [upHitFields, RankRouteNode.childCount]

public theorem upCoverFields_getD {x y : RankRouteNode A} {j : ℕ}
    (hy : (rankRouteKids start stop x)[j]? = some y) :
    (upCoverFields start stop center R lo hi x).getD j none =
      (y.value start stop center R lo hi).cover := by
  simp [upCoverFields, List.getD_eq_getElem?_getD, List.getElem?_map, hy]

public theorem upHitFields_getD {x y : RankRouteNode A} {j : ℕ}
    (hy : (rankRouteKids start stop x)[j]? = some y) :
    (upHitFields start stop center R lo hi x).getD j none =
      (y.value start stop center R lo hi).hit := by
  simp [upHitFields, List.getD_eq_getElem?_getD, List.getElem?_map, hy]

public theorem upValue_eq (x : RankRouteNode A) :
    mergeArcFieldMin R lo (x.value start stop center R lo hi).own
        (foldArcChildMax R lo (upCoverFields start stop center R lo hi x)) =
      (x.value start stop center R lo hi).cover ∧
    mergeArcFieldMin R lo (x.value start stop center R lo hi).own
        (foldArcChildMin R lo (upHitFields start stop center R lo hi x)) =
      (x.value start stop center R lo hi).hit := by
  rcases Nat.eq_zero_or_pos (x.childCount start stop) with leaf | inner
  · have nil : rankRouteKids start stop x = [] := List.eq_nil_of_length_eq_zero leaf
    obtain ⟨c, h⟩ := RankRouteNode.value_leaf start stop center R lo hi x leaf
    have eC : upCoverFields start stop center R lo hi x = [] := by simp [upCoverFields, nil]
    have eH : upHitFields start stop center R lo hi x = [] := by simp [upHitFields, nil]
    rw [eC, eH]
    exact ⟨(nodeUp_mergeMin_none R lo _).trans c.symm, (nodeUp_mergeMin_none R lo _).trans h.symm⟩
  · obtain ⟨c, h⟩ := RankRouteNode.value_inner start stop center R lo hi x inner
    exact ⟨c.symm, h.symm⟩

end semantics

public structure UpTreeCaps (R lo hi : ℝ) (cap : ℕ) {h : ℕ}
    (T : RankThresholdTree RankArcCacheNode h) : Prop where
  pieces : RankArcTreePieceCap cap T
  folds : RankArcTreeFoldBound R lo (fun _ ↦ cap) T
  valid : RankArcTreeFieldsValid R lo hi T

public theorem upPieceCap_root {cap : ℕ} :
    ∀ {h : ℕ} {T : RankThresholdTree RankArcCacheNode h},
      RankArcTreePieceCap cap T → T.rootValue.pieceCount ≤ cap
  | _, .leaf _, p => p
  | _, .branch _ _ _, p => p.1

section caps
variable {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ)

public theorem upTreeCaps_kids {cap : ℕ} {x : RankRouteNode A}
    (hx : UpTreeCaps R lo hi cap (x.cache start stop center R lo hi)) :
    ∀ y ∈ rankRouteKids start stop x, UpTreeCaps R lo hi cap (y.cache start stop center R lo hi) := by
  obtain ⟨h, tr, es⟩ := x
  cases tr with
  | leaf interval => simp [rankRouteKids]
  | branch interval last ch =>
    intro y mem
    simp only [rankRouteKids, List.mem_map] at mem
    obtain ⟨i, _, rfl⟩ := mem
    obtain ⟨p, f, v⟩ := hx
    obtain ⟨-, p⟩ := p
    obtain ⟨-, f⟩ := f
    obtain ⟨-, v⟩ := v
    exact ⟨p i, f i, v i⟩

public theorem upTreeCaps_flat {cap depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (recs : List A)
    (root : UpTreeCaps R lo hi cap (buildRankArcCacheList start stop center R lo hi tree recs)) :
    ∀ x ∈ rankRouteFlat start stop tree recs,
      UpTreeCaps R lo hi cap (x.cache start stop center R lo hi) :=
  bfsForest_invariant _
    (fun x : RankRouteNode A ↦ UpTreeCaps R lo hi cap (x.cache start stop center R lo hi))
    (fun _ hx ↦ upTreeCaps_kids start stop center R lo hi hx) _ _ (by
      intro x mem
      obtain rfl := List.mem_singleton.mp mem
      exact root)

public theorem upFold_le {cap : ℕ} {x : RankRouteNode A}
    (hx : UpTreeCaps R lo hi cap (x.cache start stop center R lo hi)) (j : ℕ) :
    arcFieldPieceCount (foldArcChildMax R lo ((upCoverFields start stop center R lo hi x).take j)) ≤
        cap ∧
      arcFieldPieceCount (foldArcChildMin R lo ((upHitFields start stop center R lo hi x).take j)) ≤
        cap := by
  obtain ⟨h, tr, es⟩ := x
  cases tr with
  | leaf interval =>
    simp [upCoverFields, upHitFields, rankRouteKids, foldArcChildMax, foldArcChildMin,
      arcFieldPieceCount]
  | branch interval last ch =>
    obtain ⟨-, f, -⟩ := hx
    obtain ⟨f, -⟩ := f
    have eC : upCoverFields start stop center R lo hi ⟨_, .branch interval last ch, es⟩ =
        (List.finRange (last + 1)).map fun i ↦ (buildRankArcCacheList start stop center R lo hi
          (ch i) (childBlockList es start stop interval (ch i).block)).rootValue.cover := by
      simp only [upCoverFields, rankRouteKids, List.map_map]
      rfl
    have eH : upHitFields start stop center R lo hi ⟨_, .branch interval last ch, es⟩ =
        (List.finRange (last + 1)).map fun i ↦ (buildRankArcCacheList start stop center R lo hi
          (ch i) (childBlockList es start stop interval (ch i).block)).rootValue.hit := by
      simp only [upHitFields, rankRouteKids, List.map_map]
      rfl
    rw [eC, eH]
    exact ⟨(f j).1, (f j).2⟩

public theorem upKid_le {cap : ℕ} {x : RankRouteNode A}
    (hx : UpTreeCaps R lo hi cap (x.cache start stop center R lo hi)) (j : ℕ) :
    arcFieldPieceCount ((upCoverFields start stop center R lo hi x).getD j none) ≤ cap ∧
      arcFieldPieceCount ((upHitFields start stop center R lo hi x).getD j none) ≤ cap := by
  rcases hy : (rankRouteKids start stop x)[j]? with _ | y
  · simp [upCoverFields, upHitFields, List.getD_eq_getElem?_getD, List.getElem?_map, hy,
      arcFieldPieceCount]
  · rw [upCoverFields_getD start stop center R lo hi hy, upHitFields_getD start stop center R lo hi hy]
    have cy := upTreeCaps_kids start stop center R lo hi hx y (List.mem_of_getElem? hy)
    have root := upPieceCap_root cy.pieces
    exact ⟨(RankArcFieldMode.pieceCount_le .cover _).trans root,
      (RankArcFieldMode.pieceCount_le .hit _).trans root⟩

public theorem upCaps_room {cap outCap scrCap : ℕ} {x : RankRouteNode A}
    (hx : UpTreeCaps R lo hi cap (x.cache start stop center R lo hi))
    (outLe : cap ≤ outCap) (scrLe : 4 * cap ≤ scrCap) :
    (∀ j ≤ (upCoverFields start stop center R lo hi x).length,
      arcFieldPieceCount (foldArcChildMax R lo
        ((upCoverFields start stop center R lo hi x).take j)) ≤ outCap) ∧
    (∀ j < (upCoverFields start stop center R lo hi x).length,
      2 * (arcFieldPieceCount (foldArcChildMax R lo
        ((upCoverFields start stop center R lo hi x).take j)) +
        arcFieldPieceCount ((upCoverFields start stop center R lo hi x).getD j none)) ≤ scrCap) ∧
    (∀ j ≤ (upHitFields start stop center R lo hi x).length,
      arcFieldPieceCount (foldArcChildMin R lo
        ((upHitFields start stop center R lo hi x).take j)) ≤ outCap) ∧
    (∀ j < (upHitFields start stop center R lo hi x).length,
      2 * (arcFieldPieceCount (foldArcChildMin R lo
        ((upHitFields start stop center R lo hi x).take j)) +
        arcFieldPieceCount ((upHitFields start stop center R lo hi x).getD j none)) ≤ scrCap) ∧
    2 * (arcFieldPieceCount (x.value start stop center R lo hi).own +
      arcFieldPieceCount (foldArcChildMax R lo (upCoverFields start stop center R lo hi x))) ≤
      scrCap ∧
    2 * (arcFieldPieceCount (x.value start stop center R lo hi).own +
      arcFieldPieceCount (foldArcChildMin R lo (upHitFields start stop center R lo hi x))) ≤
      scrCap ∧
    arcFieldPieceCount (mergeArcFieldMin R lo (x.value start stop center R lo hi).own
      (foldArcChildMax R lo (upCoverFields start stop center R lo hi x))) ≤ outCap ∧
    arcFieldPieceCount (mergeArcFieldMin R lo (x.value start stop center R lo hi).own
      (foldArcChildMin R lo (upHitFields start stop center R lo hi x))) ≤ outCap := by
  have fold := upFold_le start stop center R lo hi hx
  have kid := upKid_le start stop center R lo hi hx
  have root := upPieceCap_root hx.pieces
  have own : arcFieldPieceCount (x.value start stop center R lo hi).own ≤ cap :=
    (RankArcFieldMode.pieceCount_le .own _).trans root
  have fullC := (fold (upCoverFields start stop center R lo hi x).length).1
  have fullH := (fold (upHitFields start stop center R lo hi x).length).2
  rw [List.take_length] at fullC fullH
  obtain ⟨vC, vH⟩ := upValue_eq start stop center R lo hi x
  have outC : arcFieldPieceCount (mergeArcFieldMin R lo (x.value start stop center R lo hi).own
      (foldArcChildMax R lo (upCoverFields start stop center R lo hi x))) ≤ cap := by
    rw [vC]; exact (RankArcFieldMode.pieceCount_le .cover _).trans root
  have outH : arcFieldPieceCount (mergeArcFieldMin R lo (x.value start stop center R lo hi).own
      (foldArcChildMin R lo (upHitFields start stop center R lo hi x))) ≤ cap := by
    rw [vH]; exact (RankArcFieldMode.pieceCount_le .hit _).trans root
  refine ⟨fun j _ ↦ (fold j).1.trans outLe, fun j _ ↦ ?_, fun j _ ↦ (fold j).2.trans outLe,
    fun j _ ↦ ?_, by omega, by omega, outC.trans outLe, outH.trans outLe⟩
  · have := (fold j).1
    have := (kid j).1
    omega
  · have := (fold j).2
    have := (kid j).2
    omega

end caps

public structure UpNodeInput {w : ℕ} {A : Type*} (m : Mem w) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (S : List (RankRouteNode A)) (nb t0 vb k : ℕ)
    (x : RankRouteNode A) : Prop where
  lowFits : x.tree.block.1 < 2 ^ w
  highFits : x.tree.block.2 < 2 ^ w
  lowCell : m (BitVec.ofNat w (nb + 13 * k)) = some (.word (BitVec.ofNat w x.tree.block.1))
  highCell : m (BitVec.ofNat w (nb + 13 * k + 1)) = some (.word (BitVec.ofNat w x.tree.block.2))
  countCell : m (BitVec.ofNat w (nb + 13 * k + 2)) =
    some (.word (BitVec.ofNat w (x.childCount start stop)))
  vbCell : m (BitVec.ofNat w (nb + 13 * k + 3)) = some (.word (BitVec.ofNat w vb))
  vbAbove : nb + 13 * S.length ≤ vb
  vbBelow : vb + x.childCount start stop ≤ t0
  ptrs : ∀ j < x.childCount start stop, m (BitVec.ofNat w (vb + j)) =
    some (.word (BitVec.ofNat w (nb + 13 * (bfsFirstChild (rankRouteKids start stop) S k + j))))
  own : ∃ e c, RankArcPackedFieldMemory (nb + 13 * k + 4) e c
      (x.value start stop center R lo hi).own m ∧
    nb + 13 * S.length ≤ e ∧ nb + 13 * S.length ≤ c ∧
    ∀ p, (x.value start stop center R lo hi).own = some p → e + p.length ≤ t0 ∧ c + 2 * p.length ≤ t0

public theorem NodeFieldMemory.mono_base {w d base base' top : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w}
    (h : NodeFieldMemory m d base top R lo hi f) (le : base' ≤ base) :
    NodeFieldMemory m d base' top R lo hi f := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := h
  exact ⟨e, c, packed, by omega, by omega, arrays⟩

public theorem UpNodeInput.ownField {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R lo hi : ℝ} {S : List (RankRouteNode A)} {nb t0 vb k : ℕ}
    {x : RankRouteNode A} (inp : UpNodeInput m start stop center R lo hi S nb t0 vb k x)
    (valid : RankArcNodeFieldsValid R lo hi (x.value start stop center R lo hi)) :
    NodeFieldMemory m (nb + 13 * k + 4) (nb + 13 * S.length) t0 R lo hi
      (x.value start stop center R lo hi).own := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := inp.own
  refine ⟨e, c, packed, he, hc, fun p hp ↦ ?_⟩
  obtain ⟨h1, h2⟩ := arrays p hp
  obtain ⟨target, rep⟩ := valid .own
  change arcFieldRepresents R lo hi (x.value start stop center R lo hi).own target at rep
  rw [hp] at rep
  obtain ⟨g, -, gv, -⟩ := rep
  exact ⟨h1, h2, g, gv⟩

public theorem UpNodeInput.frame {w : ℕ} {A : Type*} {m m' : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R lo hi : ℝ} {S : List (RankRouteNode A)} {nb t0 vb k : ℕ}
    {x : RankRouteNode A} (inp : UpNodeInput m start stop center R lo hi S nb t0 vb k x)
    (hk : k < S.length) (fits : t0 < 2 ^ w)
    (hdr : Same (nb + 13 * k) (nb + 13 * k + 7) m m') (data : Same (nb + 13 * S.length) t0 m m') :
    UpNodeInput m' start stop center R lo hi S nb t0 vb k x := by
  have vA := inp.vbAbove
  have vB := inp.vbBelow
  obtain ⟨e, c, packed, he, hc, arrays⟩ := inp.own
  refine ⟨inp.lowFits, inp.highFits, ?_, ?_, ?_, ?_, vA, vB, fun j hj ↦ ?_,
    ⟨e, c, ?_, he, hc, arrays⟩⟩
  · rw [hdr.read (by omega) (by omega) (by omega)]; exact inp.lowCell
  · rw [hdr.read (by omega) (by omega) (by omega)]; exact inp.highCell
  · rw [hdr.read (by omega) (by omega) (by omega)]; exact inp.countCell
  · rw [hdr.read (by omega) (by omega) (by omega)]; exact inp.vbCell
  · rw [data.read (by omega) (by omega) (by omega)]; exact inp.ptrs j hj
  · cases hf : (x.value start stop center R lo hi).own with
    | none =>
      rw [hf] at packed
      exact packed.of_same (hdr.mono (by omega) (by omega))
        (fun i _ li ui ↦ absurd ui (by simp [arcFieldPieceCount]; omega))
        (fun i _ li ui ↦ absurd ui (by simp [arcFieldPieceCount]; omega))
    | some p =>
      rw [hf] at packed
      obtain ⟨h1, h2⟩ := arrays p hf
      exact packed.of_same (hdr.mono (by omega) (by omega)) (data.mono he (by simp [arcFieldPieceCount]; omega))
        (data.mono hc (by simp [arcFieldPieceCount]; omega))

public structure UpFrame {w : ℕ} (G H W nb N t0 Z : ℕ) (m m' : Mem w) : Prop where
  keeps : Keeps (G + 2) nb Z m m'
  hdr : ∀ k < N, Same (nb + 13 * k) (nb + 13 * k + 7) m m'
  data : Same (nb + 13 * N) t0 m m'
  low : Same 0 (H + 2) m m'
  bases : Same (H + 8) (H + 14) m m'
  gap : Same (H + 32) W m m'
  mid : Same (W + 17) G m m'

public theorem UpFrame.trans {w G H W nb N t0 Z : ℕ} {m₁ m₂ m₃ : Mem w}
    (h₁ : UpFrame G H W nb N t0 Z m₁ m₂) (h₂ : UpFrame G H W nb N t0 Z m₂ m₃) :
    UpFrame G H W nb N t0 Z m₁ m₃ :=
  ⟨h₁.keeps.trans h₂.keeps, fun k hk ↦ (h₁.hdr k hk).trans (h₂.hdr k hk), h₁.data.trans h₂.data,
    h₁.low.trans h₂.low, h₁.bases.trans h₂.bases, h₁.gap.trans h₂.gap, h₁.mid.trans h₂.mid⟩

public theorem UpFrame.of_low {w G H W nb N t0 Z : ℕ} {m m' : Mem w} (above : G + 2 ≤ nb)
    (nbZ : nb ≤ Z) (keeps : Keeps (G + 2) nb nb m m') (low : Same 0 (H + 2) m m')
    (bases : Same (H + 8) (H + 14) m m') (gap : Same (H + 32) W m m') (mid : Same (W + 17) G m m') :
    UpFrame G H W nb N t0 Z m m' :=
  ⟨keeps.mono le_rfl le_rfl nbZ, fun k _ ↦ keeps.same (by omega) (Or.inr (by omega)),
    keeps.same (by omega) (Or.inr (by omega)), low, bases, gap, mid⟩

public theorem UpFrame.of_node {w G H W nb N t0 Z i t : ℕ} {m m' : Mem w}
    (above : G + 2 ≤ nb) (loop : W + 17 ≤ G) (hi : i < N) (dataAbove : nb + 13 * N ≤ t0)
    (tt : t0 ≤ t)
    (keep : Keeps (W + 17) (nb + 13 * i + 7) Z m m') (same : Same (nb + 13 * i + 13) t m m')
    (low : NodeUpLow H W m m') :
    UpFrame G H W nb N t0 Z m m' := by
  refine ⟨keep.mono (by omega) (by omega) le_rfl, fun k hk ↦ ?_, same.mono (by omega) tt,
    low.low, low.bases, low.gap, keep.same le_rfl (Or.inl (by omega))⟩
  rcases Nat.lt_or_ge i k with lt | ge
  · exact same.mono (by omega) (by omega)
  · exact keep.same (by omega) (Or.inl (by omega))

public theorem FoldControl.of_low {w H : ℕ} {lo R : ℝ} {ae ac se sc oe oc : ℕ} {m m' : Mem w}
    (control : FoldControl m H lo R ae ac se sc oe oc) (fits : H + 14 < 2 ^ w)
    (low : Same 0 (H + 2) m m') (bases : Same (H + 8) (H + 14) m m') :
    FoldControl m' H lo R ae ac se sc oe oc := by
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [low.read (by omega) (by omega) (by omega)]; exact c0
  · rw [low.read (by omega) (by omega) (by omega)]; exact c1
  · rw [bases.read (by omega) (by omega) (by omega)]; exact c8
  · rw [bases.read (by omega) (by omega) (by omega)]; exact c9
  · rw [bases.read (by omega) (by omega) (by omega)]; exact c10
  · rw [bases.read (by omega) (by omega) (by omega)]; exact c11
  · rw [bases.read (by omega) (by omega) (by omega)]; exact c12
  · rw [bases.read (by omega) (by omega) (by omega)]; exact c13

public theorem cacheUpHead_spec {w G H W nb i : ℕ} {m : Mem w}
    (order : H + 32 ≤ W) (loop : W + 17 ≤ G) (above : G + 2 ≤ nb) (fits : nb + 13 * (i + 1) < 2 ^ w)
    (cnt : m (BitVec.ofNat w G) = some (.word (BitVec.ofNat w (i + 1))))
    (ptr : m (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w (nb + 13 * (i + 1))))) :
    MemSpec (cacheUpHead G H) m fun k m' ↦
      m' (BitVec.ofNat w G) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w (nb + 13 * i))) ∧
      m' (BitVec.ofNat w (H + 21)) = some (.word (BitVec.ofNat w (nb + 13 * i))) ∧
      Keeps (G + 2) nb nb m m' ∧ Same 0 (H + 2) m m' ∧ Same (H + 8) (H + 14) m m' ∧
      Same (H + 22) (H + 23) m m' ∧ Same (H + 32) W m m' ∧ Same (W + 17) G m m' ∧ k = 16 := by
  unfold cacheUpHead
  mstep subConstCell_spec (k := 1) cnt
  mstep subConstCell_spec (k := 13) (aSlot := G + 1) (by cell_read)
  mlast copyWordCell_spec (src := G + 1) (by cell_read)
  have e1 : i + 1 - 1 = i := by omega
  have e2 : nb + 13 * (i + 1) - 13 = nb + 13 * i := by omega
  rw [e1, e2]
  refine ⟨by cell_read, by cell_read, by cell_read, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact Keeps.update (Keeps.update (Keeps.cellUpdate _ _ (by omega) (Or.inl (by omega)))
      (by omega) (Or.inl (by omega))) (by omega) (Or.inl (by omega))
  all_goals exact Same.update (Same.update (Same.update (Same.refl _ _ _) (by omega) (by omega))
      (by omega) (by omega)) (by omega) (by omega)

@[expose] public def UpLoopInv {w : ℕ} {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) (S : List (RankRouteNode A)) (G H W nb t0 Z : ℕ) (m₀ : Mem w) (i : ℕ)
    (m : Mem w) : Prop :=
  i ≤ S.length ∧
  m (BitVec.ofNat w G) = some (.word (BitVec.ofNat w i)) ∧
  m (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w (nb + 13 * i))) ∧
  UpFrame G H W nb S.length t0 Z m₀ m ∧
  ∃ t, t0 ≤ t ∧ t ≤ t0 + 3 * ((S.drop i).map (upDataWeight start stop center R lo hi)).sum ∧
    m (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t)) ∧
    ∀ k x, i ≤ k → S[k]? = some x →
      NodeFieldMemory m (nb + 13 * k + 7) (nb + 13 * k + 13) t R lo hi
        (x.value start stop center R lo hi).cover ∧
      NodeFieldMemory m (nb + 13 * k + 10) (nb + 13 * k + 13) t R lo hi
        (x.value start stop center R lo hi).hit

@[expose] public noncomputable def upStepCost {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (S : List (RankRouteNode A)) (i : ℕ) : ℕ :=
  ((S[i]?).map (rankArcFlatUpCost start stop center R lo hi)).getD 0 + 16

public theorem drop_sum_le {α : Type*} (g : α → ℕ) (S : List α) (i : ℕ) :
    ((S.drop i).map g).sum ≤ (S.map g).sum := by
  have := congrArg (fun l ↦ (l.map g).sum) (List.take_append_drop i S)
  simp only [List.map_append, List.sum_append] at this
  omega

public theorem sum_range_getElem? {α : Type*} (f : α → ℕ) (S : List α) :
    ∑ i ∈ Finset.range S.length, ((S[i]?).map f).getD 0 = (S.map f).sum := by
  have key : ∀ n ≤ S.length, ∑ i ∈ Finset.range n, ((S[i]?).map f).getD 0 =
      ((S.take n).map f).sum := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have at_n : S[n]? = some S[n] := List.getElem?_eq_getElem (by omega)
      rw [Finset.sum_range_succ, ih (by omega), sum_take_step f at_n, at_n]
      rfl
  rw [key _ le_rfl, List.take_length]

theorem upDone_frame {w d base t t' a G nb : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m m₁ m₂ : Mem w}
    (h : NodeFieldMemory m d base t R lo hi f) (above : G + 2 ≤ nb) (dLow : a + 13 ≤ d)
    (dHigh : d + 3 ≤ t) (bLow : a + 13 ≤ base) (nbA : nb ≤ a) (tt : t ≤ t')
    (head : Keeps (G + 2) nb nb m m₁) (same : Same (a + 13) t m₁ m₂) :
    NodeFieldMemory m₂ d base t' R lo hi f :=
  ((h.frame (head.same (by omega) (Or.inr (by omega))) (head.same (by omega) (Or.inr (by omega)))).frame
    (same.mono (by omega) (by omega)) (same.mono (by omega) le_rfl)).mono_top tt

public theorem cacheUpBody_spec {w G H W nb t0 ae ac se sc oe oc scrCap outCap cap : ℕ}
    {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ} {R lo hi : ℝ}
    {depth : ℕ} {tree : RankThresholdTree (ℕ × ℕ) depth} {recs : List A}
    {S : List (RankRouteNode A)} {vb : ℕ → ℕ} {m₀ m : Mem w} {i : ℕ}
    (hS : S = rankRouteFlat start stop tree recs)
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loop : W + 17 ≤ G) (above : G + 2 ≤ nb) (positive : lo < hi)
    (dataAbove : nb + 13 * S.length ≤ t0)
    (dataRoom : t0 + 3 * (S.map (upDataWeight start stop center R lo hi)).sum ≤ ae)
    (caps : ∀ x ∈ S, UpTreeCaps R lo hi cap (x.cache start stop center R lo hi))
    (outLe : cap ≤ outCap) (scrLe : 4 * cap ≤ scrCap)
    (control : FoldControl m₀ H lo R ae ac se sc oe oc)
    (input : ∀ k x, S[k]? = some x →
      UpNodeInput m₀ start stop center R lo hi S nb t0 (vb k) k x)
    (inv : UpLoopInv start stop center R lo hi S G H W nb t0 (oc + 2 * outCap) m₀ (i + 1) m) :
    MemSpec (cacheUpBody G H W) m fun k m' ↦
      UpLoopInv start stop center R lo hi S G H W nb t0 (oc + 2 * outCap) m₀ i m' ∧
      k ≤ upStepCost start stop center R lo hi S i := by
  obtain ⟨iLe, cntCell, ptrCell, frame, t, t0t, tLe, tCell, done⟩ := inv
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fitsZ⟩ := sp
  have iLt : i < S.length := by omega
  obtain ⟨x, at_i⟩ : ∃ x, S[i]? = some x := ⟨S[i], List.getElem?_eq_getElem iLt⟩
  have sumLe := drop_sum_le (upDataWeight start stop center R lo hi) S (i + 1)
  have step := sum_drop_step (upDataWeight start stop center R lo hi) at_i
  have sumLe' := drop_sum_le (upDataWeight start stop center R lo hi) S i
  have capsX := caps x (List.mem_of_getElem? at_i)
  have validX : RankArcNodeFieldsValid R lo hi (x.value start stop center R lo hi) :=
    RankArcTreeFieldsValid.rootValid capsX.valid
  have inp := input i x at_i
  have vA := inp.vbAbove
  have vB := inp.vbBelow
  obtain ⟨cAcc, cScr, hAcc, hScr, cMerge, hMerge, cOut, hOut⟩ :=
    upCaps_room start stop center R lo hi capsX outLe scrLe
  obtain ⟨vC, vH⟩ := upValue_eq start stop center R lo hi x
  have gx : upDataWeight start stop center R lo hi x =
      arcFieldPieceCount (x.value start stop center R lo hi).cover +
        arcFieldPieceCount (x.value start stop center R lo hi).hit := rfl
  have lenC := upCoverFields_length start stop center R lo hi x
  have lenH := upHitFields_length start stop center R lo hi x
  unfold cacheUpBody
  refine MemSpec.bind (cacheUpHead_spec (i := i) ctrl loop above (by omega) cntCell ptrCell) ?_
  rintro k₁ m₁ ⟨c0, c1, c21, hKeep, hLow, hBases, hTop, hGap, hMid, rfl⟩
  have fr01 : UpFrame G H W nb S.length t0 (oc + 2 * outCap) m₀ m₁ :=
    frame.trans (UpFrame.of_low above (by omega) hKeep hLow hBases hGap hMid)
  have hdrI := fr01.hdr i iLt

  have kidsAt : ∀ j < x.childCount start stop, ∃ y,
      (rankRouteKids start stop x)[j]? = some y ∧
      S[bfsFirstChild (rankRouteKids start stop) S i + j]? = some y ∧
      i < bfsFirstChild (rankRouteKids start stop) S i := by
    intro j hj
    obtain ⟨y, hy⟩ : ∃ y, (rankRouteKids start stop x)[j]? = some y :=
      ⟨_, List.getElem?_eq_getElem hj⟩
    refine ⟨y, hy, ?_, ?_⟩
    · subst hS
      rw [rankRouteFlat_child start stop tree recs at_i hj, hy]
    · subst hS
      exact rankRouteFlat_lt_firstChild start stop tree recs at_i (by omega)
  have kidField : ∀ j < x.childCount start stop,
      FoldChildMemory m₁ (nb + 13 * i + 13) t
          (nb + 13 * (bfsFirstChild (rankRouteKids start stop) S i + j) + 7) R lo hi
          ((upCoverFields start stop center R lo hi x).getD j none) ∧
      FoldChildMemory m₁ (nb + 13 * i + 13) t
          (nb + 13 * (bfsFirstChild (rankRouteKids start stop) S i + j) + 10) R lo hi
          ((upHitFields start stop center R lo hi x).getD j none) := by
    intro j hj
    obtain ⟨y, hy, child, lt⟩ := kidsAt j hj
    have kLt : bfsFirstChild (rankRouteKids start stop) S i + j < S.length :=
      (List.getElem?_eq_some_iff.mp child).1
    obtain ⟨dc, dh⟩ := done _ y (by omega) child
    rw [upCoverFields_getD start stop center R lo hi hy, upHitFields_getD start stop center R lo hi hy]
    have sC := (dc.frame (hKeep.same (by omega) (Or.inr (by omega)))
      (hKeep.same (by omega) (Or.inr (by omega))))
    have sH := (dh.frame (hKeep.same (by omega) (Or.inr (by omega)))
      (hKeep.same (by omega) (Or.inr (by omega))))
    exact ⟨sC.toFold (by omega) (by omega) (by omega) le_rfl,
      sH.toFold (by omega) (by omega) (by omega) le_rfl⟩
  have ownMem : NodeFieldMemory m₁ (nb + 13 * i + 4) (nb + 13 * i + 13) t R lo hi
      (x.value start stop center R lo hi).own :=
    (((inp.ownField validX).frame (hdrI.mono (by omega) (by omega)) fr01.data).mono_base
      (by omega)).mono_top t0t
  refine MemSpec.mono (cacheNodeUp_spec (a := nb + 13 * i) (t := t) (vb := vb i)
    (own := (x.value start stop center R lo hi).own)
    (fsC := upCoverFields start stop center R lo hi x)
    (fsH := upHitFields start stop center R lo hi x)
    (addr := fun j ↦ nb + 13 * (bfsFirstChild (rankRouteKids start stop) S i + j))
    space ctrl positive (by omega) (by omega) (by rw [lenC, lenH]) (by omega)
    (by rw [lenC]; omega) cAcc cScr hAcc hScr cMerge hMerge cOut hOut
    (by rw [vC, vH]; rw [gx] at step; omega)
    (control.of_low (by omega) fr01.low fr01.bases) c21
    (by rw [hTop.read (by omega) (by omega) (by omega)]; exact tCell)
    (by rw [lenC, hdrI.read (by omega) (by omega) (by omega)]; exact inp.countCell)
    (by rw [hdrI.read (by omega) (by omega) (by omega)]; exact inp.vbCell)
    (fun j hj ↦ by
      rw [lenC] at hj
      rw [fr01.data.read (by omega) (by omega) (by omega)]
      exact inp.ptrs j hj)
    (fun j hj ↦ (kidField j (by rwa [lenC] at hj)).1)
    (fun j hj ↦ (kidField j (by rwa [lenC] at hj)).2)
    ownMem) ?_
  rintro k₂ m₂ ⟨t', tt', t'Le, c22, -, cover', hit', keep, same, low, cost⟩
  rw [vC] at cover'
  rw [vH] at hit'
  rw [vC, vH] at t'Le
  have fr12 : UpFrame G H W nb S.length t0 (oc + 2 * outCap) m₁ m₂ :=
    UpFrame.of_node above loop iLt dataAbove (by omega) keep same low
  refine ⟨⟨by omega, ?_, ?_, fr01.trans fr12, t', by omega, ?_, c22, ?_⟩, ?_⟩
  · rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact c0
  · rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact c1
  · rw [gx] at step
    omega
  · intro k y hk hy
    have kLt : k < S.length := (List.getElem?_eq_some_iff.mp hy).1
    rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · rw [at_i] at hy
      cases hy
      exact ⟨cover', hit'⟩
    · obtain ⟨dc, dh⟩ := done k y (by omega) hy
      exact ⟨upDone_frame dc above (by omega) (by omega) (by omega) (by omega) tt' hKeep same,
        upDone_frame dh above (by omega) (by omega) (by omega) (by omega) tt' hKeep same⟩
  · have hc : rankArcFlatUpCost start stop center R lo hi x =
        foldPrefixCost (foldArcChildMax R lo) (upCoverFields start stop center R lo hi x) +
          foldPrefixCost (foldArcChildMin R lo) (upHitFields start stop center R lo hi x) +
          700 * (2 * arcFieldPieceCount (x.value start stop center R lo hi).own +
            arcFieldPieceCount (foldArcChildMax R lo (upCoverFields start stop center R lo hi x)) +
            arcFieldPieceCount (foldArcChildMin R lo (upHitFields start stop center R lo hi x))) +
          360 * ((upCoverFields start stop center R lo hi x).length + 1) + 700 := rfl
    have hs : upStepCost start stop center R lo hi S i =
        rankArcFlatUpCost start stop center R lo hi x + 16 := by
      unfold upStepCost
      rw [at_i]
      rfl
    rw [hs, hc]
    omega

public theorem NodeFieldMemory.clean {w d base top nb T : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m : Mem w} {mutable : Set ℕ}
    (h : NodeFieldMemory m d base top R lo hi f) (bLow : nb ≤ base) (dLow : nb ≤ d)
    (dHigh : d + 3 ≤ T) (tLe : top ≤ T) (disj : Disjoint mutable (Ico nb T)) :
    ∃ e c, RankArcPackedFieldMemory d e c f m ∧
      Disjoint (rankArcPackedFieldAddresses d (arcFieldPieceCount f) e c) mutable := by
  obtain ⟨e, c, packed, he, hc, arrays⟩ := h
  refine ⟨e, c, packed, Disjoint.mono_left ?_ disj.symm⟩
  intro z hz
  simp only [rankArcPackedFieldAddresses, mem_union, mem_Ico] at hz ⊢
  cases f with
  | none =>
    simp only [arcFieldPieceCount, Option.map_none, Option.getD_none] at hz
    rcases hz with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega
  | some p =>
    obtain ⟨a1, a2, -⟩ := arrays p rfl
    simp only [arcFieldPieceCount, Option.map_some, Option.getD_some] at hz
    rcases hz with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;> omega

public theorem upPacked_node {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R lo hi : ℝ} {S : List (RankRouteNode A)} {nb t0 vb k T : ℕ}
    {x : RankRouteNode A} {mutable : Set ℕ}
    (inp : UpNodeInput m start stop center R lo hi S nb t0 vb k x) (hk : k < S.length)
    (fo : NodeFieldMemory m (nb + 13 * k + 4) nb T R lo hi (x.value start stop center R lo hi).own)
    (fc : NodeFieldMemory m (nb + 13 * k + 7) nb T R lo hi (x.value start stop center R lo hi).cover)
    (fh : NodeFieldMemory m (nb + 13 * k + 10) nb T R lo hi (x.value start stop center R lo hi).hit)
    (t0T : t0 ≤ T) (fits : T < 2 ^ w) (disj : Disjoint mutable (Ico nb T)) :
    RankArcPackedNodeMemory mutable (nb + 13 * k) (x.childCount start stop) vb
      (x.value start stop center R lo hi) m := by
  have vA := inp.vbAbove
  have vB := inp.vbBelow
  have iv := (RankRouteNode.value_own start stop center R lo hi x).1
  refine ⟨by omega, Disjoint.mono_left ?_ disj.symm, by rw [iv]; exact inp.lowFits,
    by rw [iv]; exact inp.highFits, by rw [iv]; exact inp.lowCell, by rw [iv]; exact inp.highCell,
    ⟨by omega, by omega, by omega, inp.countCell, inp.vbCell⟩, ?_⟩
  · intro z hz
    simp only [mem_Ico] at hz ⊢
    omega
  · intro mode
    cases mode with
    | own => exact fo.clean le_rfl (by omega) (by omega) le_rfl disj
    | cover => exact fc.clean le_rfl (by omega) (by omega) le_rfl disj
    | hit => exact fh.clean le_rfl (by omega) (by omega) le_rfl disj

public theorem upPacked_tree {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {R lo hi : ℝ} {depth : ℕ} {tree : RankThresholdTree (ℕ × ℕ) depth}
    {recs : List A} {nb t0 T : ℕ} {vb : ℕ → ℕ} {mutable : Set ℕ}
    (hyp : ∀ k x, (rankRouteFlat start stop tree recs)[k]? = some x →
      UpNodeInput m start stop center R lo hi (rankRouteFlat start stop tree recs) nb t0 (vb k) k x ∧
      NodeFieldMemory m (nb + 13 * k + 4) nb T R lo hi (x.value start stop center R lo hi).own ∧
      NodeFieldMemory m (nb + 13 * k + 7) nb T R lo hi (x.value start stop center R lo hi).cover ∧
      NodeFieldMemory m (nb + 13 * k + 10) nb T R lo hi (x.value start stop center R lo hi).hit)
    (t0T : t0 ≤ T) (fits : T < 2 ^ w) (disj : Disjoint mutable (Ico nb T)) :
    ∀ {h : ℕ} (tr : RankThresholdTree (ℕ × ℕ) h) (es : List A) (k : ℕ),
      (rankRouteFlat start stop tree recs)[k]? = some ⟨h, tr, es⟩ →
      RankArcPackedTreeMemory mutable m (nb + 13 * k)
        (buildRankArcCacheList start stop center R lo hi tr es) := by
  intro h tr
  induction tr with
  | leaf interval =>
    intro es k hk
    obtain ⟨inp, fo, fc, fh⟩ := hyp k _ hk
    have kLt := (List.getElem?_eq_some_iff.mp hk).1
    exact .leaf (upPacked_node inp kLt fo fc fh t0T fits disj)
  | branch interval last ch ih =>
    intro es k hk
    obtain ⟨inp, fo, fc, fh⟩ := hyp k _ hk
    have kLt := (List.getElem?_eq_some_iff.mp hk).1
    have vA := inp.vbAbove
    have vB := inp.vbBelow
    have cnt : RankRouteNode.childCount start stop
        (⟨_, .branch interval last ch, es⟩ : RankRouteNode A) = last + 1 := by
      simp [RankRouteNode.childCount, rankRouteKids]
    have node := upPacked_node inp kLt fo fc fh t0T fits disj
    rw [cnt] at node vB
    refine .branch (fun i ↦ nb + 13 * (bfsFirstChild (rankRouteKids start stop)
      (rankRouteFlat start stop tree recs) k + i.val)) node (by omega) ?_ ?_ ?_
    · refine Disjoint.mono_left ?_ disj.symm
      intro z hz
      simp only [mem_Ico] at hz ⊢
      omega
    · intro i
      exact inp.ptrs i.val (by rw [cnt]; exact i.isLt)
    · intro i
      have child : (rankRouteFlat start stop tree recs)[bfsFirstChild (rankRouteKids start stop)
          (rankRouteFlat start stop tree recs) k + i.val]? =
          some ⟨_, ch i, childBlockList es start stop interval (ch i).block⟩ := by
        rw [rankRouteFlat_child start stop tree recs hk (by rw [cnt]; exact i.isLt)]
        simp only [rankRouteKids, List.getElem?_map]
        rw [List.getElem?_eq_getElem (by have := i.isLt; simp; omega)]
        simp
      exact ih i _ _ child

public theorem cacheUp74_spec {w G H W nb t0 ae ac se sc oe oc scrCap outCap cap : ℕ}
    {A : Type*} {start stop : A → ℕ} {center : A → ℝ × ℝ} {R lo hi : ℝ}
    {depth : ℕ} {tree : RankThresholdTree (ℕ × ℕ) depth} {recs : List A}
    {vb : ℕ → ℕ} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loopAbove : W + 17 ≤ G) (loopBelow : G + 2 ≤ 160) (nodesAbove : 256 ≤ nb)
    (positive : lo < hi)
    (dataAbove : nb + 13 * (rankRouteFlat start stop tree recs).length ≤ t0)
    (dataRoom : t0 + 3 * ((rankRouteFlat start stop tree recs).map
      (upDataWeight start stop center R lo hi)).sum ≤ ae)
    (caps : UpTreeCaps R lo hi cap (buildRankArcCacheList start stop center R lo hi tree recs))
    (outLe : cap ≤ outCap) (scrLe : 4 * cap ≤ scrCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (countCell : m (BitVec.ofNat w G) =
      some (.word (BitVec.ofNat w (rankRouteFlat start stop tree recs).length)))
    (baseCell : m (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w nb)))
    (topCell : m (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t0)))
    (input : ∀ k x, (rankRouteFlat start stop tree recs)[k]? = some x →
      UpNodeInput m start stop center R lo hi (rankRouteFlat start stop tree recs) nb t0 (vb k) k x) :
    MemSpec (cacheUp74 G H W) m fun k m' ↦ ∃ T, t0 ≤ T ∧
      T ≤ t0 + 3 * ((rankRouteFlat start stop tree recs).map
        (upDataWeight start stop center R lo hi)).sum ∧
      m' (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w T)) ∧
      (∀ mutable : Set ℕ, Disjoint mutable (Ico nb T) →
        RankArcPackedTreeMemory mutable m' nb
          (buildRankArcCacheList start stop center R lo hi tree recs)) ∧
      Keeps (G + 2) nb (oc + 2 * outCap) m m' ∧ Same 160 256 m m' ∧
      Same (nb + 13 * (rankRouteFlat start stop tree recs).length) t0 m m' ∧
      Same 0 (H + 2) m m' ∧ Same (H + 8) (H + 14) m m' ∧ Same (H + 32) W m m' ∧
      Same (W + 17) G m m' ∧
      k ≤ ((rankRouteFlat start stop tree recs).map
          (rankArcFlatUpCost start stop center R lo hi)).sum +
        20 * (rankRouteFlat start stop tree recs).length + 23 := by
  set S := rankRouteFlat start stop tree recs with hS
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fitsZ⟩ := sp
  have sumAll := drop_sum_le (upDataWeight start stop center R lo hi) S 0
  have capsAll := upTreeCaps_flat start stop center R lo hi tree recs caps
  unfold cacheUp74
  refine MemSpec.bind (bumpCell_spec (dst := G + 1) (aSlot := G + 1) (bSlot := G) (mult := 13)
    baseCell countCell) ?_
  rintro k₁ m₁ ⟨rfl, rfl⟩
  refine MemSpec.mono (MemSpec.countdown (slot := G)
    (UpLoopInv start stop center R lo hi S G H W nb t0 (oc + 2 * outCap) m)
    (upStepCost start stop center R lo hi S) (by omega)
    (fun i m' inv ↦ ⟨by have := inv.1; omega, inv.2.1⟩)
    (fun i m' inv ↦ cacheUpBody_spec hS space ctrl loopAbove (by omega) positive dataAbove dataRoom
      capsAll outLe scrLe control input inv)
    (N := S.length) ?_) ?_
  · refine ⟨le_rfl, by cell_read, by cell_read, ?_, t0, le_rfl, by omega, by cell_read, ?_⟩
    · exact UpFrame.of_low (by omega) (by omega)
        (Keeps.cellUpdate _ _ (by omega) (Or.inl (by omega)))
        (Same.update (Same.refl _ _ _) (by omega) (by omega))
        (Same.update (Same.refl _ _ _) (by omega) (by omega))
        (Same.update (Same.refl _ _ _) (by omega) (by omega))
        (Same.update (Same.refl _ _ _) (by omega) (by omega))
    · intro k x hk hx
      have := (List.getElem?_eq_some_iff.mp hx).1
      omega
  · rintro k m' ⟨⟨-, -, -, fr, T, t0T, TLe, TCell, done⟩, cost⟩
    simp only [List.drop_zero] at TLe
    have TFits : T < 2 ^ w := by omega
    refine ⟨T, t0T, TLe, TCell, fun mutable disj ↦ ?_, fr.keeps.mono le_rfl le_rfl le_rfl,
      fr.keeps.same (by omega) (Or.inl (by omega)), fr.data, fr.low, fr.bases, fr.gap, fr.mid, ?_⟩
    · have tree := upPacked_tree (m := m') (vb := vb) (T := T) (t0 := t0) (nb := nb)
        (fun k x hk ↦ by
          have kLt := (List.getElem?_eq_some_iff.mp hk).1
          have inp := input k x hk
          have vA := inp.vbAbove
          have cx := capsAll x (List.mem_of_getElem? hk)
          obtain ⟨dc, dh⟩ := done k x (Nat.zero_le _) hk
          refine ⟨inp.frame kLt (by omega) (fr.hdr k kLt) fr.data, ?_, dc.mono_base (by omega),
            dh.mono_base (by omega)⟩
          exact ((((inp.ownField (RankArcTreeFieldsValid.rootValid cx.valid)).frame
            ((fr.hdr k kLt).mono (by omega) (by omega)) fr.data)).mono_base (by omega)).mono_top t0T)
        t0T TFits disj tree recs 0 (rankRouteFlat_head start stop tree recs)
      simpa using tree
    · have total := sum_range_getElem? (rankArcFlatUpCost start stop center R lo hi) S
      unfold upStepCost at cost
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul] at cost
      omega

public theorem upDataWeight_sum_le {A : Type*} (start stop : A → ℕ) (center : A → ℝ × ℝ)
    (R lo hi : ℝ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (recs : List A) :
    ((rankRouteFlat start stop tree recs).map (upDataWeight start stop center R lo hi)).sum ≤
      rankArcCacheTotalPieces (buildRankArcCacheList start stop center R lo hi tree recs) := by
  rw [← rankRouteFlat_totalPieces start stop center R lo hi tree recs]
  refine List.sum_le_sum fun x _ ↦ ?_
  unfold upDataWeight RankArcCacheNode.pieceCount
  omega

public theorem cacheUp74_canonical_spec {w G H W nb t0 ae ac se sc oe oc scrCap outCap M n len : ℕ}
    {start stop : Fin M → ℕ} {center : Fin M → ℝ × ℝ} {R left right : ℝ}
    {vb : ℕ → ℕ} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (ctrl : H + 32 ≤ W)
    (loopAbove : W + 17 ≤ G) (loopBelow : G + 2 ≤ 160) (nodesAbove : 256 ≤ nb)
    (positive : left < right) (proper : ∀ i, start i < stop i)
    (full : ∀ i, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center i).1) ^ 2)
    (lenPos : 0 < len) (lenFit : len ≤ 2 * M + 1) (count : 2 * M ≤ n ^ 2 + 3 * n)
    (outLe : rankArcExplicitCap M ≤ outCap) (scrLe : 4 * rankArcExplicitCap M ≤ scrCap)
    (dataAbove : nb + 13 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
      (List.finRange M)).length ≤ t0)
    (dataRoom : t0 + 3 * rankArcExplicitCap M ≤ ae)
    (control : FoldControl m H left R ae ac se sc oe oc)
    (countCell : m (BitVec.ofNat w G) = some (.word (BitVec.ofNat w
      (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length)))
    (baseCell : m (BitVec.ofNat w (G + 1)) = some (.word (BitVec.ofNat w nb)))
    (topCell : m (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w t0)))
    (input : ∀ k x, (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M))[k]? = some x →
      UpNodeInput m start stop center R left right
        (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len (List.finRange M))
        nb t0 (vb k) k x) :
    MemSpec (cacheUp74 G H W) m fun k m' ↦ ∃ T, t0 ≤ T ∧ T ≤ t0 + 3 * rankArcExplicitCap M ∧
      m' (BitVec.ofNat w (H + 22)) = some (.word (BitVec.ofNat w T)) ∧
      (∀ mutable : Set ℕ, Disjoint mutable (Ico nb T) →
        RankArcPackedTreeMemory mutable m' nb
          (buildRankArcCacheList start stop center R left right
            (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M))) ∧
      Keeps (G + 2) nb (oc + 2 * outCap) m m' ∧ Same 160 256 m m' ∧
      Same (nb + 13 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
        (List.finRange M)).length) t0 m m' ∧
      Same 0 (H + 2) m m' ∧ Same (H + 8) (H + 14) m m' ∧ Same (H + 32) W m m' ∧
      Same (W + 17) G m m' ∧
      k ≤ ((rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
          (List.finRange M)).map (rankArcFlatUpCost start stop center R left right)).sum +
        20 * (rankArcFlatNodes start stop (rankArcFanout len) (rankArcDepth len) len
          (List.finRange M)).length + 23 := by
  obtain ⟨capPiece, total, -, -, -, -, fold, -, -⟩ :=
    rankArcListCache74_size start stop center R left right positive proper full lenPos lenFit count
  have valid := buildRankArcCacheList_fieldsValid start stop center R left right positive
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)
    (fun r _ ↦ full r)
  have weights : ((rankRouteFlat start stop
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len)
      (List.finRange M)).map (upDataWeight start stop center R left right)).sum ≤
      rankArcExplicitCap M :=
    (upDataWeight_sum_le start stop center R left right
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) (List.finRange M)).trans
      total
  refine MemSpec.mono (cacheUp74_spec (cap := rankArcExplicitCap M) (vb := vb) space ctrl loopAbove
    loopBelow nodesAbove positive dataAbove (by omega)
    ⟨capPiece, fold, valid⟩ outLe scrLe control countCell baseCell topCell input) ?_
  rintro k m' ⟨T, t0T, TLe, rest⟩
  exact ⟨T, t0T, by omega, rest⟩

#print axioms cacheUpHead_spec
#print axioms upCoverFields_length
#print axioms upHitFields_length
#print axioms upCoverFields_getD
#print axioms upHitFields_getD
#print axioms upValue_eq
#print axioms upPieceCap_root
#print axioms upTreeCaps_kids
#print axioms upTreeCaps_flat
#print axioms upFold_le
#print axioms upKid_le
#print axioms upCaps_room
#print axioms NodeFieldMemory.mono_base
#print axioms UpNodeInput.ownField
#print axioms UpNodeInput.frame
#print axioms UpFrame.trans
#print axioms UpFrame.of_low
#print axioms UpFrame.of_node
#print axioms FoldControl.of_low
#print axioms drop_sum_le
#print axioms sum_range_getElem?
#print axioms cacheUpBody_spec
#print axioms NodeFieldMemory.clean
#print axioms upPacked_node
#print axioms upPacked_tree
#print axioms cacheUp74_spec
#print axioms upDataWeight_sum_le
#print axioms cacheUp74_canonical_spec

end BaselineAudit
