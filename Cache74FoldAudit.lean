module

public import Cache74PairMergeAudit

namespace BaselineAudit
open UDG.Ram Set

public structure FoldSpace (w H W ae ac se sc oe oc scrCap outCap : ℕ) : Prop where
  order : H + 21 ≤ W
  workBelow : W + 17 ≤ ae
  accOrdered : ae + outCap ≤ ac
  accBelow : ac + 2 * outCap ≤ se
  scrOrdered : se + scrCap ≤ sc
  scrBelow : sc + 2 * scrCap ≤ oe
  outOrdered : oe + outCap ≤ oc
  fits : oc + 2 * outCap < 2 ^ w

public structure FoldControl {w : ℕ} (m : Mem w) (H : ℕ) (lo R : ℝ) (ae ac se sc oe oc : ℕ) :
    Prop where
  loCell : m (BitVec.ofNat w H) = some (.real lo)
  radiusCell : m (BitVec.ofNat w (H + 1)) = some (.real R)
  seCell : m (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se))
  scCell : m (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc))
  oeCell : m (BitVec.ofNat w (H + 10)) = some (.word (BitVec.ofNat w oe))
  ocCell : m (BitVec.ofNat w (H + 11)) = some (.word (BitVec.ofNat w oc))
  aeCell : m (BitVec.ofNat w (H + 12)) = some (.word (BitVec.ofNat w ae))
  acCell : m (BitVec.ofNat w (H + 13)) = some (.word (BitVec.ofNat w ac))

public structure FoldFrame {w : ℕ} (H W ae oc outCap : ℕ) (m m' : Mem w) : Prop where
  keeps : Keeps (W + 17) ae (oc + 2 * outCap) m m'
  low : Same 0 (H + 2) m m'
  bases : Same (H + 8) (H + 14) m m'
  gap : Same (H + 21) W m m'

@[expose] public def FoldChildMemory {w : ℕ} (m : Mem w) (base top d : ℕ) (R lo hi : ℝ)
    (f : Option (List (ℝ × (ℝ × ℝ)))) : Prop :=
  base ≤ d ∧ d + 3 ≤ top ∧ ∃ e c, RankArcPackedFieldMemory d e c f m ∧
    ∀ p, f = some p → base ≤ e ∧ e + p.length ≤ top ∧ base ≤ c ∧ c + 2 * p.length ≤ top ∧
      ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi p

@[expose] public def FoldAccMemory {w : ℕ} (m : Mem w) (H ae ac : ℕ) (R lo hi : ℝ) :
    Option (List (ℝ × (ℝ × ℝ))) → Prop
  | none => m (BitVec.ofNat w (H + 20)) = some (.word (BitVec.ofNat w 0))
  | some p => m (BitVec.ofNat w (H + 20)) = some (.word (BitVec.ofNat w 1)) ∧
      m (BitVec.ofNat w (H + 14)) = some (.word (BitVec.ofNat w p.length)) ∧
      ArcRecordWords m ae ac p ∧ ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi p

@[expose] public def foldPrefixCost
    (agg : List (Option (List (ℝ × (ℝ × ℝ)))) → Option (List (ℝ × (ℝ × ℝ))))
    (fs : List (Option (List (ℝ × (ℝ × ℝ))))) : ℕ :=
  ∑ j ∈ Finset.range fs.length,
    494 * (arcFieldPieceCount (agg (fs.take j)) + arcFieldPieceCount (fs.getD j none))

public theorem FoldFrame.refl {w H W ae oc outCap : ℕ} (m : Mem w) :
    FoldFrame H W ae oc outCap m m :=
  ⟨Keeps.refl _ _ _ m, Same.refl _ _ m, Same.refl _ _ m, Same.refl _ _ m⟩

public theorem FoldFrame.trans {w H W ae oc outCap : ℕ} {m₁ m₂ m₃ : Mem w}
    (h₁ : FoldFrame H W ae oc outCap m₁ m₂) (h₂ : FoldFrame H W ae oc outCap m₂ m₃) :
    FoldFrame H W ae oc outCap m₁ m₃ :=
  ⟨h₁.keeps.trans h₂.keeps, h₁.low.trans h₂.low, h₁.bases.trans h₂.bases, h₁.gap.trans h₂.gap⟩

public theorem FoldControl.frame {w H W ae ac se sc oe oc outCap : ℕ} {lo R : ℝ} {m m' : Mem w}
    (control : FoldControl m H lo R ae ac se sc oe oc) (fits : H + 14 < 2 ^ w)
    (frame : FoldFrame H W ae oc outCap m m') : FoldControl m' H lo R ae ac se sc oe oc := by
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frame.low.read (by omega) (by omega) (by omega)]; exact c0
  · rw [frame.low.read (by omega) (by omega) (by omega)]; exact c1
  · rw [frame.bases.read (by omega) (by omega) (by omega)]; exact c8
  · rw [frame.bases.read (by omega) (by omega) (by omega)]; exact c9
  · rw [frame.bases.read (by omega) (by omega) (by omega)]; exact c10
  · rw [frame.bases.read (by omega) (by omega) (by omega)]; exact c11
  · rw [frame.bases.read (by omega) (by omega) (by omega)]; exact c12
  · rw [frame.bases.read (by omega) (by omega) (by omega)]; exact c13

public theorem FoldChildMemory.frame {w base top d : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {m m' : Mem w}
    (child : FoldChildMemory m base top d R lo hi f) (same : Same base top m m') :
    FoldChildMemory m' base top d R lo hi f := by
  obtain ⟨dAbove, dBelow, e, c, packed, arrays⟩ := child
  refine ⟨dAbove, dBelow, e, c, packed.congr fun x hx fx ↦ ?_, arrays⟩
  cases f with
  | none =>
    simp only [rankArcPackedFieldAddresses, arcFieldPieceCount, Option.map_none, Option.getD_none,
      Set.mem_union, Set.mem_Ico] at hx
    exact same.read fx (by omega) (by omega)
  | some q =>
    obtain ⟨h1, h2, h3, h4, -⟩ := arrays q rfl
    simp only [rankArcPackedFieldAddresses, arcFieldPieceCount, Option.map_some, Option.getD_some,
      Set.mem_union, Set.mem_Ico] at hx
    exact same.read fx (by omega) (by omega)

public theorem FoldChildMemory.of_packed {w base top d e c : ℕ} {R lo hi : ℝ}
    {f : Option (List (ℝ × (ℝ × ℝ)))} {target : ℝ → WithTop ℝ} {m : Mem w}
    (packed : RankArcPackedFieldMemory d e c f m) (rep : arcFieldRepresents R lo hi f target)
    (dAbove : base ≤ d) (dBelow : d + 3 ≤ top)
    (arrays : ∀ p, f = some p → base ≤ e ∧ e + p.length ≤ top ∧ base ≤ c ∧ c + 2 * p.length ≤ top) :
    FoldChildMemory m base top d R lo hi f := by
  refine ⟨dAbove, dBelow, e, c, packed, fun p hp ↦ ?_⟩
  subst hp
  obtain ⟨h1, h2, h3, h4⟩ := arrays p rfl
  obtain ⟨g, -, valid, -⟩ := rep
  exact ⟨h1, h2, h3, h4, g, valid⟩

private theorem foldPc_some (p : List (ℝ × (ℝ × ℝ))) : arcFieldPieceCount (some p) = p.length :=
  rfl

private theorem foldPc_none : arcFieldPieceCount none = 0 := rfl

@[expose] public def foldNop : Stmt := .prim (.wordConst 0 0)

public theorem foldNop_spec {w : ℕ} {m : Mem w} (fits : 0 < 2 ^ w) :
    MemSpec foldNop m (Writes 1 m) :=
  .of_exec fun _ _ σ hσ ↦ by subst hσ; exact ⟨_, Exec.wordConst 0 fits, rfl⟩

public theorem cbStoreConstCell_spec {w k dst : ℕ} {m : Mem w}
    (kFits : k < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (storeConstCell k dst) m (Writes 3 (cellUpdate m dst (.word (BitVec.ofNat w k)))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeConstCell_exec kFits dstFits

@[expose] public def foldLoadChild (H off : ℕ) : Stmt :=
  .seq (derefWordCell (H + 19) 0 (H + 2))
  (.seq (addConstCell (H + 2) (H + 2) off)
  (.seq (loadArcFieldDescriptor (H + 2) (H + 5))
  (.seq (addConstCell (H + 19) (H + 19) 1) (subConstCell (H + 18) (H + 18) 1))))

@[expose] public def foldCopyChild (H : ℕ) : Stmt :=
  .seq (copyWordCell (H + 5) (H + 14))
  (.seq (copyWordCell (H + 5) (H + 15))
  (.seq (copyWordCell (H + 6) (H + 16))
  (.seq (copyWordCell (H + 12) (H + 17))
  (.seq (moveRealsDown (H + 15))
  (.seq (bumpCell (H + 15) (H + 5) (H + 5) 1)
  (.seq (copyWordCell (H + 7) (H + 16))
  (.seq (copyWordCell (H + 13) (H + 17))
  (.seq (moveRealsDown (H + 15)) (storeConstCell 1 (H + 20))))))))))

@[expose] public def foldMergeStep (wantMin : Bool) (H W : ℕ) : Stmt :=
  .seq (copyWordCell (H + 14) (H + 2))
  (.seq (copyWordCell (H + 12) (H + 3))
  (.seq (copyWordCell (H + 13) (H + 4)) (cbPairMerge wantMin H W)))

@[expose] public def foldMaxBody (H W off : ℕ) : Stmt :=
  .seq (foldLoadChild H off)
    (iteCell (H + 20) foldNop
      (iteCell (H + 5) (storeConstCell 0 (H + 20)) (foldMergeStep false H W)))

@[expose] public def foldMinBody (H W off : ℕ) : Stmt :=
  .seq (foldLoadChild H off)
    (iteCell (H + 5) foldNop
      (iteCell (H + 20) (foldCopyChild H) (foldMergeStep true H W)))

@[expose] public def cbFoldMax (H W off : ℕ) : Stmt :=
  .seq (foldLoadChild H off)
  (.seq (iteCell (H + 5) (storeConstCell 0 (H + 20)) (foldCopyChild H))
    (whileCell (H + 18) (foldMaxBody H W off)))

@[expose] public def cbFoldMin (H W off : ℕ) : Stmt :=
  .seq (storeConstCell 0 (H + 20)) (whileCell (H + 18) (foldMinBody H W off))

public theorem foldLoadChild_spec {w H off p a i count e c : ℕ} {m : Mem w}
    (ptrAbove : H + 21 ≤ p) (descAbove : H + 21 ≤ a + off) (pFits : p + 1 < 2 ^ w)
    (counter : m (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w (i + 1))))
    (cursor : m (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w p)))
    (ptr : m (BitVec.ofNat w p) = some (.word (BitVec.ofNat w a)))
    (desc : ArcFieldDescriptorMemory (a + off) count e c m) :
    MemSpec (foldLoadChild H off) m fun k m' ↦
      m' (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w count)) ∧
      m' (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w e)) ∧
      m' (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w c)) ∧
      m' (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w (p + 1))) ∧
      Same 0 (H + 2) m m' ∧ Same (H + 8) (H + 18) m m' ∧ Keeps (H + 20) 0 0 m m' ∧ k = 46 := by
  obtain ⟨cap, h0, h1, h2⟩ := desc
  unfold foldLoadChild
  mstep derefWordCell_spec (p := p) (off := 0) cursor (by cell_read)
  mstep addConstCell_spec (k := off) (a := a) (by cell_read)
  refine MemSpec.bind (loadArcFieldDescriptor_spec (P := H + 2) (D := H + 5) (p := a + off)
    (count := count) (e := e) (c := c) (by omega) (by omega) (by cell_read)
    ⟨cap, by cell_read, by cell_read, by cell_read⟩) ?_
  rintro k₁ m₁ ⟨d0, d1, d2, keep, rfl⟩
  mstep addConstCell_spec (k := 1) (a := p) (by cell_read [keep.read])
  mlast subConstCell_spec (k := 1) (a := i + 1) (by cell_read [keep.read])
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read [Nat.add_sub_cancel],
    by cell_read, fun j fj lj uj ↦ by cell_read [keep.read],
    fun j fj lj uj ↦ by cell_read [keep.read], fun j fj cj wj ↦ by cell_read [keep.read], rfl⟩

public theorem foldSetNone_spec {w H W ae ac oc outCap : ℕ} {R lo hi : ℝ} {m : Mem w}
    (order : H + 21 ≤ W) (fits : W + 17 < 2 ^ w) :
    MemSpec (storeConstCell 0 (H + 20)) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi none ∧ FoldFrame H W ae oc outCap m m' ∧
      Same (H + 18) (H + 20) m m' ∧ k = 3 := by
  mlast cbStoreConstCell_spec (k := 0) (dst := H + 20)
  refine ⟨by show _ = _; cell_read, ⟨Keeps.cellUpdate _ _ (by omega) (Or.inl (by omega)),
    Same.update (Same.refl _ _ _) (by omega) (by omega),
    Same.update (Same.refl _ _ _) (by omega) (by omega),
    Same.update (Same.refl _ _ _) (by omega) (by omega)⟩,
    Same.update (Same.refl _ _ _) (by omega) (by omega), rfl⟩

public theorem foldCopyChild_spec {w H ae ac outCap e c : ℕ} {q : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (ctrlE : H + 21 ≤ e) (ctrlC : H + 21 ≤ c) (eBelow : e + q.length ≤ ae)
    (cBelow : c + 2 * q.length ≤ ae) (accOrdered : ae + outCap ≤ ac) (room : q.length ≤ outCap)
    (fits : ac + 2 * outCap < 2 ^ w)
    (qCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w q.length)))
    (qE : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w e)))
    (qC : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w c)))
    (aeCell : m (BitVec.ofNat w (H + 12)) = some (.word (BitVec.ofNat w ae)))
    (acCell : m (BitVec.ofNat w (H + 13)) = some (.word (BitVec.ofNat w ac)))
    (qWords : ArcRecordWords m e c q) :
    MemSpec (foldCopyChild H) m fun k m' ↦
      ArcRecordWords m' ae ac q ∧
      m' (BitVec.ofNat w (H + 14)) = some (.word (BitVec.ofNat w q.length)) ∧
      m' (BitVec.ofNat w (H + 20)) = some (.word (BitVec.ofNat w 1)) ∧
      Same 0 (H + 14) m m' ∧ Same (H + 18) (H + 20) m m' ∧
      Keeps (H + 21) ae (ac + 2 * outCap) m m' ∧ k ≤ 96 * q.length + 41 := by
  obtain ⟨ends, centers⟩ := arcRecordWords_flat qWords
  have n1 : H + 15 + 1 = H + 16 := rfl
  have n2 : H + 15 + 2 = H + 17 := rfl
  have two : q.length + q.length = 2 * q.length := by omega
  unfold foldCopyChild
  mstep copyWordCell_spec qCount
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (moveRealsDown_spec_apart (C := H + 15) (src := e) (dst := ae)
    (len := q.length) (v := arcSavedEndpoint q) (by omega) eBelow (by omega) (by cell_read)
    (by cell_read [n1]) (by cell_read [n2]) (fun j hj ↦ by have := ends j hj; cell_read)) ?_
  rintro k₁ m₁ ⟨ends1, keep1, same1, cost1⟩
  mstep bumpCell_spec (mult := 1) (by cell_read [same1.read]) (by cell_read [same1.read])
  mstep copyWordCell_spec (src := H + 7) (by cell_read [same1.read])
  mstep copyWordCell_spec (src := H + 13) (by cell_read [same1.read])
  refine MemSpec.bind (moveRealsDown_spec_apart (C := H + 15) (src := c) (dst := ac)
    (len := 2 * q.length) (v := arcCenterCoord q) (by omega) (by omega) (by omega)
    (by cell_read [two]) (by cell_read [n1]) (by cell_read [n2])
    (fun j hj ↦ by have := centers j hj; cell_read [keep1.read])) ?_
  rintro k₂ m₂ ⟨cent2, keep2, same2, cost2⟩
  mlast cbStoreConstCell_spec (k := 1) (dst := H + 20)
  refine ⟨arcRecordWords_of_flat (fun j hj ↦ ?_) (fun j hj ↦ ?_), ?_, by cell_read,
    fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi ci wi ↦ ?_, by omega⟩
  · have := ends1 j hj
    cell_read [keep2.read]
  · have := cent2 j hj
    cell_read
  · cell_read [same2.read, same1.read]
  · cell_read [same2.read, same1.read]
  · cell_read [keep2.read, keep1.read]
  · cell_read [keep2.read, keep1.read]

public theorem foldCopyAcc_spec {w H W ae ac se sc oe oc scrCap outCap e c : ℕ} {R lo hi : ℝ}
    {q : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap)
    (eAbove : W + 17 ≤ e) (eBelow : e + q.length ≤ ae) (cAbove : W + 17 ≤ c)
    (cBelow : c + 2 * q.length ≤ ae) (room : q.length ≤ outCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (qCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w q.length)))
    (qE : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w e)))
    (qC : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w c)))
    (qWords : ArcRecordWords m e c q)
    (qValid : ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi q) :
    MemSpec (foldCopyChild H) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi (some q) ∧ FoldFrame H W ae oc outCap m m' ∧
      Same (H + 18) (H + 20) m m' ∧ k ≤ 96 * q.length + 41 := by
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := space
  refine MemSpec.mono (foldCopyChild_spec (by omega) (by omega) eBelow cBelow accOrdered room
    (by omega) qCount qE qC control.aeCell control.acCell qWords) ?_
  rintro k m' ⟨words, count, flag, same, gap, keep, cost⟩
  exact ⟨⟨flag, count, words, qValid⟩,
    ⟨keep.mono (by omega) le_rfl (by omega), same.mono le_rfl (by omega),
      same.mono (by omega) le_rfl, keep.same le_rfl (Or.inl (by omega))⟩, gap, cost⟩

public theorem foldMergeStep_spec {w H W ae ac se sc oe oc scrCap outCap e c : ℕ}
    {wantMin : Bool} {R lo hi : ℝ} {p q : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (eAbove : W + 17 ≤ e) (eBelow : e + q.length ≤ ae) (cAbove : W + 17 ≤ c)
    (cBelow : c + 2 * q.length ≤ ae)
    (accRoom : p.length ≤ outCap) (room : 2 * (p.length + q.length) ≤ scrCap)
    (resultRoom : (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo p q)).length ≤ outCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (accMem : FoldAccMemory m H ae ac R lo hi (some p))
    (qCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w q.length)))
    (qE : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w e)))
    (qC : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w c)))
    (qWords : ArcRecordWords m e c q)
    (qValid : ∃ g : ℝ → ℝ, arcEndListValid (representsLowerHeight R g) lo hi q) :
    MemSpec (foldMergeStep wantMin H W) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi
        (some (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo p q))) ∧
      FoldFrame H W ae oc outCap m m' ∧ Same (H + 18) (H + 20) m m' ∧
      k ≤ 494 * (p.length + q.length) + 110 := by
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := space
  obtain ⟨c0, c1, c8, c9, c10, c11, c12, c13⟩ := control
  obtain ⟨flag, count, words, f, fValid⟩ := accMem
  obtain ⟨g, gValid⟩ := qValid
  unfold foldMergeStep
  mstep copyWordCell_spec count
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (cbPairMerge_spec (wantMin := wantMin) (by omega) workBelow accOrdered
    accBelow scrOrdered scrBelow outOrdered fits (by omega) (by omega) eAbove cAbove (by omega)
    (by omega) (by omega) (by omega) room resultRoom positive fValid gValid (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read)
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) words)
    (ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) qWords)) ?_
  rintro k m' ⟨words', count', valid', -, -, keep, same, gap, cost⟩
  refine ⟨⟨by cell_read [gap.read], count', words', _, valid'⟩,
    ⟨fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_⟩,
    fun i fi li ui ↦ ?_, by omega⟩
  · cell_read [keep.read]
  · cell_read [same.read]
  · cell_read [same.read]
  · cell_read [gap.read]
  · cell_read [gap.read]

@[expose] public def FoldBodySpec (w : ℕ) (body : Stmt)
    (merge : Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))) →
      Option (List (ℝ × (ℝ × ℝ))))
    (H W off ae ac se sc oe oc scrCap outCap : ℕ) (R lo hi : ℝ) : Prop :=
  ∀ (acc f : Option (List (ℝ × (ℝ × ℝ)))) (i p a : ℕ) (m : Mem w),
    FoldControl m H lo R ae ac se sc oe oc →
    m (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w (i + 1))) →
    m (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w p)) →
    W + 17 ≤ p → p + 1 ≤ ae →
    m (BitVec.ofNat w p) = some (.word (BitVec.ofNat w a)) →
    FoldChildMemory m (W + 17) ae (a + off) R lo hi f →
    FoldAccMemory m H ae ac R lo hi acc →
    arcFieldPieceCount acc ≤ outCap → arcFieldPieceCount (merge acc f) ≤ outCap →
    2 * (arcFieldPieceCount acc + arcFieldPieceCount f) ≤ scrCap →
    MemSpec body m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi (merge acc f) ∧
      m' (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w (p + 1))) ∧
      FoldFrame H W ae oc outCap m m' ∧
      k ≤ 494 * (arcFieldPieceCount acc + arcFieldPieceCount f) + 170

private theorem foldFrame_of_load {w H W ae oc outCap : ℕ} {m m₁ : Mem w} (order : H + 21 ≤ W)
    (s0 : Same 0 (H + 2) m m₁) (s8 : Same (H + 8) (H + 18) m m₁) (keep : Keeps (H + 20) 0 0 m m₁) :
    FoldFrame H W ae oc outCap m m₁ :=
  ⟨fun _ fi ci _ ↦ keep.read fi (by omega) (by omega), s0, s8.mono le_rfl (by omega),
    keep.same (by omega) (by omega)⟩

private theorem FoldAccMemory.of_load {w H ae ac outCap : ℕ} {R lo hi : ℝ}
    {acc : Option (List (ℝ × (ℝ × ℝ)))} {m m₁ : Mem w}
    (h : FoldAccMemory m H ae ac R lo hi acc) (aeAbove : H + 20 ≤ ae)
    (accOrdered : ae + outCap ≤ ac) (fits : ac + 2 * outCap < 2 ^ w)
    (room : arcFieldPieceCount acc ≤ outCap)
    (s8 : Same (H + 8) (H + 18) m m₁) (keep : Keeps (H + 20) 0 0 m m₁) :
    FoldAccMemory m₁ H ae ac R lo hi acc := by
  cases acc with
  | none =>
    show m₁ _ = _
    rw [keep.read (by omega) (by omega) (by omega)]
    exact h
  | some p =>
    rw [foldPc_some] at room
    obtain ⟨flag, count, words, valid⟩ := h
    refine ⟨by rw [keep.read (by omega) (by omega) (by omega)]; exact flag,
      by rw [s8.read (by omega) (by omega) (by omega)]; exact count,
      ArcRecordWords.congr (fun s hs ↦ ?_) words, valid⟩
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega)

private theorem mergeMax_none_left (R lo : ℝ) (f : Option (List (ℝ × (ℝ × ℝ)))) :
    mergeArcFieldMax R lo none f = none := by cases f <;> rfl

private theorem mergeMin_none_right (R lo : ℝ) (acc : Option (List (ℝ × (ℝ × ℝ)))) :
    mergeArcFieldMin R lo acc none = acc := by cases acc <;> rfl

public theorem foldMaxBody_spec {w H W off ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi) :
    FoldBodySpec w (foldMaxBody H W off) (mergeArcFieldMax R lo) H W off ae ac se sc oe oc
      scrCap outCap R lo hi := by
  intro acc f i p a m control counter cursor pAbove pBelow ptr child accMem accRoom nextRoom scrRoom
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨dAbove, dBelow, e, c, packed, arrays⟩ := child
  unfold foldMaxBody
  refine MemSpec.bind (foldLoadChild_spec (i := i) (by omega) (by omega) (by omega) counter cursor
    ptr packed.descriptorCells) ?_
  rintro k₁ m₁ ⟨d0, d1, d2, c18, c19, s0, s8, keep, rfl⟩
  have frame1 : FoldFrame H W ae oc outCap m m₁ := foldFrame_of_load order s0 s8 keep
  have control1 := control.frame (by omega) frame1
  have accMem1 := accMem.of_load (by omega) accOrdered (by omega) accRoom s8 keep
  cases acc with
  | none =>
    refine MemSpec.iteCell_zero (by exact accMem1) ?_ (by omega)
    refine MemSpec.mono (foldNop_spec (by omega)) ?_
    rintro k m' ⟨rfl, rfl⟩
    rw [mergeMax_none_left]
    exact ⟨accMem1, c18, c19, frame1, by omega⟩
  | some pa =>
    have flag : m₁ (BitVec.ofNat w (H + 20)) = some (.word (BitVec.ofNat w 1)) := accMem1.1
    refine MemSpec.iteCell_nonzero flag (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
    cases f with
    | none =>
      refine MemSpec.iteCell_zero (by exact d0) ?_ (by omega)
      refine MemSpec.mono (foldSetNone_spec (ae := ae) (ac := ac) (oc := oc) (outCap := outCap)
        (R := R) (lo := lo) (hi := hi) order (by omega)) ?_
      rintro k m' ⟨acc', frame', same', rfl⟩
      exact ⟨acc', by cell_read [same'.read], by cell_read [same'.read], frame1.trans frame',
        by omega⟩
    | some q =>
      obtain ⟨-, qWords, qeFits, qcFits⟩ := packed.records
      obtain ⟨eAbove, eBelow, cAbove, cBelow, gq, qValid⟩ := arrays q rfl
      have qne : q ≠ [] := by
        rintro rfl
        exact positive.ne qValid
      have qpos : 0 < q.length := List.length_pos_of_ne_nil qne
      rw [foldPc_some] at accRoom scrRoom
      rw [foldPc_some] at scrRoom
      rw [foldPc_some] at d0
      refine MemSpec.iteCell_nonzero d0 (ofNat_word_ne_zero qpos (by omega)) ?_ (by omega)
      refine MemSpec.mono (foldMergeStep_spec (wantMin := false) space positive eAbove eBelow
        cAbove cBelow accRoom scrRoom nextRoom control1 accMem1 d0 d1 d2
        (ArcRecordWords.congr (fun s hs ↦ by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega))
          qWords) ⟨gq, qValid⟩) ?_
      rintro k m' ⟨acc', frame', same', cost⟩
      refine ⟨acc', by cell_read [same'.read], by cell_read [same'.read], frame1.trans frame', ?_⟩
      rw [foldPc_some, foldPc_some]
      omega

public theorem foldMinBody_spec {w H W off ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi) :
    FoldBodySpec w (foldMinBody H W off) (mergeArcFieldMin R lo) H W off ae ac se sc oe oc
      scrCap outCap R lo hi := by
  intro acc f i p a m control counter cursor pAbove pBelow ptr child accMem accRoom nextRoom scrRoom
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨dAbove, dBelow, e, c, packed, arrays⟩ := child
  unfold foldMinBody
  refine MemSpec.bind (foldLoadChild_spec (i := i) (by omega) (by omega) (by omega) counter cursor
    ptr packed.descriptorCells) ?_
  rintro k₁ m₁ ⟨d0, d1, d2, c18, c19, s0, s8, keep, rfl⟩
  have frame1 : FoldFrame H W ae oc outCap m m₁ := foldFrame_of_load order s0 s8 keep
  have control1 := control.frame (by omega) frame1
  have accMem1 := accMem.of_load (by omega) accOrdered (by omega) accRoom s8 keep
  cases f with
  | none =>
    refine MemSpec.iteCell_zero (by exact d0) ?_ (by omega)
    refine MemSpec.mono (foldNop_spec (by omega)) ?_
    rintro k m' ⟨rfl, rfl⟩
    rw [mergeMin_none_right]
    exact ⟨accMem1, c18, c19, frame1, by omega⟩
  | some q =>
    obtain ⟨-, qWords, qeFits, qcFits⟩ := packed.records
    obtain ⟨eAbove, eBelow, cAbove, cBelow, gq, qValid⟩ := arrays q rfl
    have qne : q ≠ [] := by
      rintro rfl
      exact positive.ne qValid
    have qpos : 0 < q.length := List.length_pos_of_ne_nil qne
    have qWords1 : ArcRecordWords m₁ e c q := ArcRecordWords.congr (fun s hs ↦ by
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega))
      qWords
    rw [foldPc_some] at d0
    refine MemSpec.iteCell_nonzero d0 (ofNat_word_ne_zero qpos (by omega)) ?_ (by omega)
    cases acc with
    | none =>
      have qRoom : q.length ≤ outCap := nextRoom
      refine MemSpec.iteCell_zero (by exact accMem1) ?_ (by omega)
      refine MemSpec.mono (foldCopyAcc_spec space eAbove eBelow cAbove cBelow qRoom control1 d0 d1 d2
        qWords1 ⟨gq, qValid⟩) ?_
      rintro k m' ⟨acc', frame', same', cost⟩
      refine ⟨acc', by cell_read [same'.read], by cell_read [same'.read], frame1.trans frame', ?_⟩
      rw [foldPc_none, foldPc_some]
      omega
    | some pa =>
      have flag : m₁ (BitVec.ofNat w (H + 20)) = some (.word (BitVec.ofNat w 1)) := accMem1.1
      rw [foldPc_some] at accRoom scrRoom
      rw [foldPc_some] at scrRoom
      refine MemSpec.iteCell_nonzero flag (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
      refine MemSpec.mono (foldMergeStep_spec (wantMin := true) space positive eAbove eBelow
        cAbove cBelow accRoom scrRoom nextRoom control1 accMem1 d0 d1 d2 qWords1
        ⟨gq, qValid⟩) ?_
      rintro k m' ⟨acc', frame', same', cost⟩
      refine ⟨acc', by cell_read [same'.read], by cell_read [same'.read], frame1.trans frame', ?_⟩
      rw [foldPc_some, foldPc_some]
      omega

public theorem foldLoop_spec {w H W off vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {merge : Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))) →
      Option (List (ℝ × (ℝ × ℝ)))} {body : Stmt}
    {fs : List (Option (List (ℝ × (ℝ × ℝ))))} {acc : ℕ → Option (List (ℝ × (ℝ × ℝ)))}
    {addr : ℕ → ℕ} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap)
    (bodySpec : FoldBodySpec w body merge H W off ae ac se sc oe oc scrCap outCap R lo hi)
    (ptrAbove : W + 17 ≤ vb) (ptrBelow : vb + fs.length ≤ ae)
    (accSucc : ∀ j < fs.length, acc (j + 1) = merge (acc j) (fs.getD j none))
    (accRoom : ∀ j ≤ fs.length, arcFieldPieceCount (acc j) ≤ outCap)
    (scrRoom : ∀ j < fs.length,
      2 * (arcFieldPieceCount (acc j) + arcFieldPieceCount (fs.getD j none)) ≤ scrCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (countCell : m (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w fs.length)))
    (baseCell : m (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fs.length,
      m (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (children : ∀ j < fs.length,
      FoldChildMemory m (W + 17) ae (addr j + off) R lo hi (fs.getD j none))
    (start : FoldAccMemory m H ae ac R lo hi (acc 0)) :
    MemSpec (whileCell (H + 18) body) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi (acc fs.length) ∧
      FoldFrame H W ae oc outCap m m' ∧
      k ≤ ∑ j ∈ Finset.range fs.length,
        (494 * (arcFieldPieceCount (acc j) + arcFieldPieceCount (fs.getD j none)) + 174) + 3 := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  refine MemSpec.mono (MemSpec.countdown (slot := H + 18)
    (fun i m' ↦ i ≤ fs.length ∧
      m' (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w (vb + (fs.length - i)))) ∧
      FoldAccMemory m' H ae ac R lo hi (acc (fs.length - i)) ∧ FoldFrame H W ae oc outCap m m')
    (fun i ↦ 494 * (arcFieldPieceCount (acc (fs.length - (i + 1))) +
      arcFieldPieceCount (fs.getD (fs.length - (i + 1)) none)) + 170) (by omega) ?_ ?_
    (N := fs.length) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, ha, hf⟩
    have hj : fs.length - (i + 1) < fs.length := by omega
    refine MemSpec.mono (bodySpec (acc (fs.length - (i + 1))) (fs.getD (fs.length - (i + 1)) none)
      i (vb + (fs.length - (i + 1))) (addr (fs.length - (i + 1))) m₁ (control.frame (by omega) hf)
      hc hp (by omega) (by omega)
      (by rw [hf.keeps.read (by omega) (by omega) (by omega)]; exact ptrs _ hj)
      ((children _ hj).frame (hf.keeps.same le_rfl (Or.inl le_rfl))) ha (accRoom _ (by omega))
      (by rw [← accSucc _ hj]; exact accRoom _ (by omega)) (scrRoom _ hj)) ?_
    rintro k m' ⟨acc', hc', hp', frame', cost⟩
    refine ⟨⟨by omega, hc', ?_, ?_, hf.trans frame'⟩, cost⟩
    · rw [show vb + (fs.length - i) = vb + (fs.length - (i + 1)) + 1 by omega]
      exact hp'
    · rw [show fs.length - i = fs.length - (i + 1) + 1 by omega, accSucc _ hj]
      exact acc'
  · refine ⟨le_rfl, countCell, ?_, ?_, FoldFrame.refl m⟩
    · rw [Nat.sub_self, Nat.add_zero]; exact baseCell
    · rw [Nat.sub_self]; exact start
  · rintro k m' ⟨⟨-, -, -, acc', frame'⟩, cost⟩
    rw [Nat.sub_zero] at acc'
    refine ⟨acc', frame', ?_⟩
    have reflect : ∑ i ∈ Finset.range fs.length,
        (494 * (arcFieldPieceCount (acc (fs.length - (i + 1))) +
          arcFieldPieceCount (fs.getD (fs.length - (i + 1)) none)) + 170 + 4) =
        ∑ j ∈ Finset.range fs.length,
          (494 * (arcFieldPieceCount (acc j) + arcFieldPieceCount (fs.getD j none)) + 174) := by
      rw [← Finset.sum_range_reflect (fun j ↦
        494 * (arcFieldPieceCount (acc j) + arcFieldPieceCount (fs.getD j none)) + 174)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [show fs.length - 1 - i = fs.length - (i + 1) by omega]
    omega

private theorem foldl_take_succ {α β : Type*} (f : β → α → β) (d : α) :
    ∀ (l : List α) (b : β) (j : ℕ), j < l.length →
      (l.take (j + 1)).foldl f b = f ((l.take j).foldl f b) (l.getD j d)
  | [], _, _, h => absurd h (by simp)
  | x :: xs, b, 0, _ => by simp
  | x :: xs, b, j + 1, h => by
    simp only [List.take_succ_cons, List.foldl_cons, List.getD_cons_succ]
    exact foldl_take_succ f d xs (f b x) j (by simpa using h)

private theorem sum_add_const (n c : ℕ) (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range n, (g j + c) = ∑ j ∈ Finset.range n, g j + c * n := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

public theorem cbFoldMin_spec {w H W off vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {fs : List (Option (List (ℝ × (ℝ × ℝ))))} {addr : ℕ → ℕ} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (ptrAbove : W + 17 ≤ vb) (ptrBelow : vb + fs.length ≤ ae)
    (accRoom : ∀ j ≤ fs.length, arcFieldPieceCount (foldArcChildMin R lo (fs.take j)) ≤ outCap)
    (scrRoom : ∀ j < fs.length, 2 * (arcFieldPieceCount (foldArcChildMin R lo (fs.take j)) +
      arcFieldPieceCount (fs.getD j none)) ≤ scrCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (countCell : m (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w fs.length)))
    (baseCell : m (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fs.length,
      m (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (children : ∀ j < fs.length,
      FoldChildMemory m (W + 17) ae (addr j + off) R lo hi (fs.getD j none)) :
    MemSpec (cbFoldMin H W off) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi (foldArcChildMin R lo fs) ∧
      FoldFrame H W ae oc outCap m m' ∧
      k ≤ foldPrefixCost (foldArcChildMin R lo) fs + 180 * (fs.length + 1) := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  unfold cbFoldMin
  refine MemSpec.bind (foldSetNone_spec (ae := ae) (ac := ac) (oc := oc) (outCap := outCap)
    (R := R) (lo := lo) (hi := hi) order (by omega)) ?_
  rintro k₁ m₁ ⟨acc1, frame1, same1, rfl⟩
  refine MemSpec.mono (foldLoop_spec (acc := fun j ↦ foldArcChildMin R lo (fs.take j))
    (merge := mergeArcFieldMin R lo) space (foldMinBody_spec space positive) ptrAbove ptrBelow
    (fun j hj ↦ foldl_take_succ _ none fs none j hj) accRoom scrRoom
    (control.frame (by omega) frame1) (by cell_read [same1.read]) (by cell_read [same1.read])
    (fun j hj ↦ by rw [frame1.keeps.read (by omega) (by omega) (by omega)]; exact ptrs j hj)
    (fun j hj ↦ (children j hj).frame (frame1.keeps.same le_rfl (Or.inl le_rfl))) acc1) ?_
  rintro k m' ⟨acc', frame', cost⟩
  rw [List.take_length] at acc'
  refine ⟨acc', frame1.trans frame', ?_⟩
  rw [sum_add_const] at cost
  unfold foldPrefixCost
  omega

private theorem foldMax_nil (R lo : ℝ) : foldArcChildMax R lo [] = none := rfl

public theorem cbFoldMax_spec {w H W off vb ae ac se sc oe oc scrCap outCap : ℕ} {R lo hi : ℝ}
    {fs : List (Option (List (ℝ × (ℝ × ℝ))))} {addr : ℕ → ℕ} {m : Mem w}
    (space : FoldSpace w H W ae ac se sc oe oc scrCap outCap) (positive : lo < hi)
    (nonempty : fs ≠ [])
    (ptrAbove : W + 17 ≤ vb) (ptrBelow : vb + fs.length ≤ ae)
    (accRoom : ∀ j ≤ fs.length, arcFieldPieceCount (foldArcChildMax R lo (fs.take j)) ≤ outCap)
    (scrRoom : ∀ j < fs.length, 2 * (arcFieldPieceCount (foldArcChildMax R lo (fs.take j)) +
      arcFieldPieceCount (fs.getD j none)) ≤ scrCap)
    (control : FoldControl m H lo R ae ac se sc oe oc)
    (countCell : m (BitVec.ofNat w (H + 18)) = some (.word (BitVec.ofNat w fs.length)))
    (baseCell : m (BitVec.ofNat w (H + 19)) = some (.word (BitVec.ofNat w vb)))
    (ptrs : ∀ j < fs.length,
      m (BitVec.ofNat w (vb + j)) = some (.word (BitVec.ofNat w (addr j))))
    (children : ∀ j < fs.length,
      FoldChildMemory m (W + 17) ae (addr j + off) R lo hi (fs.getD j none)) :
    MemSpec (cbFoldMax H W off) m fun k m' ↦
      FoldAccMemory m' H ae ac R lo hi (foldArcChildMax R lo fs) ∧
      FoldFrame H W ae oc outCap m m' ∧
      k ≤ foldPrefixCost (foldArcChildMax R lo) fs + 180 * (fs.length + 1) := by
  have sp := space
  obtain ⟨order, workBelow, accOrdered, accBelow, scrOrdered, scrBelow, outOrdered, fits⟩ := sp
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  obtain ⟨dAbove, dBelow, e, c, packed, arrays⟩ := children 0 (by simp)
  rw [List.getD_cons_zero] at packed arrays
  have ptr0 := ptrs 0 (by simp)
  rw [Nat.add_zero] at ptr0
  have room0 : arcFieldPieceCount first ≤ outCap := accRoom 1 (by simp)
  unfold cbFoldMax
  refine MemSpec.bind (foldLoadChild_spec (i := rest.length) (by omega) (by omega)
    (by simp only [List.length_cons] at ptrBelow; omega) countCell baseCell ptr0
    packed.descriptorCells) ?_
  rintro k₁ m₁ ⟨d0, d1, d2, c18, c19, s0, s8, keep, rfl⟩
  have frame1 : FoldFrame H W ae oc outCap m m₁ := foldFrame_of_load order s0 s8 keep
  have control1 := control.frame (by omega) frame1
  refine MemSpec.bind (Q₁ := fun k m₂ ↦ FoldAccMemory m₂ H ae ac R lo hi first ∧
    FoldFrame H W ae oc outCap m₁ m₂ ∧ Same (H + 18) (H + 20) m₁ m₂ ∧
    k ≤ 96 * arcFieldPieceCount first + 45) ?_ ?_
  · cases first with
    | none =>
      refine MemSpec.iteCell_zero (by exact d0) ?_ (by omega)
      refine MemSpec.mono (foldSetNone_spec (ae := ae) (ac := ac) (oc := oc) (outCap := outCap)
        (R := R) (lo := lo) (hi := hi) order (by omega)) ?_
      rintro k m' ⟨acc', frame', same', rfl⟩
      exact ⟨acc', frame', same', by omega⟩
    | some q =>
      obtain ⟨-, qWords, qeFits, qcFits⟩ := packed.records
      obtain ⟨eAbove, eBelow, cAbove, cBelow, gq, qValid⟩ := arrays q rfl
      have qne : q ≠ [] := by
        rintro rfl
        exact positive.ne qValid
      have qpos : 0 < q.length := List.length_pos_of_ne_nil qne
      rw [foldPc_some] at d0 room0
      refine MemSpec.iteCell_nonzero d0 (ofNat_word_ne_zero qpos (by omega)) ?_ (by omega)
      refine MemSpec.mono (foldCopyAcc_spec space eAbove eBelow cAbove cBelow room0 control1 d0 d1
        d2 (ArcRecordWords.congr (fun s hs ↦ by
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep.read (by omega) (by omega) (by omega))
          qWords) ⟨gq, qValid⟩) ?_
      rintro k m' ⟨acc', frame', same', cost⟩
      exact ⟨acc', frame', same', by rw [foldPc_some]; omega⟩
  · rintro k₂ m₂ ⟨acc2, frame2, same2, cost2⟩
    have frame12 := frame1.trans frame2
    simp only [List.length_cons] at ptrBelow
    refine MemSpec.mono (foldLoop_spec (fs := rest) (vb := vb + 1)
      (addr := fun j ↦ addr (j + 1))
      (acc := fun j ↦ foldArcChildMax R lo ((first :: rest).take (j + 1)))
      (merge := mergeArcFieldMax R lo) space (foldMaxBody_spec space positive) (by omega)
      (by omega)
      (fun j hj ↦ by
        simp only [List.take_succ_cons, foldArcChildMax]
        exact foldl_take_succ _ none rest first j hj)
      (fun j hj ↦ accRoom (j + 1) (by simp only [List.length_cons]; omega))
      (fun j hj ↦ by
        have := scrRoom (j + 1) (by simp only [List.length_cons]; omega)
        rw [List.getD_cons_succ] at this
        exact this)
      (control.frame (by omega) frame12) (by cell_read [same2.read]) (by cell_read [same2.read])
      (fun j hj ↦ by
        show m₂ _ = some (.word (BitVec.ofNat w (addr (j + 1))))
        rw [show vb + 1 + j = vb + (j + 1) by omega,
          frame12.keeps.read (by omega) (by omega) (by omega)]
        exact ptrs (j + 1) (by simp only [List.length_cons]; omega))
      (fun j hj ↦ by
        have := (children (j + 1) (by simp only [List.length_cons]; omega)).frame
          (frame12.keeps.same le_rfl (Or.inl le_rfl))
        rw [List.getD_cons_succ] at this
        exact this)
      acc2) ?_
    rintro k m' ⟨acc', frame', cost⟩
    have whole : (first :: rest).take (rest.length + 1) = first :: rest := by simp
    rw [whole] at acc'
    refine ⟨acc', frame12.trans frame', ?_⟩
    rw [sum_add_const] at cost
    unfold foldPrefixCost
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.take_zero, foldMax_nil, foldPc_none]
    omega

#print axioms FoldFrame.refl
#print axioms FoldFrame.trans
#print axioms FoldControl.frame
#print axioms FoldChildMemory.frame
#print axioms FoldChildMemory.of_packed
#print axioms foldNop_spec
#print axioms cbStoreConstCell_spec
#print axioms foldLoadChild_spec
#print axioms foldSetNone_spec
#print axioms foldCopyChild_spec
#print axioms foldCopyAcc_spec
#print axioms foldMergeStep_spec
#print axioms foldMaxBody_spec
#print axioms foldMinBody_spec
#print axioms foldLoop_spec
#print axioms cbFoldMin_spec
#print axioms cbFoldMax_spec

end BaselineAudit
