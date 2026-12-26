module

public import Leg74RowAudit
public import RowList74Audit
public import Query74RecordsAudit
public import Piece74RestrictLogicAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def rowBits74 (K : ℕ) (row : List (ℕ × ℕ)) : Fin K → Bool :=
  fun j ↦ decide (∃ r ∈ row, r.1 ≤ j.val ∧ j.val < r.2)

@[expose] public def rankedRow74 (row : List (ℕ × ℕ)) : Array RankedRun :=
  rankedEndpointModel row.length (fun i ↦ (runPairAt row i).1) (fun i ↦ (runPairAt row i).2)

@[expose] public def leg74ConvRow (w : ℕ) (blocks : List RowBlock) (dest : ℕ → ℕ)
    (row : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  coalesceRuns (blocks.flatMap fun b ↦ b.fragments w (rankedRow74 row) dest)

@[expose] public def CenterClass.filter74 : CenterClass → ℕ
  | .all => 0
  | .interior => 1
  | .boundary => 1

@[expose] public def CenterClass.side74 : CenterClass → ℕ
  | .all => 0
  | .interior => 0
  | .boundary => 1

@[expose] public def CenterClass.picks74 : CenterClass → ℕ → Bool
  | .all, _ => true
  | .interior, b => decide (b = 0)
  | .boundary, b => decide (b ≠ 0)

public theorem StaticData74.select_iff_picks74 {n : ℕ} (L : StaticData74 n) {P : Finset (Fin n)}
    {v : Fin n} (hv : v ∈ P) (c : CenterClass) :
    v ∈ CenterClass.select P L.bd c ↔ c.picks74 (L.bdIndexSucc v) = true := by
  cases c with
  | all => simp [CenterClass.select, CenterClass.picks74, hv]
  | interior =>
    rw [L.mem_select_interior]
    simp [CenterClass.picks74, hv]
  | boundary =>
    rw [L.mem_select_boundary]
    simp [CenterClass.picks74, hv, Nat.pos_iff_ne_zero]

private theorem runPairAt_eq' {runs : List (ℕ × ℕ)} {i : ℕ} (h : i < runs.length) :
    runPairAt runs i = runs[i] := by simp [runPairAt, List.getElem?_eq_getElem h]

@[simp] public theorem rankedRow74_size (row : List (ℕ × ℕ)) :
    (rankedRow74 row).size = row.length := by
  simp [rankedRow74]

public theorem rankedRow74_at {row : List (ℕ × ℕ)} {j : ℕ} (hj : j < row.length) :
    (rankedRunAt (rankedRow74 row) j).start = row[j].1 ∧
      (rankedRunAt (rankedRow74 row) j).stop = row[j].2 := by
  simp [rankedRow74, rankedRunAt, rankedEndpointModel, hj, runPairAt_eq' hj]

public theorem rankedRow74_valid {row : List (ℕ × ℕ)} (hc : CanonicalRuns row) :
    RankedRunsValid (rankedRow74 row) := by
  apply rankedEndpointModel_valid
  · intro i hi
    rw [runPairAt_eq' hi]
    exact hc.1 _ (List.getElem_mem hi)
  · intro i j hij hj
    rw [runPairAt_eq' (hij.trans hj), runPairAt_eq' hj]
    exact (List.pairwise_iff_getElem.mp hc.2 i j (hij.trans hj) hj hij).le

public theorem rankedRow74_represented (K : ℕ) (row : List (ℕ × ℕ)) (x : Fin K) :
    decide (((Equiv.refl (Fin K)) x).val ∈ representedOnes (rankedRow74 row)) =
      rowBits74 K row x := by
  simp only [Equiv.refl_apply, rowBits74, rankedRow74]
  exact decide_eq_decide.mpr (rankedRunPairModel_mem row x.val)

public theorem runPairWords_of_ranked {w p : ℕ} {row : List (ℕ × ℕ)} {m : Mem w}
    (h : RankedRunMemory (rankedRow74 row) p m) : RunPairWords m p row := by
  rw [runPairWords_iff]
  intro j hj
  have hj' : j < (rankedRow74 row).size := by simpa using hj
  obtain ⟨hs, ht⟩ := rankedRow74_at hj
  have f0 := h.valuesFit j hj' 0
  have f1 := h.valuesFit j hj' 1
  have c0 := h.cells j hj' 0
  have c1 := h.cells j hj' 1
  simp only [RankedRun.field, hs, ht, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.add_zero,
    ite_true, show ((1 : Fin 3) = 0) = False by decide, ite_false] at f0 f1 c0 c1
  exact ⟨f0, f1, c0, c1⟩

public theorem minority_length_le (b : RowBlock) (runs : Array RankedRun) :
    (b.minority runs).length ≤ b.sourceHi - b.sourceLo := by
  unfold RowBlock.minority
  rw [enumerateRunMinority_length]
  refine (min_le_right _ _).trans ?_
  simp only [blockBitCount, Bool.false_eq_true, ite_false]
  omega

public theorem RowBlockPartition.card_members {X : Type*} {n : ℕ} {source target : X ≃ Fin n}
    {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members) {b : RowBlock}
    (hb : b ∈ blocks) : (members b).card = b.sourceHi - b.sourceLo := by
  have hi := partition.sourceEnd b hb
  let e : X ↪ ℕ := ⟨fun x ↦ (source x).val, fun x y h ↦ source.injective (Fin.ext h)⟩
  have img : (members b).map e = Finset.Ico b.sourceLo b.sourceHi := by
    ext y
    simp only [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (partition.sourceBlock b hb x).mp hx
    · intro hy
      refine ⟨source.symm ⟨y, by omega⟩, (partition.sourceBlock b hb _).mpr ?_, ?_⟩
      · simpa using hy
      · show (source (source.symm _)).val = y
        simp
  rw [← Finset.card_map e, img, Nat.card_Ico]

private theorem mem_foldr_union {X : Type*} [DecidableEq X] (members : RowBlock → Finset X)
    (l : List RowBlock) (x : X)
    (hx : x ∈ l.foldr (fun b s ↦ members b ∪ s) ∅) : ∃ c ∈ l, x ∈ members c := by
  induction l with
  | nil => simp at hx
  | cons b l ih =>
    simp only [List.foldr_cons, Finset.mem_union] at hx
    rcases hx with h | h
    · exact ⟨b, by simp, h⟩
    · obtain ⟨c, hc, hxc⟩ := ih h
      exact ⟨c, by simp [hc], hxc⟩

private theorem sum_card_eq {X : Type*} [DecidableEq X] (members : RowBlock → Finset X) :
    ∀ l : List RowBlock, l.Pairwise (fun a b ↦ Disjoint (members a) (members b)) →
      (l.map fun b ↦ (members b).card).sum = (l.foldr (fun b s ↦ members b ∪ s) ∅).card
  | [], _ => by simp
  | b :: l, h => by
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [sum_card_eq members l h.2, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro x hb hl
    obtain ⟨c, hc, hxc⟩ := mem_foldr_union members l x hl
    exact Finset.disjoint_left.mp (h.1 c hc) hb hxc

private theorem cap_aux {X : Type*} (runs : Array RankedRun) (members : RowBlock → Finset X) :
    ∀ l : List RowBlock, (∀ b ∈ l, (b.minority runs).length ≤ (members b).card) →
      (l.map fun b ↦ (b.minority runs).length + 1).sum ≤
        l.length + (l.map fun b ↦ (members b).card).sum
  | [], _ => by simp
  | b :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := cap_aux runs members l (fun c hc ↦ h c (by simp [hc]))
    have := h b (by simp)
    omega

public theorem rowFragmentCapacity_le_card {K : ℕ} {source target : Fin K ≃ Fin K}
    {blocks : List RowBlock} {members : RowBlock → Finset (Fin K)}
    (partition : RowBlockPartition source target blocks members) (runs : Array RankedRun) :
    rowFragmentCapacity runs blocks ≤ blocks.length + K := by
  classical
  have disj : blocks.Pairwise (fun a b ↦ Disjoint (members a) (members b)) := by
    refine partition.ordered.imp_of_mem ?_
    intro a b ha hb hab
    rw [Finset.disjoint_left]
    intro x xa xb
    have h1 := (partition.targetBlock a ha x).mp xa
    have h2 := (partition.targetBlock b hb x).mp xb
    omega
  have sumLe : (blocks.map fun b ↦ (members b).card).sum ≤ K := by
    rw [sum_card_eq members blocks disj]
    simpa using Finset.card_le_univ (blocks.foldr (fun b s ↦ members b ∪ s) ∅)
  have aux := cap_aux runs members blocks (fun b hb ↦ by
    rw [partition.card_members hb]; exact minority_length_le b runs)
  unfold rowFragmentCapacity
  omega

public theorem translate_transferOrder {n : ℕ} (source target : Fin n ≃ Fin n)
    (R : Finset (Fin n)) {y : ℕ} (hy : y < R.card) :
    translateRunPosition (Equiv.refl (Fin R.card)) (transferOrder source target R) y =
      localRank target R ((restrictOrder source R)[y]'(by rw [restrictOrder_length]; exact hy)) := by
  simp [translateRunPosition, hy, transferOrder, localEquiv, restrictAt]

public theorem StaticData74.sum_piece_positions {n : ℕ} {L : StaticData74 n}
    {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ) (p : Fin L.count) (f : Fin n → ℕ) :
    ∑ t ∈ Finset.range (L.piece p).card,
        (if hh : L.pieceStart p + t < n then f (L.member ⟨L.pieceStart p + t, hh⟩) else 0) =
      ∑ v ∈ L.piece p, f v := by
  have fitAll := L.pieceStart_add_card_le p
  refine Finset.sum_bij' (fun t ht ↦ L.member ⟨L.pieceStart p + t, by
      have := Finset.mem_range.mp ht; omega⟩)
    (fun v _ ↦ (L.member.symm v).val - L.pieceStart p) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have := Finset.mem_range.mp ht
    rw [L.mem_piece]
    exact (h.member_pieceOf_eq_iff p _).mpr ⟨by simp, by simp; omega⟩
  · intro v hv
    rw [L.mem_piece] at hv
    have := (h.member_pieceOf_eq_iff p (L.member.symm v)).mp (by simpa using hv)
    exact Finset.mem_range.mpr (by omega)
  · intro t ht
    simp
  · intro v hv
    rw [L.mem_piece] at hv
    have := (h.member_pieceOf_eq_iff p (L.member.symm v)).mp (by simpa using hv)
    have e : (⟨L.pieceStart p + ((L.member.symm v).val - L.pieceStart p), by omega⟩ : Fin n) =
        L.member.symm v := Fin.ext (by simp; omega)
    rw [e]
    simp
  · intro t ht
    have := Finset.mem_range.mp ht
    simp [show L.pieceStart p + t < n by omega]

macro "l1_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

macro "l1_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

public theorem RankedRunMemory.of_same' {w b : ℕ} {runs : Array RankedRun} {m m' : Mem w}
    (h : RankedRunMemory runs b m) (s : Same b (b + 3 * runs.size) m m') :
    RankedRunMemory runs b m' := by
  have cap := h.capacity
  exact RankedRunMemory.of_words h cap (fun j hj ↦
    (s.read (by omega) (by omega) (by omega)).trans (h.word hj))

public theorem descWords_of_same {w : ℕ} {m m' : Mem w} :
    ∀ {d : ℕ} {bs : List RowBlock}, RowDescriptorWords m d bs →
      Same d (d + 4 * bs.length) m m' → d + 4 * bs.length ≤ 2 ^ w →
      RowDescriptorWords m' d bs
  | _, [], _, _, _ => trivial
  | d, b :: bs, ⟨h0, h1, h2, h3, rest⟩, s, fit => by
    have len : (b :: bs).length = bs.length + 1 := rfl
    rw [len] at s fit
    exact ⟨(s.read (by omega) (by omega) (by omega)).trans h0,
      (s.read (by omega) (by omega) (by omega)).trans h1,
      (s.read (by omega) (by omega) (by omega)).trans h2,
      (s.read (by omega) (by omega) (by omega)).trans h3,
      descWords_of_same rest (s.mono (by omega) (by omega)) (by omega)⟩

@[expose] public def rankFill74 (lenSlot ptrSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 lenSlot) (.seq (loadRankArcControl 2 7 ptrSlot)
    (.seq (.prim (.wordConst 0 0)) fillRankProgram))

public theorem rankFill74_spec {w lenSlot ptrSlot s : ℕ} {row : List (ℕ × ℕ)} {m : Mem w}
    (words : RunPairWords m s row) (hc : CanonicalRuns row)
    (capacity : s + 3 * row.length < 2 ^ w)
    (lenFits : lenSlot < 2 ^ w) (ptrFits : ptrSlot < 2 ^ w)
    (lenCell : Holds m lenSlot row.length) (ptrCell : Holds m ptrSlot s) :
    MemSpec (rankFill74 lenSlot ptrSlot) m fun k m' ↦
      RankedRunMemory (rankedRow74 row) s m' ∧ Keeps 0 s (s + 3 * row.length) m m' ∧
      k = 12 * row.length + 6 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨s1, e1, r1, m1, o1⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 1 7 lenFits lenCell
  obtain ⟨s2, e2, r2, m2, o2⟩ := loadRankArcControl_exec (σ := s1) (tape := tape)
    (cursor := cursor) 2 7 ptrFits (by rw [m1]; exact ptrCell)
  let s3 := s2.writeWord 0 (BitVec.ofNat w 0)
  have e3 : Exec tape (.prim (.wordConst 0 0)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 0 (by omega)
  have mem3 : s3.memory = σ.memory := by simp only [s3, Store.writeWord_memory, m2, m1]
  have reg0 : s3.reg 0 = some (.word 0) := Store.writeWord_reg_same _ _ _
  have reg1 : s3.reg 1 = some (.word (BitVec.ofNat w row.length)) := by
    simp only [s3, Store.writeWord_reg_other _ _ (show (1 : Register) ≠ 0 by decide)]
    rw [o2 1 (by decide) (by decide)]
    exact r1
  have reg2 : s3.reg 2 = some (.word (BitVec.ofNat w s)) := by
    simp only [s3, Store.writeWord_reg_other _ _ (show (2 : Register) ≠ 0 by decide)]
    exact r2
  obtain ⟨out, e4, ranked, pres⟩ := rankRunPairWords_exec (tape := tape) (cursor := cursor)
    (by rw [mem3]; exact words) capacity hc.1 (hc.2.imp fun h ↦ h.le) reg0 reg1 reg2
  refine ⟨_, out, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ranked, ?_,
    by omega⟩
  intro i fi ci wi
  rw [pres _ ?_, mem3]
  intro j hj eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fi,
    Nat.mod_eq_of_lt (show s + 3 * j + 2 < 2 ^ w by omega)] at h
  omega

public theorem divThree_spec {w slot a : ℕ} {m : Mem w}
    (cell : m (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w (3 * a))))
    (slotFits : slot < 2 ^ w) (aFits : 3 * a < 2 ^ w) (threeFits : 3 < 2 ^ w) :
    MemSpec (bumpControl slot 3 .div) m
      (Writes 6 (cellUpdate m slot (.word (BitVec.ofNat w a)))) := by
  have threeNe : BitVec.ofNat w 3 ≠ 0 := ofNat_word_ne_zero (by decide) threeFits
  have quotient : (BitVec.ofNat w (3 * a)).udiv (BitVec.ofNat w 3) = BitVec.ofNat w a := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat w (3 * a) / BitVec.ofNat w 3).toNat = _
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt aFits, Nat.mod_eq_of_lt threeFits, Nat.mod_eq_of_lt (by omega)]
    omega
  exact bumpControl_spec cell (by simp only [evalWordBinary]; rw [ite_eq_right threeNe, quotient])

@[expose] public def l1ConvIn (C : ℕ) : Stmt :=
  .seq (copyWordCell 166 (C + 4)) (.seq (copyWordCell 163 (C + 5))
  (.seq (copyWordCell 150 (C + 6)) (.seq (copyWordCell 164 (C + 7))
  (.seq (rowListRead C) (rankFill74 (C + 8) (C + 7))))))

@[expose] public def l1ConvOut (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 8) (C + 6)) (.seq (copyWordCell (C + 7) (C + 5))
  (.seq (copyWordCell 167 (C + 7)) (.seq (copyWordCell 171 (C + 8))
  (.seq (copyWordCell 169 (C + 9)) (.seq (copyWordCell 170 (C + 10))
  (.seq (copyWordCell 172 (C + 11))
  (.seq (leg74Row C)
  (.seq (copyWordCell (C + 4) (C + 8)) (bumpControl (C + 8) 3 .div)))))))))

@[expose] public def l1Convert (C : ℕ) : Stmt := .seq (l1ConvIn C) (l1ConvOut C)

@[expose] public def l1Skip (C : ℕ) : Stmt := subCells (C + 8) 163 163

private theorem l1Read_spec {w C b i d : ℕ} {rows : List (List (ℕ × ℕ))} {m : Mem w}
    (ctrlB : C + 12 ≤ b) (ctrlD : C + 12 ≤ d) (list : RowList74 m b rows) (hi : i < rows.length)
    (place : b + rowListCells rows ≤ d ∨ d + 3 * rows[i].length ≤ b)
    (dFit : d + 3 * rows[i].length < 2 ^ w)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w rows.length)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)))
    (dCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d))) :
    MemSpec (rowListRead C) m fun c m' ↦
      RunPairWords m' d rows[i] ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w rows[i].length)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d)) ∧
      Keeps (C + 12) d (d + 3 * rows[i].length) m m' ∧ Same 0 C m m' ∧
      c ≤ 50 * rows[i].length + 64 := by
  rcases place with h | h
  · refine MemSpec.mono (rowListRead_spec_above ctrlB list hi (by unfold rowListCells at h; omega)
      dFit bCell kCell iCell dCell) ?_
    rintro c m' ⟨a, b, -, -, -, -, e, f, g, k⟩
    exact ⟨a, b, e, f, g, k⟩
  · refine MemSpec.mono (rowListRead_spec_below ctrlD list hi h bCell kCell iCell dCell) ?_
    rintro c m' ⟨a, b, -, -, -, -, e, f, g, k⟩
    exact ⟨a, b, e, f, g, k⟩

private theorem l1ConvIn_spec {w C i Ssrc stg : ℕ} {rows : List (List (ℕ × ℕ))}
    {inRow : List (ℕ × ℕ)} {m : Mem w}
    (hC : C = 128) (list : RowList74 m Ssrc rows) (hi : i < rows.length) (hrow : rows[i] = inRow)
    (hc : CanonicalRuns inRow) (stgLow : 256 ≤ stg) (srcLow : 256 ≤ Ssrc)
    (place : Ssrc + rowListCells rows ≤ stg ∨ stg + 3 * inRow.length ≤ Ssrc)
    (fit : stg + 3 * inRow.length < 2 ^ w)
    (c163 : Holds m 163 rows.length) (c164 : Holds m 164 stg) (c166 : Holds m 166 Ssrc)
    (c150 : Holds m 150 i) :
    MemSpec (l1ConvIn C) m fun k m' ↦
      RankedRunMemory (rankedRow74 inRow) stg m' ∧ Holds m' (C + 7) stg ∧
      Holds m' (C + 8) inRow.length ∧
      Keeps (C + 12) stg (stg + 3 * inRow.length) m m' ∧ Same 10 C m m' ∧
      k ≤ 62 * inRow.length + 86 := by
  subst hrow
  unfold l1ConvIn
  mstep copyWordCell_spec c166
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (l1Read_spec (b := Ssrc) (d := stg) (by omega) (by omega)
    (RowListBuild74.of_same list (by l1_same)) hi place fit (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)) ?_
  rintro k₁ m₁ ⟨words1, len1, ptr1, keep1, same1, cost1⟩
  refine MemSpec.mono (rankFill74_spec words1 hc fit (by omega) (by omega) len1 ptr1) ?_
  rintro k₂ m₂ ⟨ranked2, keep2, cost2⟩
  refine ⟨ranked2, ?_, ?_, ?_, ?_, by omega⟩
  · exact (keep2.read (by omega) (Nat.zero_le _) (Or.inl (by omega))).trans ptr1
  · exact (keep2.read (by omega) (Nat.zero_le _) (Or.inl (by omega))).trans len1
  · refine Keeps.trans ?_ (keep1.trans (keep2.mono (Nat.zero_le _) le_rfl le_rfl))
    refine (Keeps.of_empty (a := stg) ?_)
    l1_keeps
  · refine Same.trans (Same.trans ?_ (same1.mono (Nat.zero_le _) le_rfl))
      (keep2.same (Nat.zero_le _) (Or.inl (by omega)))
    l1_same

private theorem l1ConvOut_spec {w C n K stg ldst table base d data alt pp q : ℕ}
    {inRow : List (ℕ × ℕ)} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)} {m : Mem w}
    (hC : C = 128) (partition : RowBlockPartition (Equiv.refl (Fin K)) T lblocks lmembers)
    (countLe : lblocks.length ≤ K) (hK : K ≤ n) (wordFit : ldst + 6 * n < 2 ^ w)
    (hc : CanonicalRuns inRow) (rLe : inRow.length ≤ n)
    (ranked : RankedRunMemory (rankedRow74 inRow) stg m)
    (descs : RowDescriptorWords m d lblocks)
    (tableWords : ∀ x < K, m (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition (Equiv.refl (Fin K)) T x))))
    (stgLow : 256 ≤ stg)
    (lStg : stg + 3 * n ≤ table) (lBase : table + n + 20 ≤ base) (lD : base + 3 * n ≤ d)
    (lData : d + 4 * n + 2 ≤ data) (lAlt : data + n + 4 ≤ alt) (lP : alt + n + 2 ≤ pp)
    (lQ : pp + 6 * n < q) (lDst : q + 6 * n ≤ ldst)
    (c7 : Holds m (C + 7) stg) (c8 : Holds m (C + 8) inRow.length)
    (c167 : Holds m 167 ldst) (c169 : Holds m 169 lblocks.length) (c170 : Holds m 170 base)
    (c171 : Holds m 171 d) (c172 : Holds m 172 data)
    (cT : Holds m (C + 12) table) (cA : Holds m (C + 13) alt) (cW : Holds m (C + 14) w)
    (cP : Holds m (C + 15) pp) (cQ : Holds m (C + 16) q) :
    let out := leg74ConvRow w lblocks (translateRunPosition (Equiv.refl (Fin K)) T) inRow
    MemSpec (l1ConvOut C) m fun k m' ↦
      RunPairWords m' ldst out ∧ Holds m' (C + 8) out.length ∧
      (CanonicalRuns out ∧ ∀ x : Fin K, rowBits74 K out (T x) = rowBits74 K inRow x) ∧
      (out.length ≤ 2 * K ∧
        29 * out.length ≤ localRowCost w lblocks lmembers (rowBits74 K inRow)) ∧
      Keeps (C + 12) (base - 20) (ldst + 3 * out.length) m m' ∧ Same 10 C m m' ∧
      Same d (d + 4 * lblocks.length) m m' ∧
      k ≤ localRowCost w lblocks lmembers (rowBits74 K inRow) + 108 * inRow.length +
        108 * out.length + 124 := by
  intro out
  have cap := rowFragmentCapacity_le_card partition (rankedRow74 inRow)
  have size : (rankedRow74 inRow).size = inRow.length := rankedRow74_size inRow
  unfold l1ConvOut
  mstep copyWordCell_spec c8
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (leg74Row_spec (C := C) (src := stg) (dst := ldst) (stageHi := ldst)
    (d := d) (base := base) (data := data) (alt := alt) (table := table) (p := pp) (q := q)
    partition (by omega) (rowBits74 K inRow) (rankedRow74_valid hc)
    (rankedRow74_represented K inRow)
    (RankedRunMemory.of_same' ranked (by l1_same))
    (descWords_of_same descs (by l1_same) (by omega))
    (fun x hx ↦ by cell_read [tableWords x hx])
    (by cell_read) (by rw [size]; cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by omega) (by omega) (by rw [size]; omega) (by omega) (by rw [size]; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) le_rfl (by omega)) ?_
  rintro k₄ m₄ ⟨out4, valid4, sorted4, cover4, len4, c4, cost4, keep4, same4a, same4b, -⟩
  have len4' : out.length ≤ rowFragmentCapacity (rankedRow74 inRow) lblocks := len4
  have lenLe : out.length ≤ 2 * K := by omega
  have cost4' : k₄ ≤ (43 + rowLoopSteps w (rankedRow74 inRow) lblocks +
      29 * rowFragmentCapacity (rankedRow74 inRow) lblocks) +
      (108 * inRow.length + 108 * out.length + 86) := by
    rw [size] at cost4
    exact cost4
  have keep4' : Keeps (C + 5) (base - 20) (ldst + 3 * out.length) _ m₄ := keep4
  have sorted4' : out.Pairwise (fun a b ↦ a.2 < b.1) := sorted4
  have out4' : RankedRunMemory (rankedRow74 out) ldst m₄ := out4
  mstep copyWordCell_spec c4
  refine MemSpec.mono (divThree_spec (a := out.length) (by cell_read) (by omega) (by omega)
    (by omega)) ?_
  rintro k m' ⟨rfl, rfl⟩
  have eq := restricted_conversionSteps_eq (w := w) partition (rowBits74 K inRow)
    (rankedRow74_valid hc) (rankedRow74_represented K inRow)
  refine ⟨?_, by show _ = _; cell_read, ⟨⟨?_, sorted4'⟩, fun x ↦ ?_⟩, ⟨lenLe, by omega⟩, ?_, ?_, ?_,
    by omega⟩
  · refine runPairWords_of_same (runPairWords_of_ranked out4') ?_ (by omega)
    l1_same
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
    have pos : (rankedRunAt (rankedRow74 out) j).start <
        (rankedRunAt (rankedRow74 out) j).stop :=
      valid4.positive j (show j < (rankedRow74 out).size by simpa using hj)
    obtain ⟨e1, e2⟩ := rankedRow74_at (row := out) hj
    rw [e1, e2] at pos
    exact pos
  · exact (rankedRow74_represented K out (T x)).symm.trans (cover4 x)
  · refine Keeps.update (Keeps.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    refine Keeps.trans ?_ (keep4'.mono (by omega) le_rfl le_rfl)
    refine (Keeps.of_empty (a := base - 20) ?_)
    l1_keeps
  · refine Same.update (Same.update ?_ (by omega) (Or.inr (by omega))) (by omega)
      (Or.inr (by omega))
    exact Same.trans (by l1_same) same4a
  · refine Same.update (Same.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    exact Same.trans (by l1_same) same4b

public theorem l1Convert_spec {w C n K i Ssrc stg ldst table base d data alt pp q : ℕ}
    {rows : List (List (ℕ × ℕ))} {inRow : List (ℕ × ℕ)} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)} {m : Mem w}
    (hC : C = 128) (partition : RowBlockPartition (Equiv.refl (Fin K)) T lblocks lmembers)
    (countLe : lblocks.length ≤ K) (hK : K ≤ n) (wordFit : ldst + 6 * n < 2 ^ w)
    (list : RowList74 m Ssrc rows) (hi : i < rows.length) (hrow : rows[i] = inRow)
    (hc : CanonicalRuns inRow) (hend : ∀ r ∈ inRow, r.2 ≤ K)
    (descs : RowDescriptorWords m d lblocks)
    (tableWords : ∀ x < K, m (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition (Equiv.refl (Fin K)) T x))))
    (stgLow : 256 ≤ stg) (srcLow : 256 ≤ Ssrc)
    (lStg : stg + 3 * n ≤ table) (lBase : table + n + 20 ≤ base) (lD : base + 3 * n ≤ d)
    (lData : d + 4 * n + 2 ≤ data) (lAlt : data + n + 4 ≤ alt) (lP : alt + n + 2 ≤ pp)
    (lQ : pp + 6 * n < q) (lDst : q + 6 * n ≤ ldst)
    (srcPlace : Ssrc + rowListCells rows ≤ stg ∨ ldst + 6 * n ≤ Ssrc)
    (c163 : Holds m 163 rows.length) (c164 : Holds m 164 stg) (c166 : Holds m 166 Ssrc)
    (c167 : Holds m 167 ldst) (c169 : Holds m 169 lblocks.length) (c170 : Holds m 170 base)
    (c171 : Holds m 171 d) (c172 : Holds m 172 data) (c150 : Holds m 150 i)
    (cT : Holds m (C + 12) table) (cA : Holds m (C + 13) alt) (cW : Holds m (C + 14) w)
    (cP : Holds m (C + 15) pp) (cQ : Holds m (C + 16) q) :
    let out := leg74ConvRow w lblocks (translateRunPosition (Equiv.refl (Fin K)) T) inRow
    MemSpec (l1Convert C) m fun k m' ↦
      RunPairWords m' ldst out ∧ Holds m' (C + 8) out.length ∧
      (CanonicalRuns out ∧ ∀ x : Fin K, rowBits74 K out (T x) = rowBits74 K inRow x) ∧
      (out.length ≤ 2 * K ∧
        29 * out.length ≤ localRowCost w lblocks lmembers (rowBits74 K inRow)) ∧
      Keeps (C + 12) stg (ldst + 3 * out.length) m m' ∧ Same 10 C m m' ∧
      Same table (table + n) m m' ∧ Same d (d + 4 * lblocks.length) m m' ∧
      RowList74 m' Ssrc rows ∧
      k ≤ localRowCost w lblocks lmembers (rowBits74 K inRow) + 170 * inRow.length +
        108 * out.length + 220 := by
  intro out
  have rLe : inRow.length ≤ n := by
    have := canonicalRuns_length_le hc hend
    omega
  unfold l1Convert
  refine MemSpec.bind (l1ConvIn_spec hC list hi hrow hc stgLow srcLow
    (by rcases srcPlace with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
    (by omega) c163 c164 c166 c150) ?_
  rintro k₁ m₁ ⟨ranked1, c7, c8, keep1, same1, cost1⟩
  have r1 : ∀ a v, C + 12 ≤ a → a < stg → Holds m a v → Holds m₁ a v :=
    fun a v ha hb hv ↦ (keep1.read (by omega) ha (Or.inl hb)).trans hv
  refine MemSpec.mono (l1ConvOut_spec hC partition countLe hK wordFit hc rLe ranked1
    (descWords_of_same descs (keep1.same (by omega) (Or.inr (by omega))) (by omega))
    (fun x hx ↦ (keep1.read (by omega) (by omega) (Or.inr (by omega))).trans (tableWords x hx))
    stgLow lStg lBase lD lData lAlt lP lQ lDst c7 c8
    (r1 _ _ (by omega) (by omega) c167) (r1 _ _ (by omega) (by omega) c169)
    (r1 _ _ (by omega) (by omega) c170) (r1 _ _ (by omega) (by omega) c171)
    (r1 _ _ (by omega) (by omega) c172) (r1 _ _ (by omega) (by omega) cT)
    (r1 _ _ (by omega) (by omega) cA) (r1 _ _ (by omega) (by omega) cW)
    (r1 _ _ (by omega) (by omega) cP) (r1 _ _ (by omega) (by omega) cQ)) ?_
  rintro k₂ m₂ ⟨words2, c82, good2, len2, keep2, same2, sameD2, cost2⟩
  have len2' : out.length ≤ 2 * K := len2.1
  have cost2' : k₂ ≤ localRowCost w lblocks lmembers (rowBits74 K inRow) +
      108 * inRow.length + 108 * out.length + 124 := cost2
  have keep2' : Keeps (C + 12) (base - 20) (ldst + 3 * out.length) m₁ m₂ := keep2
  have keepAll : Keeps (C + 12) stg (ldst + 3 * out.length) m m₂ :=
    (keep1.mono le_rfl le_rfl (by omega)).trans (keep2'.mono le_rfl (by omega) le_rfl)
  refine ⟨words2, c82, good2, len2, keepAll, same1.trans same2, ?_, ?_, ?_, by omega⟩
  · exact (keep1.same (by omega) (Or.inr (by omega))).trans
      (keep2.same (by omega) (Or.inl (by omega)))
  · exact (keep1.same (by omega) (Or.inr (by omega))).trans sameD2
  · refine RowList74.of_same list (keepAll.same (by omega) ?_)
    rcases srcPlace with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)

public theorem l1Skip_spec {w C k : ℕ} {m : Mem w} (hC : C = 128)
    (c163 : Holds m 163 k) (fit : 163 < 2 ^ w) (kFit : k < 2 ^ w) :
    MemSpec (l1Skip C) m fun c m' ↦
      Holds m' (C + 8) 0 ∧ Keeps (C + 12) 0 0 m m' ∧ Same 10 C m m' ∧ c = 7 := by
  unfold l1Skip
  refine MemSpec.mono (subCells_spec c163 c163) ?_
  rintro c m' ⟨rfl, rfl⟩
  refine ⟨by show _ = _; cell_read [Nat.sub_self], ?_, by l1_same, rfl⟩
  exact Keeps.cellUpdate _ _ (by omega) (Or.inl (by omega))

public structure L1Frame {w : ℕ} (m : Mem w) (C n K Ssrc stg ldst table base d data alt pp q : ℕ)
    (rows : List (List (ℕ × ℕ))) (T : Fin K ≃ Fin K) (lblocks : List RowBlock)
    (lmembers : RowBlock → Finset (Fin K)) : Prop where
  hC : C = 128
  partition : RowBlockPartition (Equiv.refl (Fin K)) T lblocks lmembers
  countLe : lblocks.length ≤ K
  hK : K ≤ n
  wordFit : ldst + 6 * n < 2 ^ w
  list : RowList74 m Ssrc rows
  descs : RowDescriptorWords m d lblocks
  tableWords : ∀ x < K, m (BitVec.ofNat w (table + x)) =
    some (.word (BitVec.ofNat w (translateRunPosition (Equiv.refl (Fin K)) T x)))
  stgLow : 256 ≤ stg
  srcLow : 256 ≤ Ssrc
  lStg : stg + 3 * n ≤ table
  lBase : table + n + 20 ≤ base
  lD : base + 3 * n ≤ d
  lData : d + 4 * n + 2 ≤ data
  lAlt : data + n + 4 ≤ alt
  lP : alt + n + 2 ≤ pp
  lQ : pp + 6 * n < q
  lDst : q + 6 * n ≤ ldst
  srcPlace : Ssrc + rowListCells rows ≤ stg ∨ ldst + 6 * n ≤ Ssrc
  c163 : Holds m 163 rows.length
  c164 : Holds m 164 stg
  c166 : Holds m 166 Ssrc
  c167 : Holds m 167 ldst
  c169 : Holds m 169 lblocks.length
  c170 : Holds m 170 base
  c171 : Holds m 171 d
  c172 : Holds m 172 data
  cT : Holds m (C + 12) table
  cA : Holds m (C + 13) alt
  cW : Holds m (C + 14) w
  cP : Holds m (C + 15) pp
  cQ : Holds m (C + 16) q

public theorem L1Frame.of_frame {w C n K Ssrc stg ldst table base d data alt pp q hi : ℕ}
    {rows : List (List (ℕ × ℕ))} {T : Fin K ≃ Fin K} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin K)} {m m' : Mem w}
    (H : L1Frame m C n K Ssrc stg ldst table base d data alt pp q rows T lblocks lmembers)
    (keep : Keeps 162 stg hi m m') (s140 : Same 140 145 m m') (sT : Same table (table + n) m m')
    (sD : Same d (d + 4 * lblocks.length) m m') (list' : RowList74 m' Ssrc rows) :
    L1Frame m' C n K Ssrc stg ldst table base d data alt pp q rows T lblocks lmembers := by
  obtain ⟨hC, partition, countLe, hK, wordFit, -, descs, tableWords, stgLow, srcLow, lStg, lBase,
    lD, lData, lAlt, lP, lQ, lDst, srcPlace, c163, c164, c166, c167, c169, c170, c171, c172, cT,
    cA, cW, cP, cQ⟩ := H
  have r : ∀ a v, 162 ≤ a → a < stg → Holds m a v → Holds m' a v :=
    fun a v ha hb hv ↦ (keep.read (by omega) ha (Or.inl hb)).trans hv
  have r' : ∀ a v, 140 ≤ a → a < 145 → Holds m a v → Holds m' a v :=
    fun a v ha hb hv ↦ (s140.read (by omega) ha hb).trans hv
  exact ⟨hC, partition, countLe, hK, wordFit, list', descWords_of_same descs sD (by omega),
    fun x hx ↦ (sT.read (by omega) (by omega) (by omega)).trans (tableWords x hx),
    stgLow, srcLow, lStg, lBase, lD, lData, lAlt, lP, lQ, lDst, srcPlace,
    r _ _ (by omega) (by omega) c163, r _ _ (by omega) (by omega) c164,
    r _ _ (by omega) (by omega) c166, r _ _ (by omega) (by omega) c167,
    r _ _ (by omega) (by omega) c169, r _ _ (by omega) (by omega) c170,
    r _ _ (by omega) (by omega) c171, r _ _ (by omega) (by omega) c172,
    r' _ _ (by omega) (by omega) cT, r' _ _ (by omega) (by omega) cA,
    r' _ _ (by omega) (by omega) cW, r' _ _ (by omega) (by omega) cP,
    r' _ _ (by omega) (by omega) cQ⟩

@[expose] public def l1Select (C : ℕ) : Stmt :=
  iteCell 165 (l1Convert C)
    (iteCell 173 (iteCell 149 (l1Convert C) (l1Skip C)) (iteCell 149 (l1Skip C) (l1Convert C)))

@[expose] public def L1SelPost {w : ℕ} (m : Mem w) (C n K Ssrc stg ldst table d : ℕ)
    (rows : List (List (ℕ × ℕ))) (T : Fin K ≃ Fin K) (lblocks : List RowBlock)
    (lmembers : RowBlock → Finset (Fin K)) (inRow : List (ℕ × ℕ)) (sel : Bool) (k : ℕ)
    (m' : Mem w) : Prop :=
  let out := if sel then
    leg74ConvRow w lblocks (translateRunPosition (Equiv.refl (Fin K)) T) inRow else []
  RunPairWords m' ldst out ∧ Holds m' (C + 8) out.length ∧
  Keeps (C + 12) stg (ldst + 3 * out.length) m m' ∧ Same 10 C m m' ∧
  Same table (table + n) m m' ∧ Same d (d + 4 * lblocks.length) m m' ∧ RowList74 m' Ssrc rows ∧
  out.length ≤ 2 * K ∧ 29 * out.length ≤ localRowCost w lblocks lmembers (rowBits74 K inRow) ∧
  (sel = true → CanonicalRuns out ∧ ∀ x : Fin K, rowBits74 K out (T x) = rowBits74 K inRow x) ∧
  k ≤ (if sel then localRowCost w lblocks lmembers (rowBits74 K inRow) + 170 * inRow.length +
    108 * out.length + 232 else 19)

public theorem L1SelPost.mono_cost {w C n K Ssrc stg ldst table d a b : ℕ}
    {rows : List (List (ℕ × ℕ))} {T : Fin K ≃ Fin K} {lblocks : List RowBlock}
    {lmembers : RowBlock → Finset (Fin K)} {inRow : List (ℕ × ℕ)} {sel : Bool} {m m' : Mem w}
    (h : L1SelPost m C n K Ssrc stg ldst table d rows T lblocks lmembers inRow sel a m')
    (hb : b ≤ a) : L1SelPost m C n K Ssrc stg ldst table d rows T lblocks lmembers inRow sel b m' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hb.trans h11⟩

private theorem l1SelConv {w C n K i Ssrc stg ldst table base d data alt pp q : ℕ}
    {rows : List (List (ℕ × ℕ))} {inRow : List (ℕ × ℕ)} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)} {m : Mem w}
    (H : L1Frame m C n K Ssrc stg ldst table base d data alt pp q rows T lblocks lmembers)
    (hi : i < rows.length) (hrow : rows[i] = inRow) (hc : CanonicalRuns inRow)
    (hend : ∀ r ∈ inRow, r.2 ≤ K) (c150 : Holds m 150 i) :
    MemSpec (l1Convert C) m fun k m' ↦
      L1SelPost m C n K Ssrc stg ldst table d rows T lblocks lmembers inRow true (k + 12) m' := by
  refine MemSpec.mono (l1Convert_spec H.hC H.partition H.countLe H.hK H.wordFit H.list hi hrow hc
    hend H.descs H.tableWords H.stgLow H.srcLow H.lStg H.lBase H.lD H.lData H.lAlt H.lP H.lQ
    H.lDst H.srcPlace H.c163 H.c164 H.c166 H.c167 H.c169 H.c170 H.c171 H.c172 c150 H.cT H.cA
    H.cW H.cP H.cQ) ?_
  rintro k m' ⟨words, c8, good, ⟨len, len29⟩, keep, same10, sameT, sameD, list', cost⟩
  simp only [L1SelPost, eq_self_iff_true, ite_true]
  exact ⟨words, c8, keep, same10, sameT, sameD, list', len, len29, fun _ ↦ good, by omega⟩

private theorem l1SelSkip {w C n K Ssrc stg ldst table base d data alt pp q : ℕ}
    {rows : List (List (ℕ × ℕ))} {inRow : List (ℕ × ℕ)} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)} {m : Mem w}
    (H : L1Frame m C n K Ssrc stg ldst table base d data alt pp q rows T lblocks lmembers) :
    MemSpec (l1Skip C) m fun k m' ↦
      L1SelPost m C n K Ssrc stg ldst table d rows T lblocks lmembers inRow false (k + 12) m' := by
  have hC := H.hC
  have fit := H.wordFit
  have := H.stgLow
  have := H.lStg
  have := H.lBase
  have := H.lD
  have := H.lData
  have := H.lAlt
  have := H.lP
  have := H.lQ
  have := H.lDst
  have := H.srcLow
  have kFit : rows.length < 2 ^ w := by have := H.list.2.1; omega
  refine MemSpec.mono (l1Skip_spec hC H.c163 (by omega) kFit) ?_
  rintro k m' ⟨c8, keep, same10, rfl⟩
  simp only [L1SelPost, Bool.false_eq_true, ite_false, List.length_nil]
  refine ⟨trivial, c8, Keeps.of_empty keep, same10,
    keep.same (by omega) (Or.inr (Nat.zero_le _)), keep.same (by omega) (Or.inr (Nat.zero_le _)),
    RowList74.of_same H.list (keep.same (by omega) (Or.inr (Nat.zero_le _))), by omega, by omega,
    by simp, by omega⟩

public theorem l1Select_spec {w C n K i Ssrc stg ldst table base d data alt pp q : ℕ}
    {rows : List (List (ℕ × ℕ))} {inRow : List (ℕ × ℕ)} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)} {m : Mem w}
    (H : L1Frame m C n K Ssrc stg ldst table base d data alt pp q rows T lblocks lmembers)
    (hi : i < rows.length) (hrow : rows[i] = inRow) (hc : CanonicalRuns inRow)
    (hend : ∀ r ∈ inRow, r.2 ≤ K) (c150 : Holds m 150 i) (cls : CenterClass) (bdv : ℕ)
    (c165 : Holds m 165 cls.filter74) (c173 : Holds m 173 cls.side74) (c149 : Holds m 149 bdv)
    (bdvFit : bdv < 2 ^ w) :
    MemSpec (l1Select C) m
      (L1SelPost m C n K Ssrc stg ldst table d rows T lblocks lmembers inRow (cls.picks74 bdv)) := by
  have fit : 173 < 2 ^ w := by
    have := H.wordFit
    have := H.stgLow
    have := H.lStg
    have := H.lBase
    have := H.lD
    have := H.lData
    have := H.lAlt
    have := H.lP
    have := H.lQ
    have := H.lDst
    omega
  have conv := l1SelConv H hi hrow hc hend c150
  have skip := l1SelSkip (inRow := inRow) H
  have one1 : BitVec.ofNat w 1 ≠ 0 := ofNat_word_ne_zero one_pos (by omega)
  unfold l1Select
  cases cls with
  | all =>
    exact MemSpec.iteCell_zero c165
      (MemSpec.mono conv fun k m' h ↦ L1SelPost.mono_cost h (by omega)) (by omega)
  | interior =>
    refine MemSpec.iteCell_nonzero c165 one1 ?_ (by omega)
    refine MemSpec.iteCell_zero c173 ?_ (by omega)
    by_cases hb : bdv = 0
    · subst hb
      exact MemSpec.iteCell_zero c149
        (MemSpec.mono conv fun k m' h ↦ L1SelPost.mono_cost h (by omega)) (by omega)
    · have hp : CenterClass.interior.picks74 bdv = false := by simp [CenterClass.picks74, hb]
      rw [hp]
      exact MemSpec.iteCell_nonzero c149 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hb) bdvFit)
        (MemSpec.mono skip fun k m' h ↦ L1SelPost.mono_cost h (by omega)) (by omega)
  | boundary =>
    refine MemSpec.iteCell_nonzero c165 one1 ?_ (by omega)
    refine MemSpec.iteCell_nonzero c173 one1 ?_ (by omega)
    by_cases hb : bdv = 0
    · subst hb
      exact MemSpec.iteCell_zero c149
        (MemSpec.mono skip fun k m' h ↦ L1SelPost.mono_cost h (by omega)) (by omega)
    · have hp : CenterClass.boundary.picks74 bdv = true := by simp [CenterClass.picks74, hb]
      rw [hp]
      exact MemSpec.iteCell_nonzero c149 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hb) bdvFit)
        (MemSpec.mono conv fun k m' h ↦ L1SelPost.mono_cost h (by omega)) (by omega)

@[expose] public def l1Prologue : Stmt :=
  .seq (addConstCell 145 193 1) (.seq (bumpCell 146 227 145 3) (.seq (bumpCell 146 146 161 1)
  (.seq (derefWordCell 146 16 147) (.seq (bumpCell 148 227 145 2) (.seq (bumpCell 148 148 147 1)
  (.seq (derefWordCell 148 16 149) (subCells 150 161 162)))))))

private theorem l1Prologue_spec {w n S pos ps v bdv : ℕ} {m : Mem w}
    (big : 256 ≤ S) (fit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (hps : ps ≤ pos) (_bdvFit : bdv < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cpos : Holds m 161 pos) (cps : Holds m 162 ps)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec l1Prologue m fun k m' ↦
      Holds m' 149 bdv ∧ Holds m' 150 (pos - ps) ∧ Keeps 151 0 0 m m' ∧ Same 0 145 m m' ∧
      k = 62 := by
  unfold l1Prologue
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 3) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 3 * (n + 1)) (b := pos) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 3 * (n + 1) + pos) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 2 * (n + 1)) (b := v) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 2 * (n + 1) + v) (by cell_read) (by cell_read)
  mlast subCells_spec (a := pos) (b := ps) (by cell_read) (by cell_read)
  exact ⟨by show _ = _; cell_read, by show _ = _; cell_read, by l1_keeps, by l1_same, rfl⟩

@[expose] public def l1Append (C : ℕ) : Stmt :=
  .seq (copyWordCell 168 (C + 4)) (.seq (copyWordCell 163 (C + 5))
  (.seq (copyWordCell 150 (C + 6)) (.seq (copyWordCell 167 (C + 7)) (rowListAppend C))))

private theorem l1Append_spec {w C D k ldst : ℕ} {pre : List (List (ℕ × ℕ))}
    {out : List (ℕ × ℕ)} {m : Mem w} (hC : C = 128)
    (dLow : 256 ≤ ldst) (below : ldst + 3 * out.length ≤ D) (room : pre.length < k)
    (fit : D + k + 1 + 3 * (runsBefore pre pre.length + out.length) < 2 ^ w)
    (list : RowListBuild74 m D k pre) (src : RunPairWords m ldst out)
    (c168 : Holds m 168 D) (c163 : Holds m 163 k) (c150 : Holds m 150 pre.length)
    (c167 : Holds m 167 ldst) (c8 : Holds m (C + 8) out.length) :
    MemSpec (l1Append C) m fun c m' ↦
      RowListBuild74 m' D k (pre ++ [out]) ∧
      Keeps (C + 12) (D + pre.length + 1)
        (D + k + 1 + 3 * (runsBefore pre pre.length + out.length)) m m' ∧
      Same 0 C m m' ∧ c ≤ 50 * out.length + 87 := by
  unfold l1Append
  mstep copyWordCell_spec c168
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (rowListAppend_spec_below (by omega) below room fit
    (RowListBuild74.of_same list (by l1_same))
    (runPairWords_of_same src (by l1_same) (by omega))
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)) ?_
  rintro c m' ⟨list', -, -, -, -, -, -, keep, same, cost⟩
  refine ⟨list', ?_, ?_, by omega⟩
  · refine Keeps.trans ?_ keep
    refine Keeps.of_empty (a := D) ?_
    l1_keeps
  · exact Same.trans (by l1_same) same

@[expose] public def l1Body (C : ℕ) : Stmt :=
  .seq l1Prologue (.seq (l1Select C) (.seq (l1Append C)
    (.seq (addConstCell 161 161 1) (subConstCell 160 160 1))))

public theorem l1Body_spec {w C n K Ssrc stg ldst table base d data alt pp q : ℕ}
    {rows : List (List (ℕ × ℕ))} {inRow : List (ℕ × ℕ)} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)} {m : Mem w}
    {j pos ps S v bdv D Dhi : ℕ} {pre : List (List (ℕ × ℕ))} {cls : CenterClass} {sel : Bool}
    (H : L1Frame m C n K Ssrc stg ldst table base d data alt pp q rows T lblocks lmembers)
    (hsel : cls.picks74 bdv = sel)
    (h160 : Holds m 160 (j + 1)) (h161 : Holds m 161 pos) (h162 : Holds m 162 ps)
    (hps : ps ≤ pos) (c165 : Holds m 165 cls.filter74) (c173 : Holds m 173 cls.side74)
    (c168 : Holds m 168 D) (cn : Holds m 193 n) (cS : Holds m 227 S) (big : 256 ≤ S)
    (Sfit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv)
    (bdvFit : bdv < 2 ^ w) (_jFit : j + 1 < 2 ^ w)
    (hi : pos - ps < rows.length) (hrow : rows[pos - ps] = inRow) (hc : CanonicalRuns inRow)
    (hend : ∀ r ∈ inRow, r.2 ≤ K)
    (dest : RowListBuild74 m D rows.length pre) (hpre : pre.length = pos - ps)
    (dLay : ldst + 6 * n ≤ D)
    (win : D + rows.length + 1 + 3 * (runsBefore pre pre.length + 2 * K) ≤ Dhi)
    (dFit : Dhi < 2 ^ w) (srcDest : Ssrc + rowListCells rows ≤ D ∨ Dhi ≤ Ssrc) :
    let out := if sel then
      leg74ConvRow w lblocks (translateRunPosition (Equiv.refl (Fin K)) T) inRow else []
    MemSpec (l1Body C) m fun k m' ↦
      RowListBuild74 m' D rows.length (pre ++ [out]) ∧ Holds m' 160 j ∧ Holds m' 161 (pos + 1) ∧
      (sel = true → CanonicalRuns out ∧ ∀ x : Fin K, rowBits74 K out (T x) = rowBits74 K inRow x) ∧
      out.length ≤ 2 * K ∧
      Keeps 162 stg Dhi m m' ∧ Same 140 145 m m' ∧ Same 10 C m m' ∧
      Same table (table + n) m m' ∧ Same d (d + 4 * lblocks.length) m m' ∧
      Same (ldst + 6 * n) D m m' ∧ RowList74 m' Ssrc rows ∧
      k ≤ (if sel then 7 * localRowCost w lblocks lmembers (rowBits74 K inRow) +
        170 * inRow.length + 400 else 200) := by
  intro out
  have eo : out.length = (if sel = true then
      leg74ConvRow w lblocks (translateRunPosition (Equiv.refl (Fin K)) T) inRow
      else []).length := rfl
  have hC := H.hC
  have := H.hK
  have := H.countLe
  have := H.wordFit
  have := H.stgLow
  have := H.lStg
  have := H.lBase
  have := H.lD
  have := H.lData
  have := H.lAlt
  have := H.lP
  have := H.lQ
  have := H.lDst
  have := H.srcLow
  unfold l1Body
  refine MemSpec.bind (l1Prologue_spec big Sfit hpos hv hps bdvFit cn cS h161 h162 cv cb) ?_
  rintro k₁ m₁ ⟨c149, c150, keep1, same1, rfl⟩
  have keep1' : Keeps 162 stg stg m m₁ := Keeps.of_empty (keep1.mono (by omega) le_rfl le_rfl)
  have r1 : ∀ a v, 151 ≤ a → a < 256 → Holds m a v → Holds m₁ a v :=
    fun a v ha hb hv ↦ (keep1.read (by omega) ha (Or.inr (Nat.zero_le _))).trans hv
  have H1 := H.of_frame keep1' (same1.mono (by omega) le_rfl)
    (keep1.same (by omega) (Or.inr (Nat.zero_le _))) (keep1.same (by omega) (Or.inr (Nat.zero_le _)))
    (RowList74.of_same H.list (keep1.same (by omega) (Or.inr (Nat.zero_le _))))
  refine MemSpec.bind (l1Select_spec H1 hi hrow hc hend c150 cls bdv
    (r1 _ _ (by omega) (by omega) c165) (r1 _ _ (by omega) (by omega) c173) c149 bdvFit) ?_
  rintro k₂ m₂ post2
  rw [hsel] at post2
  obtain ⟨words2, c82, keep2, same2, sameT2, sameD2, list2, len2, len29, good2, cost2⟩ := post2
  have r2 : ∀ a v, C + 12 ≤ a → a < stg → Holds m₁ a v → Holds m₂ a v :=
    fun a v ha hb hv ↦ (keep2.read (by omega) ha (Or.inl hb)).trans hv
  have dest2 : RowListBuild74 m₂ D rows.length pre := by
    refine RowListBuild74.of_same dest ?_
    refine (keep1.same (by omega) (Or.inr (Nat.zero_le _))).trans
      (keep2.same (by omega) (Or.inr (by omega)))
  refine MemSpec.bind (l1Append_spec (out := out) hC (by omega) (by omega) (by omega) (by omega)
    dest2 words2 (r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) c168))
    (r2 _ _ (by omega) (by omega) H1.c163) (by rw [hpre]; exact r2 _ _ (by omega) (by omega) c150)
    (r2 _ _ (by omega) (by omega) H1.c167) c82) ?_
  rintro k₃ m₃ ⟨dest3, keep3, same3, cost3⟩
  have c161' : Holds m₃ 161 pos := by
    refine (keep3.read (by omega) (by omega) (Or.inl (by omega))).trans ?_
    exact r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) h161)
  have c160' : Holds m₃ 160 (j + 1) := by
    refine (keep3.read (by omega) (by omega) (Or.inl (by omega))).trans ?_
    exact r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) h160)
  mstep addConstCell_spec c161'
  mlast subConstCell_spec (a := j + 1) (k := 1) (by cell_read)
  have keep3' : Keeps 162 stg Dhi m₂ m₃ := keep3.mono (by omega) (by omega) (by omega)
  have keepAll : Keeps 162 stg Dhi m m₃ :=
    (keep1'.mono le_rfl le_rfl (by omega)).trans
      ((keep2.mono (by omega) le_rfl (by omega)).trans keep3')
  refine ⟨RowListBuild74.of_same dest3 ?_, by show _ = _; cell_read,
    by show _ = _; cell_read, good2, len2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · l1_same
  · l1_keeps
  · refine Same.update (Same.update ?_ (by omega) (Or.inr (by omega))) (by omega)
      (Or.inr (by omega))
    exact ((same1.mono (by omega) le_rfl).trans (keep2.same (by omega) (Or.inl (by omega)))).trans
      (keep3.same (by omega) (Or.inl (by omega)))
  · refine Same.update (Same.update ?_ (by omega) (Or.inr (by omega))) (by omega)
      (Or.inr (by omega))
    exact ((same1.mono (by omega) (by omega)).trans same2).trans (same3.mono (by omega) le_rfl)
  · refine Same.update (Same.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    exact ((keep1.same (by omega) (Or.inr (Nat.zero_le _))).trans sameT2).trans
      (keep3.same (by omega) (Or.inl (by omega)))
  · refine Same.update (Same.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    exact ((keep1.same (by omega) (Or.inr (Nat.zero_le _))).trans sameD2).trans
      (keep3.same (by omega) (Or.inl (by omega)))
  · refine Same.update (Same.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    exact ((keep1.same (by omega) (Or.inr (Nat.zero_le _))).trans
      (keep2.same (by omega) (Or.inr (by omega)))).trans
      (keep3.same (by omega) (Or.inl (by omega)))
  · refine RowList74.of_same list2 ?_
    refine Same.update (Same.update ?_ (by omega) (Or.inl (by omega))) (by omega)
      (Or.inl (by omega))
    refine keep3.same (by omega) ?_
    rcases srcDest with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · by_cases hs : sel = true
    · simp only [if_pos hs] at eo cost2 len29 ⊢
      omega
    · simp only [if_neg hs] at eo cost2 ⊢
      simp only [List.length_nil] at eo
      omega

@[expose] public def l1TableBody : Stmt :=
  .seq (derefWordCell 146 0 148) (.seq (bumpCell 149 167 148 1) (.seq (derefWordCell 149 0 148)
  (.seq (storeWordDeref 148 147 0) (.seq (addConstCell 146 146 1) (.seq (addConstCell 147 147 1)
    (subConstCell 145 145 1))))))

private theorem l1Table_spec {w n ordA rankB table : ℕ} {source target : Fin n ≃ Fin n}
    {R : Finset (Fin n)} {m : Mem w}
    (aLow : 256 ≤ ordA) (aBelow : ordA + n ≤ table) (bLow : 256 ≤ rankB)
    (bBelow : rankB + n ≤ table) (fit : table + n < 2 ^ w)
    (ordWords : PositionWords ordA ((restrictOrder source R).map Fin.val) m)
    (rankWords : ∀ x : Fin n, Holds m (rankB + x) (localRank target R x))
    (c145 : Holds m 145 R.card) (c146 : Holds m 146 ordA) (c147 : Holds m 147 table)
    (c167 : Holds m 167 rankB) :
    MemSpec (whileCell 145 l1TableBody) m fun k m' ↦
      (∀ x < R.card, m' (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w
        (translateRunPosition (Equiv.refl (Fin R.card)) (transferOrder source target R) x)))) ∧
      Keeps 150 table (table + R.card) m m' ∧ Same 0 145 m m' ∧ k ≤ 51 * R.card + 3 := by
  have cardLe : R.card ≤ n := by simpa using Finset.card_le_univ R
  have ordLen : ((restrictOrder source R).map Fin.val).length = R.card := by
    simp [restrictOrder_length]
  refine MemSpec.mono (MemSpec.countdown_const (c := 47) (N := R.card)
    (fun j m' ↦ j ≤ R.card ∧ Holds m' 145 j ∧
      Holds m' 146 (ordA + (R.card - j)) ∧ Holds m' 147 (table + (R.card - j)) ∧
      (∀ x < R.card - j, m' (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w
        (translateRunPosition (Equiv.refl (Fin R.card)) (transferOrder source target R) x)))) ∧
      Keeps 150 table (table + R.card) m m' ∧ Same 0 145 m m') (by omega)
    (fun j m' h ↦ ⟨by omega, h.2.1⟩) ?_
    ⟨le_rfl, c145, by simpa using c146, by simpa using c147, fun x hx ↦ by omega,
      Keeps.refl _ _ _ _, Same.refl _ _ _⟩) ?_
  · rintro j m₁ ⟨hj, c145', c146', c147', done, keep, same⟩
    have hx : R.card - (j + 1) < R.card := by omega
    have hxl : R.card - (j + 1) < (restrictOrder source R).length := by
      rw [restrictOrder_length]; exact hx
    have hA : m₁ (BitVec.ofNat w (ordA + (R.card - (j + 1)) + 0)) = some (.word (BitVec.ofNat w
        ((restrictOrder source R)[R.card - (j + 1)]'hxl).val)) := by
      rw [Nat.add_zero, keep.read (by omega) (by omega) (Or.inl (by omega))]
      have := ordWords (R.card - (j + 1)) (by rw [ordLen]; exact hx)
      simpa using this
    have vLt := ((restrictOrder source R)[R.card - (j + 1)]'hxl).isLt
    have hB : m₁ (BitVec.ofNat w (rankB + ((restrictOrder source R)[R.card - (j + 1)]'hxl).val)) =
        some (.word (BitVec.ofNat w (localRank target R
          ((restrictOrder source R)[R.card - (j + 1)]'hxl)))) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]
      exact rankWords _
    have c167' : Holds m₁ 167 rankB := (keep.read (by omega) (by omega) (Or.inl (by omega))).trans c167
    have hval := translate_transferOrder source target R hx
    unfold l1TableBody
    mstep derefWordCell_spec (off := 0) (p := ordA + (R.card - (j + 1))) c146' hA
    mstep bumpCell_spec (mult := 1) (a := rankB)
      (b := ((restrictOrder source R)[R.card - (j + 1)]'hxl).val) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (off := 0)
      (p := rankB + ((restrictOrder source R)[R.card - (j + 1)]'hxl).val) (by cell_read)
      (by cell_read [hB])
    mstep storeWordDeref_spec (off := 0) (p := table + (R.card - (j + 1))) (by cell_read)
      (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (a := j + 1) (k := 1) (by cell_read)
    refine ⟨⟨by omega, by show _ = _; cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · show _ = _
      cell_read [show ordA + (R.card - (j + 1)) + 1 = ordA + (R.card - j) by omega]
    · show _ = _
      cell_read [show table + (R.card - (j + 1)) + 1 = table + (R.card - j) by omega]
    · intro y hy
      rcases Nat.lt_or_ge y (R.card - (j + 1)) with hy' | hy'
      · cell_read [done y hy']
      · obtain rfl : y = R.card - (j + 1) := by omega
        rw [hval]
        cell_read
    · refine keep.trans ?_
      l1_keeps
    · refine same.trans ?_
      l1_same
  · rintro k m' ⟨⟨-, -, -, -, done, keep, same⟩, hk⟩
    exact ⟨fun x hx ↦ done x (by omega), keep, same, by omega⟩

@[expose] public def l1SetupA (C : ℕ) : Stmt :=
  .seq (addConstCell 145 193 1) (.seq (bumpCell 146 227 145 7) (.seq (bumpCell 146 146 160 1)
  (.seq (derefWordCell 146 16 162) (.seq (bumpCell 146 146 145 1) (.seq (derefWordCell 146 16 163)
  (.seq (copyWordCell 163 160) (.seq (copyWordCell 162 161) (.seq (bumpCell (C + 12) 236 193 3)
  (.seq (copyWordCell 172 145) (.seq (copyWordCell 164 146) (copyWordCell (C + 12) 147)))))))))))

private theorem l1SetupA_spec {w C n S legBase p ordA K ps P : ℕ} {m : Mem w} (hC : C = 128)
    (big : 256 ≤ S) (fitS : S + 8 * (n + 1) + p + 16 < 2 ^ w) (_fitL : legBase + 3 * n < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cL : Holds m 236 legBase) (c160 : Holds m 160 p)
    (c164 : Holds m 164 ordA) (c172 : Holds m 172 K)
    (rps : Holds m (S + 7 * (n + 1) + p + 16) ps)
    (rpz : Holds m (S + 7 * (n + 1) + p + (n + 1) + 16) P) :
    MemSpec (l1SetupA C) m fun k m' ↦
      Holds m' 160 P ∧ Holds m' 161 ps ∧ Holds m' 162 ps ∧ Holds m' 163 P ∧
      Holds m' (C + 12) (legBase + 3 * n) ∧ Holds m' 145 K ∧ Holds m' 146 ordA ∧
      Holds m' 147 (legBase + 3 * n) ∧ Keeps 164 0 0 m m' ∧ Same 10 C m m' ∧ k = 80 := by
  unfold l1SetupA
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 7) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1) + p) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p + (n + 1)) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 3) (a := legBase) (b := n) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  exact ⟨by show _ = _; cell_read, by show _ = _; cell_read, by show _ = _; cell_read,
    by show _ = _; cell_read, by show _ = _; cell_read, by show _ = _; cell_read,
    by show _ = _; cell_read, by show _ = _; cell_read, by l1_keeps, by l1_same, rfl⟩

@[expose] public def l1SetupB (C : ℕ) : Stmt :=
  .seq (copyWordCell 236 164)
  (.seq (bumpCell 170 (C + 12) 193 1) (.seq (addConstCell 170 170 20)
  (.seq (bumpCell 172 171 193 4) (.seq (addConstCell 172 172 2)
  (.seq (bumpCell (C + 13) 172 193 1) (.seq (addConstCell (C + 13) (C + 13) 4)
  (.seq (bumpCell (C + 15) (C + 13) 193 1) (.seq (addConstCell (C + 15) (C + 15) 2)
  (.seq (bumpCell (C + 16) (C + 15) 193 6) (.seq (addConstCell (C + 16) (C + 16) 1)
  (.seq (bumpCell 167 (C + 16) 193 6) (.seq (copyWordCell 197 (C + 14))
  (.seq (copyWordCell 168 (C + 4)) (.seq (copyWordCell 163 (C + 5)) (rowListInit C)))))))))))))))

private theorem l1SetupB_spec {w C n legBase d D P : ℕ} {m : Mem w} (hC : C = 128)
    (big : 256 ≤ legBase) (dLow : legBase + 7 * n + 20 ≤ d) (dHigh : d + 24 * n + 9 ≤ D)
    (fit : D + P + 1 < 2 ^ w)
    (cn : Holds m 193 n) (cL : Holds m 236 legBase) (cWd : Holds m 197 w)
    (cT : Holds m (C + 12) (legBase + 3 * n)) (c171 : Holds m 171 d) (c168 : Holds m 168 D)
    (c163 : Holds m 163 P) :
    MemSpec (l1SetupB C) m fun k m' ↦
      Holds m' 164 legBase ∧ Holds m' 170 (legBase + 3 * n + n + 20) ∧
      Holds m' 172 (d + 4 * n + 2) ∧ Holds m' (C + 13) (d + 4 * n + 2 + n + 4) ∧
      Holds m' (C + 15) (d + 4 * n + 2 + n + 4 + n + 2) ∧
      Holds m' (C + 16) (d + 4 * n + 2 + n + 4 + n + 2 + 6 * n + 1) ∧
      Holds m' 167 (d + 4 * n + 2 + n + 4 + n + 2 + 6 * n + 1 + 6 * n) ∧ Holds m' (C + 14) w ∧
      RowListBuild74 m' D P [] ∧
      Keeps 176 D (D + 1) m m' ∧ Same 10 C m m' ∧ Same (C + 12) (C + 13) m m' ∧
      Same 160 164 m m' ∧ Same 165 167 m m' ∧ Same 168 170 m m' ∧ Same 171 172 m m' ∧
      Same 173 176 m m' ∧ k ≤ 150 := by
  unfold l1SetupB
  mstep copyWordCell_spec cL
  mstep bumpCell_spec (mult := 1) (a := legBase + 3 * n) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 4) (a := d) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := d + 4 * n + 2) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := d + 4 * n + 2 + n + 4) (b := n) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 6) (a := d + 4 * n + 2 + n + 4 + n + 2) (b := n) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 6) (a := d + 4 * n + 2 + n + 4 + n + 2 + 6 * n + 1) (b := n)
    (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (rowListInit_spec (b := D) (k := P) (by omega) (by omega) (by cell_read)
    (by cell_read)) ?_
  rintro c m' ⟨list', -, -, -, keep, same, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, list', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  all_goals first
    | (show _ = _; rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; cell_read)
    | (refine Keeps.trans (Keeps.of_empty (a := D) ?_) (keep.mono (by omega) le_rfl le_rfl);
        l1_keeps)
    | (refine Same.trans ?_ (same.mono (by omega) le_rfl); l1_same)
    | (refine Same.trans ?_ (keep.same (by omega) (Or.inl (by omega))); l1_same)

@[expose] public def leg74OutRow {n : ℕ} (L : StaticData74 n) (p : Fin L.count)
    (cls : CenterClass) (w : ℕ) (blocks : List RowBlock) (dest : ℕ → ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (v : Fin n) : List (ℕ × ℕ) :=
  if v ∈ CenterClass.select (L.piece p) L.bd cls then leg74ConvRow w blocks dest (rowIn v) else []

@[expose] public def l1VertexCost {n K : ℕ} (sel : Finset (Fin n)) (w : ℕ)
    (blocks : List RowBlock) (members : RowBlock → Finset (Fin K))
    (rowIn : Fin n → List (ℕ × ℕ)) (v : Fin n) : ℕ :=
  (if v ∈ sel then 7 * localRowCost w blocks members (rowBits74 K (rowIn v)) +
    170 * (rowIn v).length else 0) + 400

private theorem sum_lengths_le (c : ℕ) :
    ∀ l : List (List (ℕ × ℕ)), (∀ r ∈ l, r.length ≤ c) → (l.map List.length).sum ≤ l.length * c
  | [], _ => by simp
  | r :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := sum_lengths_le c l (fun x hx ↦ h x (by simp [hx]))
    have := h r (by simp)
    rw [Nat.succ_mul]
    omega

private theorem bdIndexSucc_le {n : ℕ} (L : StaticData74 n) (v : Fin n) : L.bdIndexSucc v ≤ L.B := by
  unfold StaticData74.bdIndexSucc
  split_ifs with h
  · exact (Classical.choose h).isLt
  · exact Nat.zero_le _

private theorem l1Rows_spec {w n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem w}
    {C K Ssrc stg ldst table base d data alt pp q D Dhi : ℕ} {T : Fin K ≃ Fin K}
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin K)}
    (st : Static74 m ctx L) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (p : Fin L.count) (cls : CenterClass) (rowIn : Fin n → List (ℕ × ℕ))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧ ∀ r ∈ rowIn v, r.2 ≤ K)
    (H : L1Frame m C n K Ssrc stg ldst table base d data alt pp q (L.pieceRows74 p rowIn) T
      lblocks lmembers)
    (stgLeg : regionBase n .bfsWork ≤ stg) (dLay : ldst + 6 * n ≤ D)
    (hDhi : D + (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * K)) ≤ Dhi)
    (dFit : Dhi < 2 ^ w)
    (srcDest : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ D ∨ Dhi ≤ Ssrc)
    (c160 : Holds m 160 (L.piece p).card) (c161 : Holds m 161 (L.pieceStart p))
    (c162 : Holds m 162 (L.pieceStart p)) (c165 : Holds m 165 cls.filter74)
    (c173 : Holds m 173 cls.side74) (c168 : Holds m 168 D)
    (dest : RowListBuild74 m D (L.pieceRows74 p rowIn).length []) :
    let out := leg74OutRow L p cls w lblocks (translateRunPosition (Equiv.refl (Fin K)) T) rowIn
    MemSpec (whileCell 160 (l1Body C)) m fun k m' ↦
      RowList74 m' D (L.pieceRows74 p out) ∧
      (∀ v ∈ CenterClass.select (L.piece p) L.bd cls, CanonicalRuns (out v) ∧
        (∀ x : Fin K, rowBits74 K (out v) (T x) = rowBits74 K (rowIn v) x) ∧
        (out v).length ≤ 2 * K) ∧
      L1Frame m' C n K Ssrc stg ldst table base d data alt pp q (L.pieceRows74 p rowIn) T
        lblocks lmembers ∧ Static74 m' ctx L ∧
      Keeps 162 stg Dhi m m' ∧ Same 140 145 m m' ∧ Same 10 C m m' ∧
      Same (ldst + 6 * n) D m m' ∧
      k ≤ (∑ v ∈ CenterClass.select (L.piece p) L.bd cls,
          (7 * localRowCost w lblocks lmembers (rowBits74 K (rowIn v)) + 170 * (rowIn v).length)) +
        404 * (L.piece p).card + 3 := by
  intro out
  set P := (L.piece p).card with hP
  set ps := L.pieceStart p with hps
  set sel := CenterClass.select (L.piece p) L.bd cls with hsel
  have PS : ps + P ≤ n := L.pieceStart_add_card_le p
  have rowsLen : (L.pieceRows74 p rowIn).length = P := L.pieceRows74_length p rowIn
  have outsLen : (L.pieceRows74 p out).length = P := L.pieceRows74_length p out
  have hC := H.hC
  have := H.wordFit
  have := H.stgLow
  have := H.lStg
  have := H.lBase
  have := H.lD
  have := H.lData
  have := H.lAlt
  have := H.lP
  have := H.lQ
  have := H.lDst
  have := H.hK
  have bN := st.valid.B_le
  have quad := quadratic_le_seg n
  have low := low_le_seg n
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have Sfit : regionBase n .staticData + 4 * (n + 1) + 16 < 2 ^ w := by nlinarith
  let vc := l1VertexCost sel w lblocks lmembers rowIn
  let pc : ℕ → ℕ := fun t ↦ if hh : ps + t < n then vc (L.member ⟨ps + t, hh⟩) else 0
  refine MemSpec.mono (MemSpec.countdown (N := P) (cost := fun i ↦ pc (P - (i + 1)))
    (fun j m' ↦ j ≤ P ∧
      L1Frame m' C n K Ssrc stg ldst table base d data alt pp q (L.pieceRows74 p rowIn) T
        lblocks lmembers ∧ Static74 m' ctx L ∧
      Holds m' 160 j ∧ Holds m' 161 (ps + (P - j)) ∧ Holds m' 162 ps ∧
      Holds m' 165 cls.filter74 ∧ Holds m' 173 cls.side74 ∧ Holds m' 168 D ∧
      RowListBuild74 m' D (L.pieceRows74 p rowIn).length ((L.pieceRows74 p out).take (P - j)) ∧
      (∀ r ∈ (L.pieceRows74 p out).take (P - j), r.length ≤ 2 * K) ∧
      (∀ t < P - j, ∀ hh : ps + t < n, L.member ⟨ps + t, hh⟩ ∈ sel →
        CanonicalRuns (out (L.member ⟨ps + t, hh⟩)) ∧
        (∀ x : Fin K, rowBits74 K (out (L.member ⟨ps + t, hh⟩)) (T x) =
          rowBits74 K (rowIn (L.member ⟨ps + t, hh⟩)) x) ∧
        (out (L.member ⟨ps + t, hh⟩)).length ≤ 2 * K) ∧
      Keeps 162 stg Dhi m m' ∧ Same 140 145 m m' ∧ Same 10 C m m' ∧
      Same (ldst + 6 * n) D m m')
    (by omega) (fun j m' h ↦ ⟨by omega, h.2.2.2.1⟩) ?_ ⟨le_rfl, H, st, c160,
      by simpa using c161, c162, c165, c173, c168, by simpa using dest, by simp,
      fun t ht ↦ by omega, Keeps.refl _ _ _ _, Same.refl _ _ _, Same.refl _ _ _,
      Same.refl _ _ _⟩) ?_
  · rintro i m₁ ⟨hi, H1, st1, h160, h161, h162, h165, h173, h168, dest1, lens1, goods1, keep1,
      s1401, s101, sSE1⟩
    have ht : P - (i + 1) < P := by omega
    have hpos : ps + (P - (i + 1)) < n := by omega
    have vPiece : L.member ⟨ps + (P - (i + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (st.valid.member_pieceOf_eq_iff p _).mpr ⟨by simp only [Fin.val_mk]; omega,
        by simp only [Fin.val_mk]; omega⟩
    have vLt := (L.member ⟨ps + (P - (i + 1)), hpos⟩).isLt
    have hrow : (L.pieceRows74 p rowIn)[ps + (P - (i + 1)) - ps]'(by rw [rowsLen]; omega) =
        rowIn (L.member ⟨ps + (P - (i + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p rowIn]
      congr 2
      exact Fin.ext (by simp only [Fin.val_mk]; omega)
    have hout : (L.pieceRows74 p out)[P - (i + 1)]'(by rw [outsLen]; omega) =
        out (L.member ⟨ps + (P - (i + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p out]
    obtain ⟨hcan, hend⟩ := canon _ vPiece
    have iff := L.select_iff_picks74 vPiece cls
    have bdvLe := bdIndexSucc_le L (L.member ⟨ps + (P - (i + 1)), hpos⟩)
    obtain ⟨dn, -, -, -, db⟩ := st1.dirs.dir
    have cv : Holds m₁ (regionBase n .staticData + 3 * (n + 1) + (ps + (P - (i + 1))) + 16)
        (L.member ⟨ps + (P - (i + 1)), hpos⟩) := by
      have := st1.member ⟨ps + (P - (i + 1)), hpos⟩
      unfold stVec at this
      rwa [show regionBase n .staticData + (16 + 3 * (n + 1)) + (ps + (P - (i + 1))) =
        regionBase n .staticData + 3 * (n + 1) + (ps + (P - (i + 1))) + 16 by ring] at this
    have cb : Holds m₁ (regionBase n .staticData + 2 * (n + 1) +
        (L.member ⟨ps + (P - (i + 1)), hpos⟩ : ℕ) + 16)
        (L.bdIndexSucc (L.member ⟨ps + (P - (i + 1)), hpos⟩)) := by
      have := st1.bdIdx (L.member ⟨ps + (P - (i + 1)), hpos⟩)
      unfold stVec at this
      rwa [show regionBase n .staticData + (16 + 2 * (n + 1)) +
          (L.member ⟨ps + (P - (i + 1)), hpos⟩ : ℕ) = regionBase n .staticData + 2 * (n + 1) +
          (L.member ⟨ps + (P - (i + 1)), hpos⟩ : ℕ) + 16 by ring] at this
    have preLen : ((L.pieceRows74 p out).take (P - (i + 1))).length = P - (i + 1) := by
      rw [List.length_take, outsLen]; omega
    have rbLe : runsBefore ((L.pieceRows74 p out).take (P - (i + 1)))
        ((L.pieceRows74 p out).take (P - (i + 1))).length ≤ (P - (i + 1)) * (2 * K) := by
      rw [runsBefore_length]
      have := sum_lengths_le (2 * K) _ lens1
      rw [preLen] at this
      exact this
    have mulLe : (P - (i + 1) + 1) * (2 * K) ≤ P * (2 * K) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    refine MemSpec.mono (l1Body_spec (C := C) (j := i) (Dhi := Dhi) H1 rfl h160 h161 h162
      (by omega) h165 h173 h168 dn (db .staticData) (by omega) Sfit hpos vLt cv cb
      (by omega) (by omega) (by rw [rowsLen]; omega) hrow hcan hend dest1 (by rw [preLen]; omega)
      dLay (by rw [rowsLen]; omega) dFit srcDest) ?_
    rintro k m₂ ⟨dest2, c160', c161', good2, len2, keep2, s1402, s102, sT2, sD2, sSE2, list2,
      cost2⟩
    have outEq : (if cls.picks74 (L.bdIndexSucc (L.member ⟨ps + (P - (i + 1)), hpos⟩)) then
        leg74ConvRow w lblocks (translateRunPosition (Equiv.refl (Fin K)) T)
          (rowIn (L.member ⟨ps + (P - (i + 1)), hpos⟩)) else []) =
        out (L.member ⟨ps + (P - (i + 1)), hpos⟩) := by
      simp only [out, leg74OutRow]
      by_cases hs : cls.picks74 (L.bdIndexSucc (L.member ⟨ps + (P - (i + 1)), hpos⟩)) = true
      · rw [if_pos hs, if_pos (iff.mpr hs)]
      · rw [if_neg hs, if_neg (fun hm ↦ hs (iff.mp hm))]
    rw [outEq] at dest2 good2 len2
    have takeEq : (L.pieceRows74 p out).take (P - i) =
        (L.pieceRows74 p out).take (P - (i + 1)) ++
          [out (L.member ⟨ps + (P - (i + 1)), hpos⟩)] := by
      rw [show P - i = P - (i + 1) + 1 by omega, List.take_succ_eq_append_getElem
        (by rw [outsLen]; omega), hout]
    refine ⟨⟨by omega, H1.of_frame keep2 s1402 sT2 sD2 list2,
      st1.of_keeps_above fits keep2 (by unfold low74Dir; omega) stgLeg, c160', ?_, ?_, ?_, ?_, ?_,
      by rw [takeEq]; exact dest2, ?_, ?_, keep1.trans keep2, s1401.trans s1402, s101.trans s102,
      sSE1.trans sSE2⟩, ?_⟩
    · show _ = _
      rw [show ps + (P - i) = ps + (P - (i + 1)) + 1 by omega]
      exact c161'
    · exact (keep2.read (by omega) le_rfl (Or.inl (by omega))).trans h162
    · exact (keep2.read (by omega) (by omega) (Or.inl (by omega))).trans h165
    · exact (keep2.read (by omega) (by omega) (Or.inl (by omega))).trans h173
    · exact (keep2.read (by omega) (by omega) (Or.inl (by omega))).trans h168
    · rw [takeEq]
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact lens1 r hr
      · rw [List.mem_singleton.mp hr]
        exact len2
    · intro t htt hh hmem
      rcases Nat.lt_or_ge t (P - (i + 1)) with h' | h'
      · exact goods1 t h' hh hmem
      · obtain rfl : t = P - (i + 1) := by omega
        exact ⟨(good2 (iff.mp hmem)).1, (good2 (iff.mp hmem)).2, len2⟩
    · show k ≤ pc (P - (i + 1))
      simp only [pc, dif_pos hpos, vc, l1VertexCost]
      by_cases hs : cls.picks74 (L.bdIndexSucc (L.member ⟨ps + (P - (i + 1)), hpos⟩)) = true
      · rw [if_pos (iff.mpr hs)]
        rw [if_pos hs] at cost2
        omega
      · rw [if_neg (fun hm ↦ hs (iff.mp hm))]
        rw [if_neg hs] at cost2
        omega
  · rintro k m' ⟨⟨-, H', st', -, -, -, -, -, -, dest', -, goods', keep', s140', s10', sSE'⟩, hk⟩
    refine ⟨?_, ?_, H', st', keep', s140', s10', sSE', ?_⟩
    · have e : (L.pieceRows74 p out).take (P - 0) = L.pieceRows74 p out := by
        rw [Nat.sub_zero]; exact List.take_of_length_le (by rw [outsLen])
      rw [e, rowsLen, ← outsLen] at dest'
      exact dest'
    · intro v hv
      have vp : v ∈ L.piece p := CenterClass.select_subset _ _ _ hv
      rw [L.mem_piece] at vp
      have hi := (st.valid.member_pieceOf_eq_iff p (L.member.symm v)).mp (by simpa using vp)
      have hh : ps + ((L.member.symm v : ℕ) - ps) < n := by omega
      have ev : L.member ⟨ps + ((L.member.symm v : ℕ) - ps), hh⟩ = v := by
        rw [show (⟨ps + ((L.member.symm v : ℕ) - ps), hh⟩ : Fin n) = L.member.symm v from
          Fin.ext (by simp; omega)]
        simp
      have := goods' ((L.member.symm v : ℕ) - ps) (by omega) hh (by rw [ev]; exact hv)
      rw [ev] at this
      exact this
    · have reflect : ∑ i ∈ Finset.range P, pc (P - (i + 1)) = ∑ t ∈ Finset.range P, pc t := by
        rw [← Finset.sum_range_reflect pc P]
        exact Finset.sum_congr rfl (fun i _ ↦ by congr 1; omega)
      have pieceSum : ∑ t ∈ Finset.range P, pc t = ∑ v ∈ L.piece p, vc v :=
        StaticData74.sum_piece_positions st.valid p vc
      have vcSum : ∑ v ∈ L.piece p, vc v = (∑ v ∈ sel,
          (7 * localRowCost w lblocks lmembers (rowBits74 K (rowIn v)) +
            170 * (rowIn v).length)) + 400 * P := by
        simp only [vc, l1VertexCost]
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul,
          Finset.inter_eq_right.mpr (CenterClass.select_subset _ _ _), mul_comm]
      have total : ∑ i ∈ Finset.range P, (pc (P - (i + 1)) + 4) =
          ∑ i ∈ Finset.range P, pc (P - (i + 1)) + 4 * P := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      rw [total, reflect, pieceSum, vcSum] at hk
      omega

@[expose] public def leg74Loop : Stmt :=
  .seq (l1SetupA 128) (.seq (whileCell 145 l1TableBody) (.seq (l1SetupB 128)
    (whileCell 160 (l1Body 128))))

public theorem leg74Loop_spec {w n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem w} (st : Static74 m ctx L) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (hw : wordWidth 96 n = w)
    (p : Fin L.count) (cls : CenterClass) (R : Finset (Fin n)) (source target : Fin n ≃ Fin n)
    {lblocks : List RowBlock} {lmembers : RowBlock → Finset (Fin R.card)}
    (partition : RowBlockPartition (Equiv.refl (Fin R.card)) (transferOrder source target R)
      lblocks lmembers)
    (countLe : lblocks.length ≤ R.card)
    (rowIn : Fin n → List (ℕ × ℕ))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧ ∀ r ∈ rowIn v, r.2 ≤ R.card)
    {ordA rankB d Ssrc D : ℕ}
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn)) (descs : RowDescriptorWords m d lblocks)
    (ordWords : PositionWords ordA ((restrictOrder source R).map Fin.val) m)
    (rankWords : ∀ x : Fin n, Holds m (rankB + x) (localRank target R x))
    (aLow : cstackBase ≤ ordA) (aBelow : ordA + n ≤ regionBase n .leg)
    (bLow : cstackBase ≤ rankB) (bBelow : rankB + n ≤ regionBase n .leg)
    (dLow : regionBase n .leg + 7 * n + 20 ≤ d) (dHigh : d + 24 * n + 9 ≤ D)
    (srcLow : cstackBase ≤ Ssrc)
    (srcPlace : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n .leg ∨
      d + 24 * n + 9 ≤ Ssrc)
    (srcDest : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ D ∨
      D + (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * R.card)) ≤ Ssrc)
    (dFit : D + (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * R.card)) < 2 ^ w)
    (c160 : Holds m 160 p) (c164 : Holds m 164 ordA) (c165 : Holds m 165 cls.filter74)
    (c166 : Holds m 166 Ssrc) (c167 : Holds m 167 rankB) (c168 : Holds m 168 D)
    (c169 : Holds m 169 lblocks.length) (c171 : Holds m 171 d) (c172 : Holds m 172 R.card)
    (c173 : Holds m 173 cls.side74) :
    let T := transferOrder source target R
    let out := leg74OutRow L p cls w lblocks (translateRunPosition (Equiv.refl (Fin R.card)) T)
      rowIn
    MemSpec leg74Loop m fun k m' ↦
      RowList74 m' D (L.pieceRows74 p out) ∧
      (∀ v ∈ CenterClass.select (L.piece p) L.bd cls, CanonicalRuns (out v) ∧
        (∀ x : Fin R.card, rowBits74 R.card (out v) (T x) = rowBits74 R.card (rowIn v) x) ∧
        (out v).length ≤ 2 * R.card) ∧
      Static74 m' ctx L ∧ RowList74 m' Ssrc (L.pieceRows74 p rowIn) ∧
      RowDescriptorWords m' d lblocks ∧
      Keeps 176 (regionBase n .leg)
        (D + (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * R.card))) m m' ∧
      Same 10 128 m m' ∧ Same (d + 24 * n + 9) D m m' ∧ Same 176 256 m m' ∧
      k ≤ (∑ v ∈ CenterClass.select (L.piece p) L.bd cls,
          (7 * localRowCost w lblocks lmembers (rowBits74 R.card (rowIn v)) +
            170 * (rowIn v).length)) + 404 * (L.piece p).card + 51 * R.card + 240 := by
  intro T out
  set Dhi := D + (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * R.card)) with hDhi
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have quad := quadratic_le_seg n
  have low := low_le_seg n
  have lin : 9 * n + 26 ≤ seg n := by nlinarith
  have legEq : regionBase n .leg = 12 * seg n := by simp [regionBase, segBase, Region74.index]
  have cardLe : R.card ≤ n := by simpa using Finset.card_le_univ R
  have PS := L.pieceStart_add_card_le p
  obtain ⟨cN, -, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have cs : cstackBase = 256 := rfl
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have d227 : Holds m 227 (regionBase n .staticData) := db .staticData
  have d236 : Holds m 236 (regionBase n .leg) := db .leg
  have d197 : Holds m 197 w := by have := st.dirs.width; rw [hw] at this; exact this
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  unfold leg74Loop

  refine MemSpec.bind (l1SetupA_spec (C := 128) rfl (by omega) (by omega) (by omega) dn d227
    d236 c160 c164 c172 rps rpz) ?_
  rintro k₁ m₁ ⟨a160, a161, a162, a163, aT, a145, a146, a147, keepA, sameA, rfl⟩
  have r1 : ∀ a v, 164 ≤ a → a < 2 ^ w → Holds m a v → Holds m₁ a v :=
    fun a v h1 h2 hv ↦ (keepA.read h2 h1 (Or.inr (Nat.zero_le _))).trans hv

  have ordLen : ((restrictOrder source R).map Fin.val).length = R.card := by
    simp [restrictOrder_length]
  refine MemSpec.bind (l1Table_spec (table := regionBase n .leg + 3 * n) (source := source)
    (target := target) (R := R) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun j hj ↦ r1 _ _ (by omega) (by rw [ordLen] at hj; omega) (ordWords j hj))
    (fun x ↦ r1 _ _ (by omega) (by have := x.isLt; omega) (rankWords x)) a145 a146 a147
    (r1 _ _ (by omega) (by omega) c167)) ?_
  rintro k₂ m₂ ⟨tw, keepT, sameT, costT⟩
  have r2 : ∀ a v, 150 ≤ a → a < regionBase n .leg + 3 * n → Holds m₁ a v → Holds m₂ a v :=
    fun a v h1 h2 hv ↦ (keepT.read (by omega) h1 (Or.inl h2)).trans hv
  have r12 : ∀ a v, 164 ≤ a → a < regionBase n .leg + 3 * n → Holds m a v → Holds m₂ a v :=
    fun a v h1 h2 hv ↦ r2 a v (by omega) h2 (r1 a v h1 (by omega) hv)

  refine MemSpec.bind (l1SetupB_spec (C := 128) (legBase := regionBase n .leg)
    (P := (L.piece p).card) rfl (by omega) dLow dHigh (by omega)
    (r12 _ _ (by omega) (by omega) dn) (r12 _ _ (by omega) (by omega) d236)
    (r12 _ _ (by omega) (by omega) d197) ((sameT.read (by omega) (by omega) (by omega)).trans aT)
    (r12 _ _ (by omega) (by omega) c171) (r12 _ _ (by omega) (by omega) c168)
    (r2 _ _ (by omega) (by omega) a163)) ?_
  rintro k₃ m₃ ⟨b164, b170, b172, b13, b15, b16, b167, b14, destInit, keepB, sameB10, sameB12,
    s160, s165, s168, s171, s173, costB⟩
  have kA : Keeps 176 (regionBase n .leg) Dhi m m₁ :=
    Keeps.of_empty (keepA.mono (by omega) le_rfl le_rfl)
  have kT : Keeps 176 (regionBase n .leg) Dhi m₁ m₂ := keepT.mono (by omega) (by omega) (by omega)
  have kB : Keeps 176 (regionBase n .leg) Dhi m₂ m₃ := keepB.mono le_rfl (by omega) (by omega)
  have k3 := kA.trans (kT.trans kB)
  have st3 : Static74 m₃ ctx L := st.of_keeps_above fits k3 (by unfold low74Dir; omega) (by omega)
  have cellsLe : Ssrc + rowListCells (L.pieceRows74 p rowIn) < 2 ^ w := by
    have := list.2.1
    unfold rowListCells
    rw [L.pieceRows74_length] at this ⊢
    omega
  have list3 : RowList74 m₃ Ssrc (L.pieceRows74 p rowIn) := by
    refine RowList74.of_same list (((keepA.same (by omega) (Or.inr (Nat.zero_le _))).trans
      (keepT.same (by omega) ?_)).trans (keepB.same (by omega) ?_))
    · rcases srcPlace with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · rcases srcDest with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
  have descs3 : RowDescriptorWords m₃ d lblocks :=
    descWords_of_same descs (((keepA.same (by omega) (Or.inr (Nat.zero_le _))).trans
      (keepT.same (by omega) (Or.inr (by omega)))).trans (keepB.same (by omega)
      (Or.inl (by omega)))) (by omega)
  have H : L1Frame m₃ 128 n R.card Ssrc (regionBase n .leg)
      (d + 4 * n + 2 + n + 4 + n + 2 + 6 * n + 1 + 6 * n) (regionBase n .leg + 3 * n)
      (regionBase n .leg + 3 * n + n + 20) d (d + 4 * n + 2) (d + 4 * n + 2 + n + 4)
      (d + 4 * n + 2 + n + 4 + n + 2) (d + 4 * n + 2 + n + 4 + n + 2 + 6 * n + 1)
      (L.pieceRows74 p rowIn) T lblocks lmembers :=
    { hC := rfl
      partition := partition
      countLe := countLe
      hK := cardLe
      wordFit := by omega
      list := list3
      descs := descs3
      tableWords := fun x hx ↦
        (keepB.read (by omega) (by omega) (Or.inl (by omega))).trans (tw x hx)
      stgLow := by omega
      srcLow := by omega
      lStg := by omega
      lBase := by omega
      lD := by omega
      lData := by omega
      lAlt := by omega
      lP := by omega
      lQ := by omega
      lDst := by omega
      srcPlace := by
        rcases srcPlace with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      c163 := by
        rw [L.pieceRows74_length]
        exact (s160.read (by omega) (by omega) (by omega)).trans (r2 _ _ (by omega) (by omega) a163)
      c164 := b164
      c166 := (s165.read (by omega) (by omega) (by omega)).trans (r12 _ _ (by omega) (by omega) c166)
      c167 := b167
      c169 := (s168.read (by omega) (by omega) (by omega)).trans (r12 _ _ (by omega) (by omega) c169)
      c170 := b170
      c171 := (s171.read (by omega) (by omega) (by omega)).trans (r12 _ _ (by omega) (by omega) c171)
      c172 := b172
      cT := (sameB12.read (by omega) (by omega) (by omega)).trans
        ((sameT.read (by omega) (by omega) (by omega)).trans aT)
      cA := b13
      cW := b14
      cP := b15
      cQ := b16 }
  refine MemSpec.mono (l1Rows_spec (C := 128) (Dhi := Dhi) st3 fits p cls rowIn canon H
    (by omega) (by omega) (by omega) dFit srcDest
    ((s160.read (by omega) (by omega) (by omega)).trans (r2 _ _ (by omega) (by omega) a160))
    ((s160.read (by omega) (by omega) (by omega)).trans (r2 _ _ (by omega) (by omega) a161))
    ((s160.read (by omega) (by omega) (by omega)).trans (r2 _ _ (by omega) (by omega) a162))
    ((s165.read (by omega) (by omega) (by omega)).trans (r12 _ _ (by omega) (by omega) c165))
    ((s173.read (by omega) (by omega) (by omega)).trans (r12 _ _ (by omega) (by omega) c173))
    ((s168.read (by omega) (by omega) (by omega)).trans (r12 _ _ (by omega) (by omega) c168))
    (by rw [L.pieceRows74_length]; exact destInit)) ?_
  rintro k₄ m₄ ⟨list4, good4, H4, st4, keep4, -, s104, sSE4, cost4⟩
  have kAll : Keeps 176 (regionBase n .leg) Dhi m m₄ :=
    k3.trans (keep4.mono (by omega) le_rfl le_rfl)
  refine ⟨list4, good4, st4, H4.list, H4.descs, kAll, ?_, ?_,
    kAll.same le_rfl (Or.inl (by omega)), by omega⟩
  · exact ((sameA.trans (sameT.mono (by omega) (by omega))).trans sameB10).trans s104
  · exact ((keepA.same (by omega) (Or.inr (Nat.zero_le _))).trans
      (keepT.same (by omega) (Or.inr (by omega)))).trans
      ((keepB.same (by omega) (Or.inl le_rfl)).trans (sSE4.mono (by omega) le_rfl))

#print axioms StaticData74.select_iff_picks74
#print axioms runPairAt_eq'
#print axioms rankedRow74_size
#print axioms rankedRow74_at
#print axioms rankedRow74_valid
#print axioms rankedRow74_represented
#print axioms runPairWords_of_ranked
#print axioms minority_length_le
#print axioms RowBlockPartition.card_members
#print axioms mem_foldr_union
#print axioms sum_card_eq
#print axioms cap_aux
#print axioms rowFragmentCapacity_le_card
#print axioms translate_transferOrder
#print axioms StaticData74.sum_piece_positions
#print axioms RankedRunMemory.of_same'
#print axioms descWords_of_same
#print axioms rankFill74_spec
#print axioms divThree_spec
#print axioms l1Read_spec
#print axioms l1ConvIn_spec
#print axioms l1ConvOut_spec
#print axioms l1Convert_spec
#print axioms l1Skip_spec
#print axioms L1Frame.of_frame
#print axioms L1SelPost.mono_cost
#print axioms l1SelConv
#print axioms l1SelSkip
#print axioms l1Select_spec
#print axioms l1Prologue_spec
#print axioms l1Append_spec
#print axioms l1Body_spec
#print axioms l1Table_spec
#print axioms l1SetupA_spec
#print axioms l1SetupB_spec
#print axioms sum_lengths_le
#print axioms bdIndexSucc_le
#print axioms l1Rows_spec
#print axioms leg74Loop_spec

end BaselineAudit
