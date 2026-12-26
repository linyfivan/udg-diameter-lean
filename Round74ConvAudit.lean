module

public import Round74SpecAudit
public import Leg74GlueAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

macro "rc_frame" : tactic => `(tactic| (repeat (first
  | refine FrameOn.update ?_ (by omega) (by beta_reduce; omega)
  | exact FrameOn.refl _ _
  | assumption)))

@[expose] public def convAddr (vCell vDst oDst : ℕ) : Stmt :=
  .seq (order74OpCells .mul 150 193 vCell)
    (.seq (bumpCell 168 232 150 4)
      (.seq (order74OpCells .add vDst 168 193)
        (.seq (addConstCell 151 185 196)
          (.seq (order74OpCells .mul 151 193 151) (bumpCell oDst 232 151 3)))))

@[expose] public def convPiece : Stmt :=
  .seq (copyWordCell 178 160)
    (.seq (copyWordCell 235 161)
      (.seq (order74OpCells .add 164 235 193)
        (.seq (bumpCell 165 235 193 2) (.seq (addConstCell 165 165 1)
          (.seq (bumpCell 166 235 193 3) (.seq (addConstCell 166 166 1)
            (.seq (bumpCell 167 235 193 4) (.seq (addConstCell 167 167 2)
              (.seq (bumpCell 169 235 193 5) (.seq (addConstCell 169 169 2)
                (.seq (copyWordCell 193 170)
                  (.seq (bumpCell 171 236 193 7) (addConstCell 171 171 20)))))))))))))

@[expose] public def convMid (srcCell dstCell : ℕ) : Stmt :=
  .seq (halveCell 173 190)
    (.seq (subCells 165 190 173)
      (.seq (copyWordCell srcCell 166)
        (.seq (copyWordCell dstCell 168) (copyWordCell 172 124))))

@[expose] public def convRest (srcCell dstCell : ℕ) : Stmt :=
  .seq convPiece (.seq piece74RestrictCount (.seq (convMid srcCell dstCell) leg74Loop))

@[expose] public def round74Conv : Stmt :=
  .seq (convAddr 186 162 163)
    (.seq (convRest 188 237)
      (.seq (convAddr 187 163 162)
        (.seq (convRest 237 189) (copyWordCell 124 175))))

section math
variable {n : ℕ}

public theorem rowBits74_of_localRuns {ord : Fin n ≃ Fin n} {R : Finset (Fin n)}
    {X : Set (Fin n)} {row : List (ℕ × ℕ)} (h : LocalRuns ord R X row) (y : Fin R.card) :
    rowBits74 R.card row y = true ↔ restrictAt ord R y ∈ X := by
  rw [h]
  simp only [rowBits74, decide_eq_true_iff, Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage,
    localRank_restrictAt, runSet, Set.mem_ofPred_eq]
  exact ⟨fun hr ↦ ⟨restrictAt_mem ord R y, hr⟩, fun hr ↦ hr.2⟩

public theorem localRuns_of_rowBits74 {ord : Fin n ≃ Fin n} {R : Finset (Fin n)}
    {X : Set (Fin n)} {row : List (ℕ × ℕ)}
    (h : ∀ y : Fin R.card, rowBits74 R.card row y = true ↔ restrictAt ord R y ∈ X)
    (sub : X ⊆ ↑R) : LocalRuns ord R X row := by
  unfold LocalRuns
  ext z
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, runSet, Set.mem_ofPred_eq]
  constructor
  · intro hz
    have hzR : z ∈ R := sub hz
    have hy := (h ⟨localRank ord R z, localRank_lt_card ord R hzR⟩).mpr
      (by rw [restrictAt_localRank ord R hzR]; exact hz)
    simp only [rowBits74, decide_eq_true_iff] at hy
    exact ⟨hzR, hy⟩
  · rintro ⟨hzR, hr⟩
    have hy := (h ⟨localRank ord R z, localRank_lt_card ord R hzR⟩).mp
      (by simp only [rowBits74, decide_eq_true_iff]; exact hr)
    rwa [restrictAt_localRank ord R hzR] at hy

public theorem rowBits74_transfer {s t : Fin n ≃ Fin n} {R : Finset (Fin n)} {X : Set (Fin n)}
    {rowA rowB : List (ℕ × ℕ)}
    (hA : ∀ x : Fin R.card, rowBits74 R.card rowA x = true ↔ restrictAt s R x ∈ X)
    (hT : ∀ x : Fin R.card, rowBits74 R.card rowB (transferOrder s t R x) =
      rowBits74 R.card rowA x) (y : Fin R.card) :
    rowBits74 R.card rowB y = true ↔ restrictAt t R y ∈ X := by
  have e := hT ((transferOrder s t R).symm y)
  rw [Equiv.apply_symm_apply] at e
  rw [e, hA, restrictAt_transferOrder_symm]

public theorem rowMatrix_rowOf74 (ctx : Section74Context n) {step : RoundConversion}
    (hs : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1) (j : ℕ)
    (v x : Fin n) :
    ctx.rowMatrix j (rowOf74 ctx step v) x = true ↔
      x ∈ roundBallRow ctx.graph ctx.kind (ctx.radius j) step.movedFamily v := by
  obtain ⟨ht, hc⟩ := tag_rowOf74 ctx hs hne v
  unfold Section74Context.rowMatrix roundBallBit
  rw [ht, hc]
  simp only [decide_eq_true_iff]

public theorem bitsIn_of_rowBits74 (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    {step : RoundConversion} (hs : step ∈ roundConversionList ctx.σ)
    (hne : step ≠ .previousToAuxiliary 1) (j : ℕ) (v : Fin n) (ord : Fin n ≃ Fin n)
    {row : List (ℕ × ℕ)}
    (h : ∀ y : Fin (pieceGround74 ctx L p).card, rowBits74 (pieceGround74 ctx L p).card row y =
      true ↔ restrictAt ord (pieceGround74 ctx L p) y ∈ movedRow74 ctx L j p step v) :
    rowBits74 (pieceGround74 ctx L p).card row =
      fun y ↦ ctx.rowMatrix j (rowOf74 ctx step v) (restrictAt ord (pieceGround74 ctx L p) y) := by
  funext y
  rw [Bool.eq_iff_iff, h, rowMatrix_rowOf74 ctx hs hne]
  unfold movedRow74 clipRow74
  simp only [Set.mem_inter_iff, Finset.mem_coe, restrictAt_mem, and_true]

public theorem movedRow74_subset (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (step : RoundConversion) (v : Fin n) :
    movedRow74 ctx L j p step v ⊆ ↑(pieceGround74 ctx L p) := by
  unfold movedRow74 clipRow74
  exact Set.inter_subset_right

public theorem rowOf74_fields (ctx : Section74Context n) (L : StaticData74 n) (p : Fin L.count)
    {step : RoundConversion} (hs : step ∈ roundConversionList ctx.σ)
    (hne : step ≠ .previousToAuxiliary 1) :
    (∀ v ∈ sel74 L step p,
      rowOf74 ctx step v ∈ pieceConversionRows ctx.tag ctx.center step (L.piece p) L.bd) ∧
    Set.InjOn (rowOf74 ctx step) ↑(sel74 L step p) := by
  refine ⟨fun v hv ↦ ?_, fun v _ v' _ e ↦ ?_⟩
  · obtain ⟨ht, hc⟩ := tag_rowOf74 ctx hs hne v
    rw [mem_pieceConversionRows, ht, hc]
    exact ⟨rfl, hv⟩
  · have h1 := (tag_rowOf74 ctx hs hne v).2
    have h2 := (tag_rowOf74 ctx hs hne v').2
    rw [← h1, ← h2, e]

public theorem classCode74_split (c : CenterClass) :
    classCode74 c / 2 = c.side74 ∧ classCode74 c - classCode74 c / 2 = c.filter74 ∧
      classCode74 c ≤ 2 := by
  cases c <;> decide

public theorem pieceRows74_forall (L : StaticData74 n) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ)) {P : List (ℕ × ℕ) → Prop} (h0 : P []) (h : ∀ v, P (row v)) :
    ∀ r ∈ L.pieceRows74 p row, P r := by
  intro r hr
  simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  split_ifs
  · exact h _
  · exact h0

public theorem leg74OutRow_sel (L : StaticData74 n) (p : Fin L.count) (cls : CenterClass)
    (w : ℕ) (blocks : List RowBlock) (dest : ℕ → ℕ) (rowIn : Fin n → List (ℕ × ℕ)) {v : Fin n}
    (hv : v ∈ CenterClass.select (L.piece p) L.bd cls) :
    leg74OutRow L p cls w blocks dest rowIn v = leg74ConvRow w blocks dest (rowIn v) := by
  simp [leg74OutRow, hv]

public theorem leg_bits_chain (L : StaticData74 n) (p : Fin L.count) (cls : CenterClass) (w : ℕ)
    {R : Finset (Fin n)} {s t : Fin n ≃ Fin n} {X : Set (Fin n)} {blocks : List RowBlock}
    (rowA : Fin n → List (ℕ × ℕ)) {v : Fin n} (hv : v ∈ CenterClass.select (L.piece p) L.bd cls)
    (hA : ∀ x : Fin R.card, rowBits74 R.card (rowA v) x = true ↔ restrictAt s R x ∈ X)
    (hT : ∀ x : Fin R.card, rowBits74 R.card (leg74ConvRow w blocks
      (translateRunPosition (Equiv.refl _) (transferOrder s t R)) (rowA v))
        (transferOrder s t R x) = rowBits74 R.card (rowA v) x) :
    ∀ y : Fin R.card, rowBits74 R.card (leg74OutRow L p cls w blocks
      (translateRunPosition (Equiv.refl _) (transferOrder s t R)) rowA v) y = true ↔
        restrictAt t R y ∈ X := by
  rw [leg74OutRow_sel L p cls w blocks _ rowA hv]
  exact rowBits74_transfer hA hT

public theorem legRows_cells_le (L : StaticData74 n) (p : Fin L.count) (cls : CenterClass)
    (w : ℕ) (blocks : List RowBlock) (dest : ℕ → ℕ) (rowIn : Fin n → List (ℕ × ℕ)) (K : ℕ)
    (hsel : ∀ v ∈ CenterClass.select (L.piece p) L.bd cls,
      (leg74ConvRow w blocks dest (rowIn v)).length ≤ 2 * K) :
    rowListCells (L.pieceRows74 p (leg74OutRow L p cls w blocks dest rowIn)) ≤
      (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * K)) := by
  refine rowListCells_le (by rw [StaticData74.pieceRows74_length])
    (pieceRows74_forall L p _ (by simp) fun v ↦ ?_)
  by_cases hv : v ∈ CenterClass.select (L.piece p) L.bd cls
  · rw [leg74OutRow_sel L p cls w blocks dest rowIn hv]
    exact hsel v hv
  · simp [leg74OutRow, hv]

public theorem convSource_place (n j : ℕ) {src : Region74} {dst : Fin 10}
    (h : ConvSource74 j src dst) :
    0 < dst.val ∧ regionBase n .views + seg n ≤ regionBase n src ∧
      (regionBase n src + seg n ≤ regionBase n .piece ∨
        (slotBase74 n 0 + seg n ≤ regionBase n src ∧
          (regionBase n src + seg n ≤ slotBase74 n dst ∨
            slotBase74 n dst + seg n ≤ regionBase n src))) := by
  obtain ⟨hd, hb | ⟨k, rfl, hk, hne⟩⟩ := h
  · subst hb
    obtain ⟨b1, b2, -⟩ := bank74_window n j
    exact ⟨hd, b1, Or.inl b2⟩
  · refine ⟨hd, regionBase_le (by simp only [Region74.index]; omega), Or.inr ⟨?_, ?_⟩⟩
    · exact slotBase74_lt n (show (0 : Fin 10) < k by rw [Fin.lt_def]; simpa using hk)
    · have hv : k.val ≠ dst.val := fun e ↦ hne (Fin.ext e)
      rcases Nat.lt_or_gt_of_ne hv with h | h
      · exact Or.inl (slotBase74_lt n (show k < dst from h))
      · exact Or.inr (slotBase74_lt n (show dst < k from h))

public theorem delta_le_of_large (ctx : Section74Context n) (L : StaticData74 n) {p : Fin L.count}
    (hp : p ∈ largePieces74 ctx L) : ctx.Δ ≤ n := by
  classical
  have hl : ctx.Δ ^ 2 ≤ (L.piece p).card := by
    unfold largePieces74 at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp.1
  have hc : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  rcases Nat.eq_zero_or_pos ctx.Δ with h | h
  · omega
  · nlinarith

end math

#print axioms rowBits74_of_localRuns
#print axioms localRuns_of_rowBits74
#print axioms rowBits74_transfer
#print axioms rowMatrix_rowOf74
#print axioms bitsIn_of_rowBits74
#print axioms movedRow74_subset
#print axioms rowOf74_fields
#print axioms classCode74_split
#print axioms pieceRows74_forall
#print axioms leg74OutRow_sel
#print axioms leg_bits_chain
#print axioms legRows_cells_le
#print axioms convSource_place
#print axioms delta_le_of_large

section glue
variable {n : ℕ}

public theorem word_big (n : ℕ) : 256 + n < 2 ^ wordWidth 96 n :=
  (low_le_seg n).trans_lt (seg_lt n)

public theorem convAddr_spec {m : Mem (wordWidth 96 n)} {vCell vDst oDst iv is : ℕ}
    (hvc : 176 ≤ vCell ∧ vCell < 256) (hvd : vDst = 162 ∨ vDst = 163)
    (hod : oDst = 162 ∨ oDst = 163) (hne : vDst ≠ oDst)
    (dN : Holds m 193 n) (dV : Holds m 232 (regionBase n .views))
    (cv : Holds m vCell iv) (cs : Holds m 185 is) :
    MemSpec (convAddr vCell vDst oDst) m fun k m' ↦
      Holds m' 168 (regionBase n .views + 4 * (n * iv)) ∧
      Holds m' vDst (regionBase n .views + 4 * (n * iv) + n) ∧
      Holds m' oDst (regionBase n .views + 3 * (n * (is + 196))) ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 151 ∨ a = 168 ∨ a = 162 ∨ a = 163) m m' ∧ k = 48 := by
  have hbig := word_big n
  unfold convAddr
  mstep order74MulCells_spec (dst := 150) dN cv
  mstep bumpCell_spec (mult := 4) (dst := 168) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (dst := vDst) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 151) (k := 196) (by cell_read)
  mstep order74MulCells_spec (dst := 151) (by cell_read) (by cell_read)
  mlast bumpCell_spec (mult := 3) (dst := oDst) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by rc_frame,
    by omega⟩

public theorem convPiece_spec {m : Mem (wordWidth 96 n)} {p : ℕ}
    (dN : Holds m 193 n) (dP : Holds m 235 (regionBase n .piece))
    (dL : Holds m 236 (regionBase n .leg)) (cp : Holds m 178 p) :
    MemSpec convPiece m fun k m' ↦
      Holds m' 160 p ∧ Holds m' 161 (pieceMem74 n) ∧ Holds m' 164 (pieceOrdA74 n) ∧
      Holds m' 165 (pieceRankA74 n) ∧ Holds m' 166 (pieceOrdB74 n) ∧
      Holds m' 167 (pieceRankB74 n) ∧ Holds m' 169 (pieceKeys74 n) ∧ Holds m' 170 n ∧
      Holds m' 171 (legDesc74 n) ∧
      FrameOn (fun a ↦ a = 160 ∨ a = 161 ∨ (164 ≤ a ∧ a ≤ 167) ∨ (169 ≤ a ∧ a ≤ 171)) m m' ∧
      k = 105 := by
  have hbig := word_big n
  unfold convPiece pieceOrdA74 pieceRankA74 pieceOrdB74 pieceRankB74 pieceKeys74 legDesc74
    pieceMem74
  mstep copyWordCell_spec (dst := 160) cp
  mstep copyWordCell_spec (dst := 161) (by cell_read)
  mstep order74AddCells_spec (dst := 164) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (dst := 165) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 165) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 3) (dst := 166) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 166) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 4) (dst := 167) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 167) (k := 2) (by cell_read)
  mstep bumpCell_spec (mult := 5) (dst := 169) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 169) (k := 2) (by cell_read)
  mstep copyWordCell_spec (dst := 170) (by cell_read)
  mstep bumpCell_spec (mult := 7) (dst := 171) (by cell_read) (by cell_read)
  mlast addConstCell_spec (dst := 171) (k := 20) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by rc_frame, by omega⟩

public theorem convMid_spec {m : Mem (wordWidth 96 n)} {srcCell dstCell S D R : ℕ}
    (cls : CenterClass) (hs : 176 ≤ srcCell ∧ srcCell < 256) (hd : 176 ≤ dstCell ∧ dstCell < 256)
    (cc : Holds m 190 (classCode74 cls)) (csrc : Holds m srcCell S) (cdst : Holds m dstCell D)
    (cr : Holds m 172 R) :
    MemSpec (convMid srcCell dstCell) m fun k m' ↦
      Holds m' 165 cls.filter74 ∧ Holds m' 173 cls.side74 ∧ Holds m' 166 S ∧ Holds m' 168 D ∧
      Holds m' 124 R ∧
      FrameOn (fun a ↦ a = 173 ∨ a = 165 ∨ a = 166 ∨ a = 168 ∨ a = 124) m m' ∧ k = 25 := by
  have hbig := word_big n
  obtain ⟨e1, e2, e3⟩ := classCode74_split cls
  rw [← e1, ← e2]
  unfold convMid
  mstep halveCell_spec (dst := 173) cc
  mstep subCells_spec (dst := 165) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (dst := 166) (by cell_read)
  mstep copyWordCell_spec (dst := 168) (by cell_read)
  mlast copyWordCell_spec (dst := 124) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by rc_frame,
    by omega⟩

public theorem holds_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {a v : ℕ}
    (f : FrameOn W m m') (h : Holds m a v) (fa : a < 2 ^ wordWidth 96 n) (wa : ¬ W a) :
    Holds m' a v :=
  (f.read fa wa).trans h

public theorem holdsFin_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {b : ℕ} {g : Fin n → ℕ}
    (f : FrameOn W m m') (h : ∀ x : Fin n, Holds m (b + x) (g x))
    (fit : b + n ≤ 2 ^ wordWidth 96 n) (off : ∀ i, b ≤ i → i < b + n → ¬ W i) :
    ∀ x : Fin n, Holds m' (b + x) (g x) := fun x ↦
  holds_frame f (h x) (by have := x.isLt; omega) (off _ (by omega) (by have := x.isLt; omega))

public theorem posWords_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {b : ℕ} {xs : List ℕ}
    (f : FrameOn W m m') (h : PositionWords b xs m) (fit : b + xs.length ≤ 2 ^ wordWidth 96 n)
    (off : ∀ i, b ≤ i → i < b + xs.length → ¬ W i) : PositionWords b xs m' := fun j hj ↦
  (f.read (by omega) (off _ (by omega) (by omega))).trans (h j hj)

public theorem posWords_of_fin {w b : ℕ} {m : Mem w} {g : Fin n → ℕ}
    (h : ∀ x : Fin n, Holds m (b + x) (g x)) : PositionWords b ((List.finRange n).map g) m := by
  intro j hj
  have hj' : j < n := by simpa using hj
  have := h ⟨j, hj'⟩
  simpa using this

public theorem posWords_orderWords {w b : ℕ} {m : Mem w} {o : Fin n ≃ Fin n}
    (h : ∀ r : Fin n, Holds m (b + r) (o.symm r : ℕ)) : PositionWords b (orderWords o) m := by
  unfold orderWords
  exact posWords_of_fin h

public theorem rowList_frame {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {b : ℕ}
    {rows : List (List (ℕ × ℕ))} (f : FrameOn W m m') (h : RowList74 m b rows)
    (off : ∀ i, b ≤ i → i < b + rowListCells rows → ¬ W i) : RowList74 m' b rows :=
  h.of_same (f.same off)

public theorem frameOn_of_keeps {w c lo hi : ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (k : Keeps c lo hi m m') (hW : ∀ i, (i < c ∨ (lo ≤ i ∧ i < hi)) → W i) : FrameOn W m m' :=
  fun i fi wi ↦ k i fi (by by_contra h; exact wi (hW i (by omega))) (by
    by_contra h; exact wi (hW i (by omega)))

public theorem frameOn_of_keeps_same {w c lo hi a b : ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (k : Keeps c lo hi m m') (s : Same a b m m')
    (hW : ∀ i, (i < c ∨ (lo ≤ i ∧ i < hi ∧ ¬ (a ≤ i ∧ i < b))) → W i) : FrameOn W m m' := by
  intro i fi wi
  by_cases hs : a ≤ i ∧ i < b
  · exact s i fi hs.1 hs.2
  · exact k i fi (by by_contra h; exact wi (hW i (by omega))) (by
      by_contra h; exact wi (hW i (Or.inr ⟨by omega, by omega, hs⟩)))

public theorem static_of_frame {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (f : FrameOn W m m')
    (hW : ∀ i, W i → i < 176 ∨ regionBase n .views ≤ i) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have vb : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  refine st.of_frameOn (regionBase_lt n _).le f (fun i h1 h2 _ hw ↦ ?_) (fun i h1 h2 hw ↦ ?_)
    (fun i h1 h2 hw ↦ ?_)
  · unfold low74Dir at h1; unfold cstackBase at h2
    rcases hW i hw with h | h <;> omega
  · rcases hW i hw with h | h <;> omega
  · rcases hW i hw with h | h <;> omega

end glue

#print axioms holds_frame
#print axioms holdsFin_frame
#print axioms posWords_frame
#print axioms posWords_of_fin
#print axioms posWords_orderWords
#print axioms rowList_frame
#print axioms frameOn_of_keeps
#print axioms frameOn_of_keeps_same
#print axioms static_of_frame
#print axioms word_big
#print axioms convAddr_spec
#print axioms convPiece_spec
#print axioms convMid_spec

section leg
variable {n : ℕ}

public theorem convRest_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (p : Fin L.count)
    (hp : p ∈ largePieces74 ctx L) (cls : CenterClass) (R : Finset (Fin n))
    (hR : R = pieceGround74 ctx L p)
    {s : ℕ} (sample : Fin s → Bool) (matrix : Fin s → Fin n → Bool) (label : Fin n → ℕ)
    (source target : Fin n ≃ Fin n)
    (exactKey : ∀ x y, label x = label y ↔ SameSignature sample matrix x y)
    (srcRespects : Respects sample (fun i r ↦ matrix i (source.symm r)))
    (dstRespects : Respects sample (fun i r ↦ matrix i (target.symm r)))
    (labRange : ∀ x, label x < n)
    {srcOrd tgtOrd labBase Ssrc D srcCell dstCell : ℕ}
    (hsc : 176 ≤ srcCell ∧ srcCell < 256) (hdc : 176 ≤ dstCell ∧ dstCell < 256)
    (srcAbove : 256 ≤ srcOrd) (srcBelow : srcOrd + n ≤ pieceMem74 n)
    (tgtAbove : 256 ≤ tgtOrd) (tgtBelow : tgtOrd + n ≤ pieceMem74 n)
    (labAbove : 256 ≤ labBase) (labBelow : labBase + n ≤ pieceMem74 n)
    (srcWords : ∀ r : Fin n, Holds m (srcOrd + r) (source.symm r : ℕ))
    (tgtWords : ∀ r : Fin n, Holds m (tgtOrd + r) (target.symm r : ℕ))
    (labWords : ∀ x : Fin n, Holds m (labBase + x) (label x))
    (rowIn : Fin n → List (ℕ × ℕ)) (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧ ∀ x ∈ rowIn v, x.2 ≤ R.card)
    (srcLow : cstackBase ≤ Ssrc)
    (srcPlace : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n .piece ∨
      legEnd74 n ≤ Ssrc)
    (srcDest : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ D ∨
      D + (L.piece p).card + 1 + 3 * ((L.piece p).card * (2 * R.card)) ≤ Ssrc)
    (dLow : legEnd74 n ≤ D) (dHigh : D + seg n ≤ regionBase n .query)
    (c162 : Holds m 162 srcOrd) (c163 : Holds m 163 tgtOrd) (c168 : Holds m 168 labBase)
    (c178 : Holds m 178 p) (c190 : Holds m 190 (classCode74 cls))
    (cSrc : Holds m srcCell Ssrc) (cDst : Holds m dstCell D) :
    MemSpec (convRest srcCell dstCell) m fun k m' ↦
      ∃ (blocks : List RowBlock) (members : RowBlock → Finset (Fin R.card)),
        RowBlockPartition (Equiv.refl _) (transferOrder source target R) blocks members ∧
        RestrictedDescriptors sample matrix R (restrictAt source R) blocks members ∧
        RowList74 m' D (L.pieceRows74 p (leg74OutRow L p cls (wordWidth 96 n) blocks
          (translateRunPosition (Equiv.refl _) (transferOrder source target R)) rowIn)) ∧
        (∀ v ∈ CenterClass.select (L.piece p) L.bd cls,
          CanonicalRuns (leg74ConvRow (wordWidth 96 n) blocks
            (translateRunPosition (Equiv.refl _) (transferOrder source target R)) (rowIn v)) ∧
          (∀ x : Fin R.card, rowBits74 R.card (leg74ConvRow (wordWidth 96 n) blocks
            (translateRunPosition (Equiv.refl _) (transferOrder source target R)) (rowIn v))
              (transferOrder source target R x) = rowBits74 R.card (rowIn v) x) ∧
          (leg74ConvRow (wordWidth 96 n) blocks
            (translateRunPosition (Equiv.refl _) (transferOrder source target R)) (rowIn v)).length
            ≤ 2 * R.card) ∧
        (∀ t : Fin n, Holds m' (pieceMem74 n + t) (if t ∈ R then 1 else 0)) ∧
        (∀ x : Fin n, Holds m' (pieceRankB74 n + x) (localRank target R x)) ∧
        Holds m' 124 R.card ∧ Static74 m' ctx L ∧
        FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
          (D ≤ a ∧ a < D + seg n)) m m' ∧
        k ≤ 381 * n + 440 + ((∑ v ∈ CenterClass.select (L.piece p) L.bd cls,
          (7 * localRowCost (wordWidth 96 n) blocks members (rowBits74 R.card (rowIn v)) +
            170 * (rowIn v).length)) + 404 * (L.piece p).card + 51 * R.card + 240) + 130 := by
  subst hR
  have hbig := word_big n
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ :=
    pieceLeg74_chain n
  have hΔ := delta_le_of_large ctx L hp
  have cardR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have q := quadratic_le_seg n
  have three : 3 * n < 2 ^ wordWidth 96 n := by
    have := seg_lt n
    nlinarith
  have qlt := regionBase_lt n .query
  have pmem : pieceMem74 n = regionBase n .piece := rfl
  have vp : regionBase n .views + seg n ≤ regionBase n .piece := c1
  have legOut := legOut74_fits cardP cardR
  have fitsB : regionBase n .bfsWork ≤ 2 ^ wordWidth 96 n := (regionBase_lt n _).le
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  unfold convRest

  refine MemSpec.bind (convPiece_spec dN (dB .piece) (dB .leg) c178) ?_
  rintro k₁ m₁ ⟨a160, a161, a164, a165, a166, a167, a169, a170, a171, f₁, rfl⟩
  have f₁' : FrameOn (fun a ↦ a < 176) m m₁ := f₁.mono fun i h ↦ by omega
  have st₁ := static_of_frame st f₁' fun i h ↦ Or.inl h
  have lowOff : ∀ b len, 256 ≤ b → ∀ i, b ≤ i → i < b + len → ¬ (fun a ↦ a < 176) i :=
    fun b len hb i h1 _ h ↦ by beta_reduce at h; omega

  refine MemSpec.bind (piece74RestrictCount_spec (memBase := pieceMem74 n)
    (ordA := pieceOrdA74 n) (rankA := pieceRankA74 n) (ordB := pieceOrdB74 n)
    (rankB := pieceRankB74 n) (a := pieceKeys74 n) (K := n) (d := legDesc74 n)
    st₁ p (pieceGround74 ctx L p) rfl sample matrix label source target exactKey srcRespects
    dstRespects labRange fitsB (by omega) srcAbove srcBelow tgtAbove tgtBelow labAbove labBelow
    (by omega) c3 c4 c5 c6 c7 c8 (by omega) a160 a161
    (holds_frame f₁ c162 (by omega) (by omega))
    (holds_frame f₁ c163 (by omega) (by omega)) a164 a165 a166 a167
    (holds_frame f₁ c168 (by omega) (by omega)) a169 a170 a171
    (posWords_orderWords
      (holdsFin_frame f₁' srcWords (by omega) (lowOff _ _ srcAbove)))
    (posWords_orderWords
      (holdsFin_frame f₁' tgtWords (by omega) (lowOff _ _ tgtAbove)))
    (posWords_of_fin (holdsFin_frame f₁' labWords (by omega) (lowOff _ _ labAbove)))) ?_
  rintro k₂ m₂ ⟨mem₂, card₂, ordA₂, -, -, rankB₂, -, -, ⟨blocks, members, descs₂, cnt₂, len₂,
    part₂, restr₂⟩, st₂, s160₂, s170₂, s176₂, keep₂, -, cost₂⟩
  have s176' : ∀ a v, 176 ≤ a → a < 256 → Holds m a v → Holds m₂ a v := fun a v h1 h2 hv ↦
    (holds_frame f₁' hv (by omega) (by omega)).of_same s176₂ (by omega) h1 h2

  refine MemSpec.bind (convMid_spec cls hsc hdc (s176' _ _ (by omega) (by omega) c190)
    (s176' _ _ hsc.1 hsc.2 cSrc) (s176' _ _ hdc.1 hdc.2 cDst) card₂) ?_
  rintro k₃ m₃ ⟨h165, h173, h166, h168, h124, f₃, rfl⟩
  have f₃' : FrameOn (fun a ↦ a < 176) m₂ m₃ := f₃.mono fun i h ↦ by omega
  have st₃ := static_of_frame st₂ f₃' fun i h ↦ Or.inl h
  have r₃ : ∀ a v, 160 ≤ a → a < 173 → a ≠ 165 → a ≠ 166 → a ≠ 168 → Holds m₂ a v →
      Holds m₃ a v := fun a v h1 h2 h3 h4 h5 hv ↦
    holds_frame f₃ hv (by omega) (by omega)
  have countLe : blocks.length ≤ (pieceGround74 ctx L p).card := by
    rw [len₂]
    exact Finset.card_image_le.trans (by simp)
  have listCells : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n .piece ∨
      legEnd74 n ≤ Ssrc := srcPlace
  have list₂ : RowList74 m₂ Ssrc (L.pieceRows74 p rowIn) := by
    have l1 := rowList_frame f₁' list (lowOff _ _ (by unfold cstackBase at srcLow; omega))
    exact l1.of_same (keep₂.same (by unfold cstackBase at srcLow; omega) (by omega))

  refine MemSpec.mono (leg74Loop_spec st₃ fitsB rfl p cls (pieceGround74 ctx L p) source target
    part₂ countLe rowIn canon
    (rowList_frame f₃' list₂ (lowOff _ _ (by unfold cstackBase at srcLow; omega)))
    (descWords_of_same descs₂ (f₃'.same (lowOff _ _ (by unfold cstackBase at c9; omega)))
      (by omega))
    (posWords_frame f₃' ordA₂ (by simp [restrictOrder_length]; omega)
      (lowOff _ _ (by unfold cstackBase at c9; omega)))
    (holdsFin_frame f₃' rankB₂ (by omega) (lowOff _ _ (by unfold cstackBase at c11; omega)))
    c9 c10 c11 c12 c13 (by omega) srcLow (by omega) srcDest (by omega)
    (r₃ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (a160.of_same s160₂ (by omega) (by omega) (by omega)))
    (r₃ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (a164.of_same s160₂ (by omega) (by omega) (by omega)))
    h165 h166
    (r₃ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (a167.of_same s160₂ (by omega) (by omega) (by omega)))
    h168 (r₃ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) cnt₂)
    (r₃ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (a171.of_same s170₂ (by omega) (by omega) (by omega)))
    (r₃ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) card₂) h173) ?_
  rintro k₄ m₄ ⟨out₄, sel₄, st₄, -, -, keep₄, s10₄, sDD₄, -, cost₄⟩
  have pieceOff : ∀ b, regionBase n .piece ≤ b → ∀ len, b + len ≤ regionBase n .leg →
      Same b (b + len) m₃ m₄ := fun b hb len hl ↦
    keep₄.same (by omega) (Or.inl hl)
  refine ⟨blocks, members, part₂, restr₂, out₄, fun v hv ↦ ?_, fun t ↦ ?_, fun x ↦ ?_, ?_, st₄, ?_, ?_⟩
  · have h := sel₄ v hv
    rw [leg74OutRow_sel L p cls _ _ _ _ hv] at h
    exact h
  · have h := holdsFin_frame f₃' mem₂ (by omega) (lowOff _ _ (by omega)) t
    exact h.of_same (pieceOff _ le_rfl n (by omega)) (by have := t.isLt; omega)
      (by omega) (by have := t.isLt; omega)
  · have h := holdsFin_frame f₃' rankB₂ (by omega) (lowOff _ _ (by unfold cstackBase at c11; omega)) x
    exact h.of_same (pieceOff (pieceRankB74 n) (by omega) n (by omega)) (by have := x.isLt; omega)
      (by omega) (by have := x.isLt; omega)
  · exact h124.of_same s10₄ (by omega) (by omega) (by omega)
  · have g₁ := f₁.mono (W' := fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
      (D ≤ a ∧ a < D + seg n)) fun i h ↦ by omega
    have g₂ : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
        (D ≤ a ∧ a < D + seg n)) m₁ m₂ :=
      frameOn_of_keeps keep₂ fun i h ↦ by omega
    have g₃ := f₃.mono (W' := fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
      (D ≤ a ∧ a < D + seg n)) fun i h ↦ by omega
    have g₄ : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
        (D ≤ a ∧ a < D + seg n)) m₃ m₄ :=
      frameOn_of_keeps_same keep₄ sDD₄ fun i h ↦ by omega
    exact g₁.trans (g₂.trans (g₃.trans g₄))
  · omega

end leg

#print axioms convRest_spec

section main
variable {n : ℕ}

public theorem convCost_le {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    (c : ConvRun74 ctx L p) {k a b : ℕ}
    (ha : a ≤ c.restrictCost false + c.legCost false + 130)
    (hb : b ≤ c.restrictCost true + c.legCost true + 130) (hk : k ≤ a + b + 100) :
    k ≤ c.cost + 400 := by
  unfold ConvRun74.cost
  omega

public theorem round74Conv_spec : Round74ConvSpec round74Conv 400 := by
  unfold Round74ConvSpec
  intro n ctx L raw j step p src dst Ssrc rowIn m hs hne hp st vr vf hsrc srcLo srcHi list canon
    lr c178 c185 c186 c187 c188 c189 c190

  have hbig := word_big n
  have σ36 := st.sigma_eq
  have hσ : ctx.σ ≤ 36 := σ36.le
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ :=
    pieceLeg74_chain n
  have pmem : pieceMem74 n = regionBase n .piece := rfl
  have low := low_le_seg n
  have vb : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have plt := regionBase_lt n .piece
  have cardR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have cardP : (L.piece p).card ≤ n := by simpa using Finset.card_le_univ (L.piece p)
  have legOut := legOut74_fits cardP cardR
  obtain ⟨hd0, hsv, hplace⟩ := convSource_place n j hsrc
  have s0d : slotBase74 n 0 + seg n ≤ slotBase74 n dst :=
    slotBase74_lt n (show (0 : Fin 10) < dst by rw [Fin.lt_def]; simpa using hd0)
  have qd := slotBase74_query n dst
  have q0 := slotBase74_query n 0
  have qlt := regionBase_lt n .query

  obtain ⟨hv1, hv2⟩ := step_views_mem hs
  have hv1' : step.views.1 ∈ roundViews ctx.σ := List.mem_toFinset.mpr hv1
  have hv2' : step.views.2 ∈ roundViews ctx.σ := List.mem_toFinset.mpr hv2
  obtain ⟨vfV, vfS⟩ := vf
  obtain ⟨vrV, vrO⟩ := vr
  obtain ⟨lab1, ord1, -, -⟩ := vrV _ hv1
  obtain ⟨lab2, ord2, -, -⟩ := vrV _ hv2
  obtain ⟨shw, -, -⟩ := vrO _ hs
  obtain ⟨w1a, w1b⟩ := viewBase74_window n hv1
  obtain ⟨w2a, w2b⟩ := viewBase74_window n hv2
  obtain ⟨woa, wob⟩ := orderBase74_window n hσ hs
  have eV1 : regionBase n .views + 4 * (n * viewIdx74 step.views.1) =
      viewBase74 n step.views.1 := by unfold viewBase74; ring
  have eV2 : regionBase n .views + 4 * (n * viewIdx74 step.views.2) =
      viewBase74 n step.views.2 := by unfold viewBase74; ring
  have eO : regionBase n .views + 3 * (n * (stepIdx74 step + 196)) =
      orderBase74 n ctx.σ step := by unfold orderBase74 viewsEnd74; rw [σ36]; ring
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have d237 : Holds m 237 (slotBase74 n 0) := dB (.slot 0)
  unfold round74Conv

  refine MemSpec.bind (convAddr_spec (vCell := 186) (vDst := 162) (oDst := 163)
    ⟨by norm_num, by norm_num⟩ (Or.inl rfl) (Or.inr rfl) (by norm_num) dN (dB .views) c186 c185) ?_
  rintro k₁ m₁ ⟨l1, s1, o1, f₁, rfl⟩
  rw [eV1] at l1 s1
  rw [eO] at o1
  have st₁ := static_of_frame st f₁ fun i h ↦ Or.inl (by omega)

  refine MemSpec.bind (convRest_spec (srcCell := 188) (dstCell := 237)
    (srcOrd := viewBase74 n step.views.1 + n) (tgtOrd := orderBase74 n ctx.σ step)
    (labBase := viewBase74 n step.views.1) (Ssrc := Ssrc) (D := slotBase74 n 0)
    st₁ p hp step.centerClass (pieceGround74 ctx L p) rfl
    (viewSample ctx.tag (view74Draw ctx j raw) step.views.1) (ctx.rowMatrix j)
    (fun x ↦ view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.views.1)).flatten x)
    (viewOrder74 ctx j raw step.views.1) (sharedOrder74 ctx j raw step)
    (vfV _ hv1').2 (vfV _ hv1').1 (vfS _ hs).1 (fun x ↦ view74Label_lt _ _ x.isLt)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (holdsFin_frame f₁ ord1 (by omega) fun i h1 h2 h ↦ by omega)
    (holdsFin_frame f₁ shw (by omega) fun i h1 h2 h ↦ by omega)
    (holdsFin_frame f₁ lab1 (by omega) fun i h1 h2 h ↦ by omega)
    rowIn (rowList_frame f₁ list fun i h1 h2 h ↦ by omega) canon (by unfold cstackBase; omega)
    (by omega) (by omega) c15 q0 s1 o1 l1
    (holds_frame f₁ c178 (by omega) (by omega)) (holds_frame f₁ c190 (by omega) (by omega))
    (holds_frame f₁ c188 (by omega) (by omega)) (holds_frame f₁ d237 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨blocksF, membersF, partF, restrF, outF, selF, -, -, -, st₂, f₂, cost₂⟩
  have g₁ : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
      (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 0 + seg n) ∨
      (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)) m m₁ :=
    f₁.mono fun i h ↦ by omega
  have g₂ : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
      (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 0 + seg n) ∨
      (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)) m₁ m₂ :=
    f₂.mono fun i h ↦ by omega
  have g₁₂ := g₁.trans g₂

  obtain ⟨dN₂, -, -, -, dB₂⟩ := st₂.dirs.dir
  refine MemSpec.bind (convAddr_spec (vCell := 187) (vDst := 163) (oDst := 162)
    ⟨by norm_num, by norm_num⟩ (Or.inr rfl) (Or.inl rfl) (by norm_num) dN₂ (dB₂ .views)
    (holds_frame g₁₂ c187 (by omega) (by omega)) (holds_frame g₁₂ c185 (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨l3, s3, o3, f₃, rfl⟩
  rw [eV2] at l3 s3
  rw [eO] at o3
  have g₃ : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
      (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 0 + seg n) ∨
      (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)) m₂ m₃ :=
    f₃.mono fun i h ↦ by omega
  have G := g₁₂.trans g₃
  have st₃ := static_of_frame st₂ f₃ fun i h ↦ Or.inl (by omega)
  obtain ⟨-, -, -, -, dB₃⟩ := st₃.dirs.dir
  have canonT := leg74OutRow_canon L p step.centerClass (wordWidth 96 n) partF rowIn canon
    fun v hv ↦ by rw [leg74OutRow_sel L p _ _ _ _ _ hv]; exact (selF v hv).1
  have cellsT := legRows_cells_le L p step.centerClass (wordWidth 96 n) blocksF
    (translateRunPosition (Equiv.refl _) (transferOrder (viewOrder74 ctx j raw step.views.1)
      (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn (pieceGround74 ctx L p).card
    fun v hv ↦ (selF v hv).2.2

  refine MemSpec.bind (convRest_spec (srcCell := 237) (dstCell := 189)
    (srcOrd := orderBase74 n ctx.σ step) (tgtOrd := viewBase74 n step.views.2 + n)
    (labBase := viewBase74 n step.views.2) (Ssrc := slotBase74 n 0) (D := slotBase74 n dst)
    st₃ p hp step.centerClass (pieceGround74 ctx L p) rfl
    (viewSample ctx.tag (view74Draw ctx j raw) step.views.2) (ctx.rowMatrix j)
    (fun x ↦ view74Label (view74Blocks ctx j raw (viewSlots74 ctx.σ step.views.2)).flatten x)
    (sharedOrder74 ctx j raw step) (viewOrder74 ctx j raw step.views.2)
    (vfV _ hv2').2 (vfS _ hs).2 (vfV _ hv2').1 (fun x ↦ view74Label_lt _ _ x.isLt)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (holdsFin_frame G shw (by omega) fun i h1 h2 h ↦ by omega)
    (holdsFin_frame G ord2 (by omega) fun i h1 h2 h ↦ by omega)
    (holdsFin_frame G lab2 (by omega) fun i h1 h2 h ↦ by omega)
    _ (rowList_frame f₃ outF fun i h1 h2 h ↦ by omega) canonT (by unfold cstackBase; omega)
    (Or.inr c15)
    (Or.inl (by omega)) (by omega) qd o3 s3 l3
    (holds_frame G c178 (by omega) (by omega)) (holds_frame G c190 (by omega) (by omega))
    (dB₃ (.slot 0)) (holds_frame G c189 (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨blocksT, membersT, partT, restrT, outT, selT, memT, rankT, h124T, st₄, f₄, cost₄⟩
  have g₄ : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
      (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 0 + seg n) ∨
      (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)) m₃ m₄ :=
    f₄.mono fun i h ↦ by omega

  refine MemSpec.mono (copyWordCell_spec (dst := 175) h124T (by omega) (by omega)) ?_
  rintro k₅ m₅ ⟨rfl, rfl⟩
  have f₅ : FrameOn (fun a ↦ a = 175) m₄
      (BaselineAudit.cellUpdate m₄ 175 (.word (BitVec.ofNat (wordWidth 96 n)
        (pieceGround74 ctx L p).card))) :=
    (FrameOn.refl _ m₄).update (by omega) rfl

  have chain : ∀ v ∈ sel74 L step p,
      (∀ y, rowBits74 (pieceGround74 ctx L p).card
          (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksF
            (translateRunPosition (Equiv.refl _) (transferOrder (viewOrder74 ctx j raw step.views.1)
              (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn v) y = true ↔
        restrictAt (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p) y ∈
          movedRow74 ctx L j p step v) ∧
      (∀ y, rowBits74 (pieceGround74 ctx L p).card
          (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksT
            (translateRunPosition (Equiv.refl _) (transferOrder (sharedOrder74 ctx j raw step)
              (viewOrder74 ctx j raw step.views.2) (pieceGround74 ctx L p)))
            (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksF
              (translateRunPosition (Equiv.refl _) (transferOrder (viewOrder74 ctx j raw step.views.1)
                (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn) v) y = true ↔
        restrictAt (viewOrder74 ctx j raw step.views.2) (pieceGround74 ctx L p) y ∈
          movedRow74 ctx L j p step v) := by
    intro v hv
    have hA1 := leg_bits_chain L p step.centerClass (wordWidth 96 n) rowIn hv
      (rowBits74_of_localRuns (lr v hv)) (selF v hv).2.1
    exact ⟨hA1, leg_bits_chain L p step.centerClass (wordWidth 96 n)
      (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksF
        (translateRunPosition (Equiv.refl _) (transferOrder (viewOrder74 ctx j raw step.views.1)
          (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn) hv hA1 (selT v hv).2.1⟩
  refine ⟨{ restrictCost := fun _ ↦ 381 * n + 440
            legCost := fun b ↦ cond b
              ((∑ v ∈ sel74 L step p, (7 * localRowCost (wordWidth 96 n) blocksT membersT
                  (rowBits74 (pieceGround74 ctx L p).card
                    (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksF
                      (translateRunPosition (Equiv.refl _)
                        (transferOrder (viewOrder74 ctx j raw step.views.1)
                          (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn v)) +
                  170 * (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksF
                      (translateRunPosition (Equiv.refl _)
                        (transferOrder (viewOrder74 ctx j raw step.views.1)
                          (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn v).length)) +
                404 * (L.piece p).card + 51 * (pieceGround74 ctx L p).card + 240)
              ((∑ v ∈ sel74 L step p, (7 * localRowCost (wordWidth 96 n) blocksF membersF
                  (rowBits74 (pieceGround74 ctx L p).card (rowIn v)) + 170 * (rowIn v).length)) +
                404 * (L.piece p).card + 51 * (pieceGround74 ctx L p).card + 240)
            idx := fun b ↦ cond b (restrictAt (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))
              (restrictAt (viewOrder74 ctx j raw step.views.1) (pieceGround74 ctx L p))
            lblocks := fun b ↦ cond b blocksT blocksF
            lmembers := fun b ↦ cond b membersT membersF
            transfer := fun b ↦ cond b
              (transferOrder (sharedOrder74 ctx j raw step) (viewOrder74 ctx j raw step.views.2)
                (pieceGround74 ctx L p))
              (transferOrder (viewOrder74 ctx j raw step.views.1) (sharedOrder74 ctx j raw step)
                (pieceGround74 ctx L p))
            rowIn := fun b ↦ cond b
              (leg74OutRow L p step.centerClass (wordWidth 96 n) blocksF
                (translateRunPosition (Equiv.refl _)
                  (transferOrder (viewOrder74 ctx j raw step.views.1)
                    (sharedOrder74 ctx j raw step) (pieceGround74 ctx L p))) rowIn) rowIn },
    ⟨fun _ ↦ le_rfl, fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_, fun b ↦ ?_,
      (rowOf74_fields ctx L p hs hne).1, (rowOf74_fields ctx L p hs hne).2⟩,
    rfl, rfl, rowList_frame f₅ outT fun i h1 h2 h ↦ by omega, ?_, fun v hv ↦ ?_,
    ⟨fun t ↦ holds_frame f₅ (memT t) (by omega) (by omega),
      fun x ↦ holds_frame f₅ (rankT x) (by omega) (by omega)⟩,
    cellUpdate_same _ _ _, static_of_frame st₄ f₅ fun i h ↦ Or.inl (by omega),
    g₁₂.trans (g₃.trans (g₄.trans (f₅.mono fun i h ↦ by omega))),
    convCost_le _ cost₂ cost₄ (by omega)⟩
  · cases b <;> exact le_rfl
  · cases b
    · exact partF
    · exact partT
  · cases b
    · exact restrF
    · exact restrT
  · cases b
    · exact fun v hv ↦ canon v (CenterClass.select_subset _ _ _ hv)
    · exact fun v hv ↦ canonT v (CenterClass.select_subset _ _ _ hv)
  · cases b
    · exact fun v hv ↦ bitsIn_of_rowBits74 ctx L p hs hne j v _
        (rowBits74_of_localRuns (lr v hv))
    · exact fun v hv ↦ bitsIn_of_rowBits74 ctx L p hs hne j v _ (chain v hv).1
  · cases b
    · exact fun v hv ↦ ⟨(selF v hv).1, (selF v hv).2.1⟩
    · exact fun v hv ↦ ⟨(selT v hv).1, (selT v hv).2.1⟩
  · exact leg74OutRow_canon L p step.centerClass (wordWidth 96 n) partT _ canonT
      fun v hv ↦ by rw [leg74OutRow_sel L p _ _ _ _ _ hv]; exact (selT v hv).1
  · exact localRuns_of_rowBits74 (chain v hv).2 (movedRow74_subset ctx L j p step v)

end main

#print axioms convCost_le
#print axioms round74Conv_spec

end BaselineAudit
