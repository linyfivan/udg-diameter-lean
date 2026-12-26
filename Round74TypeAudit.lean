module

public import Round74ConvAudit
public import Grow74Step5TypedPieceAudit
public import Grow74Step11UnionAudit

namespace BaselineAudit

open scoped BigOperators
open UDG.Ram

macro "ty_frame" : tactic => `(tactic| (repeat (first
  | refine FrameOn.update ?_ (by omega) (by beta_reduce; omega)
  | exact FrameOn.refl _ _
  | assumption)))

macro "ty_val" : tactic => `(tactic| ((simp (disch := omega) only [Holds, cellUpdate_other,
    cellUpdate_same, Nat.add_zero]) <;> exact holds_word_congr (by omega)))

@[expose] public def typeConvSet (s a1 v1 v2 srcCell dstCell code : ℕ) : Stmt :=
  .seq (storeConstCell 0 150) (.seq (subConstCell 151 182 1)
  (.seq (bumpCell 185 150 151 5) (.seq (addConstCell 185 185 s)
  (.seq (bumpCell 186 150 151 a1) (.seq (addConstCell 186 186 v1)
  (.seq (bumpCell 187 150 151 4) (.seq (addConstCell 187 187 v2)
  (.seq (copyWordCell srcCell 188) (.seq (copyWordCell dstCell 189)
    (storeConstCell code 190))))))))))

@[expose] public def typeCumSel : Stmt :=
  .seq (subConstCell 151 182 1) (.seq (halveCell 154 151)
  (.seq (order74OpCells .add 155 154 154) (.seq (subCells 156 151 155)
    (iteCell 156 (.seq (copyWordCell 241 152) (copyWordCell 245 153))
      (.seq (copyWordCell 245 152) (copyWordCell 241 153))))))

@[expose] public def typeOTS : Stmt := .seq (typeConvSet 2 0 0 5 181 238 0) round74Conv

@[expose] public def typeSTT : Stmt := .seq (typeConvSet 3 4 5 3 239 240 1) round74Conv

@[expose] public def typeFront : Stmt := .seq typeOTS (.seq q5TypedPiece74 typeSTT)

@[expose] public def typePTA : Stmt :=
  .seq (subConstCell 151 182 1)
    (iteCell 151 skipStmt (.seq typeCumSel (.seq (typeConvSet 4 4 0 6 152 242 1) round74Conv)))

@[expose] public def typeTTA : Stmt := .seq (typeConvSet 5 4 3 6 240 243 1) round74Conv

@[expose] public def typeUnion : Stmt :=
  .seq (subConstCell 151 182 1)
    (iteCell 151 (copyWordCell 243 157) (.seq step11Union74 (copyWordCell 244 157)))

@[expose] public def typeATC : Stmt :=
  .seq typeCumSel (.seq (typeConvSet 6 4 6 4 157 153 1) round74Conv)

@[expose] public def round74Type : Stmt :=
  .seq typeFront (.seq typePTA (.seq typeTTA (.seq typeUnion typeATC)))

section math
variable {n : ℕ}

public theorem radius74_pos (ctx : Section74Context n) (j : ℕ) : 0 < ctx.radius j := by
  have h := le_max_right ((ctx.E : ℤ) - 4 * ctx.Δ) 0
  unfold Section74Context.radius Section74Context.r0
  omega

public theorem q5TypedRow74_eq_clip (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ)
    (p : Fin L.count) (s : Fin n) :
    q5TypedRow74 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) t p s =
      clipRow74 ctx L j p (.typed t) s := by
  unfold q5TypedRow74 pieceTyped clipRow74
  simp only [roundBallRow]
  rw [signedTypedBall_clipped_growth _ _ _ (radius74_pos ctx j)]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    refine ⟨h, ?_⟩
    obtain ⟨w, -, -, hx⟩ := h
    exact hx

public theorem clipRow74_cum_succ (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (k : ℕ) (v : Fin n) :
    clipRow74 ctx L j p (.cumulative (k + 1)) v =
      clipRow74 ctx L j p (.cumulative k) v ∪ clipRow74 ctx L j p (.typed (k + 1)) v :=
  roundBallRow_cumulative_clipped _ _ _ _ _ _

public theorem clipRow74_cum_one (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (v : Fin n) :
    clipRow74 ctx L j p (.cumulative (0 + 1)) v = clipRow74 ctx L j p (.typed (0 + 1)) v := by
  rw [clipRow74_cum_succ]
  simp [clipRow74]

public theorem movedRow74_pTA (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (i : ℕ) (v : Fin n) :
    movedRow74 ctx L j p (.previousToAuxiliary (i + 1)) v = clipRow74 ctx L j p (.cumulative i) v := by
  simp [movedRow74, RoundConversion.movedFamily]

public theorem views_pTA (i : ℕ) :
    (RoundConversion.previousToAuxiliary (i + 1)).views.1 = .cumulative i := by
  simp [RoundConversion.views]

public theorem convOut74_interior_bd {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (c : ConvRun74 ctx L p) {step : RoundConversion}
    (hcls : step.centerClass = .interior) (b : Bool) {v : Fin n} (hv : v ∈ L.bd) :
    convOut74 c step b v = [] := by
  unfold convOut74 leg74OutRow
  simp [hcls, CenterClass.select, hv]

public theorem type74_cells {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count}
    {row : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ L.piece p, CanonicalRuns (row v) ∧
      ∀ x ∈ row v, x.2 ≤ (pieceGround74 ctx L p).card) :
    rowListCells (L.pieceRows74 p row) ≤ seg n := by
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Dn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have c := rowListCells_le_slot (n := n) (rows := L.pieceRows74 p row)
    (by rw [StaticData74.pieceRows74_length]; exact Pn) fun r hr ↦ by
      rcases q5_pieceRows_mem st.valid hr with rfl | ⟨v, hvp, rfl⟩
      · exact ⟨by simp [CanonicalRuns], by simp⟩
      · obtain ⟨c1, c2⟩ := h v ((L.mem_piece).mpr hvp)
        exact ⟨c1, fun x hx ↦ (c2 x hx).trans Dn⟩
  have f := bank74_fits n
  unfold bankTable74 at f
  omega

public theorem cumSlot74_base (n i : ℕ) :
    slotBase74 n (cumSlot74 i) = 17 * seg n ∨ slotBase74 n (cumSlot74 i) = 21 * seg n := by
  unfold cumSlot74
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end math

#print axioms radius74_pos
#print axioms q5TypedRow74_eq_clip
#print axioms clipRow74_cum_succ
#print axioms clipRow74_cum_one
#print axioms movedRow74_pTA
#print axioms views_pTA
#print axioms convOut74_interior_bd
#print axioms type74_cells
#print axioms cumSlot74_base

section frames
variable {n : ℕ}

@[expose] public def typeW74 (n a : ℕ) : Prop :=
  a < 176 ∨ (185 ≤ a ∧ a ≤ 190) ∨ (256 ≤ a ∧ a < seg n) ∨ (7 * seg n ≤ a ∧ a < 8 * seg n) ∨
    (11 * seg n ≤ a ∧ a < 27 * seg n)

@[expose] public def frontW74 (n a : ℕ) : Prop :=
  a < 176 ∨ (185 ≤ a ∧ a ≤ 190) ∨ (256 ≤ a ∧ a < seg n) ∨ (7 * seg n ≤ a ∧ a < 8 * seg n) ∨
    (11 * seg n ≤ a ∧ a < 17 * seg n) ∨ (23 * seg n ≤ a ∧ a < 27 * seg n)

@[expose] public def convW74 (n : ℕ) (dst : Fin 10) (a : ℕ) : Prop :=
  a < 176 ∨ (185 ≤ a ∧ a ≤ 190) ∨ (regionBase n .piece ≤ a ∧ a < legEnd74 n) ∨
    (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 0 + seg n) ∨
    (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)

public theorem legEnd74_le (n : ℕ) : legEnd74 n ≤ 13 * seg n := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, c15, -, -, -⟩ := pieceLeg74_chain n
  exact c15

public theorem frontW74_typeW (n a : ℕ) (h : frontW74 n a) : typeW74 n a := by
  unfold frontW74 at h
  unfold typeW74
  omega

public theorem convW74_typeW (n : ℕ) (k : Fin 10) (a : ℕ) (h : convW74 n k a) : typeW74 n a := by
  have q := slotBase74_query n k
  have pk : regionBase n .piece + seg n ≤ slotBase74 n k :=
    regionBase_le (by simp only [Region74.index]; omega)
  have le := legEnd74_le n
  have s0 : slotBase74 n 0 = 13 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have qv : regionBase n .query = 23 * seg n := rfl
  have low := low_le_seg n
  unfold convW74 at h
  unfold typeW74
  omega

public theorem convW74_front (n : ℕ) (k : Fin 10) (hk : k.val ≤ 3) (a : ℕ) (h : convW74 n k a) :
    frontW74 n a := by
  have pk : regionBase n .piece + seg n ≤ slotBase74 n k :=
    regionBase_le (by simp only [Region74.index]; omega)
  have k3 : slotBase74 n k + seg n ≤ slotBase74 n 4 :=
    slotBase74_lt n (show k < 4 from Fin.lt_def.mpr (by show k.val < 4; omega))
  have s4 : slotBase74 n 4 = 17 * seg n := rfl
  have le := legEnd74_le n
  have s0 : slotBase74 n 0 = 13 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have low := low_le_seg n
  unfold convW74 at h
  unfold frontW74
  omega

public theorem convW74_off {k k' : Fin 10} (h0 : k'.val ≠ 0) (hk : k'.val ≠ k.val) {c : ℕ}
    (hc : c ≤ seg n) : ∀ a, slotBase74 n k' ≤ a → a < slotBase74 n k' + c → ¬ convW74 n k a := by
  intro a l u h
  have p0 : slotBase74 n 0 + seg n ≤ slotBase74 n k' :=
    slotBase74_lt n (show (0 : Fin 10) < k' from Fin.lt_def.mpr (by show 0 < k'.val; omega))
  have dk : slotBase74 n k' + seg n ≤ slotBase74 n k ∨ slotBase74 n k + seg n ≤ slotBase74 n k' := by
    rcases Nat.lt_or_gt_of_ne hk with h' | h'
    · exact Or.inl (slotBase74_lt n (show k' < k from h'))
    · exact Or.inr (slotBase74_lt n (show k < k' from h'))
  have le := legEnd74_le n
  have s0 : slotBase74 n 0 = 13 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  have low := low_le_seg n
  unfold convW74 at h
  omega

public theorem type74_static {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (f : FrameOn W m m')
    (hW : ∀ a, W a → typeW74 n a) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := segments_fit n
  have low := low_le_seg n
  refine st.of_frameOn (by omega) f (fun i h1 h2 _ hw ↦ ?_) (fun i h1 h2 hw ↦ ?_)
    (fun i h1 h2 hw ↦ ?_)
  · have := hW i hw
    unfold typeW74 at this
    unfold low74Dir at h1
    unfold cstackBase at h2
    omega
  · have := hW i hw
    unfold typeW74 at this
    omega
  · have := hW i hw
    unfold typeW74 at this
    omega

public theorem holds_of_same74 {w lo hi a v : ℕ} {m m' : Mem w} (s : Same lo hi m m')
    (h : Holds m a v) (fa : a < 2 ^ w) (l : lo ≤ a) (u : a < hi) : Holds m' a v :=
  (s a fa l u).trans h

public theorem type74_mid {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (f : FrameOn W m m')
    (hW : ∀ a, W a → typeW74 n a) :
    Same (regionBase n .views) (regionBase n .piece) m m' ∧ Same 176 185 m m' := by
  have low := low_le_seg n
  have vv : regionBase n .views = 8 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  refine ⟨f.same fun i l u hw ↦ ?_, f.same fun i l u hw ↦ ?_⟩
  · have := hW i hw
    unfold typeW74 at this
    omega
  · have := hW i hw
    unfold typeW74 at this
    omega

public theorem type74_viewsReady {ctx : Section74Context n} {j : Fin ctx.rounds}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {m m' : Mem (wordWidth 96 n)}
    (hσ : ctx.σ ≤ 36) (h : ViewsReady74 ctx j raw m)
    (s : Same (regionBase n .views) (regionBase n .views + seg n) m m') :
    ViewsReady74 ctx j raw m' := by
  have fit := segments_fit n
  have vv : regionBase n .views = 8 * seg n := rfl
  have e := views_fit n hσ
  have e' : viewsEnd74 n ctx.σ ≤ regionBase n .views + seg n := le_trans (Nat.le_add_right _ _) e
  have e'' : regionBase n .views ≤ viewsEnd74 n ctx.σ := Nat.le_add_right _ _
  unfold ViewsReady74 ViewArrays74 OrderArrays74 at h ⊢
  obtain ⟨hv, ho⟩ := h
  refine ⟨fun v hv' ↦ ?_, fun step hs ↦ ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := hv v hv'
    obtain ⟨w1, w2⟩ := viewBase74_window n hv'
    refine ⟨fun x ↦ holds_of_same74 s (a1 x) ?_ ?_ ?_, fun r ↦ holds_of_same74 s (a2 r) ?_ ?_ ?_,
      fun x ↦ holds_of_same74 s (a3 x) ?_ ?_ ?_, fun r ↦ holds_of_same74 s (a4 r) ?_ ?_ ?_⟩
    all_goals first | (have := x.isLt; omega) | (have := r.isLt; omega)
  · obtain ⟨o1, o2, o3⟩ := ho step hs
    obtain ⟨b1, b2⟩ := orderBase74_window n hσ hs
    refine ⟨fun r ↦ holds_of_same74 s (o1 r) ?_ ?_ ?_, fun x ↦ holds_of_same74 s (o2 x) ?_ ?_ ?_,
      fun r ↦ holds_of_same74 s (o3 r) ?_ ?_ ?_⟩
    all_goals first | (have := x.isLt; omega) | (have := r.isLt; omega)

public theorem frame_single {w a : ℕ} {m m' : Mem w} {v : Value w} (h : m' = cellUpdate m a v)
    (fa : a < 2 ^ w) : FrameOn (fun x ↦ x = a) m m' := by
  subst h
  exact FrameOn.update (FrameOn.refl _ _) fa rfl

@[expose] public def TypeBase74 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (i : ℕ)
    (p : Fin L.count) (Sb : ℕ) (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) : Prop :=
  Static74 m ctx L ∧ ViewsReady74 ctx j raw m ∧ RowList74 m Sb (L.pieceRows74 p prow) ∧
    Holds m 178 p ∧ Holds m 182 (i + 1) ∧ Holds m 181 Sb

public theorem TypeBase74.frame {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds} {i : ℕ}
    {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)} {m m' : Mem (wordWidth 96 n)}
    {W : ℕ → Prop} (h : TypeBase74 ctx L raw j i p Sb prow m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn W m m') (hW : ∀ a, W a → typeW74 n a) :
    TypeBase74 ctx L raw j i p Sb prow m' := by
  obtain ⟨st, vr, pl, c178, c182, c181⟩ := h
  obtain ⟨s1, s2⟩ := type74_mid f hW
  have hbig := word_big n
  have low := low_le_seg n
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  unfold TypeBase74
  exact ⟨type74_static st f hW, type74_viewsReady st.sigma_eq.le vr (s1.mono le_rfl (by omega)),
    pl.of_same (s1.mono hSb.1 hSb.2), holds_of_same74 s2 c178 (by omega) (by omega) (by omega),
    holds_of_same74 s2 c182 (by omega) (by omega) (by omega),
    holds_of_same74 s2 c181 (by omega) (by omega) (by omega)⟩

end frames

#print axioms legEnd74_le
#print axioms frontW74_typeW
#print axioms convW74_typeW
#print axioms convW74_front
#print axioms convW74_off
#print axioms type74_static
#print axioms holds_of_same74
#print axioms type74_mid
#print axioms type74_viewsReady
#print axioms frame_single
#print axioms TypeBase74.frame

section glue
variable {n : ℕ}

public theorem typeConvSet_spec {m : Mem (wordWidth 96 n)} {s a1 v1 v2 srcCell dstCell code i S D : ℕ}
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ srcCell ≠ 151 ∧ (srcCell < 185 ∨ 190 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ dstCell ≠ 151 ∧ (dstCell < 185 ∨ 190 < dstCell))
    (c182 : Holds m 182 (i + 1)) (cS : Holds m srcCell S) (cD : Holds m dstCell D)
    (small : a1 < 256 ∧ s < 256 ∧ v1 < 256 ∧ v2 < 256 ∧ code < 256) :
    MemSpec (typeConvSet s a1 v1 v2 srcCell dstCell code) m fun k m' ↦
      Holds m' 185 (5 * i + s) ∧ Holds m' 186 (a1 * i + v1) ∧ Holds m' 187 (4 * i + v2) ∧
      Holds m' 188 S ∧ Holds m' 189 D ∧ Holds m' 190 code ∧
      FrameOn (fun a ↦ a = 150 ∨ a = 151 ∨ (185 ≤ a ∧ a ≤ 190)) m m' ∧ k = 68 + a1 := by
  have hbig := word_big n
  obtain ⟨sc1, sc2, sc3, sc4⟩ := hsc
  obtain ⟨dc1, dc2, dc3, dc4⟩ := hdc
  obtain ⟨k1, k2, k3, k4, k5⟩ := small
  unfold typeConvSet
  mstep storeConstCell_spec (k := 0) (dst := 150)
  mstep subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := i + 1) (by cell_read)
  mstep bumpCell_spec (dst := 185) (aSlot := 150) (bSlot := 151) (mult := 5) (a := 0)
    (b := i + 1 - 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 185) (aSlot := 185) (k := s) (a := 0 + 5 * (i + 1 - 1))
    (by cell_read)
  mstep bumpCell_spec (dst := 186) (aSlot := 150) (bSlot := 151) (mult := a1) (a := 0)
    (b := i + 1 - 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 186) (aSlot := 186) (k := v1) (a := 0 + a1 * (i + 1 - 1))
    (by cell_read)
  mstep bumpCell_spec (dst := 187) (aSlot := 150) (bSlot := 151) (mult := 4) (a := 0)
    (b := i + 1 - 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 187) (aSlot := 187) (k := v2) (a := 0 + 4 * (i + 1 - 1))
    (by cell_read)
  mstep copyWordCell_spec (src := srcCell) (dst := 188) (by cell_read)
  mstep copyWordCell_spec (src := dstCell) (dst := 189) (by cell_read)
  mlast storeConstCell_spec (k := code) (dst := 190)
  have e : 0 + a1 * (i + 1 - 1) + v1 = a1 * i + v1 := by rw [Nat.add_sub_cancel, Nat.zero_add]
  refine ⟨by ty_val, by rw [← e]; cell_read [Holds], by ty_val, by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by ty_frame, by omega⟩

public theorem typeCumSel_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {i : ℕ} (st : Static74 m ctx L) (c182 : Holds m 182 (i + 1))
    (hi : i < 256) :
    MemSpec typeCumSel m fun k m' ↦
      Holds m' 152 (slotBase74 n (cumSlot74 i)) ∧
      Holds m' 153 (slotBase74 n (cumSlot74 (i + 1))) ∧
      FrameOn (fun a ↦ 151 ≤ a ∧ a ≤ 156) m m' ∧ k ≤ 50 := by
  have hbig := word_big n
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d4 : Holds m 241 (slotBase74 n 4) := dB (.slot 4)
  have d8 : Holds m 245 (slotBase74 n 8) := dB (.slot 8)
  unfold typeCumSel
  mstep subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := i + 1) (by cell_read)
  mstep halveCell_spec (dst := 154) (aSlot := 151) (a := i + 1 - 1) (by cell_read)
  mstep order74AddCells_spec (dst := 155) (aSlot := 154) (bSlot := 154) (a := (i + 1 - 1) / 2)
    (b := (i + 1 - 1) / 2) (by cell_read) (by cell_read)
  mstep subCells_spec (dst := 156) (aSlot := 151) (bSlot := 155) (a := i + 1 - 1)
    (b := (i + 1 - 1) / 2 + (i + 1 - 1) / 2) (by cell_read) (by cell_read)
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have hv : i + 1 - 1 - ((i + 1 - 1) / 2 + (i + 1 - 1) / 2) = 0 := by omega
    have e1 : cumSlot74 i = 4 := by unfold cumSlot74; simp [h]
    have e2 : cumSlot74 (i + 1) = 8 := by unfold cumSlot74; simp only [show (i + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    refine MemSpec.iteCell_zero (by rw [cellUpdate_same, hv] <;> rfl) ?_
    mstep copyWordCell_spec (src := 241) (dst := 152) (by cell_read)
    mlast copyWordCell_spec (src := 245) (dst := 153) (by cell_read)
    rw [e1, e2]
    exact ⟨by cell_read [Holds], by cell_read [Holds], by ty_frame, by omega⟩
  · have hv : i + 1 - 1 - ((i + 1 - 1) / 2 + (i + 1 - 1) / 2) = 1 := by omega
    have e1 : cumSlot74 i = 8 := by unfold cumSlot74; simp only [show i % 2 ≠ 0 by omega, ↓reduceIte]
    have e2 : cumSlot74 (i + 1) = 4 := by unfold cumSlot74; simp only [show (i + 1) % 2 = 0 by omega, ↓reduceIte]
    refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ 1) (by rw [cellUpdate_same, hv])
      (ofNat_word_ne_zero (by norm_num) (by omega)) ?_
    mstep copyWordCell_spec (src := 245) (dst := 152) (by cell_read)
    mlast copyWordCell_spec (src := 241) (dst := 153) (by cell_read)
    rw [e1, e2]
    exact ⟨by cell_read [Holds], by cell_read [Holds], by ty_frame, by omega⟩

end glue

#print axioms typeConvSet_spec
#print axioms typeCumSel_spec

section conv
variable {n : ℕ}

@[expose] public def TypeConvOut74 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (step : RoundConversion) (p : Fin L.count) (dst : Fin 10) (c : ConvRun74 ctx L p)
    (m : Mem (wordWidth 96 n)) : Prop :=
  c.Ok j (view74Draw ctx j raw) step ∧
  RowList74 m (slotBase74 n dst) (L.pieceRows74 p (convOut74 c step true)) ∧
  (∀ v ∈ L.piece p, CanonicalRuns (convOut74 c step true v) ∧
    ∀ x ∈ convOut74 c step true v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
  (∀ v ∈ sel74 L step p, LocalRuns (viewOrder74 ctx j raw step.views.2)
    (pieceGround74 ctx L p) (movedRow74 ctx L j p step v) (convOut74 c step true v)) ∧
  PieceScratch74 ctx L p (viewOrder74 ctx j raw step.views.2) m ∧
  Holds m convRCell74 (pieceGround74 ctx L p).card

public theorem typeConvCall {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {step : RoundConversion} {p : Fin L.count} {src : Region74} {dst : Fin 10} {Ssrc i : ℕ}
    {rowIn : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    {s a1 v1 v2 srcCell dstCell code : ℕ}
    (hs : step ∈ roundConversionList ctx.σ) (hne : step ≠ .previousToAuxiliary 1)
    (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m)
    (vf : ViewFacts74 ctx j raw) (hsrc : ConvSource74 j src dst)
    (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ sel74 L step p, LocalRuns (viewOrder74 ctx j raw step.views.1)
      (pieceGround74 ctx L p) (movedRow74 ctx L j p step v) (rowIn v))
    (c178 : Holds m 178 p) (c182 : Holds m 182 (i + 1)) (cS : Holds m srcCell Ssrc)
    (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ srcCell ≠ 151 ∧ (srcCell < 185 ∨ 190 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ dstCell ≠ 151 ∧ (dstCell < 185 ∨ 190 < dstCell))
    (eS : 5 * i + s = stepIdx74 step) (eV1 : a1 * i + v1 = viewIdx74 step.views.1)
    (eV2 : 4 * i + v2 = viewIdx74 step.views.2) (eC : code = classCode74 step.centerClass)
    (small : a1 ≤ 4 ∧ s ≤ 6 ∧ v1 ≤ 6 ∧ v2 ≤ 6 ∧ code ≤ 2) :
    MemSpec (.seq (typeConvSet s a1 v1 v2 srcCell dstCell code) round74Conv) m fun k m' ↦
      ∃ c : ConvRun74 ctx L p, TypeConvOut74 ctx L raw j step p dst c m' ∧
        FrameOn (convW74 n dst) m m' ∧ k ≤ c.cost + 500 := by
  have hbig := word_big n
  have low := low_le_seg n
  obtain ⟨-, hsv, -⟩ := convSource_place n j hsrc
  have vv : regionBase n .views = 8 * seg n := rfl
  obtain ⟨sa, ss, sv1, sv2, sc⟩ := small
  refine MemSpec.bind (typeConvSet_spec (s := s) (a1 := a1) (v1 := v1) (v2 := v2) (code := code)
    hsc hdc c182 cS cD ⟨by omega, by omega, by omega, by omega, by omega⟩) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, f₁, rfl⟩
  have sub₁ : ∀ a, (fun a ↦ a = 150 ∨ a = 151 ∨ (185 ≤ a ∧ a ≤ 190)) a → typeW74 n a :=
    fun a h ↦ by beta_reduce at h; unfold typeW74; omega
  have st₁ := type74_static st f₁ sub₁
  have vr₁ := type74_viewsReady st.sigma_eq.le vr
    (((type74_mid f₁ sub₁).1).mono le_rfl (by
      have pv : regionBase n .piece = 11 * seg n := rfl
      omega))
  have list₁ := rowList_frame f₁ list fun a l u h ↦ by beta_reduce at h; omega
  have c178₁ : Holds m₁ 178 p := holds_frame f₁ c178 (by omega) (by beta_reduce; omega)
  refine MemSpec.mono (round74Conv_spec ctx L raw j step p src dst Ssrc rowIn m₁ hs hne hp st₁
    vr₁ vf hsrc srcLo srcHi list₁ canon lr c178₁ (by rw [← eS]; exact h185)
    (by rw [← eV1]; exact h186) (by rw [← eV2]; exact h187) h188 h189
    (by rw [← eC]; exact h190)) ?_
  rintro k₂ m₂ ⟨c, ok, -, -, out, cn, lr2, scr, r175, -, f₂, hk⟩
  refine ⟨c, by unfold TypeConvOut74; exact ⟨ok, out, cn, lr2, scr, r175⟩, ?_, by omega⟩
  refine (f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_)
  · beta_reduce at h
    unfold convW74
    omega
  · beta_reduce at h
    unfold convW74
    omega

public theorem typeSteps_mem {σ i : ℕ} (hi : i < σ) :
    ∀ step ∈ typeSteps74 (i + 1), step ∈ roundConversionList σ := by
  intro step hs
  simp only [typeSteps74, List.mem_cons, List.mem_nil_iff, or_false] at hs
  rw [mem_roundConversionList]
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [RoundConversion.inRound]; constructor <;> omega)

public theorem convSource_bank (j : ℕ) {dst : Fin 10} (h : 0 < dst.val) :
    ConvSource74 j (bank74 j) dst := by
  unfold ConvSource74
  exact ⟨h, Or.inl rfl⟩

public theorem convSource_slot (j : ℕ) {k dst : Fin 10} (h0 : 0 < dst.val) (hk : 0 < k.val)
    (hne : k.val ≠ dst.val) : ConvSource74 j (.slot k) dst := by
  unfold ConvSource74
  exact ⟨h0, Or.inr ⟨k, rfl, hk, fun e ↦ hne (congrArg Fin.val e)⟩⟩

@[expose] public def typeConvPick {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} (c1 c2 c3 c4 c5 : ConvRun74 ctx L p) : RoundConversion → ConvRun74 ctx L p
  | .oldToSearch _ => c1
  | .searchToTyped _ => c2
  | .previousToAuxiliary _ => c3
  | .typedToAuxiliary _ => c4
  | _ => c5

end conv

#print axioms typeConvCall
#print axioms typeSteps_mem
#print axioms convSource_bank
#print axioms convSource_slot

section stages
variable {n : ℕ}

public theorem typeFront_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {j : Fin ctx.rounds} {i : ℕ} {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (npos : 0 < n) (hi : i < ctx.σ) (hp : p ∈ largePieces74 ctx L)
    (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m) (vf : ViewFacts74 ctx j raw)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, CanonicalRuns (prow v) ∧
      (∀ x ∈ prow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw .previousFull) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m 178 p) (c182 : Holds m 182 (i + 1)) (c181 : Holds m 181 Sb) :
    MemSpec typeFront m fun k m' ↦ ∃ (c1 c2 : ConvRun74 ctx L p) (q : Q5Run74 n),
      c1.Ok j (view74Draw ctx j raw) (.oldToSearch (i + 1)) ∧
      q.Ok (queryConsts74 T C C1 ε n 1000) ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
        (viewOrder74 ctx j raw (.search (i + 1))) (i + 1) p
        (∑ v ∈ L.piece p, (convOut74 c1 (.oldToSearch (i + 1)) true v).length) ∧
      TypeConvOut74 ctx L raw j (.searchToTyped (i + 1)) p 3 c2 m' ∧
      FrameOn (frontW74 n) m m' ∧ k ≤ c1.cost + q.cost + c2.cost + 1300 := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  have bw := bank74_window n j
  obtain ⟨-, -, -, -, dB⟩ := st.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  unfold typeFront typeOTS
  refine MemSpec.bind (typeConvCall (step := .oldToSearch (i + 1)) (src := bank74 j) (dst := 1)
    (Ssrc := Sb) (i := i) (rowIn := prow)
    (typeSteps_mem hi _ (by simp [typeSteps74])) (fun h ↦ by cases h) hp st vr vf
    (convSource_bank j (by decide)) (by unfold bankTable74 at bLo; omega) bHi plist
    (fun v hv ↦ ⟨(pfacts v hv).1, (pfacts v hv).2.1⟩) (fun v hv ↦ (pfacts v hv).2.2)
    c178 c182 c181 d238 (by decide) (by decide)
    (by simp only [stepIdx74]; omega) (by simp [RoundConversion.views, viewIdx74])
    (by simp only [RoundConversion.views, viewIdx74]; omega) rfl (by decide)) ?_
  rintro k₁ m₁ ⟨c1, ⟨ok1, out1, cn1, lr1, scr1, r1⟩, f₁, hk₁⟩
  have sub₁ := convW74_typeW n 1
  have st₁ := type74_static st f₁ sub₁
  have c178₁ : Holds m₁ 178 p := holds_of_same74 (type74_mid f₁ sub₁).2 c178 (by omega)
    (by omega) (by omega)
  have c182₁ : Holds m₁ 182 (i + 1) := holds_of_same74 (type74_mid f₁ sub₁).2 c182 (by omega)
    (by omega) (by omega)
  refine MemSpec.bind (grow74Step5Typed_spec rep Cpos C1pos lin T 1000 ctx L i p
    (viewOrder74 ctx j raw (.search (i + 1))) (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
    (convOut74 c1 (.oldToSearch (i + 1)) true) m₁ npos hi hp st₁ out1 cn1
    (fun v hv ↦ lr1 v hv) scr1 c178₁ c182₁ r1) ?_
  rintro k₂ m₂ ⟨q, qok, out2, st₂, f₂, hk₂⟩
  have sub₂ : ∀ a, (fun a ↦ a < 176 ∨ (cstackBase ≤ a ∧ a < seg n) ∨
      (regionBase n .sort ≤ a ∧ a < regionBase n .views) ∨
      (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 2 + seg n) ∨
      (regionBase n .query ≤ a ∧ a < segBase n 27)) a → frontW74 n a := fun a h ↦ by
    have e1 : regionBase n .sort = 7 * seg n := rfl
    have e2 : regionBase n .views = 8 * seg n := rfl
    have e3 : slotBase74 n 2 = 15 * seg n := rfl
    have e4 : regionBase n .query = 23 * seg n := rfl
    have e5 : segBase n 27 = 27 * seg n := rfl
    beta_reduce at h
    unfold cstackBase at h
    unfold frontW74
    omega
  have F₂ : FrameOn (frontW74 n) m m₂ :=
    (f₁.mono (convW74_front n 1 (by decide))).trans (f₂.mono sub₂)
  have T₂ : ∀ a, frontW74 n a → typeW74 n a := frontW74_typeW n
  have vr₂ := type74_viewsReady σ36.le vr (((type74_mid F₂ T₂).1).mono le_rfl (by
    have pv : regionBase n .piece = 11 * seg n := rfl
    have vv : regionBase n .views = 8 * seg n := rfl
    omega))
  have c178₂ : Holds m₂ 178 p := holds_of_same74 (type74_mid F₂ T₂).2 c178 (by omega)
    (by omega) (by omega)
  have c182₂ : Holds m₂ 182 (i + 1) := holds_of_same74 (type74_mid F₂ T₂).2 c182 (by omega)
    (by omega) (by omega)
  obtain ⟨-, -, -, -, dB₂⟩ := st₂.dirs.dir
  have d239 : Holds m₂ 239 (slotBase74 n 2) := dB₂ (.slot 2)
  have d240 : Holds m₂ 240 (slotBase74 n 3) := dB₂ (.slot 3)
  have canonS : ∀ v ∈ L.piece p, CanonicalRuns (if v ∈ L.bd then [] else q.out v) ∧
      ∀ x ∈ (if v ∈ L.bd then [] else q.out v), x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · simp only [hb, ↓reduceIte]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · simp only [hb, ↓reduceIte]
      obtain ⟨a, b, -⟩ := qok.rows v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨a, b⟩
  refine MemSpec.mono (typeConvCall (step := .searchToTyped (i + 1)) (src := .slot 2) (dst := 3)
    (Ssrc := slotBase74 n 2) (i := i) (rowIn := fun v ↦ if v ∈ L.bd then [] else q.out v)
    (typeSteps_mem hi _ (by simp [typeSteps74])) (fun h ↦ by cases h) hp st₂ vr₂ vf
    (convSource_slot _ (by decide) (by decide) (by decide)) le_rfl
    (Nat.add_le_add_left (type74_cells st₂ canonS) _) out2 canonS ?_ c178₂ c182₂ d239 d240
    (by decide) (by decide) (by simp only [stepIdx74]; omega)
    (by simp only [RoundConversion.views, viewIdx74]; omega)
    (by simp only [RoundConversion.views, viewIdx74]; omega) rfl (by decide)) ?_
  · intro v hv
    have hv' : v ∈ L.piece p \ L.bd := hv
    have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
    show LocalRuns _ _ (clipRow74 ctx L j p (.typed (i + 1)) v)
      (if v ∈ L.bd then [] else q.out v)
    simp only [hb, ↓reduceIte]
    rw [← q5TypedRow74_eq_clip]
    exact (qok.rows v hv').2.2
  rintro k₃ m₃ ⟨c2, out3, f₃, hk₃⟩
  have g : q5TypedGlue74 = 200 := rfl
  exact ⟨c1, c2, q, ok1, qok, out3, F₂.trans (f₃.mono (convW74_front n 3 (by decide))),
    by omega⟩

public theorem typePTA_spec {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds} {i : ℕ}
    {p : Fin L.count} {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hi : i < ctx.σ) (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L)
    (vr : ViewsReady74 ctx j raw m) (vf : ViewFacts74 ctx j raw) (c178 : Holds m 178 p)
    (c182 : Holds m 182 (i + 1))
    (clist : RowList74 m (slotBase74 n (cumSlot74 i)) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (crow v) ∧
      (∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw (.cumulative i)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative i) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec typePTA m fun k m' ↦ ∃ c : ConvRun74 ctx L p,
      (i = 0 → c = ConvRun74.empty) ∧
      (0 < i → TypeConvOut74 ctx L raw j (.previousToAuxiliary (i + 1)) p 5 c m') ∧
      FrameOn (convW74 n 5) m m' ∧ k ≤ c.cost + 600 := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  unfold typePTA
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := i + 1)
    c182) ?_
  intro k₀ m₀ h₀
  obtain ⟨hk₀, hm₀⟩ := h₀
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) = some (.word (BitVec.ofNat _ (i + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · refine MemSpec.iteCell_zero (by rw [h151]; rfl) ?_
    refine MemSpec.mono (skipStmt_spec _) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨ConvRun74.empty, fun _ ↦ rfl, fun h ↦ absurd h (by omega),
      f₀.mono fun a h ↦ ?_, by omega⟩
    beta_reduce at h
    unfold convW74
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    have sub₀ : ∀ x, (fun x ↦ x = 151) x → typeW74 n x := fun x h ↦ by
      beta_reduce at h
      unfold typeW74
      omega
    have st₀ := type74_static st f₀ sub₀
    have c182₀ : Holds m₀ 182 (a + 1 + 1) := holds_frame f₀ c182 (by omega) (by beta_reduce; omega)
    refine MemSpec.bind (typeCumSel_spec st₀ c182₀ (by omega)) ?_
    rintro k₁ m₁ ⟨h152, -, f₁, hk₁⟩
    have f01 : FrameOn (fun x ↦ 151 ≤ x ∧ x ≤ 156) m m₁ :=
      (f₀.mono fun x h ↦ by beta_reduce at h ⊢; omega).trans f₁
    have sub₁ : ∀ x, (fun x ↦ 151 ≤ x ∧ x ≤ 156) x → typeW74 n x := fun x h ↦ by
      beta_reduce at h
      unfold typeW74
      omega
    have st₁ := type74_static st f01 sub₁
    have vr₁ := type74_viewsReady σ36.le vr (((type74_mid f01 sub₁).1).mono le_rfl (by
      have pv : regionBase n .piece = 11 * seg n := rfl
      have vv : regionBase n .views = 8 * seg n := rfl
      omega))
    have canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
        ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card := by
      intro v hv
      by_cases hb : v ∈ L.bd
      · rw [cbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
        exact ⟨by simp [CanonicalRuns], by simp⟩
      · obtain ⟨c1, c2, -⟩ := cfacts v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
        exact ⟨c1, c2⟩
    have cells := type74_cells st canon
    have cb := cumSlot74_base n (a + 1)
    have clist₁ := rowList_frame f01 clist fun x l u h ↦ by beta_reduce at h; omega
    have c178₁ : Holds m₁ 178 p := holds_frame f01 c178 (by omega) (by beta_reduce; omega)
    have c182₁ : Holds m₁ 182 (a + 1 + 1) :=
      holds_frame f01 c182 (by omega) (by beta_reduce; omega)
    obtain ⟨-, -, -, -, dB₁⟩ := st₁.dirs.dir
    have d242 : Holds m₁ 242 (slotBase74 n 5) := dB₁ (.slot 5)
    have role := cumSlot74_role (a + 1)
    have five : ((5 : Fin 10) : ℕ) = 5 := rfl
    refine MemSpec.mono (typeConvCall (step := .previousToAuxiliary (a + 1 + 1))
      (src := .slot (cumSlot74 (a + 1))) (dst := 5) (Ssrc := slotBase74 n (cumSlot74 (a + 1)))
      (i := a + 1) (rowIn := crow)
      (typeSteps_mem hi _ (by simp [typeSteps74]))
      (fun h ↦ by injection h with h; omega) hp st₁ vr₁ vf
      (convSource_slot _ (by decide) (by omega) (by rw [five]; omega))
      le_rfl (Nat.add_le_add_left cells _) clist₁ canon ?_ c178₁ c182₁ h152 d242
      (by decide) (by decide) (by simp only [stepIdx74]; omega)
      (by rw [views_pTA]; simp only [viewIdx74]; omega)
      (by simp only [RoundConversion.views, viewIdx74]; omega) rfl (by decide)) ?_
    · intro v hv
      rw [views_pTA, movedRow74_pTA]
      exact (cfacts v hv).2.2
    rintro k₂ m₂ ⟨c, out, f₂, hk₂⟩
    refine ⟨c, fun h ↦ absurd h (by omega), fun _ ↦ out, ?_, by omega⟩
    refine (f01.mono fun x h ↦ ?_).trans f₂
    beta_reduce at h
    unfold convW74
    omega

public theorem typeUnion_spec {ctx : Section74Context n} {L : StaticData74 n} {j : ℕ} {i : ℕ}
    {p : Fin L.count} {ord : Fin n ≃ Fin n} {a b : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (hp : p ∈ largePieces74 ctx L) (st : Static74 m ctx L) (c178 : Holds m 178 p)
    (c182 : Holds m 182 (i + 1)) (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (listB : RowList74 m (slotBase74 n 6) (L.pieceRows74 p b))
    (hB : ∀ v ∈ L.piece p, CanonicalRuns (b v) ∧
      ∀ x ∈ b v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lrB : ∀ v ∈ L.piece p \ L.bd,
      LocalRuns ord (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed (i + 1)) v) (b v))
    (listA : 0 < i → RowList74 m (slotBase74 n 5) (L.pieceRows74 p a))
    (hA : 0 < i → ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (a v) ∧
      (∀ x ∈ a v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns ord (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative i) v) (a v))
    (hi : i < 256) :
    MemSpec typeUnion m fun k m' ↦ ∃ (ks : Fin 10) (unionCost : Fin n → ℕ)
      (u : Fin n → List (ℕ × ℕ)),
      (ks = 6 ∨ ks = 7) ∧ Holds m' 157 (slotBase74 n ks) ∧
      RowList74 m' (slotBase74 n ks) (L.pieceRows74 p u) ∧
      (∀ v ∈ L.piece p, CanonicalRuns (u v) ∧ ∀ x ∈ u v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      (∀ v ∈ L.piece p \ L.bd, unionCost v ≤ 1000 * ((a v).length + (b v).length + 1) ∧
        LocalRuns ord (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative (i + 1)) v)
          (u v)) ∧
      FrameOn (fun x ↦ x < 176 ∨ (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
        (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) m m' ∧
      k ≤ ∑ v ∈ L.piece p \ L.bd, unionCost v + 1000 * ((L.piece p).card + 1) + 30 := by
  have hbig := word_big n
  have low := low_le_seg n
  have s5 : slotBase74 n 5 = 18 * seg n := rfl
  have s6 : slotBase74 n 6 = 19 * seg n := rfl
  have s7 : slotBase74 n 7 = 20 * seg n := rfl
  have lg : regionBase n .leg = 12 * seg n := rfl
  unfold typeUnion
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1) (a := i + 1)
    c182) ?_
  intro k₀ m₀ h₀
  obtain ⟨hk₀, hm₀⟩ := h₀
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) = some (.word (BitVec.ofNat _ (i + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  have sub₀ : ∀ x, (fun x ↦ x = 151) x → typeW74 n x := fun x h ↦ by
    beta_reduce at h
    unfold typeW74
    omega
  have st₀ := type74_static st f₀ sub₀
  have listB₀ := rowList_frame f₀ listB fun x l u h ↦ by beta_reduce at h; omega
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · refine MemSpec.iteCell_zero (by rw [h151]; rfl) ?_
    obtain ⟨-, -, -, -, dB₀⟩ := st₀.dirs.dir
    have d243 : Holds m₀ 243 (slotBase74 n 6) := dB₀ (.slot 6)
    refine MemSpec.mono (copyWordCell_spec (src := 243) (dst := 157) d243) ?_
    rintro k m' ⟨rfl, hm'⟩
    have f₁ := frame_single hm' (by omega)
    refine ⟨6, fun _ ↦ 0, b, Or.inl rfl, by rw [hm']; cell_read [Holds],
      rowList_frame f₁ listB₀ fun x l u h ↦ by beta_reduce at h; omega, hB,
      fun v hv ↦ ⟨Nat.zero_le _, ?_⟩, ?_, ?_⟩
    · rw [clipRow74_cum_one]
      exact lrB v hv
    · refine (f₀.mono fun x h ↦ ?_).trans (f₁.mono fun x h ↦ ?_)
      · beta_reduce at h ⊢
        omega
      · beta_reduce at h ⊢
        omega
    · simp only [Finset.sum_const_zero]
      omega
  · refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    have listA₀ := rowList_frame f₀ (listA hpos) fun x l u h ↦ by beta_reduce at h; omega
    have c178₀ : Holds m₀ 178 p := holds_frame f₀ c178 (by omega) (by beta_reduce; omega)
    have c175₀ : Holds m₀ convRCell74 (pieceGround74 ctx L p).card :=
      holds_frame f₀ c175 (by unfold convRCell74; omega) (by beta_reduce; unfold convRCell74; omega)
    refine MemSpec.bind (step11Union74_spec ctx L p ord a b
      (fun v ↦ clipRow74 ctx L j p (.cumulative i) v)
      (fun v ↦ clipRow74 ctx L j p (.typed (i + 1)) v) m₀ hp st₀ listA₀ listB₀ (hA hpos)
      (fun v hv ↦ ⟨(hB v (Finset.mem_sdiff.mp hv).1).1, (hB v (Finset.mem_sdiff.mp hv).1).2,
        lrB v hv⟩) c178₀ c175₀) ?_
    rintro k₂ m₂ ⟨uc, u, hu, hbd, ulist, st₂, f₂, hk₂⟩
    obtain ⟨-, -, -, -, dB₂⟩ := st₂.dirs.dir
    have d244 : Holds m₂ 244 (slotBase74 n 7) := dB₂ (.slot 7)
    refine MemSpec.mono (copyWordCell_spec (src := 244) (dst := 157) d244) ?_
    rintro k₃ m₃ ⟨rfl, hm₃⟩
    have f₃ := frame_single hm₃ (by omega)
    refine ⟨7, uc, u, Or.inr rfl, by rw [hm₃]; cell_read [Holds],
      rowList_frame f₃ ulist fun x l u h ↦ by beta_reduce at h; omega, ?_, ?_, ?_, ?_⟩
    · intro v hv
      by_cases hb : v ∈ L.bd
      · rw [hbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
        exact ⟨by simp [CanonicalRuns], by simp⟩
      · obtain ⟨-, c1, c2, -⟩ := hu v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
        exact ⟨c1, c2⟩
    · intro v hv
      obtain ⟨hc, -, -, hl⟩ := hu v hv
      refine ⟨hc, ?_⟩
      rw [clipRow74_cum_succ]
      exact hl
    · refine ((f₀.mono fun x h ↦ ?_).trans f₂).trans (f₃.mono fun x h ↦ ?_)
      · beta_reduce at h ⊢
        omega
      · beta_reduce at h ⊢
        omega
    · omega

public theorem typeATC_spec {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds} {i : ℕ}
    {p : Fin L.count} {ks : Fin 10} {u : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (hks : ks = 6 ∨ ks = 7) (hi : i < ctx.σ) (hp : p ∈ largePieces74 ctx L)
    (st : Static74 m ctx L) (vr : ViewsReady74 ctx j raw m) (vf : ViewFacts74 ctx j raw)
    (c178 : Holds m 178 p) (c182 : Holds m 182 (i + 1)) (c157 : Holds m 157 (slotBase74 n ks))
    (ulist : RowList74 m (slotBase74 n ks) (L.pieceRows74 p u))
    (ucanon : ∀ v ∈ L.piece p, CanonicalRuns (u v) ∧
      ∀ x ∈ u v, x.2 ≤ (pieceGround74 ctx L p).card)
    (ulr : ∀ v ∈ L.piece p \ L.bd, LocalRuns (viewOrder74 ctx j raw (.auxiliary (i + 1)))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative (i + 1)) v) (u v)) :
    MemSpec typeATC m fun k m' ↦ ∃ c : ConvRun74 ctx L p,
      TypeConvOut74 ctx L raw j (.auxiliaryToCumulative (i + 1)) p (cumSlot74 (i + 1)) c m' ∧
      FrameOn (convW74 n (cumSlot74 (i + 1))) m m' ∧ k ≤ c.cost + 600 := by
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  have hks' : ks.val = 6 ∨ ks.val = 7 := by rcases hks with rfl | rfl <;> decide
  have role := cumSlot74_role (i + 1)
  have p0 : slotBase74 n 0 + seg n ≤ slotBase74 n ks :=
    slotBase74_lt n (Fin.lt_def.mpr (by show 0 < ks.val; omega))
  have s0 : slotBase74 n 0 = 13 * seg n := rfl
  unfold typeATC
  refine MemSpec.bind (typeCumSel_spec st c182 (by omega)) ?_
  rintro k₁ m₁ ⟨-, h153, f₁, hk₁⟩
  have sub₁ : ∀ x, (fun x ↦ 151 ≤ x ∧ x ≤ 156) x → typeW74 n x := fun x h ↦ by
    beta_reduce at h
    unfold typeW74
    omega
  have st₁ := type74_static st f₁ sub₁
  have vr₁ := type74_viewsReady σ36.le vr (((type74_mid f₁ sub₁).1).mono le_rfl (by
    have pv : regionBase n .piece = 11 * seg n := rfl
    have vv : regionBase n .views = 8 * seg n := rfl
    omega))
  have ulist₁ := rowList_frame f₁ ulist fun x l u h ↦ by beta_reduce at h; omega
  have c178₁ : Holds m₁ 178 p := holds_frame f₁ c178 (by omega) (by beta_reduce; omega)
  have c182₁ : Holds m₁ 182 (i + 1) := holds_frame f₁ c182 (by omega) (by beta_reduce; omega)
  have c157₁ : Holds m₁ 157 (slotBase74 n ks) :=
    holds_frame f₁ c157 (by omega) (by beta_reduce; omega)
  refine MemSpec.mono (typeConvCall (step := .auxiliaryToCumulative (i + 1)) (src := .slot ks)
    (dst := cumSlot74 (i + 1)) (Ssrc := slotBase74 n ks) (i := i) (rowIn := u)
    (typeSteps_mem hi _ (by simp [typeSteps74])) (fun h ↦ by cases h) hp st₁ vr₁ vf
    (convSource_slot _ (by omega) (by omega) (by omega))
    le_rfl (Nat.add_le_add_left (type74_cells st ucanon) _) ulist₁ ucanon (fun v hv ↦ ulr v hv)
    c178₁ c182₁ c157₁ h153 (by decide) (by decide) (by simp only [stepIdx74]; omega)
    (by simp only [RoundConversion.views, viewIdx74]; omega)
    (by simp only [RoundConversion.views, viewIdx74]; omega) rfl (by decide)) ?_
  rintro k₂ m₂ ⟨c, out, f₂, hk₂⟩
  refine ⟨c, out, (f₁.mono fun x h ↦ ?_).trans f₂, by omega⟩
  beta_reduce at h
  unfold convW74
  omega

end stages

#print axioms typeFront_spec
#print axioms typePTA_spec
#print axioms typeUnion_spec
#print axioms typeATC_spec

section main
variable {n : ℕ}

public theorem round74Type_spec {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) (T : ℕ → ℕ) :
    Round74TypeSpec round74Type (fun n ↦ queryConsts74 T C C1 ε n 1000) 1000 5000 := by
  unfold Round74TypeSpec
  intro n ctx L raw j i p Sb prow crow m npos hi hp st vr vf bLo bHi plist pfacts clist cfacts
    cbd c178 c182 c181
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := st.sigma_eq
  have bw := bank74_window n j
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have pv : regionBase n .piece = 11 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece := by
    unfold bankTable74 at bLo
    omega
  have base0 : TypeBase74 ctx L raw j i p Sb prow m := by
    unfold TypeBase74
    exact ⟨st, vr, plist, c178, c182, c181⟩
  have canonC : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [cbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · obtain ⟨c1, c2, -⟩ := cfacts v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c1, c2⟩
  have cellsC := type74_cells st canonC
  have cbC := cumSlot74_base n i
  unfold round74Type

  refine MemSpec.bind (typeFront_spec rep Cpos C1pos lin T npos hi hp st vr vf bLo bHi plist
    pfacts c178 c182 c181) ?_
  rintro k₁ m₁ ⟨c1, c2, q, ok1, qok, ⟨ok2, out2, cn2, lr2, -, -⟩, f₁, hk₁⟩
  have base1 := base0.frame hSb f₁ (frontW74_typeW n)
  obtain ⟨st₁, vr₁, -, c178₁, c182₁, -⟩ := id base1
  have clist₁ := rowList_frame f₁ clist fun a l u h ↦ by unfold frontW74 at h; omega

  refine MemSpec.bind (typePTA_spec hi hp st₁ vr₁ vf c178₁ c182₁ clist₁ cfacts cbd) ?_
  rintro k₂ m₂ ⟨c3, e3, out3, f₂, hk₂⟩
  have base2 := base1.frame hSb f₂ (convW74_typeW n 5)
  obtain ⟨st₂, vr₂, -, c178₂, c182₂, -⟩ := id base2
  have out2₂ := rowList_frame f₂ out2
    (convW74_off (k := 5) (k' := 3) (by decide) (by decide) (type74_cells st₁ cn2))
  obtain ⟨-, -, -, -, dB₂⟩ := st₂.dirs.dir
  have d240 : Holds m₂ 240 (slotBase74 n 3) := dB₂ (.slot 3)
  have d243 : Holds m₂ 243 (slotBase74 n 6) := dB₂ (.slot 6)

  refine MemSpec.bind (typeConvCall (step := .typedToAuxiliary (i + 1)) (src := .slot 3)
    (dst := 6) (Ssrc := slotBase74 n 3) (i := i)
    (rowIn := convOut74 c2 (.searchToTyped (i + 1)) true)
    (typeSteps_mem hi _ (by simp [typeSteps74])) (fun h ↦ by cases h) hp st₂ vr₂ vf
    (convSource_slot _ (by decide) (by decide) (by decide)) le_rfl
    (Nat.add_le_add_left (type74_cells st₂ cn2) _) out2₂ cn2 (fun v hv ↦ lr2 v hv) c178₂ c182₂
    d240 d243 (by decide) (by decide) (by simp only [stepIdx74]; omega)
    (by simp only [RoundConversion.views, viewIdx74]; omega)
    (by simp only [RoundConversion.views, viewIdx74]; omega) rfl (by decide)) ?_
  rintro k₃ m₃ ⟨c4, ⟨ok4, out4, cn4, lr4, -, r4⟩, f₃, hk₃⟩
  have base3 := base2.frame hSb f₃ (convW74_typeW n 6)
  obtain ⟨st₃, vr₃, -, c178₃, c182₃, -⟩ := id base3
  have listA₃ : 0 < i → RowList74 m₃ (slotBase74 n 5)
      (L.pieceRows74 p (convOut74 c3 (.previousToAuxiliary (i + 1)) true)) := fun h ↦ by
    obtain ⟨-, l3, cn3, -, -, -⟩ := out3 h
    exact rowList_frame f₃ l3
      (convW74_off (k := 6) (k' := 5) (by decide) (by decide) (type74_cells st₂ cn3))
  have hA : 0 < i → ∀ v ∈ L.piece p \ L.bd,
      CanonicalRuns (convOut74 c3 (.previousToAuxiliary (i + 1)) true v) ∧
      (∀ x ∈ convOut74 c3 (.previousToAuxiliary (i + 1)) true v,
        x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (viewOrder74 ctx j raw (.auxiliary (i + 1))) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative i) v)
        (convOut74 c3 (.previousToAuxiliary (i + 1)) true v) := fun h v hv ↦ by
    obtain ⟨-, -, cn3, lr3, -, -⟩ := out3 h
    have l := lr3 v hv
    rw [movedRow74_pTA] at l
    exact ⟨(cn3 v (Finset.mem_sdiff.mp hv).1).1, (cn3 v (Finset.mem_sdiff.mp hv).1).2, l⟩

  refine MemSpec.bind (typeUnion_spec (j := j) (ord := viewOrder74 ctx j raw (.auxiliary (i + 1)))
    (a := convOut74 c3 (.previousToAuxiliary (i + 1)) true)
    (b := convOut74 c4 (.typedToAuxiliary (i + 1)) true) hp st₃ c178₃ c182₃ r4 out4 cn4
    (fun v hv ↦ lr4 v hv) listA₃ hA (by omega)) ?_
  rintro k₄ m₄ ⟨ks, uc, u, hks, c157, ulist, ucanon, uprop, f₄, hk₄⟩
  have sub₄ : ∀ a, (fun x ↦ x < 176 ∨ (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
      (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) a → typeW74 n a := fun a h ↦ by
    have lg : regionBase n .leg = 12 * seg n := rfl
    have s7 : slotBase74 n 7 = 20 * seg n := rfl
    beta_reduce at h
    unfold typeW74
    omega
  have base4 := base3.frame hSb f₄ sub₄
  obtain ⟨st₄, vr₄, -, c178₄, c182₄, -⟩ := id base4

  refine MemSpec.mono (typeATC_spec hks hi hp st₄ vr₄ vf c178₄ c182₄ c157 ulist ucanon
    (fun v hv ↦ (uprop v hv).2)) ?_
  rintro k₅ m₅ ⟨c5, ⟨ok5, out5, cn5, lr5, -, -⟩, f₅, hk₅⟩
  have base5 := base4.frame hSb f₅ (convW74_typeW n _)
  obtain ⟨st₅, vr₅, plist₅, -, -, -⟩ := id base5
  have FT : FrameOn (typeW74 n) m m₅ :=
    ((((f₁.mono (frontW74_typeW n)).trans (f₂.mono (convW74_typeW n 5))).trans
      (f₃.mono (convW74_typeW n 6))).trans (f₄.mono sub₄)).trans (f₅.mono (convW74_typeW n _))
  refine ⟨typeConvPick c1 c2 c3 c4 c5, q, uc, ?_, e3, qok, fun v hv ↦ (uprop v hv).1, out5,
    fun v hv ↦ lr5 v hv, cn5,
    fun v hv ↦ convOut74_interior_bd c5 rfl true (Finset.mem_inter.mp hv).2,
    plist₅, st₅, vr₅, ?_, ?_⟩
  · intro step hs hne
    simp only [typeSteps74, List.mem_cons, List.mem_nil_iff, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ok1
    · exact ok2
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · exact (hne (by rw [h0])).elim
      · exact (out3 hpos).1
    · exact ok4
    · exact ok5
  · refine FT.mono fun a h ↦ ?_
    have r1 : regionBase n .sort = 7 * seg n := rfl
    have r2 : segBase n 27 = 27 * seg n := rfl
    unfold typeW74 at h
    beta_reduce
    unfold ctl74ConvStep ctl74ConvClass cstackBase
    omega
  · simp only [typeSteps74, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      typeConvPick]
    omega

public theorem round74Type_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ T : ℕ → ℕ,
      Round74TypeSpec round74Type (fun n ↦ queryConsts74 T C C1 ε n 1000) 1000 5000 := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T ↦ round74Type_spec rep Cpos.le C1pos lin T⟩

end main

#print axioms round74Type_spec
#print axioms round74Type_constants

end BaselineAudit
