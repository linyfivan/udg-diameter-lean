module

public import BeyondImp037TypeRestAudit
public import BeyondImp037ConvRelocAudit
public import BeyondImp038DenseCallSpecAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038FullSave

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch
  BeyondImp037Loop BeyondImp037CallFam BeyondImp037TypeRest BeyondImp037ConvReloc
  BeyondImp038DenseCharge BeyondImp038DenseCallSpec BeyondImp033Bridge

section Progs

@[expose] public def saveCtl38 : Stmt :=
  .seq (addConstCell 51 193 1) (.seq (bumpCell 58 227 51 8) (.seq (addConstCell 58 58 16)
  (.seq (bumpCell 59 58 178 1) (.seq (derefWordCell 59 0 437)
  (.seq (copyWordCell 244 438) (copyWordCell 238 436))))))

@[expose] public def save38 : Stmt := .seq saveCtl38 (relocateRows37 439 437 438 436)

@[expose] public def hLoop38 (bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq save38 (.seq svCtl36 (.seq acc36Init (.seq sCand37 (.seq ldG36
    (.seq (whileCell 183 (body37 bfs (symPar33 (.auxiliary t)))) (.seq acc36Export rsCtl36))))))

@[expose] public def ty38Rest (bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq ty33Cls (.seq ty37Conv2 (.seq (hLoop38 bfs t) stitch33))

public theorem fullSaveProgs_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    hLoop37 bfs t = hLoopWith save37 bt37Calls bfs t ∧
    hLoop38 bfs t = hLoopWith save38 bt37Calls bfs t ∧
    ty38Rest bfs t = restWith ty37Conv2 (hLoop38 bfs t) :=
  ⟨rfl, rfl, rfl⟩

end Progs

section Frame

variable {n : ℕ}

@[expose] public def save38W (n a : ℕ) : Prop :=
  a = 51 ∨ a = 58 ∨ a = 59 ∨ (436 ≤ a ∧ a < 443) ∨
    (slotBase74 n 1 ≤ a ∧ a < slotBase74 n 1 + seg n)

public theorem save38W_ty31CW (n a : ℕ) (h : save38W n a) : ty31CW n 1 a := by
  unfold save38W at h
  unfold ty31CW conv31Writes cstackBase
  left
  rcases h with h | h | h | h | h
  · left; omega
  · left; omega
  · left; omega
  · right; left; omega
  · right; right; right; left; exact h

public theorem save38W_low (n a : ℕ) (h : save38W n a) :
    a < segBase n 32 ∧ (a < 175 ∨ 256 ≤ a) := by
  obtain ⟨a1, b1, -⟩ := reloc37_addr (n := n) 1 (Sout := segBase n 32) le_rfl
  unfold save38W at h
  omega

@[expose] public def save38Cost (L : StaticData74 n) (p : Fin L.count)
    (row : Fin n → List (ℕ × ℕ)) : ℕ :=
  36 * ((L.piece p).card + 1) + 50 * glTot (posRow36 L p row) (L.piece p).card + 115

public theorem save38Cost_eq {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) :
    save38Cost L p row = 36 * ((L.piece p).card + 1) + 50 * ∑ v ∈ L.piece p, (row v).length +
      115 := by
  unfold save38Cost
  rw [glTot_posRow36 hv]

public theorem save38Cost_le_linear {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) :
    save38Cost L p row ≤ 36 * n + 50 * ∑ v ∈ L.piece p, (row v).length + 151 := by
  rw [save38Cost_eq hv]
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  omega

public theorem save38Cost_sum_le (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : ℕ) {Δ : ℕ} (hv : L.Valid ctx.point Δ) (Ps : Finset (Fin L.count))
    (rowA : Fin ctx.σ → Fin L.count → Fin n → List (ℕ × ℕ))
    (h : ∀ t ∈ posTypes38 ctx, ∀ p ∈ Ps, ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative (t : ℕ)) v) (rowA t p v) ∨ rowA t p v = []) :
    ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, save38Cost L p (rowA t p) ≤
      50 * ∑ t, runsCumulative33 ctx j u t + ctx.σ * (36 * n + 151 * Ps.card) := by
  have base := saveCost38_le ctx L u j hv Ps rowA h
  have e : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, save38Cost L p (rowA t p) =
      ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps,
        (36 * ((L.piece p).card + 1) + 50 * glTot (posRow36 L p (rowA t p)) (L.piece p).card +
          55) + (posTypes38 ctx).card * (Ps.card * 60) := by
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    unfold save38Cost
    simp only [smul_eq_mul, mul_one]
  have hc : (posTypes38 ctx).card * (Ps.card * 60) ≤ ctx.σ * (Ps.card * 60) :=
    Nat.mul_le_mul_right _ (card_posTypes38_le ctx)
  have e2 : ctx.σ * (36 * n + 151 * Ps.card) =
      ctx.σ * (36 * n + 91 * Ps.card) + ctx.σ * (Ps.card * 60) := by ring
  omega

end Frame

section Save

variable {n : ℕ}

public theorem saveCtl38_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (c178 : Holds m 178 p) :
    MemSpec saveCtl38 m fun k m' ↦
      Holds m' 437 (L.piece p).card ∧ Holds m' 438 (slotBase74 n 7) ∧
      Holds m' 436 (slotBase74 n 1) ∧
      FrameOn (fun a ↦ a = 51 ∨ a = 58 ∨ a = 59 ∨ (436 ≤ a ∧ a ≤ 438)) m m' ∧ k ≤ 60 := by
  obtain ⟨sd1, sd2, -⟩ := ss31_sd_facts n
  have hb := word_big n
  have LF := (lay36_facts n).2.2.2.2.2.2.2.2.2
  obtain ⟨cN, -, -⟩ := st.sizes
  have hp := p.isLt
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have hK := st.pSize p
  have e8 : regionBase n .staticData + stVec n 8 + p =
      regionBase n .staticData + 8 * (n + 1) + 16 + p := by unfold stVec; ring
  have s13 : stVec n 8 + p ≤ stVec n 13 + n := by unfold stVec; omega
  have sd2' := sd2
  unfold stVec at sd2'
  rw [e8] at hK
  unfold Holds at dN dS hK c178 d244 d238
  unfold saveCtl38
  mstep addConstCell_spec (dst := 51) (k := 1) dN
  mstep bumpCell_spec (mult := 8) (dst := 58) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 58) (k := 16) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 59) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (dst := 437) (by cell_read)
    (by unfold stVec at s13; cell_read)
  mstep copyWordCell_spec (dst := 438) (by cell_read)
  mlast copyWordCell_spec (dst := 436) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by vr_frame,
    by omega⟩

set_option maxHeartbeats 400000 in

public theorem save38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m) :
    MemSpec save38 m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crowP rowB m' ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p crowP) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crowP) ∧
      FrameOn (save38W n) m m' ∧
      k ≤ save38Cost L p crowP := by
  have K := pre.cur.keep
  have st := K.static
  have Fa := lay33_facts n
  have hbig := word_big n
  have S := ty33_slots n
  have cells7 := type74_cells st pre.canon7
  have cells2 := type74_cells st pre.canon2
  obtain ⟨a1, b1, -⟩ := reloc37_addr (n := n) 1 (Sout := segBase n 32) le_rfl
  obtain ⟨a7, b7, -⟩ := reloc37_addr (n := n) 7 (Sout := segBase n 32) le_rfl
  have e1 : slotBase74 n 1 = 14 * seg n := rfl
  have e7 : slotBase74 n 7 = 20 * seg n := rfl
  have h17 : slotBase74 n 1 ≤ slotBase74 n 7 := by omega
  unfold save38
  refine MemSpec.bind (saveCtl38_spec st pre.c178) ?_
  rintro k₁ m₁ ⟨cM, cS, cD, F₁, hk₁⟩
  have l7₁ : RowList74 m₁ (slotBase74 n 7) (glRows (posRow36 L p crowP) (L.piece p).card) := by
    rw [← pieceRows74_eq_glRows]
    exact rowList_frame F₁ pre.l7 fun a l _ w ↦ by omega
  refine MemSpec.mono (relocateRows37_frameOn (C := 439) (aM := 437) (aS := 438) (aD := 436)
    l7₁ h17 (by omega) (by omega) (by omega) (by omega) cM cS cD) ?_
  rintro k₂ m₂ ⟨l1₂, F₂, hk₂⟩
  have cl : rowListCells (glRows (posRow36 L p crowP) (L.piece p).card) ≤ seg n := by
    rw [← pieceRows74_eq_glRows]; exact cells7
  have F : FrameOn (save38W n) m m₂ :=
    (F₁.mono fun a h ↦ by unfold save38W; omega).trans (F₂.mono fun a h ↦ by
      unfold relocW37 at h; unfold save38W; omega)
  have F' : FrameOn (ty31CW n 1) m m₂ := F.mono (save38W_ty31CW n)
  have W : ∀ a, ty31CW n 1 a → type31Writes n a := ty31CW_type n 1
  have K' := keep37_low K F (fun a h ↦ Or.inl (W a (save38W_ty31CW n a h)))
    (fun a h ↦ Or.inl (save38W_low n a h).1)
  have cur' := cur37_type33_frame hbfs pre.cur (F'.mono fun a h ↦ Or.inl (W a h)) K'.static
    K'.posClean
  have l1 : RowList74 m₂ (slotBase74 n 1) (L.pieceRows74 p crowP) := by
    rw [pieceRows74_eq_glRows]; exact l1₂
  refine ⟨⟨cur', cell_keep_t31 F' W (a := 176) (by omega) (by omega) (by omega) pre.jc,
    cell_keep_t31 F' W (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
      (by unfold ctl74Piece; omega) pre.c178,
    cell_keep_t31 F' W (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
      (by unfold ctl74Item; omega) pre.c182,
    slotWords33_staged_keep pre.stS (Or.inr rfl) F' fun a h ↦ Or.inl (W a h),
    routeWords33_type31 pre.words (by omega) (by omega) (F'.mono W), l1, pre.canon7, pre.lr7,
    rowList_frame F' pre.l2 (ty31CW_off (by decide) cells2), pre.canon2, pre.lr2⟩,
    l1, rowList_frame F' pre.l7 (ty31CW_off (by decide) cells7), F, ?_⟩
  unfold save38Cost
  omega

end Save

section Sources

variable {n : ℕ}

public theorem denseSources38_of_ty {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {sr : ℕ} {crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n}
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) :
    DenseSources38 ctx L u j t p crow (fun v ↦ if v ∈ L.bd then [] else q.out v) := by
  refine ⟨cfacts, fun v hv ↦ ?_⟩
  have hv' := Finset.mem_sdiff.mp hv
  have c := ty33_canonQ qok v hv'.1
  simp only [hv'.2, ↓reduceIte] at c ⊢
  exact ⟨c.1, c.2, BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv⟩

public theorem save38_rows_ok {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow : Fin n → List (ℕ × ℕ)}
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    ∀ v ∈ L.piece p, RunsOk31 (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative (t : ℕ)) v) (crow v) ∨ crow v = [] := by
  intro v hv
  by_cases hb : v ∈ L.bd
  · exact Or.inr (cbd v (Finset.mem_inter.mpr ⟨hv, hb⟩))
  · exact Or.inl (cfacts v (Finset.mem_sdiff.mpr ⟨hv, hb⟩))

public theorem save38_sources_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {sr : ℕ}
    {crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (cur : Cur37 Ready ctx L padS u j m) (jc : Holds m 176 (j : ℕ))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec save38 m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow (fun v ↦ if v ∈ L.bd then [] else q.out v) m' ∧
      DenseSources38 ctx L u j t p crow (fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p crow) ∧
      FrameOn (save38W n) m m' ∧ k ≤ save38Cost L p crow := by
  refine MemSpec.mono (save38_spec hbfs
    (savePre37_of_ty35 cur jc c178 c182 sS words qok l2 l7 cfacts cbd)) ?_
  rintro k m' ⟨pre', l1, -, F, hk⟩
  exact ⟨pre', denseSources38_of_ty qok cfacts, l1, F, hk⟩

end Sources

section Main

variable {n : ℕ}

@[expose] public noncomputable def hLoop38Cost (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crowP : Fin n → List (ℕ × ℕ)) : ℕ :=
  save38Cost L p crowP +
    50 + (30 * (L.piece p).card + 78) + spCost37 ctx L Ps padS padD u j t p + 120 +
    (∑ y ∈ Finset.range (L.pieceGrpCount p),
      (100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + y)) + 3) +
    (50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
      101 * (L.piece p).card + 75) + 70

set_option maxHeartbeats 400000 in

public theorem hLoop38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x₂ x₃ : ℕ}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m)
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (c181 : Holds m 181 x₂) (c183 : Holds m 183 x₃)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (hLoop38 bfs t) m fun k m' ↦
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p
        (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) ∧
      (∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      BatchPre37 Ready ctx L padS u j t p crowP rowB m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Holds m' 181 x₂ ∧ Holds m' 183 x₃ ∧
      Holds m' ctl31Leg (lay33Route n) ∧
      FrameOn (type36PortWrites n) m m' ∧
      k ≤ hLoop38Cost T ctx L Ps padS padD u j t p crowP := by
  have st₀ := pre.cur.keep.static
  have hv := st₀.valid
  have hbig := word_big n
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have big := LF.2.2.2.2.2.2.2.2.2.2
  have eS := (sv36_eq n).1
  obtain ⟨e8, e9, eB, quad, low, fit, eS'⟩ := acc36_lay n
  have hHP : routeSet33 ctx L j ((t : ℕ) + 1) p .h ⊆ L.piece p := routeSet33_sub ctx L j _ p _
  have svOff : ∀ (W : ℕ → Prop), (∀ a, W a → batch36Writes n a ∨ acc36W n a ∨ ty31CW n 1 a ∨
      a < 256) → ∀ q, q < 3 → ¬ W (sv36 n + q) := fun W hW q hq w ↦
    sv36_off n _ (hW _ w) ⟨by omega, by omega⟩
  unfold hLoop38

  refine MemSpec.bind (save38_spec hbfs pre) ?_
  rintro k₁ m₁ ⟨pre₁, -, -, F₁', hk₁⟩
  have F₁ : FrameOn (ty31CW n 1) m m₁ := F₁'.mono (save38W_ty31CW n)
  have g175 : Holds m₁ 175 (pieceGround74 ctx L p).card :=
    holds_frame F₁' c175 (by omega) fun w ↦ by have := save38W_low n _ w; omega
  have W₁ : ∀ a, ty31CW n 1 a → type31Writes n a := fun a h ↦ ty31CW_type n 1 a h
  have c181₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c181
  have c183₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c183

  refine MemSpec.bind (svCtl36_spec pre₁.cur.keep.dir pre₁.cur.keep.static.dirs.dir.1 g175
    c181₁ c183₁) ?_
  rintro k₂ m₂ ⟨s₁, s₂, s₃, F₂, hk₂⟩
  have pre₂ := batchPre37_misc hbfs pre₁ F₂ fun a h ↦ by
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr h)

  refine MemSpec.bind (acc36Init_spec pre₂.cur.keep.static p pre₂.c178) ?_
  rintro k₃ m₃ ⟨acc₃, -, -, F₃, hk₃⟩
  have pre₃ := batchPre37_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
  have o₃ := svOff (acc36W9 n) fun a h ↦ Or.inr (Or.inl (Or.inl h))
  have s₁₃ := holds_frame F₃ s₁ (by omega) (by simpa using o₃ 0 (by omega))
  have s₂₃ := holds_frame F₃ s₂ (by omega) (o₃ 1 (by omega))
  have s₃₃ := holds_frame F₃ s₃ (by omega) (o₃ 2 (by omega))
  have acc₃' : AccAt36 m₃ (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 ∅ (cumRows36 ctx L u j t p))) (acc36Start n (L.piece p).card) := by
    rw [posRow36_restr_empty]; exact acc₃

  refine MemSpec.bind (sCand37_spec (Ps := Ps) (padD := padD) hbfs pre₃ acc₃'
    (cap36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none)) hp ht hΔ) ?_
  rintro k₄ m₄ ⟨pre₄, acc₄, F₄, recS, hk₄⟩
  rw [Finset.empty_union, ← done36_zero hv (j : ℕ) ((t : ℕ) + 1) p] at acc₄
  have o₄ := svOff (fun a ↦ batch36Writes n a ∨ acc36W n a) fun a h ↦ by tauto
  have s₁₄ := holds_frame F₄ s₁₃ (by omega) (by simpa using o₄ 0 (by omega))
  have s₂₄ := holds_frame F₄ s₂₃ (by omega) (o₄ 1 (by omega))
  have s₃₄ := holds_frame F₄ s₃₃ (by omega) (o₄ 2 (by omega))

  refine MemSpec.bind (ldG36_spec pre₄.cur.keep.static pre₄.c178) ?_
  rintro k₅ m₅ ⟨g₅, n₅, F₅, hk₅⟩
  have W₅ : ∀ a, ((40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₅ := batchPre37_misc hbfs pre₄ F₅ W₅
  have acc₅ := acc36_misc acc₄ F₅ rfl (cap36 (done36_sub ctx L j _ p 0 |>.trans hHP)) W₅
  have s₁₅ := holds_frame F₅ s₁₄ (by omega) (by omega)
  have s₂₅ := holds_frame F₅ s₂₄ (by omega) (by omega)
  have s₃₅ := holds_frame F₅ s₃₄ (by omega) (by omega)

  refine MemSpec.bind (loop37_spec (Ps := Ps) (padD := padD) (T := T) hbfs pre₅ acc₅
    (by simpa using g₅) n₅ s₁₅ s₂₅ s₃₅ hp hpP ht hΔ hd hpad) ?_
  rintro k₆ m₆ ⟨pre₆, acc₆, s₁₆, s₂₆, s₃₆, F₆, recD, hk₆⟩

  refine MemSpec.bind (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆ (cap36 hHP)) ?_
  rintro k₇ m₇ ⟨list, -, -, -, F₇, hk₇⟩
  have pre₇ := batchPre37_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have o₇ := svOff (acc36W8 n) fun a h ↦ Or.inr (Or.inl (Or.inr h))
  have s₁₇ := holds_frame F₇ s₁₆ (by omega) (by simpa using o₇ 0 (by omega))
  have s₂₇ := holds_frame F₇ s₂₆ (by omega) (o₇ 1 (by omega))
  have s₃₇ := holds_frame F₇ s₃₆ (by omega) (o₇ 2 (by omega))

  refine MemSpec.mono (rsCtl36_spec pre₇.cur.keep.dir pre₇.cur.keep.static.dirs.dir.1 s₁₇ s₂₇
    s₃₇) ?_
  rintro k₈ m₈ ⟨r175, r181, r183, r191, F₈, hk₈⟩
  have W₈ : ∀ a, (a = 66 ∨ a = 175 ∨ a = 181 ∨ a = 183 ∨ a = 191) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₈ := batchPre37_misc hbfs pre₇ F₈ W₈
  have list₈ : RowList74 m₈ (slotBase74 n 8) (L.pieceRows74 p
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) := by
    rw [pieceRows74_eq_glRows]
    exact RowList74.of_same list (F₈.same fun i li _ ↦ by omega)
  have glT : glTot (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p))) (L.piece p).card =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length := by
    rw [glTot_posRow36 hv, ← Finset.sum_subset hHP fun v _ hv ↦ by simp [restr36, hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [restr36, hv]
  rw [glT] at hk₇
  refine ⟨list₈, ?_, pre₈, r175, r181, r183, r191, ?_, ?_⟩
  · rintro (_ | g) hne
    · exact recS hne
    · exact recD g hne
  · have G₂ : FrameOn (type36PortWrites n) m₁ m₂ := F₂.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have G₃ : FrameOn (type36PortWrites n) m₂ m₃ := F₃.mono fun a h ↦
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    have G₄ : FrameOn (type36PortWrites n) m₃ m₄ := F₄.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    have G₅ : FrameOn (type36PortWrites n) m₄ m₅ := F₅.mono fun a h ↦ by
      rcases h with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have G₆ : FrameOn (type36PortWrites n) m₅ m₆ := F₆.mono fun a h ↦ by
      rcases h with h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    have G₇ : FrameOn (type36PortWrites n) m₆ m₇ := F₇.mono fun a h ↦
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have G₈ : FrameOn (type36PortWrites n) m₇ m₈ := F₈.mono fun a h ↦ by
      rcases h with h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    exact ((((((((F₁.mono fun a h ↦ Or.inl h).trans G₂).trans G₃).trans G₄).trans G₅).trans
      G₆).trans G₇).trans G₈)
  · unfold hLoop38Cost
    omega

end Main

section Tail

variable {n : ℕ}

@[expose] public noncomputable def ty38RestCost (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow cum : Fin n → List (ℕ × ℕ)) :
    ℕ :=
  (94 * (L.piece p).card + 200) +
    (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
      (ordC33 ctx u j t) + cv33SetCost) +
    (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cv33SetCost) +
    hLoop38Cost T ctx L Ps padS padD u j t p crow +
    (100 * ∑ v ∈ L.piece p \ L.bd, (cum v).length + 406 * (L.piece p).card + 150)

set_option maxHeartbeats 400000 in

public theorem ty38Rest_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃) :
    MemSpec (ty38Rest bfs t) m fun k m' ↦ ∃ r : Type36Run n,
      r.o3 = o3 ∧ r.q = q ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      r.Ok K0 ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      (∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      FrameOn (ty36RestWrites n) m m' ∧
      k ≤ ty38RestCost T ctx L Ps padS padD u j t p crow r.cum := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, bankL, c178, -, -⟩ := id base
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have WC : ∀ a, ty33ClsW n a → type33Writes n a := fun a h ↦ (ty33ClsW_facts n a h).2.1
  have W34 : ∀ a, (ty31CW n 3 a ∨ ty31CW n 4 a) → type33Writes n a := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl (ty31CW_type n 3 a h)
    · exact Or.inl (ty31CW_type n 4 a h)
  have WS : ∀ a, stitch33Writes n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).2.2.1 h).1
  unfold ty38Rest

  refine MemSpec.bind (ty37Cls_spec K c178 qok l2 l7 cfacts cbd) ?_
  rintro k₁ m₁ ⟨words₁, -, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ WC K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have cur₁ := cur37_type33_frame hbfs cur (F₁.mono WC) K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) c183

  refine MemSpec.bind (ty37Conv2_spec ht hp hSb base₁ sS₁ words₁ qok l2₁ l7₁ cfacts cbd) ?_
  rintro k₂ m₂ ⟨oX, oY, oXo, oYo, lX₂, l2₂, l7₂, base₂, sS₂, words₂, F₂, hk₂⟩
  obtain ⟨K₂, -, c178₂, c182₂, c181₂⟩ := id base₂
  have cur₂ := cur37_type33_frame hbfs cur₁ (F₂.mono W34) K₂.static K₂.posClean
  have jc₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) jc₁
  have c183₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) c183₁
  have cellsX := type74_cells K₂.static oXo.2.1
  have cellsY := type74_cells K₂.static oYo.2.1

  have g175₂ : Holds m₂ convRCell74 (pieceGround74 ctx L p).card := oYo.2.2.2.2.2.1

  have spre := savePre37_of_ty35 cur₂ jc₂ c178₂ c182₂ sS₂ words₂ qok l2₂ l7₂ cfacts cbd
  refine MemSpec.bind (hLoop38_spec (Ps := Ps) (padD := padD) (T := T) hbfs spre g175₂ c181₂
    c183₂ hp hpP ht hΔ hd hpad) ?_
  rintro k₃ m₃ ⟨list8, recs, preL, r175, r181, r183, r191, F₃, hk₃⟩
  have lX₃ := ty33_slotKeep F₃ lX₂ cellsX fun a h ↦ by have := (port36_num n a h).2; omega
  have lY₃ := ty33_slotKeep F₃ oYo.1 cellsY fun a h ↦ by have := (port36_num n a h).2; omega
  have bank₃ : RowList74 m₃ Sb (L.pieceRows74 p prow) := by
    obtain ⟨-, bl, -, -, -⟩ := id base₂
    exact rowList_frame F₃ bl fun a l u w ↦ by have := (port36_num n a w).1; omega
  have base₃ : Ty37Base ctx L u j t p Sb prow m₃ :=
    ⟨preL.cur.keep, bank₃, preL.c178, preL.c182, r181⟩
  have fH := hRows36 recs
  have offH : ∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h →
      restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) v = [] :=
    fun v _ hv ↦ restr36_off hv
  have fX := oXo.runsOk (routeSet33_sub ctx L j _ p _)
  have fY := oYo.runsOk (routeSet33_sub ctx L j _ p _)
  have b1 : segBase n 28 ≤ lay33Route n := by omega
  have b2 : lay33Route n + n ≤ segBase n 29 := by omega

  refine MemSpec.mono (stitch33_spec ctx L j ((t : ℕ) + 1) p preL.cur.keep.static
    (ord := ordC33 ctx u j t) fX fY fH oXo.2.2.2.1 oYo.2.2.2.1 lX₃ lY₃ list8 preL.words r175
    preL.c178 r191 b1 b2) ?_
  rintro k₄ m₄ ⟨rows, okI, okB, st₄, F₄, hk₄⟩
  have K₄ := keep37_low preL.cur.keep F₄ WS fun a h ↦ by
    have := ((ty33W_facts n a).2.2.1 h).2; omega
  refine ⟨⟨o3, q, oX, oY, restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p), stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))⟩,
    rfl, rfl, rfl, rfl,
    ⟨ho3, ho3off, qok, fun _ ↦ fX, fun _ ↦ fY, fun _ ↦ fH,
      fun _ v hv ↦ ⟨oXo.2.2.2.1 v hv, oYo.2.2.2.1 v hv, offH v hv⟩, okI, okB⟩,
    rows, recs, base₃.frame hSb F₄ WS K₄,
    cur37_type33_frame hbfs preL.cur (F₄.mono WS) K₄.static K₄.posClean,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) preL.jc,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) r183, ?_, ?_⟩
  · have G₁ : FrameOn (ty36RestWrites n) m m₁ := F₁.mono fun a h ↦ Or.inl h
    have G₂ : FrameOn (ty36RestWrites n) m₁ m₂ := F₂.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    have G₃ : FrameOn (ty36RestWrites n) m₂ m₃ := F₃.mono fun a h ↦
      Or.inr (Or.inr (Or.inr (Or.inl h)))
    have G₄ : FrameOn (ty36RestWrites n) m₃ m₄ := F₄.mono fun a h ↦
      Or.inr (Or.inr (Or.inr (Or.inr h)))
    exact ((G₁.trans G₂).trans G₃).trans G₄
  · dsimp only [ty38RestCost]
    omega

end Tail

section Safe

variable {n : ℕ}

public theorem save38_realFree : save38.RealFree = true := rfl

public theorem save38_safe (Ucat : Catalogue (wordWidth 96 n))
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m) :
    SafeAtG Ucat save38 m :=
  SafeAtG.of_realFree_memSpec save38_realFree (save38_spec hbfs pre)

end Safe

end BeyondImp038FullSave

#print axioms BeyondImp038FullSave.fullSaveProgs_eq
#print axioms BeyondImp038FullSave.save38W_ty31CW
#print axioms BeyondImp038FullSave.save38W_low
#print axioms BeyondImp038FullSave.save38Cost_eq
#print axioms BeyondImp038FullSave.save38Cost_le_linear
#print axioms BeyondImp038FullSave.save38Cost_sum_le
#print axioms BeyondImp038FullSave.saveCtl38_spec
#print axioms BeyondImp038FullSave.save38_spec
#print axioms BeyondImp038FullSave.denseSources38_of_ty
#print axioms BeyondImp038FullSave.save38_rows_ok
#print axioms BeyondImp038FullSave.save38_sources_spec
#print axioms BeyondImp038FullSave.hLoop38_spec
#print axioms BeyondImp038FullSave.ty38Rest_spec
#print axioms BeyondImp038FullSave.save38_realFree
#print axioms BeyondImp038FullSave.save38_safe
