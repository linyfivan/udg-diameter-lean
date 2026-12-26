module

public import BeyondImp037BatchAudit
public import BeyondImp036TwoBatchAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037TwoBatch

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp037Call BeyondImp037Views
  BeyondImp037Ledger BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch

section Progs

@[expose] public def saveWith (conv : Stmt) : Stmt :=
  .seq (cv33Set 1 35 1 35 1 36 0 3 3 244 238 false) conv

@[expose] public def dBatchWith (dense : Stmt) (gC g : ℕ) : Stmt := .seq (ld36 gC g) dense

@[expose] public def twoBatchWith (save X₁ X₂ : Stmt) : Stmt := .seq save (acc36Two X₁ X₂)

@[expose] public def twoBatchMidWith (save X₁ : Stmt) : Stmt :=
  .seq save (.seq acc36Init (.seq X₁ acc36Append))

@[expose] public def dBatch37 (bfs : Stmt) (sp : SymPar33) (gC g : ℕ) : Stmt :=
  .seq (ld36 gC g) (bt37Dense bfs sp gC)

@[expose] public def twoBatch37 (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g₁ g₂ : ℕ) : Stmt :=
  .seq save37 (acc36Two (dBatch37 bfs (symPar33 (.auxiliary t)) gC g₁)
    (dBatch37 bfs (symPar33 (.auxiliary t)) gC g₂))

@[expose] public def twoBatch37Mid (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g₁ : ℕ) : Stmt :=
  .seq save37 (.seq acc36Init (.seq (dBatch37 bfs (symPar33 (.auxiliary t)) gC g₁)
    acc36Append))

@[expose] public def twoBatch37SD (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g : ℕ) : Stmt :=
  .seq save37 (acc36Two bt37Sparse (dBatch37 bfs (symPar33 (.auxiliary t)) gC g))

public theorem twoBatch37Progs_eq :
    (save36 = saveWith (conv31Full c33Sel c33Sc) ∧ save37 = saveWith maskedConv37) ∧
    (∀ (bfs : Stmt) (sp : SymPar33) (gC g : ℕ),
      dBatch36 bfs sp gC g = dBatchWith (bt36Dense bfs sp gC) gC g ∧
      dBatch37 bfs sp gC g = dBatchWith (bt37Dense bfs sp gC) gC g) ∧
    (∀ (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g₁ g₂ : ℕ),
      twoBatch36 bfs t gC g₁ g₂ = twoBatchWith save36
        (dBatch36 bfs (symPar33 (.auxiliary t)) gC g₁)
        (dBatch36 bfs (symPar33 (.auxiliary t)) gC g₂) ∧
      twoBatch37 bfs t gC g₁ g₂ = twoBatchWith save37
        (dBatch37 bfs (symPar33 (.auxiliary t)) gC g₁)
        (dBatch37 bfs (symPar33 (.auxiliary t)) gC g₂)) ∧
    (∀ (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g₁ : ℕ),
      twoBatch36Mid bfs t gC g₁ = twoBatchMidWith save36
        (dBatch36 bfs (symPar33 (.auxiliary t)) gC g₁) ∧
      twoBatch37Mid bfs t gC g₁ = twoBatchMidWith save37
        (dBatch37 bfs (symPar33 (.auxiliary t)) gC g₁)) ∧
    (∀ (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g : ℕ),
      twoBatch36SD bfs t gC g = twoBatchWith save36 bt36Sparse
        (dBatch36 bfs (symPar33 (.auxiliary t)) gC g) ∧
      twoBatch37SD bfs t gC g = twoBatchWith save37 bt37Sparse
        (dBatch37 bfs (symPar33 (.auxiliary t)) gC g)) :=
  ⟨⟨rfl, rfl⟩, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩,
    fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩

end Progs

section Save

variable {n : ℕ}

public structure SavePre37 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crowP rowB : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop where
  cur : Cur37 Ready ctx L padS u j m
  jc : Holds m 176 (j : ℕ)
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item ((t : ℕ) + 1)
  stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t)
  words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m
  l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crowP)
  canon7 : ∀ v ∈ L.piece p, CanonicalRuns (crowP v) ∧
    ∀ x ∈ crowP v, x.2 ≤ (pieceGround74 ctx L p).card
  lr7 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crowP v)
  l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB)
  canon2 : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
    ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card
  lr2 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v)

public theorem savePre37_of_ty35
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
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
    SavePre37 Ready ctx L padS u j t p crow (fun v ↦ if v ∈ L.bd then [] else q.out v) m := by
  refine ⟨cur, jc, c178, c182, sS, words, l7, ty33_canonC cfacts cbd, fun v hv ↦ ?_, l2,
    ty33_canonQ qok, fun v hv ↦ ?_⟩
  · rw [Nat.add_sub_cancel]
    exact (cfacts v (routeSet33_sdiff hv)).2.2
  · have hv' := routeSet33_sdiff hv
    have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv'

set_option maxHeartbeats 400000 in

public theorem save37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) :
    MemSpec save37 m fun k m' ↦ ∃ crow : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordC33 ctx u j (prevType31 t)) 1 crow m' ∧
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → crow v = []) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crowP) ∧
      FrameOn (ty31CW n 1) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost := by
  have K := pre.cur.keep
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  have hbig := word_big n
  have S := ty33_slots n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  have cells7 := type74_cells K.static pre.canon7
  have cells2 := type74_cells K.static pre.canon2
  unfold save37
  refine MemSpec.mono (cv37Call_spec (sM := 1) (s0 := 35) (dM := 1) (d0 := 35) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 244) (dstCell := 238) (wrap := false)
    (src := .slot 7) (dst := 1) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep37_slotC K (prevType31 t))
    (keep37_slotC K (prevType31 t)) K.posClean
    ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by have e : slotBase74 n 7 = regionBase n (.slot 7) := rfl; omega) pre.l7 pre.canon7 pre.lr7
    ?_ pre.c178 pre.c182 (by simp) d244 d238 (by decide) (by decide) (by rw [eP]; omega)
    (by rw [eP]; omega) (by rw [eP]; omega) (by rw [eP]; omega) ?_ (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) pre.words F (by simpa [routeCode33] using c190)
      c191
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  rintro k m' ⟨crow, o, -, -, F, hk⟩
  have W : ∀ a, ty31CW n 1 a → type31Writes n a := ty31CW_type n 1
  have K' := o.keep K F
  have cur' := cur37_type33_frame hbfs pre.cur (F.mono fun a h ↦ Or.inl (W a h)) K'.static
    K'.posClean
  have hIP := routeSet33_sub ctx L j ((t : ℕ) + 1) p .h
  have eqH : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v := fun v hv ↦
    runsOk31_unique (o.runsOk hIP v hv) ⟨(pre.canon7 v (hIP hv)).1, (pre.canon7 v (hIP hv)).2,
      pre.lr7 v hv⟩
  refine ⟨crow, o, eqH, o.2.2.2.1, ⟨cur', cell_keep_t31 F W (a := 176) (by omega) (by omega)
    (by omega) pre.jc, cell_keep_t31 F W (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre.c178,
    cell_keep_t31 F W (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) pre.c182,
    slotWords33_staged_keep pre.stS (Or.inr rfl) F fun a h ↦ Or.inl (W a h),
    routeWords33_type31 pre.words (by omega) (by omega) (F.mono W), o.1, o.2.1, o.2.2.1,
    rowList_frame F pre.l2 (ty31CW_off (by decide) cells2), pre.canon2, pre.lr2⟩,
    rowList_frame F pre.l7 (ty31CW_off (by decide) cells7), F, hk⟩

end Save

section Load

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem cur37_cell_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → 176 < a ∧ a < 185) : Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := hW
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    have := off a h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ W a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := off a w
    omega
  refine ⟨?_, keep37_of_off c.keep F st' (fun a l u w ↦ by have := off a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := off a w; omega)
      (fun a l u w ↦ by have := off a w; have LF := lay36_facts n; omega),
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by have := off a w; omega⟩
  · have off' : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a :=
      fun a ha w ↦ by have := off a w; omega
    refine hbfs.ready_frame ctx m m' c.ready (F.same fun i l u ↦ off' i ?_)
      (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_)
    all_goals (try simp only [low74Dir, cstackBase] at l u)
    all_goals omega
  · have := t.isLt
    obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
    exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦ slotOff _ a (by omega) l u

public theorem batchPre37_cell
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre37 Ready ctx L padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → 176 < a ∧ a < 185 ∧ a ≠ 178 ∧ a ≠ 182) :
    BatchPre37 Ready ctx L padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  refine h.frame F (cur37_cell_frame hbfs h.cur F fun a w ↦ ⟨(hW a w).1, (hW a w).2.1⟩)
    (fun a w ↦ by have := hW a w; omega) (fun a l u w ↦ by have := hW a w; omega)
    (fun a l u w ↦ by have := hW a w; omega) (fun a l u w ↦ by have := hW a w; omega)

public theorem cur37_acc_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} (c : Cur37 Ready ctx L padS u j m)
    (F : FrameOn (acc36W n) m m') : Cur37 Ready ctx L padS u j m' := by
  obtain ⟨e8, e9, -, quad, low, fit, -⟩ := acc36_lay n
  have eP : lay31Pos n = 32 * seg n := rfl
  refine cur37_type33_frame hbfs c (F.mono fun a h ↦ acc36W_type33 n a h)
    (pc_static c.keep.static F fun a h ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at h; omega)
    fun q hq ↦ ?_
  rw [F.read (by omega) (by unfold acc36W acc36W9 acc36W8 acc36Low; omega)]
  exact c.keep.posClean q hq

public theorem batchPre37_acc
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)}
    (h : BatchPre37 Ready ctx L padS u j t p crow rowB m) (F : FrameOn (acc36W n) m m') :
    BatchPre37 Ready ctx L padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e1 : slotBase74 n 1 = 14 * seg n := rfl
  have e3 : slotBase74 n 3 = 16 * seg n := rfl
  refine h.frame F (cur37_acc_frame hbfs h.cur F)
    (fun a w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)
    (fun a l u w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)
    (fun a l u w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)
    (fun a l u w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)

end Load

section Step

variable {n : ℕ}

@[expose] public noncomputable def dCost37 (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) (uc : Fin n → ℕ) : ℕ :=
  conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
    conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
    conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
    3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
    ordCost33 T n ctx.Δ + 288 * (L.piece p).card + 57 * ctx.Δ + 800

set_option maxHeartbeats 400000 in

public theorem dBatch37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)} {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur) (cap : cur ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = []) (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) :
    MemSpec (dBatch37 bfs (symPar33 (.auxiliary t)) gC g) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card a cur ∧ Holds m' gC g ∧
      FrameOn (fun x ↦ x = gC ∨ batch36Writes n x) m m' ∧
      k ≤ 3 + dCost37 T ctx L Ps padS padD u j t p g uc := by
  have st := pre.cur.keep.static
  have hbig := word_big n
  have gn := grp_lt_n st.valid g
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  unfold dBatch37 ld36
  refine MemSpec.bind (storeConstCell_spec (k := (g : ℕ)) (dst := gC) (by omega) (by omega)) ?_
  rintro k₁ m₁ ⟨rfl, rfl⟩
  have F₁ : FrameOn (fun x ↦ x = gC) m
      (cellUpdate m gC (.word (BitVec.ofNat (wordWidth 96 n) (g : ℕ)))) := by vr_frame
  have cgC : Holds (cellUpdate m gC (.word (BitVec.ofNat (wordWidth 96 n) (g : ℕ)))) gC g := by
    vr_val
  have pre₁ := batchPre37_cell hbfs pre F₁ fun x h ↦ by subst h; exact hgC
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦ by subst h; omega
  refine MemSpec.mono (batch37Dense_spec hbfs pre₁ hp hpP ht hgC cgC hg hΔ hd hpad hne) ?_
  rintro k m' ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, g', F, hk⟩
  have acc' := acc₁.of_frame F (by omega) fun x l u h ↦
    (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, acc', g',
    (F₁.mono fun x h ↦ Or.inl h).trans (F.mono fun x h ↦ Or.inr h), ?_⟩
  unfold dCost37
  omega

end Step

section Two

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem twoBatch37_mid_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g₁ : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg₁ : DenseGrp L ctx.Δ g₁) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad₁ : padD j g₁ u = []) (hne₁ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)).Nonempty) :
    MemSpec (twoBatch37Mid bfs t gC g₁) m fun k m' ↦
      ∃ (crow oA₁ oB₁ uu₁ oU₁ : Fin n → List (ℕ × ℕ)) (uc₁ : Fin n → ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) oA₁ oB₁ uu₁ oU₁ ∧
      (∀ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁), oU₁ v = cumRows36 ctx L u j t p v) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
          (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
          (cumRows36 ctx L u j t p v).length) ∧
      FrameOn (twoBatch36Writes n gC) m m' ∧
      k ≤ (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        (30 * (L.piece p).card + 78) +
        (3 + dCost37 T ctx L Ps padS padD u j t p g₁ uc₁) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold twoBatch37Mid
  refine MemSpec.bind (save37_spec hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, -, eqH, -, pre₁, -, F₁, hk₁⟩
  refine MemSpec.bind (acc36Init_spec pre₁.cur.keep.static p pre₁.c178) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, F₂, hk₂⟩
  have pre₂ := batchPre37_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h)
  refine MemSpec.bind (dBatch37_spec hbfs pre₂ acc₂ (by omega) hp hpP ht hgC hg₁ hΔ hd
    hpad₁ hne₁) ?_
  rintro k₃ m₃ ⟨oA₁, oB₁, uu₁, oU₁, uc₁, ok₁, -, l8₃, pre₃, -, acc₃, -, F₃, hk₃⟩
  have on₁ := batch36Ok_hu_cum ok₁
  have hI₁P := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)
  have sl₁ := sum_len_batch36 hI₁P ok₁.huOff on₁
  have rb₁ := runsBefore_pieceRows74 hv p oU₁
  have len₁ := L.pieceRows74_length p oU₁
  have cap₁ := cap_two36 ok₁.huCanon ok₁.huCanon
  refine MemSpec.mono (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len₁ l8₃ acc₃
    (by rw [rb₁]; omega)) ?_
  rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
  rw [rb₁] at acc₄ hk₄
  have pre₄ := batchPre37_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)
  have acc₄' := acc₄.congr (b := posRow36 L p (restr36
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) (cumRows36 ctx L u j t p))) fun s hs ↦ by
    have := accUpd36_batch hv p (J := ∅) (U := cumRows36 ctx L u j t p) ok₁.huOff on₁ hs
    rw [posRow36_restr_empty, Finset.empty_union] at this
    exact this
  rw [sl₁] at acc₄' hk₄
  refine ⟨crow, oA₁, oB₁, uu₁, oU₁, uc₁, eqH, pre₄, ok₁, on₁, acc₄', ?_, by omega⟩
  exact (((F₁.mono fun x h ↦ Or.inl h).trans
    (F₂.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₃.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₄.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))

set_option maxHeartbeats 400000 in

public theorem twoBatch37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g₁ g₂ : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg₁ : DenseGrp L ctx.Δ g₁) (hg₂ : DenseGrp L ctx.Δ g₂) (hgg : g₁ ≠ g₂)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad₁ : padD j g₁ u = []) (hpad₂ : padD j g₂ u = [])
    (hne₁ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)).Nonempty)
    (hne₂ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)).Nonempty) :
    MemSpec (twoBatch37 bfs t gC g₁ g₂) m fun k m' ↦
      ∃ (crow oA₁ oB₁ uu₁ oU₁ oA₂ oB₂ uu₂ oU₂ : Fin n → List (ℕ × ℕ)) (uc₁ uc₂ : Fin n → ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → crow v = []) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p crow) ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g₂) m' ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) oA₁ oB₁ uu₁ oU₁ ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) oA₂ oB₂ uu₂ oU₂ ∧
      pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u = order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) hne₁ u ctx.Δ).get ∧
      pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u = order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) hne₂ u ctx.Δ).get ∧
      (∀ v ∈ L.piece p \ L.bd, uc₁ v ≤ 1000 * ((oA₁ v).length + (oB₁ v).length + 1)) ∧
      (∀ v ∈ L.piece p \ L.bd, uc₂ v ≤ 1000 * ((oA₂ v).length + (oB₂ v).length + 1)) ∧
      (∀ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁), oU₁ v = cumRows36 ctx L u j t p v) ∧
      (∀ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂), oU₂ v = cumRows36 ctx L u j t p v) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁) ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
            (cumRows36 ctx L u j t p v).length +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂),
            (cumRows36 ctx L u j t p v).length) ∧
      Disjoint (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
        (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁) ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (cumRows36 ctx L u j t p))) ∧
      FrameOn (twoBatch36Writes n gC) m m' ∧
      k ≤ (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        (30 * (L.piece p).card + 78) +
        (3 + dCost37 T ctx L Ps padS padD u j t p g₁ uc₁) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (3 + dCost37 T ctx L Ps padS padD u j t p g₂ uc₂) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (50 * (∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
            (cumRows36 ctx L u j t p v).length +
          ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂),
            (cumRows36 ctx L u j t p v).length) + 101 * (L.piece p).card + 75) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold twoBatch37 acc36Two

  refine MemSpec.bind (save37_spec hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, -, eqH, offH, pre₁, -, F₁, hk₁⟩

  refine MemSpec.bind (acc36Init_spec pre₁.cur.keep.static p pre₁.c178) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, F₂, hk₂⟩
  have pre₂ := batchPre37_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (dBatch37_spec hbfs pre₂ acc₂ (by omega) hp hpP ht hgC hg₁ hΔ hd
    hpad₁ hne₁) ?_
  rintro k₃ m₃ ⟨oA₁, oB₁, uu₁, oU₁, uc₁, ok₁, huc₁, l8₃, pre₃, -, acc₃, -, F₃, hk₃⟩
  have on₁ := batch36Ok_hu_cum ok₁
  have sl₁ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
    ok₁.huOff on₁
  have rb₁ := runsBefore_pieceRows74 hv p oU₁
  have len₁ := L.pieceRows74_length p oU₁
  have cap₁ := cap_two36 ok₁.huCanon ok₁.huCanon

  refine MemSpec.bind (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len₁ l8₃ acc₃
    (by rw [rb₁]; omega)) ?_
  rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
  rw [rb₁] at acc₄ hk₄
  have pre₄ := batchPre37_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (dBatch37_spec hbfs pre₄ acc₄ (by omega) hp hpP ht hgC hg₂ hΔ hd
    hpad₂ hne₂) ?_
  rintro k₅ m₅ ⟨oA₂, oB₂, uu₂, oU₂, uc₂, ok₂, huc₂, l8₅, pre₅, bor₅, acc₅, -, F₅, hk₅⟩
  have on₂ := batch36Ok_hu_cum ok₂
  have sl₂ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂))
    ok₂.huOff on₂
  have rb₂ := runsBefore_pieceRows74 hv p oU₂
  have len₂ := L.pieceRows74_length p oU₂
  have cap₂ := cap_two36 ok₁.huCanon ok₂.huCanon

  refine MemSpec.bind (acc36Append_spec pre₅.cur.keep.static p pre₅.c178 len₂ l8₅ acc₅
    (by rw [rb₂]; omega)) ?_
  rintro k₆ m₆ ⟨acc₆, -, -, -, F₆, hk₆⟩
  rw [rb₂] at acc₆ hk₆
  have pre₆ := batchPre37_acc hbfs pre₅ (F₆.mono fun x h ↦ Or.inl h)
  have bor₆ := bor_acc bor₅ (F₆.mono fun x h ↦ Or.inl h)
  have acc₆' := acc₆.congr fun s hs ↦ accUpd36_two hv p ok₁.huOff on₁ ok₂.huOff on₂ hs

  refine MemSpec.mono (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆' (by omega)) ?_
  rintro k₇ m₇ ⟨list, acc₇, -, -, F₇, hk₇⟩
  have pre₇ := batchPre37_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have bor₇ := bor_acc bor₆ (F₇.mono fun x h ↦ Or.inr h)
  have gle := acc₇.2.1
  rw [sl₁, sl₂] at acc₇ gle
  rw [sl₁] at hk₄
  rw [sl₂] at hk₆
  refine ⟨crow, oA₁, oB₁, uu₁, oU₁, oA₂, oB₂, uu₂, oU₂, uc₁, uc₂, eqH, offH, pre₇, pre₇.l1,
    pre₇.stS, pre₇.cur.ready, pre₇.cur.draws, bor₇, ok₁, ok₂,
    pi36_dense_eq ctx L hv t Ps padS padD j u hpP hne₁ hpad₁,
    pi36_dense_eq ctx L hv t Ps padS padD j u hpP hne₂ hpad₂, huc₁, huc₂, on₁, on₂, acc₇,
    hBatch_disjoint36 ctx L ctx.Δ j ((t : ℕ) + 1) p (by simpa using hgg),
    by rw [pieceRows74_eq_glRows]; exact list, ?_, by omega⟩
  exact (((((((F₁.mono fun x h ↦ Or.inl h).trans
    (F₂.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₃.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₄.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₅.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₆.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₇.mono fun x h ↦ Or.inr (Or.inl (Or.inr h))))

public theorem twoBatch37_ledger (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) {g₁ g₂ : Fin L.G} (hgg : g₁ ≠ g₂)
    (hne₁ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)).Nonempty)
    (hne₂ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)).Nonempty) :
    conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j (prevType31 t)) +
      (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) (ordC33 ctx u j t)) +
      (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) (ordC33 ctx u j t)) ≤
    hRoute36Calls (fun f I so ta ↦ conv37Charge convCoef37 2 ctx L j p f I so ta) ((t : ℕ) + 1)
      (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
      (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
      (ordS33 ctx u j t) (ordC33 ctx u j t) := by
  have mem : ∀ g : Fin L.G, (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
      some g ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ) := by
    rintro g ⟨v, hv⟩
    obtain ⟨h1, h2⟩ := (mem_hBatch ctx L ctx.Δ j _ p).1 hv
    exact Finset.mem_image.2 ⟨v, h1, h2⟩
  exact hRoute36Calls_two_le (fun f I so ta ↦ conv37Charge convCoef37 2 ctx L j p f I so ta)
    ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
    (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
    (ordS33 ctx u j t) (ordC33 ctx u j t) (by simpa using hgg) (mem g₁ hne₁) (mem g₂ hne₂)

end Two

section Mixed

variable {n : ℕ}

@[expose] public noncomputable def sCost37 (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (uc : Fin n → ℕ) : ℕ :=
  conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
    conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
    conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) (ordC33 ctx u j t) +
    3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
    36 * n + 144 * (L.piece p).card + 280

set_option maxHeartbeats 400000 in

public theorem sBatch37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur) (cap : cur ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty) :
    MemSpec bt37Sparse m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (pi36 ctx L ctx.Δ t Ps padS padD j none u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card a cur ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ sCost37 ctx L Ps padS padD u j t p uc := by
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  refine MemSpec.mono (batch37Sparse_spec (Ps := Ps) (padD := padD) hbfs pre hp ht hΔ hne) ?_
  rintro k m' ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, F, hk⟩
  have acc' := acc.of_frame F (by omega) fun x l u h ↦
    (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, acc', F, ?_⟩
  unfold sCost37
  omega

set_option maxHeartbeats 400000 in

public theorem twoBatch37SD_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = [])
    (hne₀ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty)
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) :
    MemSpec (twoBatch37SD bfs t gC g) m fun k m' ↦
      ∃ (crow oA₁ oB₁ uu₁ oU₁ oA₂ oB₂ uu₂ oU₂ : Fin n → List (ℕ × ℕ)) (uc₁ uc₂ : Fin n → ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (pi36 ctx L ctx.Δ t Ps padS padD j none u) oA₁ oB₁ uu₁ oU₁ ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA₂ oB₂ uu₂ oU₂ ∧
      pi36 ctx L ctx.Δ t Ps padS padD j (some g) u = order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) hne u ctx.Δ).get ∧
      (∀ v ∈ L.piece p \ L.bd, uc₁ v ≤ 1000 * ((oA₁ v).length + (oB₁ v).length + 1)) ∧
      (∀ v ∈ L.piece p \ L.bd, uc₂ v ≤ 1000 * ((oA₂ v).length + (oB₂ v).length + 1)) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
            (cumRows36 ctx L u j t p v).length +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
            (cumRows36 ctx L u j t p v).length) ∧
      Disjoint (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (cumRows36 ctx L u j t p))) ∧
      FrameOn (twoBatch36Writes n gC) m m' ∧
      k ≤ (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        (30 * (L.piece p).card + 78) +
        sCost37 ctx L Ps padS padD u j t p uc₁ +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (3 + dCost37 T ctx L Ps padS padD u j t p g uc₂) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (50 * (∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
            (cumRows36 ctx L u j t p v).length +
          ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
            (cumRows36 ctx L u j t p v).length) + 101 * (L.piece p).card + 75) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold twoBatch37SD acc36Two
  refine MemSpec.bind (save37_spec hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, -, eqH, -, pre₁, -, F₁, hk₁⟩
  refine MemSpec.bind (acc36Init_spec pre₁.cur.keep.static p pre₁.c178) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, F₂, hk₂⟩
  have pre₂ := batchPre37_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (sBatch37_spec (Ps := Ps) (padD := padD) hbfs pre₂ acc₂ (by omega) hp
    ht hΔ hne₀) ?_
  rintro k₃ m₃ ⟨oA₁, oB₁, uu₁, oU₁, uc₁, ok₁, huc₁, l8₃, pre₃, -, acc₃, F₃, hk₃⟩
  have on₁ := batch36Ok_hu_cum ok₁
  have sl₁ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none)
    ok₁.huOff on₁
  have rb₁ := runsBefore_pieceRows74 hv p oU₁
  have len₁ := L.pieceRows74_length p oU₁
  have cap₁ := cap_two36 ok₁.huCanon ok₁.huCanon
  refine MemSpec.bind (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len₁ l8₃ acc₃
    (by rw [rb₁]; omega)) ?_
  rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
  rw [rb₁] at acc₄ hk₄
  have pre₄ := batchPre37_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (dBatch37_spec hbfs pre₄ acc₄ (by omega) hp hpP ht hgC hg hΔ hd
    hpad hne) ?_
  rintro k₅ m₅ ⟨oA₂, oB₂, uu₂, oU₂, uc₂, ok₂, huc₂, l8₅, pre₅, bor₅, acc₅, -, F₅, hk₅⟩
  have on₂ := batch36Ok_hu_cum ok₂
  have sl₂ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
    ok₂.huOff on₂
  have rb₂ := runsBefore_pieceRows74 hv p oU₂
  have len₂ := L.pieceRows74_length p oU₂
  have cap₂ := cap_two36 ok₁.huCanon ok₂.huCanon
  refine MemSpec.bind (acc36Append_spec pre₅.cur.keep.static p pre₅.c178 len₂ l8₅ acc₅
    (by rw [rb₂]; omega)) ?_
  rintro k₆ m₆ ⟨acc₆, -, -, -, F₆, hk₆⟩
  rw [rb₂] at acc₆ hk₆
  have pre₆ := batchPre37_acc hbfs pre₅ (F₆.mono fun x h ↦ Or.inl h)
  have bor₆ := bor_acc bor₅ (F₆.mono fun x h ↦ Or.inl h)
  have acc₆' := acc₆.congr fun s hs ↦ accUpd36_two hv p ok₁.huOff on₁ ok₂.huOff on₂ hs
  refine MemSpec.mono (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆' (by omega)) ?_
  rintro k₇ m₇ ⟨list, acc₇, -, -, F₇, hk₇⟩
  have pre₇ := batchPre37_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have bor₇ := bor_acc bor₆ (F₇.mono fun x h ↦ Or.inr h)
  have gle := acc₇.2.1
  rw [sl₁, sl₂] at acc₇ gle
  rw [sl₁] at hk₄
  rw [sl₂] at hk₆
  refine ⟨crow, oA₁, oB₁, uu₁, oU₁, oA₂, oB₂, uu₂, oU₂, uc₁, uc₂, eqH, pre₇, pre₇.cur.ready,
    pre₇.cur.draws, bor₇, ok₁, ok₂, pi36_dense_eq ctx L hv t Ps padS padD j u hpP hne hpad,
    huc₁, huc₂, acc₇, hBatch_disjoint36 ctx L ctx.Δ j ((t : ℕ) + 1) p (by simp),
    by rw [pieceRows74_eq_glRows]; exact list, ?_, by omega⟩
  exact (((((((F₁.mono fun x h ↦ Or.inl h).trans
    (F₂.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₃.mono fun x h ↦ Or.inr (Or.inr (Or.inr h)))).trans
    (F₄.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₅.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₆.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₇.mono fun x h ↦ Or.inr (Or.inl (Or.inr h))))

end Mixed

end BeyondImp037TwoBatch

#print axioms BeyondImp037TwoBatch.twoBatch37Progs_eq
#print axioms BeyondImp037TwoBatch.savePre37_of_ty35
#print axioms BeyondImp037TwoBatch.save37_spec
#print axioms BeyondImp037TwoBatch.cur37_cell_frame
#print axioms BeyondImp037TwoBatch.batchPre37_cell
#print axioms BeyondImp037TwoBatch.cur37_acc_frame
#print axioms BeyondImp037TwoBatch.batchPre37_acc
#print axioms BeyondImp037TwoBatch.dBatch37_spec
#print axioms BeyondImp037TwoBatch.twoBatch37_mid_spec
#print axioms BeyondImp037TwoBatch.twoBatch37_spec
#print axioms BeyondImp037TwoBatch.twoBatch37_ledger
#print axioms BeyondImp037TwoBatch.sBatch37_spec
#print axioms BeyondImp037TwoBatch.twoBatch37SD_spec
