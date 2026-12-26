module

public import BeyondImp037LoopAudit
public import BeyondImp037CallFamAudit
public import BeyondImp036TypeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp037TypeRest

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch
  BeyondImp037Loop BeyondImp037CallFam

section Prog

@[expose] public def restWith (conv2 loop : Stmt) : Stmt :=
  .seq ty33Cls (.seq conv2 (.seq loop stitch33))

@[expose] public def ty37Rest (bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq ty33Cls (.seq ty37Conv2 (.seq (hLoop37 bfs t) stitch33))

public theorem ty37RestProgs_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    ty36Rest bfs t = restWith ty36Conv2 (hLoop36 bfs t) ∧
    ty37Rest bfs t = restWith ty37Conv2 (hLoop37 bfs t) :=
  ⟨rfl, rfl⟩

end Prog

section Cls

variable {n : ℕ}

public theorem ty37Cls_spec {K0 : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {sr : ℕ} {q : Q5Run74 n}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (c178 : Holds m ctl74Piece p)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Cls m fun k m' ↦
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      Keep37 ctx L u j m' ∧ FrameOn (ty33ClsW n) m m' ∧ k ≤ 94 * (L.piece p).card + 200 := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have canon2 := ty33_canonQ qok
  have cells2 := type74_cells K.static canon2
  have canon7 := ty33_canonC cfacts cbd
  have cells7 := type74_cells K.static canon7
  unfold ty33Cls
  refine MemSpec.bind (cv33Base_spec (bM := 3) (by norm_num) K.dir K.static.dirs.dir.1) ?_
  rintro k₁ m₁ ⟨h191, F₁, hk₁⟩
  rw [cv33BaseVal_route] at h191
  have W₁ : ∀ a, a = 191 → ty33ClsW n a := fun a h ↦ Or.inl h
  have st₁ := static33_frame K.static F₁ fun a h ↦ (ty33ClsW_facts n a (W₁ a h)).2.1
  have l2₁ := ty33_slotKeep F₁ l2 cells2 fun a h ↦ by omega
  have l7₁ := ty33_slotKeep F₁ l7 cells7 fun a h ↦ by omega
  have c178₁ := holds_frame F₁ c178 (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
  have hq := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  refine MemSpec.mono (classify33_spec ctx L j ((t : ℕ) + 1) p (ordC33 ctx u j (prevType31 t))
    (ordS33 ctx u j t) crow (fun v ↦ if v ∈ L.bd then [] else q.out v) (lay33Route n) m₁ st₁
    l7₁ cells7 l2₁ cells2 (fun v hv ↦ ?_) (fun v hv ↦ ?_) (fun v hv ↦ ?_) c178₁ h191
    (by omega) (by omega)) ?_
  · rw [Nat.add_sub_cancel]
    exact cfacts v hv
  · have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv).2
    simp only [hb, ↓reduceIte]
    exact ⟨(qok.rows v hv).1, (qok.rows v hv).2.1, BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv⟩
  · exact ⟨cbd v hv, by simp [(Finset.mem_inter.mp hv).2]⟩
  rintro k₂ m₂ ⟨words, l7₂, l2₂, st₂, c191₂, F₂, hk₂⟩
  have F : FrameOn (ty33ClsW n) m m₂ := (F₁.mono W₁).trans (F₂.mono fun a h ↦ Or.inr h)
  refine ⟨words, c191₂, l7₂, l2₂, keep37_low K F (fun a h ↦ (ty33ClsW_facts n a h).2.1)
    (fun a h ↦ by have := (ty33ClsW_facts n a h).2.2; omega), F, by omega⟩

end Cls

section Tail

variable {n : ℕ}

@[expose] public noncomputable def ty37RestCost (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ)) : ℕ :=
  (94 * (L.piece p).card + 200) +
    (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
      (ordC33 ctx u j t) + cv33SetCost) +
    (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cv33SetCost) +
    hLoop37Cost T ctx L Ps padS padD u j t p +
    (100 * ∑ v ∈ L.piece p \ L.bd, (cum v).length + 406 * (L.piece p).card + 150)

set_option maxHeartbeats 400000 in

public theorem ty37Rest_spec {K0 : RoundConsts74}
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
    MemSpec (ty37Rest bfs t) m fun k m' ↦ ∃ r : Type36Run n,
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
      k ≤ ty37RestCost T ctx L Ps padS padD u j t p r.cum := by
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
  unfold ty37Rest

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

  have spre := savePre37_of_ty35 cur₂ jc₂ c178₂ c182₂ sS₂ words₂ qok l2₂ l7₂ cfacts cbd
  refine MemSpec.bind (hLoop37_spec (Ps := Ps) (padD := padD) (T := T) hbfs spre c181₂
    c183₂ hp hpP ht hΔ hd hpad) ?_
  rintro k₃ m₃ ⟨crowS, -, -, list8, recs, preL, r175, r181, r183, r191, F₃, hk₃⟩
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
  · dsimp only [ty37RestCost]
    omega

end Tail

section Ledger

variable {n : ℕ}

public theorem enum37_refined {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    ∑ y ∈ Finset.range (L.pieceGrpCount p),
        (100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + y)) ≤
      100 * L.pieceGrpCount p + denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
        (chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ) := by
  classical
  let Cg : Fin L.G → ℕ := fun g ↦
    if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty then
      chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ
    else 0
  let Dg : Fin L.G → ℕ := fun g ↦
    if DenseGrp L ctx.Δ g then 144 * (L.piece p).card + 198 else 0
  have per : ∀ x ∈ Finset.range (L.pieceGrpCount p),
      100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + x) ≤
        100 + (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
          (if hx : L.pieceGrpStart p + x < L.G then Dg ⟨_, hx⟩ else 0) := by
    intro x _
    unfold candCost37
    by_cases hx : L.pieceGrpStart p + x < L.G
    · simp only [hx, ↓reduceDIte, Cg, Dg]
      by_cases hd : DenseGrp L ctx.Δ ⟨L.pieceGrpStart p + x, hx⟩
      · by_cases hn : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
            (some ⟨L.pieceGrpStart p + x, hx⟩)).Nonempty
        · simp only [hd, hn, ↓reduceIte]; omega
        · simp only [hd, hn, ↓reduceIte]; omega
      · simp only [hd, ↓reduceIte]; omega
    · simp only [hx, ↓reduceDIte]; omega
  have sumC : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) ≤
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
        (chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some g) +
          ordCost33 T n ctx.Δ) := by
    rw [q5_sum_pieceGroups hv p Cg]
    calc ∑ g ∈ q5PieceGroups L p, Cg g ≤ ∑ g, Cg g :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by rw [cand36, Finset.sum_filter]
  have sumD : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (if hx : L.pieceGrpStart p + x < L.G then Dg ⟨_, hx⟩ else 0) =
      denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) := by
    rw [q5_sum_pieceGroups hv p Dg, denseOwned36, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul]
  refine (Finset.sum_le_sum per).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, sumD]
  omega

public theorem hLoop37_reconcileR {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    hLoop37Cost T ctx L Ps padS padD u j t p ≤
      hRoute36Calls (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta)
        ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
        (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
        (ordS33 ctx u j t) (ordC33 ctx u j t) +
      hLoop36ExtraR T ctx L u j t p := by
  have enum := enum37_refined T ctx L hv Ps padS padD u j t p
  have split : ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
      (chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ) =
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
        chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some g) +
      (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have bat := batches36_le ctx L j ((t : ℕ) + 1) p
    (chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p)
  have sp : spCost37 ctx L Ps padS padD u j t p ≤
      (if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty then
        chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p none else 0) +
      (36 * n + 144 * (L.piece p).card + 278) := by
    unfold spCost37
    split_ifs <;> omega
  have save := conv37Charge_mono (show convCoef37 ≤ convCoef37 + 3400 by omega) 2 ctx L j p
    (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j (prevType31 t))
  have hR : hRoute36Calls (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta)
      ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
      (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
      (ordS33 ctx u j t) (ordC33 ctx u j t) =
      conv37Charge (convCoef37 + 3400) 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j (prevType31 t)) +
      ∑ b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ),
        chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p b := rfl
  rw [hR]
  unfold hLoop37Cost hLoop36ExtraR
  omega

public theorem ty37Rest_reconcile {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ))
    (ht : 0 < (t : ℕ)) :
    ty37RestCost T ctx L Ps padS padD u j t p cum +
        conv37Charge (convCoef37 + 3400) 2 ctx L j p .previousFull
          (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) ≤
      type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta) +
      ty36Extra T ctx L u j t p cum := by
  have hL := hLoop37_reconcileR T ctx L hv Ps padS padD u j t p
  have mX := conv37Charge_mono (show convCoef37 ≤ convCoef37 + 3400 by omega) 2 ctx L j p
    (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
    (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t)
  have mY := conv37Charge_mono (show convCoef37 ≤ convCoef37 + 3400 by omega) 2 ctx L j p
    (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t)
    (ordC33 ctx u j t)
  have e : type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
      (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta) =
      conv37Charge (convCoef37 + 3400) 2 ctx L j p .previousFull
          (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        (conv37Charge (convCoef37 + 3400) 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
            (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
            (ordC33 ctx u j t) +
          conv37Charge (convCoef37 + 3400) 2 ctx L j p (.typed ((t : ℕ) + 1))
            (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
          hRoute36Calls (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta)
            ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
            (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
            (ordS33 ctx u j t) (ordC33 ctx u j t)) := by
    simp only [type36Calls, ht, ↓reduceIte]
  rw [e]
  unfold ty37RestCost ty36Extra
  omega

public theorem ty37Rest_reconcile' {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ))
    (ht : 0 < (t : ℕ)) :
    ty37RestCost T ctx L Ps padS padD u j t p cum ≤
      type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta) +
      ty36Extra T ctx L u j t p cum :=
  le_trans (Nat.le_add_right _ _)
    (ty37Rest_reconcile T ctx L hv Ps padS padD u j t p cum ht)

end Ledger

end BeyondImp037TypeRest

#print axioms BeyondImp037TypeRest.ty37RestProgs_eq
#print axioms BeyondImp037TypeRest.ty37Cls_spec
#print axioms BeyondImp037TypeRest.ty37Rest_spec
#print axioms BeyondImp037TypeRest.enum37_refined
#print axioms BeyondImp037TypeRest.hLoop37_reconcileR
#print axioms BeyondImp037TypeRest.ty37Rest_reconcile
#print axioms BeyondImp037TypeRest.ty37Rest_reconcile'
