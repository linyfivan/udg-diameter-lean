module

public import BeyondImp037CallAudit
public import BeyondImp036BatchAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Batch

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge

section Progs

@[expose] public def btCallsWith (conv : Stmt) : Stmt :=
  .seq (.seq (cv33Set 1 35 0 1 1 36 0 1 0 238 242 false) conv)
    (.seq (.seq (cv33Set 0 2 0 1 1 0 0 1 0 239 243 false) conv)
      (.seq step11Union74 (.seq (cv33Set 0 1 1 36 1 37 0 1 0 244 245 true) conv)))

@[expose] public def btDenseWith (calls bfs : Stmt) (sp : SymPar33) (gC : ℕ) : Stmt :=
  .seq (scan36 (setTD gC) tstD) (iteCell 52 skipStmt
    (.seq smp36 (.seq ordCells36 (.seq (ord36Call bfs sp slot33StageSrc 189 190)
      (.seq (scan36 (setTD gC) tstD) calls)))))

@[expose] public def btSparseWith (calls : Stmt) : Stmt :=
  .seq (stage33Copy 72 slot33StageSrc) (.seq (scan36 setTS tstS) (iteCell 52 skipStmt calls))

@[expose] public def bt37Calls : Stmt := .seq bt37HA (.seq bt37HB (.seq step11Union74 bt37HU))

@[expose] public def bt37Dense (bfs : Stmt) (sp : SymPar33) (gC : ℕ) : Stmt :=
  .seq (scan36 (setTD gC) tstD) (iteCell 52 skipStmt
    (.seq smp36 (.seq ordCells36 (.seq (ord36Call bfs sp slot33StageSrc 189 190)
      (.seq (scan36 (setTD gC) tstD) bt37Calls)))))

@[expose] public def bt37Sparse : Stmt :=
  .seq (stage33Copy 72 slot33StageSrc) (.seq (scan36 setTS tstS) (iteCell 52 skipStmt bt37Calls))

public theorem bt37Progs_eq :
    (bt36Calls = btCallsWith (conv31Full c33Sel c33Sc) ∧ bt37Calls = btCallsWith maskedConv37) ∧
    (∀ (bfs : Stmt) (sp : SymPar33) (gC : ℕ),
      bt36Dense bfs sp gC = btDenseWith bt36Calls bfs sp gC ∧
      bt37Dense bfs sp gC = btDenseWith bt37Calls bfs sp gC) ∧
    (bt36Sparse = btSparseWith bt36Calls ∧ bt37Sparse = btSparseWith bt37Calls) :=
  ⟨⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Progs

section Cur

variable {n : ℕ}

public structure Cur37 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (m : Mem (wordWidth 96 n)) : Prop where
  ready : Ready n ctx m
  keep : Keep37 ctx L u j m
  sparse : SparseOrdersReady36 ctx L padS u j m
  draws : DrawsAt33 ctx u m

public theorem Cur37.orders {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (c : Cur37 Ready ctx L padS u j m) :
    OrdersReady36 ctx L padS u j m :=
  ⟨c.keep.orders, c.sparse⟩

public theorem cur37_of_cur36 {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (c : Cur36 Ready ctx L raw padS u j m) :
    Cur37 Ready ctx L padS u j m :=
  ⟨c.ready, keep37_of_keep33 c.keep, c.sparse, c.draws⟩

public theorem cur37_type33_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn (type33Writes n) m m')
    (st' : Static74 m' ctx L) (cl' : CleanWords (lay31Pos n) n n m') :
    Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  refine ⟨ready_of_frame36 hbfs c.ready F fun a h ↦ Or.inl h, keep37_frame c.keep F st' cl',
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ (draws33_keep n a l u).2.2.2.2.2.2.2.2.1 w⟩
  have := t.isLt
  obtain ⟨h74, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦
    slot_off_type33 (by omega) (by omega) l u

public theorem cur37_sample_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn (sample36Writes n) m m') :
    Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have sF := lay36Sample_facts n
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  have eL := (static74_bases n).2.2.2.2
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    unfold sample36Writes at h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ sample36Writes n a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    unfold sample36Writes at w
    omega
  refine ⟨ready_of_frame36 hbfs c.ready F fun a h ↦ Or.inr h,
    keep37_of_off c.keep F st' (fun a l u w ↦ by unfold sample36Writes at w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by unfold sample36Writes at w; omega)
      (fun a l u w ↦ by unfold sample36Writes lay36Sample at w; omega),
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by unfold sample36Writes at w; omega⟩
  have := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦
    slotOff _ a (by omega) l u

public theorem cur37_local_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → local36Writes n a) : Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := fun a w ↦ local36_num n a (hW a w)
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

public theorem dense37Call_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m : Mem (wordWidth 96 n)} (cur : Cur37 Ready ctx L padS u j m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (t : Fin ctx.σ)
    (g : Fin L.G) (hI : (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g).Nonempty)
    (hK : (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u ctx.Δ ++
      padD j g u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) _ (denseW36 ctx L Ps padD u j t g hI) m)
    {cB cK : ℕ} (hcB : 176 ≤ cB ∧ cB < 256) (hcK : 176 ≤ cK ∧ cK < 256)
    (cb : Holds m cB (lay36Sample n))
    (ck : Holds m cK (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u
      ctx.Δ ++ padD j g u).length) :
    MemSpec (ord36Call bfs (symPar33 (.auxiliary t)) slot33StageSrc cB cK) m fun c m' ↦
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧
      Cur37 Ready ctx L padS u j m' ∧
      SampleAt36 n (lay36Sample n) _ (denseW36 ctx L Ps padD u j t g hI) m' ∧
      (∀ (d : Fin 10) (rows : List (List (ℕ × ℕ))), rowListCells rows ≤ seg n →
        RowList74 m (slotBase74 n d) rows → RowList74 m' (slotBase74 n d) rows) ∧
      (∀ (t' : ℕ) (p : Fin L.count), RouteWords33 ctx L j t' p (lay33Route n) m →
        RouteWords33 ctx L j t' p (lay33Route n) m') ∧
      (∀ (s : ℕ) (o : Fin n ≃ Fin n), s ≤ 180 → s ≠ slot33StageSrc → SlotWords33 m s o →
        SlotWords33 m' s o) ∧
      (∀ a x, 176 ≤ a → a < 256 → Holds m a x → Holds m' a x) ∧
      FrameOn (build33Writes n slot33StageSrc) m m' ∧
      c ≤ ordCost33 T n (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI u
        ctx.Δ ++ padD j g u).length + 320 := by
  have h1 : slot33StageSrc ≤ 180 := by decide
  have hg1 : ¬ GlobalSlot33 slot33StageSrc := by unfold GlobalSlot33 slot33StageSrc; omega
  refine MemSpec.mono (ord36Call_spec hbfs cur.keep.static cur.keep.dir cur.ready jc
    (.auxiliary t) rfl h1 _ sample (lay36Sample_off hK h1) hd hcB hcK cb ck) ?_
  rintro c m' ⟨ow, st', rd', sm', F, hc⟩
  refine ⟨?_, ⟨rd', keep37_build h1 hg1 cur.keep F st',
      sparseReady_keep_build h1 (fun τ _ _ ↦ by unfold sparseSlot36 slot33StageSrc; omega)
        cur.keep.static.sigma_eq cur.sparse F, draws_keep_build h1 F cur.draws⟩,
    sm', fun d rows cells h ↦ rowList_keep_build h1 F d h cells,
    fun t' p h ↦ routeWords_keep_build h1 F h,
    fun s o hs hne h ↦ slotWords_keep_build h1 hs hne F h,
    fun a x l u h ↦ cell_keep_build h1 F l u h, F, hc⟩
  unfold BatchOrderReady36
  rw [pi36_some ctx L Ps padS padD u j t g hI]
  exact slotWords33_of_orderWords ow

end Cur

section Calls

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem bt37Calls_spec {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {I : Finset (Fin n)} {π : Fin n ≃ Fin n} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ))
    (hIH : I ⊆ routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (stπ : SlotWords33 m slot33StageSrc π) (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (bw : BatchWords36 L p I m)
    (l1 : RowList74 m (slotBase74 n 1) (L.pieceRows74 p crow))
    (canon1 : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr1 : ∀ v ∈ I, LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (canon2 : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr2 : ∀ v ∈ I, LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec bt37Calls m fun k m' ↦ ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p I π oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      Keep37 ctx L u j m' ∧ SlotWords33 m' slot33StageSrc π ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧ BatchWords36 L p I m' ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p crow) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p rowB) ∧
      Holds m' ctl31ConvCenter 1 ∧ Holds m' ctl33SelBase (lay36W n) ∧
      FrameOn (bt36CW n) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I
          (ordC33 ctx u j (prevType31 t)) π +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) I (ordS33 ctx u j t) π +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1)) I π (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  have hbig := word_big n
  have S := ty33_slots n
  have low := low_le_seg n
  have hIP : I ⊆ L.piece p := hIH.trans (routeSet33_sub ctx L j _ p _)
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d242 : Holds m 242 (slotBase74 n 5) := dB (.slot 5)
  have d243 : Holds m 243 (slotBase74 n 6) := dB (.slot 6)
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d245 : Holds m 245 (slotBase74 n 8) := dB (.slot 8)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  have cells1 := type74_cells K.static canon1
  have cells2 := type74_cells K.static canon2
  unfold bt37Calls bt37HA

  refine MemSpec.bind (cv37Call_spec (sM := 1) (s0 := 35) (dM := 0) (d0 := 1) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 1) (bM := 0) (srcCell := 238) (dstCell := 242) (wrap := false)
    (src := .slot 1) (dst := 5) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := slot33StageSrc) (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    hIP hp K.static K.dir (keep37_slotC K (prevType31 t)) stπ K.posClean
    ⟨by decide, Or.inr ⟨1, rfl, by decide, by decide⟩⟩ le_rfl
    (by have e : slotBase74 n 1 = regionBase n (.slot 1) := rfl; omega) l1 canon1 lr1
    (fun m' F c190 c191 ↦ selB36 bw F (by simpa using c190) c191) c178 c182 (by simp) d238 d242
    (by decide) (by decide) (by rw [eP]; omega) (by simp [slot33StageSrc]) (by rw [eP]; omega)
    (by decide) ?_ (by decide) (by simp)) ?_
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  rintro k₁ m₁ ⟨oA, oAo, -, -, F₁, hk₁⟩
  have W₁ : ∀ a, ty31CW n 5 a → type31Writes n a := ty31CW_type n 5
  have K₁ := oAo.keep K F₁
  have stπ₁ := slotWords33_staged_keep stπ (Or.inl rfl) F₁ fun a h ↦ Or.inl (W₁ a h)
  have stS₁ := slotWords33_staged_keep stS (Or.inr rfl) F₁ fun a h ↦ Or.inl (W₁ a h)
  have bw₁ := bw.frame F₁ fun a l u ↦ (lay36W_off_conv 5 a l u).1
  have l1₁ := rowList_frame F₁ l1 (ty31CW_off (by decide) cells1)
  have l2₁ := rowList_frame F₁ l2 (ty31CW_off (by decide) cells2)
  have c178₁ := cell_keep_t31 F₁ W₁ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) c178
  have c182₁ := cell_keep_t31 F₁ W₁ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) c182
  have d239₁ := cell_keep_t31 F₁ W₁ (a := 239) (by omega) (by omega) (by omega) d239
  have d243₁ := cell_keep_t31 F₁ W₁ (a := 243) (by omega) (by omega) (by omega) d243
  have cellsA := type74_cells K₁.static oAo.2.1

  unfold bt37HB
  refine MemSpec.bind (cv37Call_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 1)
    (fM := 1) (f0 := 0) (cM := 0) (c0 := 1) (bM := 0) (srcCell := 239) (dstCell := 243)
    (wrap := false) (src := .slot 2) (dst := 6) (kSo := slot33StageDst) (kTa := slot33StageSrc)
    (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩ hIP hp K₁.static K₁.dir stS₁ stπ₁
    K₁.posClean ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by have e : slotBase74 n 2 = regionBase n (.slot 2) := rfl; omega) l2₁ canon2
    lr2 (fun m' F c190 c191 ↦ selB36 bw₁ F (by simpa using c190) c191) c178₁ c182₁ (by simp)
    d239₁ d243₁ (by decide) (by decide) (by simp [slot33StageDst]) (by simp [slot33StageSrc])
    (by decide) (by decide) (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide) (by simp)) ?_
  rintro k₂ m₂ ⟨oB, oBo, -, -, F₂, hk₂⟩
  have W₂ : ∀ a, ty31CW n 6 a → type31Writes n a := ty31CW_type n 6
  have K₂ := oBo.keep K₁ F₂
  have stπ₂ := slotWords33_staged_keep stπ₁ (Or.inl rfl) F₂ fun a h ↦ Or.inl (W₂ a h)
  have stS₂ := slotWords33_staged_keep stS₁ (Or.inr rfl) F₂ fun a h ↦ Or.inl (W₂ a h)
  have bw₂ := bw₁.frame F₂ fun a l u ↦ (lay36W_off_conv 6 a l u).1
  have l1₂ := rowList_frame F₂ l1₁ (ty31CW_off (by decide) cells1)
  have l2₂ := rowList_frame F₂ l2₁ (ty31CW_off (by decide) cells2)
  have lA₂ := rowList_frame F₂ oAo.1 (ty31CW_off (by decide) cellsA)
  have c178₂ := cell_keep_t31 F₂ W₂ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) c178₁
  have c182₂ := cell_keep_t31 F₂ W₂ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) c182₁

  have hA : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oA v) ∧
      (∀ x ∈ oA v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns π (pieceGround74 ctx L p)
        (if v ∈ I then clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅) (oA v) := by
    intro v hv
    have hvP := (Finset.mem_sdiff.mp hv).1
    refine ⟨(oAo.2.1 v hvP).1, (oAo.2.1 v hvP).2, ?_⟩
    by_cases hh : v ∈ I
    · simp only [hh, ↓reduceIte]
      exact oAo.2.2.1 v hh
    · simp only [hh, ↓reduceIte]
      rw [oAo.2.2.2.1 v hvP hh]
      exact (runsOk33_empty _ _).2.2
  have hB : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oB v) ∧
      (∀ x ∈ oB v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns π (pieceGround74 ctx L p)
        (if v ∈ I then clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) (oB v) := by
    intro v hv
    have hvP := (Finset.mem_sdiff.mp hv).1
    refine ⟨(oBo.2.1 v hvP).1, (oBo.2.1 v hvP).2, ?_⟩
    by_cases hh : v ∈ I
    · simp only [hh, ↓reduceIte]
      exact oBo.2.2.1 v hh
    · simp only [hh, ↓reduceIte]
      rw [oBo.2.2.2.1 v hvP hh]
      exact (runsOk33_empty _ _).2.2
  refine MemSpec.bind (step11Union74Sel35_spec ctx L p π oA oB
    (fun v ↦ if v ∈ I then clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅)
    (fun v ↦ if v ∈ I then clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) m₂ hp
    K₂.static lA₂ oBo.1 hA hB c178₂ oBo.2.2.2.2.2.1) ?_
  rintro k₃ m₃ ⟨uc, uu, hu, hbd, ulist, st₃, F₃, hk₃⟩
  have F₃' : FrameOn (ty33S11W n) m₂ m₃ := F₃
  have W₃ : ∀ a, ty33S11W n a → type31Writes n a := fun a h ↦ ((ty33W_facts n a).2.1 h).1
  have K₃ := keep37_low K₂ F₃' (fun a h ↦ Or.inl (W₃ a h))
    (fun a h ↦ by have := ((ty33W_facts n a).2.1 h).2; omega)
  have stπ₃ := slotWords33_staged_keep stπ₂ (Or.inl rfl) F₃' fun a h ↦ Or.inl (W₃ a h)
  have stS₃ := slotWords33_staged_keep stS₂ (Or.inr rfl) F₃' fun a h ↦ Or.inl (W₃ a h)
  have bw₃ := bw₂.frame F₃' fun a l u ↦ (lay36W_off_conv 6 a l u).2
  have l1₃ := ty33_slotKeep F₃' l1₂ cells1 fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have l2₃ := ty33_slotKeep F₃' l2₂ cells2 fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have c178₃ := cell_keep_t31 F₃' W₃ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) c178₂
  have c182₃ := cell_keep_t31 F₃' W₃ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) c182₂
  have d244₃ := cell_keep_t31 F₃' W₃ (a := 244) (by omega) (by omega) (by omega)
    (cell_keep_t31 F₂ W₂ (a := 244) (by omega) (by omega) (by omega)
      (cell_keep_t31 F₁ W₁ (a := 244) (by omega) (by omega) (by omega) d244))
  have d245₃ := cell_keep_t31 F₃' W₃ (a := 245) (by omega) (by omega) (by omega)
    (cell_keep_t31 F₂ W₂ (a := 245) (by omega) (by omega) (by omega)
      (cell_keep_t31 F₁ W₁ (a := 245) (by omega) (by omega) (by omega) d245))
  have oU : ∀ v ∈ I, RunsOk31 π (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v) := by
    intro v hv
    obtain ⟨-, c1, c2, c3⟩ := hu v (routeSet33_sdiff (hIH hv))
    refine ⟨c1, c2, ?_⟩
    simp only [hv, ↓reduceIte] at c3
    rw [route33_union_clip_eq ctx L j ((t : ℕ) + 1) p v]
    exact c3
  have canonU : ∀ v ∈ L.piece p, CanonicalRuns (uu v) ∧
      ∀ x ∈ uu v, x.2 ≤ (pieceGround74 ctx L p).card := by
    intro v hv
    by_cases hb : v ∈ L.bd
    · rw [hbd v (Finset.mem_inter.mpr ⟨hv, hb⟩)]
      exact ⟨by simp [CanonicalRuns], by simp⟩
    · obtain ⟨-, c1, c2, -⟩ := hu v (Finset.mem_sdiff.mpr ⟨hv, hb⟩)
      exact ⟨c1, c2⟩
  have cellsU := type74_cells st₃ canonU

  have eF : cv33FamVal 1 37 true ((t : ℕ) + 1) = famIdx33 ctx.σ (.cumulative ((t : ℕ) + 1)) := by
    exact (cv33FamVal_T9 (by omega) (by omega)).2.trans
      (congrArg (fun s ↦ famIdx33 s (.cumulative ((t : ℕ) + 1))) σ36.symm)
  unfold bt37HU
  refine MemSpec.mono (cv37Call_spec (sM := 0) (s0 := 1) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 37) (cM := 0) (c0 := 1) (bM := 0) (srcCell := 244) (dstCell := 245) (wrap := true)
    (src := .slot 7) (dst := 8) (kSo := slot33StageSrc) (kTa := 36 + ((t : ℕ) + 1))
    (f := .cumulative ((t : ℕ) + 1)) ⟨by omega, by omega⟩ hIP hp K₃.static K₃.dir stπ₃
    (keep37_slotC K₃ t) K₃.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩
    le_rfl (by have e : slotBase74 n 7 = regionBase n (.slot 7) := rfl; omega) ulist canonU
    (fun v hv ↦ (oU v hv).2.2) (fun m' F c190 c191 ↦ selB36 bw₃ F (by simpa using c190) c191)
    c178₃ c182₃ (fun _ ↦ by omega) d244₃ d245₃ (by decide) (by decide) (by simp [slot33StageSrc])
    (by omega) (by decide) (by omega) eF (by decide) (fun _ _ ↦ by omega)) ?_
  rintro k₄ m₄ ⟨oHU, oUo, c190₄, c191₄, F₄, hk₄⟩
  have W₄ : ∀ a, ty31CW n 8 a → type31Writes n a := ty31CW_type n 8
  refine ⟨oA, oB, uu, oHU, uc,
    ⟨oAo.runsOk hIP, oBo.runsOk hIP, oU, oUo.runsOk hIP, oAo.2.2.2.1, oBo.2.2.2.1,
      oUo.2.2.2.1, oUo.2.1⟩,
    fun v hv ↦ (hu v hv).1, oUo.1, oUo.keep K₃ F₄,
    slotWords33_staged_keep stπ₃ (Or.inl rfl) F₄ fun a h ↦ Or.inl (W₄ a h),
    slotWords33_staged_keep stS₃ (Or.inr rfl) F₄ fun a h ↦ Or.inl (W₄ a h),
    bw₃.frame F₄ fun a l u ↦ (lay36W_off_conv 8 a l u).1,
    rowList_frame F₄ l1₃ (ty31CW_off (by decide) cells1),
    rowList_frame F₄ l2₃ (ty31CW_off (by decide) cells2), by simpa using c190₄, c191₄,
    ((((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inl h))).trans
      (F₃'.mono fun a h ↦ Or.inr (Or.inr (Or.inl h)))).trans
      (F₄.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))), ?_⟩
  unfold cv33SetCost at hk₁ hk₂ hk₄ ⊢
  omega

end Calls

section Batch

variable {n : ℕ}

public structure BatchPre37 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow rowB : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop where
  cur : Cur37 Ready ctx L padS u j m
  jc : Holds m 176 (j : ℕ)
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item ((t : ℕ) + 1)
  stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t)
  words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m
  l1 : RowList74 m (slotBase74 n 1) (L.pieceRows74 p crow)
  canon1 : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
    ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card
  lr1 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v)
  l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB)
  canon2 : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
    ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card
  lr2 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v)

public theorem BatchPre37.frame {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre37 Ready ctx L padS u j t p crow rowB m) (F : FrameOn W m m')
    (cur' : Cur37 Ready ctx L padS u j m')
    (hc : ∀ a, W a → a ≠ 176 ∧ a ≠ 178 ∧ a ≠ 182)
    (hS : ∀ a, lay31OrdSlot n slot33StageDst ≤ a → a < lay31OrdSlot n slot33StageDst + n → ¬ W a)
    (hR : ∀ a, lay33Route n ≤ a → a < lay33Route n + n → ¬ W a)
    (hL : ∀ a, slotBase74 n 1 ≤ a → a < slotBase74 n 3 → ¬ W a) :
    BatchPre37 Ready ctx L padS u j t p crow rowB m' := by
  have hbig := word_big n
  have Fa := lay33_facts n
  have S := ty33_slots n
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  have cells1 := type74_cells h.cur.keep.static h.canon1
  have cells2 := type74_cells h.cur.keep.static h.canon2
  refine ⟨cur', holds_frame F h.jc (by omega) fun w ↦ (hc _ w).1 rfl,
    holds_frame F h.c178 (by unfold ctl74Piece; omega) fun w ↦ (hc _ w).2.1 rfl,
    holds_frame F h.c182 (by unfold ctl74Item; omega) fun w ↦ (hc _ w).2.2 rfl,
    h.stS.frame (by decide) F hS, routeWords33_frame h.words F (by omega) hR,
    rowList_frame F h.l1 fun a l u ↦ hL a l (by omega), h.canon1, h.lr1,
    rowList_frame F h.l2 fun a l u ↦ hL a (by omega) (by omega), h.canon2, h.lr2⟩

public theorem BatchPre37.local
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre37 Ready ctx L padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → local36Writes n a) :
    BatchPre37 Ready ctx L padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have off := fun a w ↦ local36_num n a (hW a w)
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e' : lay31OrdSlot n slot33StageDst = 29 * seg n + 4 * n := by
    rw [e]; unfold slot33StageDst; ring
  refine h.frame F (cur37_local_frame hbfs h.cur F hW) (fun a w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)

set_option maxHeartbeats 400000 in

public theorem calls37_post
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {I : Finset (Fin n)} {π : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) (hIH : I ⊆ routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (stπ : SlotWords33 m slot33StageSrc π) (bw : BatchWords36 L p I m) :
    MemSpec bt37Calls m fun k m' ↦ ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p I π oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧ SlotWords33 m' slot33StageSrc π ∧
      FrameOn (bt36CW n) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I
          (ordC33 ctx u j (prevType31 t)) π +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) I (ordS33 ctx u j t) π +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1)) I π (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) := by
  refine MemSpec.mono (bt37Calls_spec pre.cur.keep hp ht hIH stπ pre.stS bw pre.l1 pre.canon1
    (fun v hv ↦ pre.lr1 v (hIH hv)) pre.l2 pre.canon2 (fun v hv ↦ pre.lr2 v (hIH hv)) pre.c178
    pre.c182) ?_
  rintro k m' ⟨oA, oB, uu, oU, uc, ok, huc, l8, K', stπ', stS', -, l1', l2', -, -, F, hk⟩
  have hbig := word_big n
  have Fa := lay33_facts n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have W : ∀ a, bt36CW n a → type31Writes n a := bt36CW_type n
  have cur' := cur37_type33_frame hbfs pre.cur (F.mono fun a h ↦ Or.inl (W a h)) K'.static
    K'.posClean
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, ⟨cur', cell_keep_t31 F W (a := 176) (by omega)
    (by omega) (by omega) pre.jc, cell_keep_t31 F W (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre.c178,
    cell_keep_t31 F W (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) pre.c182, stS',
    routeWords33_type31 pre.words (by omega) (by omega) (F.mono W), l1', pre.canon1, pre.lr1, l2',
    pre.canon2, pre.lr2⟩, stπ', F, hk⟩

set_option maxHeartbeats 400000 in

public theorem bt37DenseTail_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (bor : BatchOrderReady36 ctx L Ps padS padD u j t (some g) m) :
    MemSpec (.seq (scan36 (setTD gC) tstD) bt37Calls) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧ Holds m' gC g ∧
      FrameOn (fun a ↦ local36Writes n a ∨ bt36CW n a) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        144 * (L.piece p).card + 193 := by
  have hbig := word_big n
  have LF := lay36_facts n
  have Fa := lay33_facts n
  refine MemSpec.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₄ m₄ ⟨⟨bw₄, -, -⟩, F₄, hk₄⟩
  have pre₄ := pre.local hbfs F₄ (scan36Writes_local n)
  have off₄ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have bor₄ : BatchOrderReady36 ctx L Ps padS padD u j t (some g) m₄ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₄ fun a l u w ↦ by
      have := local36_num n a (off₄ a w); omega
  have g₄ : Holds m₄ gC g := holds_frame F₄ cgC (by omega) fun w ↦ by
    have := local36_num n _ (off₄ _ w); omega
  refine MemSpec.mono (calls37_post hbfs pre₄ hp ht (hBatch_sub_H ctx L _ j _ p _) bor₄ bw₄)
    ?_
  rintro k₅ m₅ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₅, bor₅, F₅, hk₅⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₅, bor₅,
    cell_keep_t31 F₅ (bt36CW_type n) (by omega) (by omega) (by omega) g₄,
    (F₄.mono fun a h ↦ Or.inl (off₄ a h)).trans (F₅.mono fun a h ↦ Or.inr h), by omega⟩

set_option maxHeartbeats 400000 in

public theorem bt37DenseRest_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = []) (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty)
    (so : ScanOut36 L p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) m) :
    MemSpec (.seq smp36 (.seq ordCells36 (.seq
        (ord36Call bfs (symPar33 (.auxiliary t)) slot33StageSrc 189 190)
        (.seq (scan36 (setTD gC) tstD) bt37Calls)))) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧ Holds m' gC g ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        ordCost33 T n ctx.Δ + 144 * (L.piece p).card + 57 * ctx.Δ + 603 := by
  set I := hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) with hIdef
  have st := pre.cur.keep.static
  have hbig := word_big n
  have LF := lay36_facts n
  have Fa := lay33_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hc : 0 < I.card := Finset.card_pos.2 hne
  have hDD : ctx.Δ ≤ ctx.Δ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hDn : ctx.Δ ≤ n := hDD.trans hΔ
  have cells1 := type74_cells st pre.canon1
  have cells2 := type74_cells st pre.canon2
  obtain ⟨bw₀, ml₀, c52₀⟩ := so

  refine MemSpec.bind (smp36_spec hc st pre.cur.keep.dir pre.cur.draws hΔ ml₀ c52₀) ?_
  rintro k₁ m₁ ⟨samp, F₁, hk₁⟩
  have W₁ : ∀ a, ((60 ≤ a ∧ a < 70) ∨ sample36Writes n a) → local36Writes n a := fun a h ↦ by
    unfold sample36Writes at h; unfold local36Writes; omega
  have pre₁ := pre.local hbfs F₁ W₁
  have g₁ : Holds m₁ gC g := holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (W₁ _ w); omega

  refine MemSpec.bind (ordCells36_spec pre₁.cur.keep.static pre₁.cur.keep.dir) ?_
  rintro k₂ m₂ ⟨c189, c190, F₂, hk₂⟩
  have pre₂ := pre₁.local hbfs F₂ fun a h ↦ by unfold local36Writes; omega
  have g₂ : Holds m₂ gC g := holds_frame F₂ g₁ (by omega) (by omega)
  have samp₂ : ∀ i : Fin (ctx.Δ ^ 2), (i : ℕ) < ctx.Δ →
      Holds m₂ (lay36Sample n + i) (dEntry36 L I hc u i).val := fun i hi ↦
    holds_frame F₂ (samp i hi) (by omega) (by omega)

  have hE : denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g = I :=
    denseSet_eq_of_mem_denseEnum36 ctx L ctx.Δ st.valid j ((t : ℕ) + 1) hpP
      ((mem_denseEnum36 ctx L ctx.Δ j _ p g).2 hne)
  have hI' : (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g).Nonempty := hE ▸ hne
  have hlen : (denseSample36 L (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) hI' u ctx.Δ ++
      padD j g u).length = ctx.Δ := by
    rw [hpad, List.append_nil, denseSample36_length, Nat.min_eq_left hDD]
  have sample : SampleAt36 n (lay36Sample n) _ (denseW36 ctx L Ps padD u j t g hI') m₂ := by
    unfold denseW36
    rw [hpad]
    exact sample_dense36 hE hI' hc hDD (by omega) (by omega) samp₂
  refine MemSpec.bind (dense37Call_safe hbfs pre₂.cur pre₂.jc hd t g hI' (by rw [hlen]; omega)
    sample (cB := 189) (cK := 190) (by omega) (by omega) c189 (by rw [hlen]; exact c190)) ?_
  rintro k₃ m₃ ⟨bor, cur₃, -, rl₃, rw₃, sw₃, cl₃, F₃, hk₃⟩
  rw [hlen] at hk₃
  have pre₃ : BatchPre37 Ready ctx L padS u j t p crow rowB m₃ :=
    ⟨cur₃, cl₃ _ _ (by omega) (by omega) pre₂.jc,
      cl₃ _ _ (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre₂.c178,
      cl₃ _ _ (by unfold ctl74Item; omega) (by unfold ctl74Item; omega) pre₂.c182,
      sw₃ _ _ (by decide) (by decide) pre₂.stS, rw₃ _ _ pre₂.words, rl₃ 1 _ cells1 pre₂.l1,
      pre.canon1, pre.lr1, rl₃ 2 _ cells2 pre₂.l2, pre.canon2, pre.lr2⟩
  have g₃ : Holds m₃ gC g := cl₃ _ _ (by omega) (by omega) g₂
  refine MemSpec.mono (bt37DenseTail_spec hbfs pre₃ hp ht hgC g₃ hg bor) ?_
  rintro k₅ m₅ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₅, bor₅, g₅, F₅, hk₅⟩
  rw [← hIdef] at hk₅
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₅, bor₅, g₅, ?_, by omega⟩
  exact (((F₁.mono fun a h ↦ Or.inl (W₁ a h)).trans
    (F₂.mono fun a h ↦ Or.inl (by unfold local36Writes; omega))).trans
    (F₃.mono fun a h ↦ Or.inr (Or.inl h))).trans
    (F₅.mono fun a h ↦ h.elim (fun h' ↦ Or.inl h') fun h' ↦ Or.inr (Or.inr (Or.inr h')))

set_option maxHeartbeats 400000 in

public theorem batch37Dense_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = []) (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) :
    MemSpec (bt37Dense bfs (symPar33 (.auxiliary t)) gC) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧ Holds m' gC g ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        ordCost33 T n ctx.Δ + 288 * (L.piece p).card + 57 * ctx.Δ + 800 := by
  have hbig := word_big n
  have hc : 0 < (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).card := Finset.card_pos.2 hne
  have hcn : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).card ≤ n :=
    (Finset.card_le_univ _).trans (by simp)
  have LF := lay36_facts n
  unfold bt37Dense
  refine MemSpec.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local hbfs F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ gC g := holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  have c52 := so.2.2
  unfold Holds at c52
  refine MemSpec.mono (iteCell_nonzero_spec c52 (ofNat_word_ne_zero hc (by omega))
    (bt37DenseRest_spec hbfs pre₁ hp hpP ht hgC g₁ hg hΔ hd hpad hne so)) ?_
  rintro k m' ⟨k₀, rfl, oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, g', F, hk⟩
  exact ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, g',
    (F₁.mono fun a h ↦ Or.inl (scan36Writes_local n a h)).trans F, by omega⟩

set_option maxHeartbeats 400000 in

public theorem batch37Dense_empty
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182) (cgC : Holds m gC g)
    (hg : DenseGrp L ctx.Δ g) (he : hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) = ∅)
    (sp : SymPar33) :
    MemSpec (bt37Dense bfs sp gC) m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧ Holds m' gC g ∧
      FrameOn (local36Writes n) m m' ∧ k ≤ 144 * (L.piece p).card + 200 := by
  have hbig := word_big n
  have LF := lay36_facts n
  unfold bt37Dense
  refine MemSpec.bind (scanD36_spec pre.cur.keep.static pre.cur.keep.dir pre.c178 pre.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) ⟨by omega, by omega⟩ cgC hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have c52 := so.2.2
  rw [he, Finset.card_empty] at c52
  unfold Holds at c52
  refine MemSpec.mono (iteCell_zero_spec c52 (skipStmt_spec m₁)) ?_
  rintro k m' ⟨k₀, rfl, rfl, rfl⟩
  exact ⟨pre.local hbfs F₁ (scan36Writes_local n), holds_frame F₁ cgC (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega,
    F₁.mono (scan36Writes_local n), by omega⟩

set_option maxHeartbeats 400000 in

public theorem batch37Sparse_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty) :
    MemSpec bt37Sparse m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (pi36 ctx L ctx.Δ t Ps padS padD j none u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
        conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
        conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u) (ordC33 ctx u j t) +
        3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
        36 * n + 144 * (L.piece p).card + 280 := by
  have hbig := word_big n
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have σ36 := pre.cur.keep.static.sigma_eq
  have c193 : Holds m 193 n := pre.cur.keep.static.dirs.dir.1
  have hc : 0 < (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).card := Finset.card_pos.2 hne
  have hcn : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).card ≤ n :=
    (Finset.card_le_univ _).trans (by simp)
  unfold bt37Sparse
  refine MemSpec.bind (batchReady36_sparse (Ps := Ps) (padD := padD) t ht σ36 pre.cur.sparse
    pre.cur.keep.dir c193 pre.c182) ?_
  rintro k₁ m₁ ⟨bor, F₁, hk₁⟩
  have hF := fun a h ↦ stage36_frame n a h
  have K₁ := keep37_low pre.cur.keep F₁ (fun a h ↦ (hF a h).1) (fun a h ↦ (hF a h).2.1)
  have cur₁ := cur37_type33_frame hbfs pre.cur (F₁.mono fun a h ↦ (hF a h).1) K₁.static
    K₁.posClean
  have pre₁ := pre.frame F₁ cur₁ (fun a h ↦ ⟨(hF a h).2.2.1, (hF a h).2.2.2.1, (hF a h).2.2.2.2.1⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.1 ⟨l, u⟩) (fun a l u h ↦ (hF a h).2.2.2.2.2.2.1 ⟨l, u⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.2.2.1 ⟨l, u⟩)
  refine MemSpec.bind (scanS36_spec pre₁.cur.keep.static pre₁.cur.keep.dir pre₁.c178 pre₁.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) hΔ) ?_
  rintro k₂ m₂ ⟨so, F₂, hk₂⟩
  have off₂ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have pre₂ := pre₁.local hbfs F₂ off₂
  have bor₂ : BatchOrderReady36 ctx L Ps padS padD u j t none m₂ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₂ fun a l u w ↦ by
      have := local36_num n a (off₂ a w); omega
  have c52 := so.2.2
  unfold Holds at c52
  refine MemSpec.mono (iteCell_nonzero_spec c52 (ofNat_word_ne_zero hc (by omega))
    (calls37_post hbfs pre₂ hp ht (hBatch_sub_H ctx L _ j _ p _) bor₂ so.1)) ?_
  rintro k m' ⟨k₀, rfl, oA, oB, uu, oU, uc, ok, huc, l8, pre', bor', F, hk⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor', ?_, by omega⟩
  exact ((F₁.mono fun a h ↦ Or.inr (Or.inr (Or.inl h))).trans
    (F₂.mono fun a h ↦ Or.inl (off₂ a h))).trans (F.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))

set_option maxHeartbeats 400000 in

public theorem batch37Sparse_empty
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m) (ht : 0 < (t : ℕ))
    (hΔ : ctx.Δ ^ 2 ≤ n) (he : hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none = ∅) :
    MemSpec bt37Sparse m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧ FrameOn (batch36Writes n) m m' ∧
      k ≤ 36 * n + 144 * (L.piece p).card + 280 := by
  have hbig := word_big n
  have σ36 := pre.cur.keep.static.sigma_eq
  have c193 : Holds m 193 n := pre.cur.keep.static.dirs.dir.1
  unfold bt37Sparse
  refine MemSpec.bind (batchReady36_sparse (Ps := Ps) (padD := padD) t ht σ36 pre.cur.sparse
    pre.cur.keep.dir c193 pre.c182) ?_
  rintro k₁ m₁ ⟨bor, F₁, hk₁⟩
  have hF := fun a h ↦ stage36_frame n a h
  have K₁ := keep37_low pre.cur.keep F₁ (fun a h ↦ (hF a h).1) (fun a h ↦ (hF a h).2.1)
  have cur₁ := cur37_type33_frame hbfs pre.cur (F₁.mono fun a h ↦ (hF a h).1) K₁.static
    K₁.posClean
  have pre₁ := pre.frame F₁ cur₁ (fun a h ↦ ⟨(hF a h).2.2.1, (hF a h).2.2.2.1, (hF a h).2.2.2.2.1⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.1 ⟨l, u⟩) (fun a l u h ↦ (hF a h).2.2.2.2.2.2.1 ⟨l, u⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.2.2.1 ⟨l, u⟩)
  refine MemSpec.bind (scanS36_spec pre₁.cur.keep.static pre₁.cur.keep.dir pre₁.c178 pre₁.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) hΔ) ?_
  rintro k₂ m₂ ⟨so, F₂, hk₂⟩
  have off₂ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have Fa := lay33_facts n
  have LF := lay36_facts n
  have bor₂ : BatchOrderReady36 ctx L Ps padS padD u j t none m₂ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₂ fun a l u w ↦ by
      have := local36_num n a (off₂ a w); omega
  have c52 := so.2.2
  rw [he, Finset.card_empty] at c52
  unfold Holds at c52
  refine MemSpec.mono (iteCell_zero_spec c52 (skipStmt_spec m₂)) ?_
  rintro k m' ⟨k₀, rfl, rfl, rfl⟩
  exact ⟨pre₁.local hbfs F₂ off₂, bor₂, (F₁.mono fun a h ↦ Or.inr (Or.inr (Or.inl h))).trans
    (F₂.mono fun a h ↦ Or.inl (off₂ a h)), by omega⟩

public theorem conv37Charge_add (cg K c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    conv37Charge cg c ctx L j p f I so ta + K * (n + 1) ≤
      conv37Charge (cg + K) c ctx L j p f I so ta := by
  unfold conv37Charge
  set X := legPieceCost37 ctx L j p f I so ta
  set Q := (lg31 n + 1) ^ c
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have h1 : n + 1 ≤ Q * (1 + n + X) :=
    calc n + 1 ≤ 1 + n + X := by omega
      _ ≤ Q * (1 + n + X) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : K * (n + 1) ≤ K * Q * (1 + n + X) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h1
  have e : (cg + K) * Q * (1 + n + X) = cg * Q * (1 + n + X) + K * Q * (1 + n + X) := by ring
  omega

end Batch

end BeyondImp037Batch

#print axioms BeyondImp037Batch.bt37Progs_eq
#print axioms BeyondImp037Batch.Cur37.orders
#print axioms BeyondImp037Batch.cur37_of_cur36
#print axioms BeyondImp037Batch.cur37_type33_frame
#print axioms BeyondImp037Batch.cur37_sample_frame
#print axioms BeyondImp037Batch.cur37_local_frame
#print axioms BeyondImp037Batch.dense37Call_safe
#print axioms BeyondImp037Batch.bt37Calls_spec
#print axioms BeyondImp037Batch.BatchPre37.frame
#print axioms BeyondImp037Batch.BatchPre37.local
#print axioms BeyondImp037Batch.calls37_post
#print axioms BeyondImp037Batch.bt37DenseTail_spec
#print axioms BeyondImp037Batch.bt37DenseRest_spec
#print axioms BeyondImp037Batch.batch37Dense_spec
#print axioms BeyondImp037Batch.batch37Dense_empty
#print axioms BeyondImp037Batch.batch37Sparse_spec
#print axioms BeyondImp037Batch.batch37Sparse_empty
#print axioms BeyondImp037Batch.conv37Charge_add
