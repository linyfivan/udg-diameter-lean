module

public import BeyondImp038DenseCandAudit
public import BeyondImp037RoundTypeAudit
public import BeyondImp037NPQ5SafeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038Type

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp037Call BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Batch BeyondImp037TwoBatch
  BeyondImp037Loop BeyondImp037CallFam BeyondImp037TypeRest BeyondImp037RoundType
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038DenseMid BeyondImp038FullSave BeyondImp038ReqPrep BeyondImp038DenseCand

section Progs

@[expose] public def ty38URest : Stmt := .seq ty33Cls (.seq ty37Conv2 (.seq hLoop38U stitch33))

@[expose] public def ty38Tail : Stmt :=
  .seq (subConstCell 151 182 1) (iteCell 151 cv37T3d (disp36 150 151 (fun _ ↦ ty38URest) 1 35))

@[expose] public def round38Type : Stmt := .seq ty37Front ty38Tail

public theorem round38TypeProgs_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    ty38Rest bfs t = restWith ty37Conv2 (hLoop38 bfs t) ∧
    ty38URest = restWith ty37Conv2 hLoop38U ∧
    round37Type bfs = roundTypeWith ty37Front cv37T3d (ty37RestN bfs) ∧
    round38Type = roundTypeWith ty37Front cv37T3d (fun _ ↦ ty38URest) :=
  ⟨rfl, rfl, rfl, rfl⟩

public theorem ty38URest_realFree : ty38URest.RealFree = true := rfl
public theorem ty38Tail_realFree : ty38Tail.RealFree = true := rfl

end Progs

section Frame

variable {n : ℕ}

public theorem round31_low38 {a : ℕ} (h : round31Writes n a) : a < segBase n arenaSeg38 := by
  by_contra hc
  exact (arena38_not_037 (n := n) (by omega)).2.1 h

public theorem type33_low38 {a : ℕ} (h : type33Writes n a) : a < segBase n arenaSeg38 := by
  obtain ⟨-, -, -, -, -, -, ty, -⟩ := writes33_sub_round31 n a
  exact round31_low38 (ty h)

public theorem ty36Rest_low38 {a : ℕ} (h : ty36RestWrites n a) : a < segBase n arenaSeg38 :=
  round31_low38 (ty36RestWrites_round31 n a h)

public theorem round36Type_low38 {a : ℕ} (h : round36TypeWrites n a) :
    a < segBase n arenaSeg38 := by
  rcases h with h | h
  · exact type33_low38 h
  · exact ty36Rest_low38 h

public theorem arenaW38_num {a : ℕ} (h : arenaW38 n a) : 37 * seg n ≤ a := h.1

end Frame

section Rec

variable {n : ℕ}

public structure Type38Rec (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type36Run n) : Prop where
  ok : r.Ok K ctx L u j p t
  zero : (t : ℕ) = 0 → r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])
  hu : 0 < (t : ℕ) →
    r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p)
  dense : 0 < (t : ℕ) → ∀ (g : Fin L.G), ∀ v ∈ hB38 ctx L j t p g,
    r.oHU v = cumRows36 ctx L u j t p v
  cum : 0 < (t : ℕ) → r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU
  sparse : 0 < (t : ℕ) → (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
    BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
      (pi36 ctx L ctx.Δ t Ps padS padD j none u)

public theorem dense_of_hu {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {oHU : Fin n → List (ℕ × ℕ)}
    (h : oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))
    (g : Fin L.G) : ∀ v ∈ hB38 ctx L j t p g, oHU v = cumRows36 ctx L u j t p v := by
  intro v hv
  have hH := hBatch_sub_H ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) hv
  rw [h]
  simp [restr36, hH]

public theorem Type38Rec.of_zero {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {p : Fin L.count} {t : Fin ctx.σ} {r : Type36Run n}
    (h0 : (t : ℕ) = 0) (ok : r.Ok K ctx L u j p t)
    (e : r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])) :
    Type38Rec K ctx L Ps padS padD u j p t r :=
  ⟨ok, fun _ ↦ e, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega),
    fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩

end Rec

section Tail

variable {n : ℕ}

@[expose] public noncomputable def ty38URestCost (ctx : Section74Context n) (L : StaticData74 n)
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
    hLoop38UCost ctx L Ps padS padD u j t p crow +
    (100 * ∑ v ∈ L.piece p \ L.bd, (cum v).length + 406 * (L.piece p).card + 150)

set_option maxHeartbeats 1000000 in

public theorem ty38URest_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec ty38URest m fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      r.o3 = o3 ∧ r.q = q ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      r.Ok K0 ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ ty38URestCost ctx L Ps padS padD u j t p crow r.cum +
        pot38 L p t F := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, bankL, c178, -, -⟩ := id base
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have e37 : segBase n arenaSeg38 = 37 * seg n := rfl
  have WC : ∀ a, ty33ClsW n a → type33Writes n a := fun a h ↦ (ty33ClsW_facts n a h).2.1
  have W34 : ∀ a, (ty31CW n 3 a ∨ ty31CW n 4 a) → type33Writes n a := fun a h ↦ by
    rcases h with h | h
    · exact Or.inl (ty31CW_type n 3 a h)
    · exact Or.inl (ty31CW_type n 4 a h)
  have WS : ∀ a, stitch33Writes n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).2.2.1 h).1
  unfold ty38URest

  refine MemSpec.bind (ty37Cls_spec K c178 qok l2 l7 cfacts cbd) ?_
  rintro k₁ m₁ ⟨words₁, -, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ WC K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have cur₁ := cur37_type33_frame hbfs cur (F₁.mono WC) K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) c183
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ type33_low38 (WC a h)

  refine MemSpec.bind (ty37Conv2_spec ht hp hSb base₁ sS₁ words₁ qok l2₁ l7₁ cfacts cbd) ?_
  rintro k₂ m₂ ⟨oX, oY, oXo, oYo, lX₂, l2₂, l7₂, base₂, sS₂, words₂, F₂, hk₂⟩
  obtain ⟨K₂, -, c178₂, c182₂, c181₂⟩ := id base₂
  have cur₂ := cur37_type33_frame hbfs cur₁ (F₂.mono W34) K₂.static K₂.posClean
  have jc₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) jc₁
  have c183₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) c183₁
  have cache₂ := cacheFamilyOK38_frame_low cache₁ F₂ fun a h ↦ type33_low38 (W34 a h)
  have cellsX := type74_cells K₂.static oXo.2.1
  have cellsY := type74_cells K₂.static oYo.2.1
  have g175₂ : Holds m₂ convRCell74 (pieceGround74 ctx L p).card := oYo.2.2.2.2.2.1

  have spre := savePre37_of_ty35 cur₂ jc₂ c178₂ c182₂ sS₂ words₂ qok l2₂ l7₂ cfacts cbd
  refine MemSpec.bind (hLoop38U_spec (Ps := Ps) (padD := padD) hbfs spre
    (denseSources38_of_ty qok cfacts) cache₂ calls g175₂ c181₂ c183₂ hp ht hΔ) ?_
  rintro k₃ m₃ ⟨F, cache₃, touch, list8, recS, preL, r175, r181, r183, r191, F₃, hk₃⟩
  have off3 : ∀ a, (type36PortWrites n a ∨ arenaW38 n a) →
      (a < 8 * seg n ∨ 11 * seg n ≤ a) ∧ ¬ (16 * seg n ≤ a ∧ a < 18 * seg n) := fun a h ↦ by
    rcases h with h | h
    · exact port36_num n a h
    · have := arenaW38_num h
      omega
  have lX₃ := ty33_slotKeep F₃ lX₂ cellsX fun a h ↦ by have := (off3 a h).2; omega
  have lY₃ := ty33_slotKeep F₃ oYo.1 cellsY fun a h ↦ by have := (off3 a h).2; omega
  have bank₃ : RowList74 m₃ Sb (L.pieceRows74 p prow) := by
    obtain ⟨-, bl, -, -, -⟩ := id base₂
    exact rowList_frame F₃ bl fun a l u w ↦ by have := (off3 a w).1; omega
  have base₃ : Ty37Base ctx L u j t p Sb prow m₃ :=
    ⟨preL.cur.keep, bank₃, preL.c178, preL.c182, r181⟩
  have fH := hRows38 (u := u) (j := j) (t := t) (p := p)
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
  have cache₄ := cacheFamilyOK38_frame_low cache₃ F₄ fun a h ↦ type33_low38 (WS a h)
  refine ⟨⟨o3, q, oX, oY, restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p), stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))⟩, F,
    rfl, rfl, rfl, rfl,
    ⟨ho3, ho3off, qok, fun _ ↦ fX, fun _ ↦ fY, fun _ ↦ fH,
      fun _ v hv ↦ ⟨oXo.2.2.2.1 v hv, oYo.2.2.2.1 v hv, offH v hv⟩, okI, okB⟩,
    rows, recS, base₃.frame hSb F₄ WS K₄,
    cur37_type33_frame hbfs preL.cur (F₄.mono WS) K₄.static K₄.posClean,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) preL.jc,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) r183, cache₄, touch, ?_, ?_⟩
  · have G₁ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m m₁ :=
      F₁.mono fun a h ↦ Or.inl (Or.inl h)
    have G₂ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m₁ m₂ := F₂.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
    have G₃ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m₂ m₃ := F₃.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr h
    have G₄ : FrameOn (fun a ↦ ty36RestWrites n a ∨ arenaW38 n a) m₃ m₄ :=
      F₄.mono fun a h ↦ Or.inl (Or.inr (Or.inr (Or.inr (Or.inr h))))
    exact ((G₁.trans G₂).trans G₃).trans G₄
  · dsimp only [ty38URestCost]
    omega

end Tail

section TypeProg

variable {n : ℕ}

@[expose] public noncomputable def ty38TailCost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ))
    (r : Type36Run n) : ℕ :=
  6 + if 0 < (t : ℕ) then 3 + disp36Over + ty38URestCost ctx L Ps padS padD u j t p crow r.cum
    else 4 + (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
      (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + cv33SetCost)

@[expose] public noncomputable def round38TypeCost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ))
    (r : Type36Run n) : ℕ :=
  stage33Cost n + (conv37Charge convCoef37 2 ctx L j p .previousFull
      (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
      cv33SetCost) + (r.q.cost + q5TypedGlue74) +
    ty38TailCost cg ctx L Ps padS padD u j t p crow r

set_option maxHeartbeats 1000000 in

public theorem disp38Rest_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m₁ m₀ : Mem (wordWidth 96 n)}
    (hpos : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (l7 : RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m₁) (jc : Holds m₁ 176 (j : ℕ)) (c183 : Holds m₁ 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m₁) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n)
    (f₀ : FrameOn (fun a ↦ a = 151) m₁ m₀) (h151 : Holds m₀ 151 (t : ℕ)) :
    MemSpec (disp36 150 151 (fun _ ↦ ty38URest) 1 35) m₀ fun k m'' ↦
      ∃ (r : Type36Run n) (F : CacheFamily38),
      r.o3 = o3 ∧ r.q = q ∧ r.Ok K0 ctx L u j p t ∧
      RowList74 m'' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m'' ∧ Cur37 Ready ctx L padS u j m'' ∧
      Holds m'' 176 (j : ℕ) ∧ Holds m'' 183 x₃ ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      CacheFamilyOK38 ctx L F m'' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m₁ m'' ∧
      k + pot38 L p t F₀ ≤ disp36Over + ty38URestCost ctx L Ps padS padD u j t p crow r.cum +
        pot38 L p t F := by
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := pre.2.2.2.2.1.1.static.sigma_eq
  have tlt := t.isLt
  refine disp36_spec 35 1 h151 (by omega) (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  intro m' d F' hd
  show MemSpec ty38URest m' _
  have Fg : FrameOn (fun a ↦ a = 150 ∨ a = 151) m₁ m' :=
    (f₀.mono fun a h ↦ Or.inr h).trans (F'.mono fun a h ↦ Or.inl h)
  have WG : ∀ a, (a = 150 ∨ a = 151) → type33Writes n a := glue36_type33 n
  have pre' := ty37Pre_glue pre hSb Fg
  obtain ⟨-, -, -, -, ⟨K', -, -, -, -⟩, -, -⟩ := id pre'
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  have cur' := cur37_type33_frame hbfs cur (Fg.mono WG) K'.static K'.posClean
  have jc' := cell_keep_t33 Fg WG (by omega) (by omega) (Or.inl (by omega)) jc
  have c183' := cell_keep_t33 Fg WG (by omega) (by omega) (Or.inl (by omega)) c183
  have l7' := ty33_slotKeep Fg l7 (type74_cells K₁.static (ty33_canonC cfacts cbd))
    fun a h ↦ by omega
  have cache' := cacheFamilyOK38_frame_low cache Fg fun a h ↦ type33_low38 (WG a h)
  refine MemSpec.mono (ty38URest_spec (Ps := Ps) (padD := padD) hbfs hpos hp hΔ hSb pre' l7'
    cfacts cbd cur' jc' c183' cache' calls) ?_
  rintro k m'' ⟨r, F, ro3, rq, rHU, rcum, rok, l7'', recS, base'', cur'', jc'', c183'', cache'',
    touch, F'', hk''⟩
  refine ⟨r, F, ro3, rq, rok, l7'', base'', cur'', jc'', c183'', rHU, rcum, recS, cache'', touch,
    (Fg.mono fun a h ↦ Or.inl (Or.inl (WG a h))).trans (F''.mono fun a h ↦ ?_), ?_⟩
  · rcases h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · unfold disp36Over
    omega

set_option maxHeartbeats 1000000 in

public theorem ty38Tail_spec {cg : ℕ} {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m₁ : Mem (wordWidth 96 n)}
    (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (hcrow : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m₁) (jc : Holds m₁ 176 (j : ℕ)) (c183 : Holds m₁ 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m₁) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec ty38Tail m₁ fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      r.o3 = o3 ∧ r.q = q ∧ Type38Rec K0 ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m₁ m' ∧
      k + pot38 L p t F₀ ≤ ty38TailCost cg ctx L Ps padS padD u j t p crow r + pot38 L p t F := by
  have hbig := word_big n
  have low := low_le_seg n
  obtain ⟨-, -, -, -, ⟨K₁, -, -, c182₁, -⟩, -, -⟩ := id pre
  have σ36 := K₁.static.sigma_eq
  have tlt := t.isLt
  unfold ty38Tail
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1)
    (a := (t : ℕ) + 1) c182₁) ?_
  rintro k₀ m₀ ⟨hk₀, hm₀⟩
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) =
      some (.word (BitVec.ofNat _ ((t : ℕ) + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
  ·
    refine MemSpec.iteCell_zero (by rw [h151, h0]; rfl) ?_
    refine MemSpec.mono (ty37TailOne_spec (cg := cg) h0 hp hSb pre f₀) ?_
    rintro k m' ⟨r, ro3, rq, rok, l7, base', F', eX, eY, eHU, hk'⟩
    obtain ⟨K', -, -, -, -⟩ := id base'
    have Fall : FrameOn (type33Writes n) m₁ m' := F'
    have hn0 : ¬ 0 < (t : ℕ) := by omega
    refine ⟨r, F₀, ro3, rq, Type38Rec.of_zero h0 rok ⟨eX, eY, eHU⟩, l7, base',
      cur37_type33_frame hbfs cur Fall K'.static K'.posClean,
      cell_keep_t33 Fall (fun a h ↦ h) (by omega) (by omega) (Or.inl (by omega)) jc,
      cell_keep_t33 Fall (fun a h ↦ h) (by omega) (by omega) (Or.inl (by omega)) c183,
      cacheFamilyOK38_frame_low cache Fall fun a h ↦ type33_low38 h,
      Touch38.refl _ _ _ _, Fall.mono fun a h ↦ Or.inl (Or.inl h), ?_⟩
    subst hk₀
    unfold ty38TailCost
    simp only [hn0, ↓reduceIte]
    omega
  ·
    refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    have h151' : Holds m₀ 151 (t : ℕ) := by
      show m₀ (BitVec.ofNat _ 151) = _
      rw [h151, Nat.add_sub_cancel]
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    refine MemSpec.mono (disp38Rest_spec (Ps := Ps) (padD := padD) (x₃ := x₃) hbfs hpos hp hΔ
      hSb pre clist cfacts cbd cur jc c183 cache calls f₀ h151') ?_
    rintro k m'' ⟨r, F, ro3, rq, rok, l7'', base'', cur'', jc'', c183'', rHU, rcum, recS, cache'',
      touch, F'', hk''⟩
    refine ⟨r, F, ro3, rq, ⟨rok, fun h ↦ absurd h (by omega), fun _ ↦ rHU,
        fun _ ↦ dense_of_hu rHU, fun _ ↦ rcum, fun _ ↦ recS⟩, l7'', base'', cur'', jc'', c183'',
      cache'', touch, F'', ?_⟩
    subst hk₀
    unfold ty38TailCost
    simp only [hpos, ↓reduceIte]
    omega

set_option maxHeartbeats 1000000 in

public theorem round38Type_spec {cg : ℕ} {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (cur : Cur37 Ready ctx L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    MemSpec round38Type m fun k m' ↦ ∃ (r : Type36Run n) (F : CacheFamily38),
      Type38Rec (queryConsts74 Tq C C1 ε n 1000) ctx L Ps padS padD u j p t r ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      CacheFamilyOK38 ctx L F m' ∧
      Touch38 F₀ F t (L.pieceGrpStart p) (L.pieceGrpStart p + L.pieceGrpCount p) ∧
      FrameOn (fun a ↦ round36TypeWrites n a ∨ arenaW38 n a) m m' ∧
      k + pot38 L p t F₀ ≤ round38TypeCost cg ctx L Ps padS padD u j t p crow r +
        pot38 L p t F := by
  have hSb := ty33_hSb bLo bHi
  have K := cur.keep
  have base : Ty37Base ctx L u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have hbig := word_big n
  have low := low_le_seg n
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  unfold round38Type

  refine MemSpec.bind (ty37Front_spec rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, hk₁⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  have cur₁ := cur37_type33_frame hbfs cur F₁ K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183
  have cache₁ := cacheFamilyOK38_frame_low cache F₁ fun a h ↦ type33_low38 h
  have hcrow₁ : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [] := fun hpos ↦ by
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have cells := type74_cells K.static (ty33_canonC cfacts cbd)
    exact ⟨clist.of_same (s₁.mono (by have := ty33_slots n; omega)
      (by have := ty33_slots n; omega)), cfacts, cbd⟩

  refine MemSpec.mono (ty38Tail_spec (cg := cg) (Ps := Ps) (padD := padD) (x₃ := x₃) hbfs hp hΔ
    hSb pre hcrow₁ cur₁ jc₁ c183₁ cache₁ calls) ?_
  rintro k₂ m₂ ⟨r, F, -, rq, rec, l7, base₂, cur₂, jc₂, c183₂, cache₂, touch, F₂, hk₂⟩
  refine ⟨r, F, rec, l7, base₂, cur₂, jc₂, c183₂, cache₂, touch,
    (F₁.mono fun a h ↦ Or.inl (Or.inl h)).trans F₂, ?_⟩
  unfold round38TypeCost
  rw [rq]
  omega

end TypeProg

section Ledger

variable {n : ℕ}

public theorem hLoop38U_swap (T : ℕ → ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ)) :
    hLoop38UCost ctx L Ps padS padD u j t p crow +
        ((conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        ∑ y ∈ Finset.range (L.pieceGrpCount p),
          (100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + y))) =
      hLoop37Cost T ctx L Ps padS padD u j t p +
        (save38Cost L p crow + ∑ y ∈ Finset.range (L.pieceGrpCount p),
          (100 + candCost38 ctx L u j t p (L.pieceGrpStart p + y))) := by
  unfold hLoop38UCost hLoop37Cost
  omega

public theorem round38TypeCost_swap (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ))
    (r : Type36Run n) :
    round38TypeCost cg ctx L Ps padS padD u j t p crow r +
        (if 0 < (t : ℕ) then hLoop37Cost T ctx L Ps padS padD u j t p else 0) =
      round37TypeCost cg T ctx L Ps padS padD u j t p r +
        (if 0 < (t : ℕ) then hLoop38UCost ctx L Ps padS padD u j t p crow else 0) := by
  unfold round38TypeCost ty38TailCost round37TypeCost
  by_cases ht : 0 < (t : ℕ)
  · simp only [ht, ↓reduceIte]
    unfold ty38URestCost ty37RestCost
    omega
  · simp only [ht, ↓reduceIte]
    omega

@[expose] public noncomputable def denseCall38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) : ℕ :=
  denseBase38 1008190 ctx L u j t p g +
    (50 * ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length +
      104 * (L.piece p).card + 80)

public theorem enum38_refined {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    ∑ y ∈ Finset.range (L.pieceGrpCount p),
        (100 + candCost38 ctx L u j t p (L.pieceGrpStart p + y)) ≤
      100 * L.pieceGrpCount p + denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, denseCall38 ctx L u j t p g := by
  classical
  let Cg : Fin L.G → ℕ := fun g ↦
    if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty then
      denseCall38 ctx L u j t p g else 0
  let Dg : Fin L.G → ℕ := fun g ↦
    if DenseGrp L ctx.Δ g then 144 * (L.piece p).card + 198 else 0
  have per : ∀ x ∈ Finset.range (L.pieceGrpCount p),
      100 + candCost38 ctx L u j t p (L.pieceGrpStart p + x) ≤
        100 + (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
          (if hx : L.pieceGrpStart p + x < L.G then Dg ⟨_, hx⟩ else 0) := by
    intro x _
    unfold candCost38
    by_cases hx : L.pieceGrpStart p + x < L.G
    · simp only [hx, ↓reduceDIte, Cg, Dg]
      by_cases hd : DenseGrp L ctx.Δ ⟨L.pieceGrpStart p + x, hx⟩
      · by_cases hn : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
            (some ⟨L.pieceGrpStart p + x, hx⟩)).Nonempty
        · simp only [hd, hn, ↓reduceIte, denseCall38]; omega
        · simp only [hd, hn, ↓reduceIte]; omega
      · simp only [hd, ↓reduceIte]; omega
    · simp only [hx, ↓reduceDIte]; omega
  have sumC : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) ≤
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, denseCall38 ctx L u j t p g := by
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

@[expose] public noncomputable def hLoop38Extra (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) : ℕ :=
  100 * L.pieceGrpCount p + denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
    50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
    131 * (L.piece p).card + 396

public theorem hLoop38U_reconcile {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ)) :
    hLoop38UCost ctx L Ps padS padD u j t p crow ≤
      save38Cost L p crow + spCost37 ctx L Ps padS padD u j t p +
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, denseCall38 ctx L u j t p g +
      hLoop38Extra ctx L u j t p := by
  have e := enum38_refined ctx L hv u j t p
  unfold hLoop38UCost hLoop38Extra
  omega

public theorem pot38_touch_other {L : StaticData74 n} {p : Fin L.count} {F₀ F : CacheFamily38}
    {t lo hi t' : ℕ} (h : Touch38 F₀ F t lo hi) (ht : t' ≠ t) :
    pot38 L p t' F = pot38 L p t' F₀ := by
  unfold pot38
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rcases h t' g with e | ⟨e, -⟩
  · rw [e]
  · exact absurd e ht

end Ledger

section Safe

variable {n : ℕ}

public theorem ty38URest_safe {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG U ty38URest m :=
  SafeAtG.of_realFree_memSpec ty38URest_realFree
    (ty38URest_spec (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ []) hbfs ht hp hΔ hSb pre l7 cfacts
      cbd cur jc c183 cache calls)

public theorem ty38Tail_safe {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {F₀ : CacheFamily38}
    {m₁ : Mem (wordWidth 96 n)}
    (hp : p ∈ selected35 ctx L) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (hcrow : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m₁) (jc : Holds m₁ 176 (j : ℕ)) (c183 : Holds m₁ 183 x₃)
    (cache : CacheFamilyOK38 ctx L F₀ m₁) (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG U ty38Tail m₁ :=
  SafeAtG.of_realFree_memSpec ty38Tail_realFree
    (ty38Tail_spec (cg := 0) (Ps := fun _ ↦ ∅) (padD := fun _ _ _ ↦ []) hbfs hp hΔ hSb pre hcrow
      cur jc c183 cache calls)

public theorem round38Type_safe {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {point : UDG.Spec.Input n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin ((BeyondImp037Param.main37Ctx point L).Δ ^ 2) → Fin n) → List (Fin n)}
    {u : Draws33 (BeyondImp037Param.main37Ctx point L)}
    {j : Fin (BeyondImp037Param.main37Ctx point L).rounds}
    {t : Fin (BeyondImp037Param.main37Ctx point L).σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {F₀ : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 (BeyondImp037Param.main37Ctx point L) L)
    (hΔ : (BeyondImp037Param.main37Ctx point L).Δ ^ 2 ≤ n)
    (cur : Cur37 Ready (BeyondImp037Param.main37Ctx point L) L padS u j m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (plist : RowList74 m Sb (L.pieceRows74 p prow))
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 (BeyondImp037Param.main37Ctx point L) u j)
      (pieceGround74 (BeyondImp037Param.main37Ctx point L) L p)
      (clipRow74 (BeyondImp037Param.main37Ctx point L) L j p .previousFull v) (prow v))
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd,
        RunsOk31 (ordC33 (BeyondImp037Param.main37Ctx point L) u j (prevType31 t))
          (pieceGround74 (BeyondImp037Param.main37Ctx point L) L p)
          (clipRow74 (BeyondImp037Param.main37Ctx point L) L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃)
    (cache : CacheFamilyOK38 (BeyondImp037Param.main37Ctx point L) L F₀ m)
    (calls : ∀ g : ℕ, (F₀ t g).a ≤ 5 * zz38 n) :
    SafeAtG (BaselineEntry37 point) round38Type m := by
  have hSb := ty33_hSb bLo bHi
  have base : Ty37Base (BeyondImp037Param.main37Ctx point L) L u j t p Sb prow m :=
    ⟨cur.keep, plist, c178, c182, c181⟩
  have hbig := word_big n
  have low := low_le_seg n
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  unfold round38Type
  refine SafeAtG.bind (ty37Front_spec rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts)
    (BeyondImp037NPQ5Safe.ty37Front_safe npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, -⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, -, -⟩, -, -⟩ := id pre
  refine ty38Tail_safe (crow := crow) hbfs _ hp hΔ hSb pre (fun hpos ↦ ?_)
    (cur37_type33_frame hbfs cur F₁ K₁.static K₁.posClean)
    (cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc)
    (cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183)
    (cacheFamilyOK38_frame_low cache F₁ fun a h ↦ type33_low38 h) calls
  obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
  have cells := type74_cells cur.keep.static (ty33_canonC cfacts cbd)
  exact ⟨clist.of_same (s₁.mono (by have := ty33_slots n; omega)
    (by have := ty33_slots n; omega)), cfacts, cbd⟩

end Safe

end BeyondImp038Type

#print axioms BeyondImp038Type.round38TypeProgs_eq
#print axioms BeyondImp038Type.ty38URest_realFree
#print axioms BeyondImp038Type.ty38Tail_realFree
#print axioms BeyondImp038Type.round31_low38
#print axioms BeyondImp038Type.type33_low38
#print axioms BeyondImp038Type.ty36Rest_low38
#print axioms BeyondImp038Type.round36Type_low38
#print axioms BeyondImp038Type.dense_of_hu
#print axioms BeyondImp038Type.Type38Rec.of_zero
#print axioms BeyondImp038Type.ty38URest_spec
#print axioms BeyondImp038Type.disp38Rest_spec
#print axioms BeyondImp038Type.ty38Tail_spec
#print axioms BeyondImp038Type.round38Type_spec
#print axioms BeyondImp038Type.hLoop38U_swap
#print axioms BeyondImp038Type.round38TypeCost_swap
#print axioms BeyondImp038Type.enum38_refined
#print axioms BeyondImp038Type.hLoop38U_reconcile
#print axioms BeyondImp038Type.pot38_touch_other
#print axioms BeyondImp038Type.ty38URest_safe
#print axioms BeyondImp038Type.ty38Tail_safe
#print axioms BeyondImp038Type.round38Type_safe
