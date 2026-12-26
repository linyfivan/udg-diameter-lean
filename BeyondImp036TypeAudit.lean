module

public import BeyondImp036LoopAudit
public import BeyondImp036CallAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp036Type

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev

section Prog

variable {n : ℕ}

@[expose] public def ty36Conv2 : Stmt := .seq cv33T4 cv33T5

@[expose] public def ty36Rest (bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq ty33Cls (.seq ty36Conv2 (.seq (hLoop36 bfs t) stitch33))

@[expose] public def ty36RestWrites (n a : ℕ) : Prop :=
  ty33ClsW n a ∨ ty31CW n 3 a ∨ ty31CW n 4 a ∨ type36PortWrites n a ∨ stitch33Writes n a

public theorem ty36RestWrites_round31 (n a : ℕ) (h : ty36RestWrites n a) : round31Writes n a := by
  obtain ⟨-, -, -, -, -, -, ty, -⟩ := writes33_sub_round31 n a
  rcases h with h | h | h | h | h
  · exact ty (ty33ClsW_facts n a h).2.1
  · exact ty (Or.inl (ty31CW_type n 3 a h))
  · exact ty (Or.inl (ty31CW_type n 4 a h))
  · exact type36PortWrites_round31 n a h
  · exact ty ((ty33W_facts n a).2.2.1 h).1

public theorem port36_num (n a : ℕ) (h : type36PortWrites n a) :
    (a < 8 * seg n ∨ 11 * seg n ≤ a) ∧ ¬ (16 * seg n ≤ a ∧ a < 18 * seg n) := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have low := low_le_seg n
  have eS := (sv36_eq n).1
  obtain ⟨e8, e9, -, -, -, -, -⟩ := acc36_lay n
  have top := repIdTop31 n
  rcases h with h | h | h | h | h | h | h | h | h | h
  · have := ty33CW_facts n 1 a h
    have e1 : slotBase74 n 1 = 14 * seg n := rfl
    omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · have off := (batch36Writes_off n a h).1
    have e0 : slotBase74 n 0 = 13 * seg n := rfl
    have e5 : slotBase74 n 5 = 18 * seg n := rfl
    refine ⟨?_, by omega⟩
    rcases h with h | h | h | h
    · have := local36_num n a h; omega
    · obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
      unfold build33Writes at h
      omega
    · obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
      omega
    · have := bt36CW_type n a h
      unfold type31Writes at this
      omega
  · unfold acc36W acc36W9 acc36W8 acc36Low at h
    omega

end Prog

section Rec

variable {n : ℕ}

public structure Type36Run (n : ℕ) where
  o3 : Fin n → List (ℕ × ℕ)
  q : Q5Run74 n
  oX : Fin n → List (ℕ × ℕ)
  oY : Fin n → List (ℕ × ℕ)
  oHU : Fin n → List (ℕ × ℕ)
  cum : Fin n → List (ℕ × ℕ)

public structure Type36Run.Ok (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type36Run n) :
    Prop where
  o3 : ∀ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, RunsOk31 (ordS33 ctx u j t)
    (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (r.o3 v)
  o3_off : ∀ v ∈ L.piece p, v ∉ typedMembers33 ctx L ((t : ℕ) + 1) p → r.o3 v = []
  q5 : r.q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
    ((t : ℕ) + 1) p (∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length)
  oX : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (r.oX v)
  oY : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (r.oY v)
  oHU : 0 < (t : ℕ) → ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.oHU v)
  route_off : 0 < (t : ℕ) → ∀ v ∈ L.piece p,
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .x → r.oX v = []) ∧
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .y → r.oY v = []) ∧
    (v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → r.oHU v = [])
  cum : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (r.cum v)
  cum_bd : ∀ v ∈ L.piece p ∩ L.bd, r.cum v = []

public theorem hRows36 {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {π : Option (Fin L.G) → Fin n ≃ Fin n}
    (recs : ∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
      BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b) (π b)) :
    ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordC33 ctx u j t)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) v) := by
  intro v hv
  have hb : v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (batchOf L ctx.Δ v) :=
    (mem_hBatch ctx L ctx.Δ j _ p).2 ⟨hv, rfl⟩
  obtain ⟨oA, oB, uu, oU, ok⟩ := recs _ ⟨v, hb⟩
  have e := batch36Ok_hu_cum ok v hb
  simp only [restr36, hv, ↓reduceIte]
  rw [← e]
  exact ok.hu v hb

public theorem restr36_off {J : Finset (Fin n)} {U : Fin n → List (ℕ × ℕ)} {v : Fin n}
    (h : v ∉ J) : restr36 J U v = [] := by
  simp [restr36, h]

public theorem ty36_slot8_H_empty (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count)
    (hH : routeSet33 ctx L j ((t : ℕ) + 1) p .h = ∅) :
    L.pieceRows74 p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p)) =
      L.pieceRows74 p (fun _ ↦ []) := by
  rw [(hLoop36_H_empty ctx L j ((t : ℕ) + 1) p (cumRows36 ctx L u j t p) hH).1]

end Rec

section Tail

variable {n : ℕ}

@[expose] public noncomputable def ty36RestCost (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ)) : ℕ :=
  (94 * (L.piece p).card + 200) +
    (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
      (ordC33 ctx u j t) + cv33SetCost) +
    (conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cv33SetCost) +
    hLoop36Cost cg T ctx L raw Ps padS padD u j t p +
    (100 * ∑ v ∈ L.piece p \ L.bd, (cum v).length + 406 * (L.piece p).card + 150)

set_option maxHeartbeats 16000000 in

public theorem ty36Conv2_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb sr : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty36Conv2 m fun k m' ↦ ∃ oX oY : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 oX m' ∧
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 oY m' ∧
      RowList74 m' (slotBase74 n 3) (L.pieceRows74 p oX) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      FrameOn (fun a ↦ ty31CW n 3 a ∨ ty31CW n 4 a) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) + cv33SetCost +
        (conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
          cv33SetCost) := by
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have canon2 := ty33_canonQ qok
  have cells2 := type74_cells K.static canon2
  have canon7 := ty33_canonC cfacts cbd
  have cells7 := type74_cells K.static canon7
  have WT : ∀ (d : Fin 10) a, ty31CW n d a → type33Writes n a :=
    fun d a h ↦ Or.inl (ty31CW_type n d a h)
  have WS : ∀ (d : Fin 10) a, ty31CW n d a → type31Writes n a ∨
      classify33Writes n (lay33Route n) a := fun d a h ↦ Or.inl (ty31CW_type n d a h)
  unfold ty36Conv2

  refine MemSpec.bind (cv35T4_spec hcg K hp ht words l7 cells7 canon7
    (fun v hv ↦ by rw [Nat.add_sub_cancel]; exact (cfacts v (routeSet33_sdiff hv)).2.2)
    c178 c182) ?_
  rintro k₁ m₁ ⟨oX, oXo, K₁, words₁, -, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ (WT 3) K₁
  obtain ⟨-, -, c178₁, c182₁, -⟩ := id base₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ (WS 3)
  have l2₁ := rowList_frame F₁ l2 (ty31CW_off (by decide) cells2)
  have l7₁ := rowList_frame F₁ l7 (ty31CW_off (by decide) cells7)
  have cellsX := type74_cells K.static oXo.2.1

  refine MemSpec.mono (cv35T5_spec hcg K₁ hp sS₁ words₁ l2₁ cells2 canon2 (fun v hv ↦ ?_)
    c178₁ c182₁) ?_
  · have hv' := routeSet33_sdiff hv
    have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv'
  rintro k₂ m₂ ⟨oY, oYo, K₂, words₂, -, F₂, hk₂⟩
  have base₂ := base₁.frame hSb F₂ (WT 4) K₂
  have lX₂ := rowList_frame F₂ oXo.1 (ty31CW_off (by decide) cellsX)
  refine ⟨oX, oY, ?_, oYo, lX₂, rowList_frame F₂ l2₁ (ty31CW_off (by decide) cells2),
    rowList_frame F₂ l7₁ (ty31CW_off (by decide) cells7), base₂,
    slotWords33_staged_keep sS₁ (Or.inr rfl) F₂ (WS 4), words₂,
    (F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr h), by omega⟩

  obtain ⟨-, cX, lrX, offX, -, -, -, -⟩ := oXo
  obtain ⟨-, -, -, -, scY, c175Y, stY, clY⟩ := oYo
  exact ⟨lX₂, cX, lrX, offX, scY, c175Y, stY, clY⟩

set_option maxHeartbeats 64000000 in

public theorem ty36Rest_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur36 Ready ctx L raw padS u j m) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃) :
    MemSpec (ty36Rest bfs t) m fun k m' ↦ ∃ r : Type36Run n,
      r.o3 = o3 ∧ r.q = q ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      r.Ok K0 ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      (∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      FrameOn (ty36RestWrites n) m m' ∧
      k ≤ ty36RestCost cg T ctx L raw Ps padS padD u j t p r.cum := by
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
  unfold ty36Rest

  refine MemSpec.bind (ty33Cls_spec K c178 qok l2 l7 cfacts cbd) ?_
  rintro k₁ m₁ ⟨words₁, -, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ WC K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have cur₁ := cur36_type33_frame hbfs cur (F₁.mono WC) K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WC (by omega) (by omega) (Or.inl (by omega)) c183

  refine MemSpec.bind (ty36Conv2_spec hcg ht hp hSb base₁ sS₁ words₁ qok l2₁ l7₁ cfacts cbd) ?_
  rintro k₂ m₂ ⟨oX, oY, oXo, oYo, lX₂, l2₂, l7₂, base₂, sS₂, words₂, F₂, hk₂⟩
  obtain ⟨K₂, -, c178₂, c182₂, c181₂⟩ := id base₂
  have cur₂ := cur36_type33_frame hbfs cur₁ (F₂.mono W34) K₂.static K₂.posClean
  have jc₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) jc₁
  have c183₂ := cell_keep_t33 F₂ W34 (by omega) (by omega) (Or.inl (by omega)) c183₁
  have cellsX := type74_cells K₂.static oXo.2.1
  have cellsY := type74_cells K₂.static oYo.2.1

  have spre := savePre36_of_ty35 cur₂ jc₂ c178₂ c182₂ sS₂ words₂ qok l2₂ l7₂ cfacts cbd
  refine MemSpec.bind (hLoop36_spec (Ps := Ps) (padD := padD) (T := T) hcg hbfs spre c181₂
    c183₂ hp hpP ht hΔ hd hpad) ?_
  rintro k₃ m₃ ⟨crowS, -, -, list8, recs, preL, r175, r181, r183, r191, F₃, hk₃⟩
  have lX₃ := ty33_slotKeep F₃ lX₂ cellsX fun a h ↦ by have := (port36_num n a h).2; omega
  have lY₃ := ty33_slotKeep F₃ oYo.1 cellsY fun a h ↦ by have := (port36_num n a h).2; omega
  have bank₃ : RowList74 m₃ Sb (L.pieceRows74 p prow) := by
    obtain ⟨-, bl, -, -, -⟩ := id base₂
    exact rowList_frame F₃ bl fun a l u w ↦ by have := (port36_num n a w).1; omega
  have base₃ : Ty33Base ctx L raw u j t p Sb prow m₃ :=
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
  have K₄ := keep33_low preL.cur.keep F₄ WS fun a h ↦ by
    have := ((ty33W_facts n a).2.2.1 h).2; omega
  have hSb' := hSb
  refine ⟨⟨o3, q, oX, oY, restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p), stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))⟩,
    rfl, rfl, rfl, rfl,
    ⟨ho3, ho3off, qok, fun _ ↦ fX, fun _ ↦ fY, fun _ ↦ fH,
      fun _ v hv ↦ ⟨oXo.2.2.2.1 v hv, oYo.2.2.2.1 v hv, offH v hv⟩, okI, okB⟩,
    rows, recs, base₃.frame hSb F₄ WS K₄,
    cur36_type33_frame hbfs preL.cur (F₄.mono WS) K₄.static K₄.posClean,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) preL.jc,
    cell_keep_t33 F₄ WS (by omega) (by omega) (Or.inl (by omega)) r183, ?_, ?_⟩
  · have G₁ : FrameOn (ty36RestWrites n) m m₁ := F₁.mono fun a h ↦ Or.inl h
    have G₂ : FrameOn (ty36RestWrites n) m₁ m₂ := F₂.mono fun a h ↦ by
      unfold ty36RestWrites; tauto
    have G₃ : FrameOn (ty36RestWrites n) m₂ m₃ := F₃.mono fun a h ↦ by
      unfold ty36RestWrites; tauto
    have G₄ : FrameOn (ty36RestWrites n) m₃ m₄ := F₄.mono fun a h ↦ by
      unfold ty36RestWrites; tauto
    exact ((G₁.trans G₂).trans G₃).trans G₄
  · dsimp only [ty36RestCost]
    omega

end Tail

section Ledger

variable {n : ℕ}

@[expose] public def denseOwned36 (L : StaticData74 n) (D : ℕ) (p : Fin L.count) : ℕ :=
  ((q5PieceGroups L p).filter (DenseGrp L D)).card

public theorem enum36_refined {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    ∑ y ∈ Finset.range (L.pieceGrpCount p),
        (100 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + y)) ≤
      100 * L.pieceGrpCount p + denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
        (chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ) := by
  classical
  let Cg : Fin L.G → ℕ := fun g ↦
    if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty then
      chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ
    else 0
  let Dg : Fin L.G → ℕ := fun g ↦
    if DenseGrp L ctx.Δ g then 144 * (L.piece p).card + 198 else 0
  have per : ∀ x ∈ Finset.range (L.pieceGrpCount p),
      100 + candCost36 cg T ctx L raw Ps padS padD u j t p (L.pieceGrpStart p + x) ≤
        100 + (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
          (if hx : L.pieceGrpStart p + x < L.G then Dg ⟨_, hx⟩ else 0) := by
    intro x _
    unfold candCost36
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
        (chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ) := by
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

public theorem batches36_le (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (C : Option (Fin L.G) → ℕ) :
    (if (hBatch ctx L ctx.Δ j τ p none).Nonempty then C none else 0) +
      ∑ g ∈ cand36 ctx L j τ p, C (some g) ≤
      ∑ b ∈ (routeSet33 ctx L j τ p .h).image (batchOf L ctx.Δ), C b := by
  classical
  have memS : ∀ b, (hBatch ctx L ctx.Δ j τ p b).Nonempty →
      b ∈ (routeSet33 ctx L j τ p .h).image (batchOf L ctx.Δ) := by
    rintro b ⟨v, hv'⟩
    obtain ⟨h1, h2⟩ := (mem_hBatch ctx L ctx.Δ j _ p).1 hv'
    exact Finset.mem_image.2 ⟨v, h1, h2⟩
  have imgS : ∑ g ∈ cand36 ctx L j τ p, C (some g) =
      ∑ b ∈ (cand36 ctx L j τ p).image some, C b :=
    (Finset.sum_image fun a _ b _ h ↦ Option.some_injective _ h).symm
  have notNone : none ∉ (cand36 ctx L j τ p).image some := by simp
  have subS : (cand36 ctx L j τ p).image some ⊆
      (routeSet33 ctx L j τ p .h).image (batchOf L ctx.Δ) := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hb
    exact memS _ (Finset.mem_filter.1 hg).2
  rw [imgS]
  by_cases hn : (hBatch ctx L ctx.Δ j τ p none).Nonempty
  · simp only [hn, ↓reduceIte]
    rw [← Finset.sum_insert notNone]
    exact Finset.sum_le_sum_of_subset (Finset.insert_subset (memS none hn) subS)
  · simp only [hn, ↓reduceIte, Nat.zero_add]
    exact Finset.sum_le_sum_of_subset subS

@[expose] public noncomputable def hLoop36ExtraR (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ)
    (p : Fin L.count) : ℕ :=
  cv33SetCost + (36 * n + 144 * (L.piece p).card + 278) + (30 * (L.piece p).card + 78) + 243 +
    (100 * L.pieceGrpCount p + denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198)) +
    (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ +
    (50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
      101 * (L.piece p).card + 75)

public theorem hLoop36ExtraR_le {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (t : Fin ctx.σ) (p : Fin L.count) :
    hLoop36ExtraR T ctx L u j t p ≤ hLoop36Extra T ctx L u j t p := by
  have h : denseOwned36 L ctx.Δ p ≤ L.pieceGrpCount p := by
    rw [← q5PieceGroups_card hv p]
    exact Finset.card_filter_le _ _
  have h2 := Nat.mul_le_mul_right (144 * (L.piece p).card + 198) h
  unfold hLoop36ExtraR hLoop36Extra
  nlinarith [h2]

public theorem hLoop36_reconcileR {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    hLoop36Cost cg T ctx L raw Ps padS padD u j t p ≤
      hRoute36Calls (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta)
        ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
        (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
        (ordS33 ctx u j t) (ordC33 ctx u j t) +
      hLoop36ExtraR T ctx L u j t p := by
  have enum := enum36_refined cg T ctx L hv raw Ps padS padD u j t p
  have split : ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
      (chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ) =
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p,
        chg36 (cg + 3400) ctx L raw Ps padS padD u j t p (some g) +
      (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  have bat := batches36_le ctx L j ((t : ℕ) + 1) p
    (chg36 (cg + 3400) ctx L raw Ps padS padD u j t p)
  have sp : spCost36 cg ctx L raw Ps padS padD u j t p ≤
      (if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty then
        chg36 (cg + 3400) ctx L raw Ps padS padD u j t p none else 0) +
      (36 * n + 144 * (L.piece p).card + 278) := by
    unfold spCost36
    split_ifs <;> omega
  have save := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p
    (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j (prevType31 t))
  have hR : hRoute36Calls (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta)
      ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
      (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
      (ordS33 ctx u j t) (ordC33 ctx u j t) =
      conv33Charge (cg + 3400) ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j (prevType31 t)) +
      ∑ b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ),
        chg36 (cg + 3400) ctx L raw Ps padS padD u j t p b := rfl
  rw [hR]
  unfold hLoop36Cost hLoop36ExtraR
  omega

public theorem denseOwned36_global {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {D : ℕ} (hD : 0 < D) :
    ∑ p : Fin L.count, denseOwned36 L D p < D ^ 2 := by
  classical
  have disj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (q5PieceGroups L) := by
    intro p _ p' _ hpp'
    refine Finset.disjoint_left.2 fun g h h' ↦ hpp' ?_
    obtain ⟨v, hg, hp⟩ := (mem_q5PieceGroups' hv p g).1 h
    exact hp.symm.trans ((mem_q5PieceGroups hv p' g).1 h' v hg)
  have dj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint
      (fun p ↦ (q5PieceGroups L p).filter (DenseGrp L D)) := by
    intro p _ p' _ hpp'
    exact (disj (Set.mem_univ p) (Set.mem_univ p') hpp').mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  calc ∑ p : Fin L.count, denseOwned36 L D p
        = (Finset.univ.biUnion (fun p ↦ (q5PieceGroups L p).filter (DenseGrp L D))).card :=
        (Finset.card_biUnion (by simpa using dj)).symm
    _ ≤ (denseGroups L D).card := Finset.card_le_card fun g hg ↦ by
        obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hg
        simp only [denseGroups, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.1 hp).2
    _ < D ^ 2 := card_denseGroups_lt L hD

public theorem denseOwned36_cost_global {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) {D : ℕ} (hD : 0 < D) :
    ∑ p : Fin L.count, denseOwned36 L D p * (144 * (L.piece p).card + 198) ≤
      D ^ 2 * (144 * n + 198) := by
  have hg := denseOwned36_global L hv hD
  calc ∑ p : Fin L.count, denseOwned36 L D p * (144 * (L.piece p).card + 198)
        ≤ ∑ p : Fin L.count, denseOwned36 L D p * (144 * n + 198) :=
        Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_left _ (by
          have : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
          omega)
    _ = (∑ p : Fin L.count, denseOwned36 L D p) * (144 * n + 198) := by rw [Finset.sum_mul]
    _ ≤ D ^ 2 * (144 * n + 198) := Nat.mul_le_mul_right _ hg.le

@[expose] public noncomputable def ty36Extra (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ)
    (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ)) : ℕ :=
  (94 * (L.piece p).card + 200) + 2 * cv33SetCost + hLoop36ExtraR T ctx L u j t p +
    (100 * ∑ v ∈ L.piece p \ L.bd, (cum v).length + 406 * (L.piece p).card + 150)

public theorem ty36Rest_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ))
    (ht : 0 < (t : ℕ)) :
    ty36RestCost cg T ctx L raw Ps padS padD u j t p cum +
        conv33Charge (cg + 3400) ctx L raw j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
          (prevOrder33 ctx u j) (ordS33 ctx u j t) ≤
      type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) +
      ty36Extra T ctx L u j t p cum := by
  have hL := hLoop36_reconcileR cg T ctx L hv raw Ps padS padD u j t p
  have mX := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p
    (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
    (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t)
  have mY := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p
    (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t)
    (ordC33 ctx u j t)
  have e : type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
      (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) =
      conv33Charge (cg + 3400) ctx L raw j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
          (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        (conv33Charge (cg + 3400) ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
            (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
            (ordC33 ctx u j t) +
          conv33Charge (cg + 3400) ctx L raw j p (.typed ((t : ℕ) + 1))
            (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
          hRoute36Calls (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta)
            ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
            (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
            (ordS33 ctx u j t) (ordC33 ctx u j t)) := by
    simp only [type36Calls, ht, ↓reduceIte]
  rw [e]
  unfold ty36RestCost ty36Extra
  omega

public theorem ty36Rest_reconcile' {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (cum : Fin n → List (ℕ × ℕ))
    (ht : 0 < (t : ℕ)) :
    ty36RestCost cg T ctx L raw Ps padS padD u j t p cum ≤
      type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) +
      ty36Extra T ctx L u j t p cum :=
  le_trans (Nat.le_add_right _ _)
    (ty36Rest_reconcile cg T ctx L hv raw Ps padS padD u j t p cum ht)

end Ledger

end BeyondImp036Type

#print axioms BeyondImp036Type.ty36RestWrites_round31
#print axioms BeyondImp036Type.port36_num
#print axioms BeyondImp036Type.hRows36
#print axioms BeyondImp036Type.restr36_off
#print axioms BeyondImp036Type.ty36_slot8_H_empty
#print axioms BeyondImp036Type.ty36Conv2_spec
#print axioms BeyondImp036Type.ty36Rest_spec
#print axioms BeyondImp036Type.enum36_refined
#print axioms BeyondImp036Type.batches36_le
#print axioms BeyondImp036Type.hLoop36ExtraR_le
#print axioms BeyondImp036Type.hLoop36_reconcileR
#print axioms BeyondImp036Type.denseOwned36_global
#print axioms BeyondImp036Type.denseOwned36_cost_global
#print axioms BeyondImp036Type.ty36Rest_reconcile
#print axioms BeyondImp036Type.ty36Rest_reconcile'
