module

public import BeyondImp033TypeAudit
public import BeyondImp035CallAudit
public import BeyondImp035Q5Audit
public import BeyondImp035Step11Audit
public import BeyondImp035SpecAudit

namespace BeyondImp035Type

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp033Classify BeyondImp033Route BeyondImp033Q5
  BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev BeyondImp033Expect BeyondImp033Call
  BeyondImp033Stitch BeyondImp033Type BeyondImp035Partition BeyondImp035RoundSpec
  BeyondImp035Step11 BeyondImp035Q5 BeyondImp035Call BeyondImp035Spec

section Ports

variable {n : ℕ}

public theorem ty35Front_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) :
    MemSpec ty33Front m fun k m' ↦ ∃ (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n),
      Ty33Pre (queryConsts74 T C C1 ε n 1000) ctx L raw u j t p Sb prow o3 q m' ∧
      Same (slotBase74 n 3) (regionBase n .query) m m' ∧
      FrameOn (type33Writes n) m m' ∧
      k ≤ stage33Cost n + (conv33Charge cg ctx L raw j p .previousFull
        (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        cv33SetCost) + (q.cost + q5TypedGlue74) := by
  have hSb := ty33_hSb bLo bHi
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have bw := bank74_window n j
  obtain ⟨K, plist, c178, c182, c181⟩ := id base
  unfold ty33Front

  refine MemSpec.bind (stage33_keep33 K c182) ?_
  rintro k₁ m₁ ⟨sS₁, sH₁, K₁, -, F₁, hk₁⟩
  have W₁ : ∀ a, stage33Writes n a → type33Writes n a := fun a h ↦ (ty33W_facts n a).2.2.2.2 h |>.1
  have base₁ := base.frame hSb F₁ W₁ K₁
  obtain ⟨-, plist₁, c178₁, c182₁, c181₁⟩ := id base₁

  refine MemSpec.bind (cv35T1_spec hcg K₁ hp sS₁ (by unfold bankTable74 at bLo; omega) bHi plist₁
    pfacts c178₁ c182₁ c181₁) ?_
  rintro k₂ m₂ ⟨o3, ⟨l1, cn1, lr1, off1, scr1, r1, st1, cl1⟩, K₂, F₂, hk₂⟩
  have W₂ : ∀ a, ty31CW n 1 a → type33Writes n a := fun a h ↦ Or.inl (ty31CW_type n 1 a h)
  have base₂ := base₁.frame hSb F₂ W₂ K₂
  obtain ⟨-, -, c178₂, c182₂, -⟩ := id base₂
  have sS₂ := slotWords33_staged_keep sS₁ (Or.inr rfl) F₂ fun a h ↦ Or.inl (ty31CW_type n 1 a h)
  have sH₂ : 0 < (t : ℕ) → SlotWords33 m₂ slot33StageSrc (ordH33 ctx u j t) := fun h ↦
    slotWords33_staged_keep (sH₁ h) (Or.inl rfl) F₂ fun a h ↦ Or.inl (ty31CW_type n 1 a h)

  refine MemSpec.mono (restrictedQ5Spec35_q5TypedPiece74 rep Cpos C1pos lin T 1000 ctx L t p
    (ordS33 ctx u j t) (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) o3 m₂ npos t.isLt hp
    st1 l1 (fun v hv hk ↦ ?_) (fun v hv hk ↦ ?_) scr1 c178₂ c182₂ r1) ?_
  · have hm : v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p := by
      unfold typedMembers33; exact Finset.mem_filter.mpr ⟨hv, hk⟩
    exact ⟨(cn1 v hv).1, (cn1 v hv).2, lr1 v hm⟩
  · refine off1 v hv fun hm ↦ hk ?_
    unfold typedMembers33 at hm
    exact (Finset.mem_filter.mp hm).2
  rintro k₃ m₃ ⟨q, qok, l2, st₃, F₃, hk₃⟩
  have F₃' : FrameOn (ty33Q5W n) m₂ m₃ := F₃
  have W₃ : ∀ a, ty33Q5W n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).1 h).1
  have K₃ := keep33_low K₂ F₃' W₃ fun a h ↦ by have := ((ty33W_facts n a).1 h).2; omega
  have base₃ := base₂.frame hSb F₃' W₃ K₃
  have T₃ : ∀ a, ty33Q5W n a → type31Writes n a ∨ classify33Writes n (lay33Route n) a :=
    fun a h ↦ Or.inl (ty31_step5W n a h)
  refine ⟨o3, q, ⟨fun v hv ↦ ⟨(cn1 v (Finset.filter_subset _ _ hv)).1,
      (cn1 v (Finset.filter_subset _ _ hv)).2, lr1 v hv⟩, off1, qok, l2, base₃,
      slotWords33_staged_keep sS₂ (Or.inr rfl) F₃' T₃,
      fun h ↦ slotWords33_staged_keep (sH₂ h) (Or.inl rfl) F₃' T₃⟩, ?_,
    ((F₁.mono W₁).trans (F₂.mono W₂)).trans (F₃'.mono W₃), ?_⟩
  · refine ((F₁.same fun a l u w ↦ ?_).trans (F₂.same fun a l u w ↦ ?_)).trans
      (F₃'.same fun a l u w ↦ ?_)
    · have := ((ty33W_facts n a).2.2.2.2 w).2; omega
    · have := ty33CW_facts n 1 a w; omega
    · have := ((ty33W_facts n a).1 w).2; omega
  · omega

public theorem ty35Tail0_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : (t : ℕ) = 0) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m) :
    MemSpec cv33T3d m (Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m cv33SetCost) := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have canon := ty33_canonQ qok
  have cells := type74_cells K.static canon
  refine MemSpec.mono (cv35T3d_spec hcg K hp ht sS l2 cells canon (fun v hv ↦ ?_) c178 c182) ?_
  · have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv).2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv
  rintro k m' ⟨out, o, K', F, hk⟩
  have h0 : ¬ 0 < (t : ℕ) := by omega
  refine ⟨⟨o3, q, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], fun _ ↦ 0, fun _ ↦ [],
    fun _ ↦ [], out⟩, rfl, rfl, ⟨ho3, ho3off, qok, fun h ↦ absurd h h0, fun h ↦ absurd h h0,
    fun h ↦ absurd h h0, fun h ↦ absurd h h0, fun h ↦ absurd h h0, fun h ↦ absurd h h0,
    fun h ↦ absurd h h0, fun h ↦ absurd h h0, fun v hv ↦ ?_, fun v hv ↦ ?_⟩, o.1,
    base.frame hSb F (fun a h ↦ Or.inl (ty31CW_type n 7 a h)) K',
    F.mono fun a h ↦ Or.inl (ty31CW_type n 7 a h), ?_⟩
  · have := o.runsOk Finset.sdiff_subset v hv
    show RunsOk31 _ _ (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (out v)
    rw [ht, clipRow74_cum_one]
    rw [ht] at this
    exact this
  · obtain ⟨hvp, hvb⟩ := Finset.mem_inter.mp hv
    exact o.2.2.2.1 v hvp fun h ↦ (Finset.mem_sdiff.mp h).2 hvb
  · unfold type33Cost type33Calls
    simp only [h0, ↓reduceIte]
    omega

public theorem ty35Conv4_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb sr : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (sH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Conv4 m fun k m' ↦ ∃ oX oY oHA oHB : Fin n → List (ℕ × ℕ),
      Ty33Routes ctx L u j t p oX oY oHA oHB ∧
      RowList74 m' (slotBase74 n 3) (L.pieceRows74 p oX) ∧
      RowList74 m' (slotBase74 n 4) (L.pieceRows74 p oY) ∧
      RowList74 m' (slotBase74 n 5) (L.pieceRows74 p oHA) ∧
      RowList74 m' (slotBase74 n 6) (L.pieceRows74 p oHB) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧
      SlotWords33 m' slot33StageSrc (ordH33 ctx u j t) ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧
      FrameOn (type31Writes n) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordH33 ctx u j t) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordS33 ctx u j t) (ordH33 ctx u j t) +
        4 * cv33SetCost := by
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have canon2 := ty33_canonQ qok
  have cells2 := type74_cells K.static canon2
  have canon7 := ty33_canonC cfacts cbd
  have cells7 := type74_cells K.static canon7
  have lrA : ∀ (c : RouteClass33) (ord : Fin n ≃ Fin n), ord = ordC33 ctx u j (prevType31 t) →
      ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p c, LocalRuns ord (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v) := by
    rintro c ord rfl v hv
    rw [Nat.add_sub_cancel]
    exact (cfacts v (routeSet33_sdiff hv)).2.2
  have lrB : ∀ (c : RouteClass33), ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p c,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v)
        (if v ∈ L.bd then [] else q.out v) := by
    intro c v hv
    have hv' := routeSet33_sdiff hv
    have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv'
  have WT : ∀ (d : Fin 10) a, ty31CW n d a → type33Writes n a :=
    fun d a h ↦ Or.inl (ty31CW_type n d a h)
  have WS : ∀ (d : Fin 10) a, ty31CW n d a → type31Writes n a ∨
      classify33Writes n (lay33Route n) a := fun d a h ↦ Or.inl (ty31CW_type n d a h)
  unfold ty33Conv4

  refine MemSpec.bind (cv35T4_spec hcg K hp ht words l7 cells7 canon7
    (lrA .x _ rfl) c178 c182) ?_
  rintro k₁ m₁ ⟨oX, oXo, K₁, words₁, -, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ (WT 3) K₁
  obtain ⟨-, -, c178₁, c182₁, -⟩ := id base₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ (WS 3)
  have sH₁ := slotWords33_staged_keep sH (Or.inl rfl) F₁ (WS 3)
  have l2₁ := rowList_frame F₁ l2 (ty31CW_off (by decide) cells2)
  have l7₁ := rowList_frame F₁ l7 (ty31CW_off (by decide) cells7)
  have cellsX := type74_cells K.static oXo.2.1

  refine MemSpec.bind (cv35T5_spec hcg K₁ hp sS₁ words₁ l2₁ cells2 canon2 (lrB .y) c178₁
    c182₁) ?_
  rintro k₂ m₂ ⟨oY, oYo, K₂, words₂, -, F₂, hk₂⟩
  have base₂ := base₁.frame hSb F₂ (WT 4) K₂
  obtain ⟨-, -, c178₂, c182₂, -⟩ := id base₂
  have sS₂ := slotWords33_staged_keep sS₁ (Or.inr rfl) F₂ (WS 4)
  have sH₂ := slotWords33_staged_keep sH₁ (Or.inl rfl) F₂ (WS 4)
  have l2₂ := rowList_frame F₂ l2₁ (ty31CW_off (by decide) cells2)
  have l7₂ := rowList_frame F₂ l7₁ (ty31CW_off (by decide) cells7)
  have lX₂ := rowList_frame F₂ oXo.1 (ty31CW_off (by decide) cellsX)
  have cellsY := type74_cells K.static oYo.2.1

  refine MemSpec.bind (cv35T6_spec hcg K₂ hp ht sH₂ words₂ l7₂ cells7 canon7
    (lrA .h _ rfl) c178₂ c182₂) ?_
  rintro k₃ m₃ ⟨oHA, oAo, K₃, words₃, -, F₃, hk₃⟩
  have base₃ := base₂.frame hSb F₃ (WT 5) K₃
  obtain ⟨-, -, c178₃, c182₃, -⟩ := id base₃
  have sS₃ := slotWords33_staged_keep sS₂ (Or.inr rfl) F₃ (WS 5)
  have sH₃ := slotWords33_staged_keep sH₂ (Or.inl rfl) F₃ (WS 5)
  have l2₃ := rowList_frame F₃ l2₂ (ty31CW_off (by decide) cells2)
  have lX₃ := rowList_frame F₃ lX₂ (ty31CW_off (by decide) cellsX)
  have lY₃ := rowList_frame F₃ oYo.1 (ty31CW_off (by decide) cellsY)
  have cellsA := type74_cells K.static oAo.2.1

  refine MemSpec.mono (cv35T7_spec hcg K₃ hp sS₃ sH₃ words₃ l2₃ cells2 canon2 (lrB .h)
    c178₃ c182₃) ?_
  rintro k₄ m₄ ⟨oHB, oBo, K₄, words₄, c191₄, F₄, hk₄⟩
  have base₄ := base₃.frame hSb F₄ (WT 6) K₄
  have sH₄ := slotWords33_staged_keep sH₃ (Or.inl rfl) F₄ (WS 6)
  have routes : Ty33Routes ctx L u j t p oX oY oHA oHB :=
    ⟨oXo.runsOk (routeSet33_sub ctx L j _ p _), oYo.runsOk (routeSet33_sub ctx L j _ p _),
      oAo.runsOk (routeSet33_sub ctx L j _ p _), oBo.runsOk (routeSet33_sub ctx L j _ p _),
      fun v hv ↦ ⟨oXo.2.2.2.1 v hv, oYo.2.2.2.1 v hv,
        fun h ↦ ⟨oAo.2.2.2.1 v hv h, oBo.2.2.2.1 v hv h⟩⟩⟩
  refine ⟨oX, oY, oHA, oHB, routes,
    rowList_frame F₄ lX₃ (ty31CW_off (by decide) cellsX),
    rowList_frame F₄ lY₃ (ty31CW_off (by decide) cellsY),
    rowList_frame F₄ oAo.1 (ty31CW_off (by decide) cellsA), oBo.1, base₄, sH₄, words₄, c191₄,
    oBo.2.2.2.2.2.1, (((F₁.mono fun a h ↦ ty31CW_type n 3 a h).trans
      (F₂.mono fun a h ↦ ty31CW_type n 4 a h)).trans
      (F₃.mono fun a h ↦ ty31CW_type n 5 a h)).trans (F₄.mono fun a h ↦ ty31CW_type n 6 a h),
    by omega⟩

public theorem ty35Fin_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {oX oY oHA oHB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty33Base ctx L raw u j t p Sb prow m)
    (sH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (c191 : Holds m ctl33SelBase (lay33Route n))
    (c175 : Holds m convRCell74 (pieceGround74 ctx L p).card)
    (routes : Ty33Routes ctx L u j t p oX oY oHA oHB)
    (lX : RowList74 m (slotBase74 n 3) (L.pieceRows74 p oX))
    (lY : RowList74 m (slotBase74 n 4) (L.pieceRows74 p oY))
    (lA : RowList74 m (slotBase74 n 5) (L.pieceRows74 p oHA))
    (lB : RowList74 m (slotBase74 n 6) (L.pieceRows74 p oHB)) :
    MemSpec ty33Fin m fun k m' ↦ ∃ (uc : Fin n → ℕ) (uu oHU : Fin n → List (ℕ × ℕ)),
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oHA v).length + (oHB v).length + 1)) ∧
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordH33 ctx u j t)
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v)) ∧
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordC33 ctx u j t)
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (oHU v)) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → oHU v = []) ∧
      RowList74 m' (slotBase74 n 7)
        (L.pieceRows74 p (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU)) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)
        (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v)) ∧
      (∀ v ∈ L.piece p ∩ L.bd, stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v = []) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧ FrameOn (type33Writes n) m m' ∧
      k ≤ ∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1) +
        (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordH33 ctx u j t) (ordC33 ctx u j t) +
          cv33SetCost) +
        (100 * ∑ v ∈ L.piece p \ L.bd, (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v).length +
          406 * (L.piece p).card + 150) := by
  obtain ⟨fX, fY, fA, fB, offs⟩ := routes
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have hq := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have b1 : segBase n 28 ≤ lay33Route n := by omega
  have b2 : lay33Route n + n ≤ segBase n 29 := by omega
  have cellsX := type74_cells K.static (ty33_canonSel fX fun v hv h ↦ (offs v hv).1 h)
  have cellsY := type74_cells K.static (ty33_canonSel fY fun v hv h ↦ (offs v hv).2.1 h)
  have hA : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oHA v) ∧
      (∀ x ∈ oHA v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (ordH33 ctx u j t) (pieceGround74 ctx L p)
        (if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
          clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅) (oHA v) := by
    intro v hv
    by_cases hh : v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h
    · simp only [hh, ↓reduceIte]
      exact fA v hh
    · simp only [hh, ↓reduceIte]
      rw [((offs v (Finset.mem_sdiff.mp hv).1).2.2 hh).1]
      exact runsOk33_empty _ _
  have hB : ∀ v ∈ L.piece p \ L.bd, CanonicalRuns (oHB v) ∧
      (∀ x ∈ oHB v, x.2 ≤ (pieceGround74 ctx L p).card) ∧
      LocalRuns (ordH33 ctx u j t) (pieceGround74 ctx L p)
        (if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
          clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) (oHB v) := by
    intro v hv
    by_cases hh : v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h
    · simp only [hh, ↓reduceIte]
      exact fB v hh
    · simp only [hh, ↓reduceIte]
      rw [((offs v (Finset.mem_sdiff.mp hv).1).2.2 hh).2]
      exact runsOk33_empty _ _
  unfold ty33Fin

  refine MemSpec.bind (step11Union74Sel35_spec ctx L p (ordH33 ctx u j t) oHA oHB
    (fun v ↦ if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
      clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v else ∅)
    (fun v ↦ if v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h then
      clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v else ∅) m hp K.static lA lB hA hB c178
    c175) ?_
  rintro k₁ m₁ ⟨uc, uu, hu, hbd, ulist, st₁, F₁, hk₁⟩
  have F₁' : FrameOn (ty33S11W n) m m₁ := F₁
  have W₁ : ∀ a, ty33S11W n a → type31Writes n a := fun a h ↦ ((ty33W_facts n a).2.1 h).1
  have K₁ := keep33_low K F₁' (fun a h ↦ Or.inl (W₁ a h))
    (fun a h ↦ by have := ((ty33W_facts n a).2.1 h).2; omega)
  have base₁ := base.frame hSb F₁' (fun a h ↦ Or.inl (W₁ a h)) K₁
  obtain ⟨-, -, c178₁, c182₁, -⟩ := id base₁
  have sH₁ := slotWords33_staged_keep sH (Or.inl rfl) F₁' fun a h ↦ Or.inl (W₁ a h)
  have words₁ := routeWords33_type31 words b1 b2 (F₁'.mono W₁)
  have c191₁ := holds_frame F₁' c191 (by unfold ctl33SelBase; omega)
    (by unfold ty33S11W ctl33SelBase; omega)
  have lX₁ := ty33_slotKeep F₁' lX cellsX fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have lY₁ := ty33_slotKeep F₁' lY cellsY fun a h ↦ by
    have := ((ty33W_facts n a).2.1 h).2; omega
  have oU : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, RunsOk31 (ordH33 ctx u j t)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (uu v) := by
    intro v hv
    obtain ⟨-, c1, c2, c3⟩ := hu v (routeSet33_sdiff hv)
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
  have cellsU := type74_cells st₁ canonU

  refine MemSpec.bind (cv35T9_spec hcg K₁ hp sH₁ words₁ ulist cellsU canonU
    (fun v hv ↦ (oU v hv).2.2) c178₁ c182₁) ?_
  rintro k₂ m₂ ⟨oHU, o9, K₂, words₂, c191₂, F₂, hk₂⟩
  have base₂ := base₁.frame hSb F₂ (fun a h ↦ Or.inl (ty31CW_type n 8 a h)) K₂
  obtain ⟨-, -, c178₂, -, -⟩ := id base₂
  have lX₂ := rowList_frame F₂ lX₁ (ty31CW_off (by decide) cellsX)
  have lY₂ := rowList_frame F₂ lY₁ (ty31CW_off (by decide) cellsY)

  refine MemSpec.mono (stitch33_spec ctx L j ((t : ℕ) + 1) p o9.2.2.2.2.2.2.1
    (ord := ordC33 ctx u j t) fX fY (o9.runsOk (routeSet33_sub ctx L j _ p _))
    (fun v hv h ↦ (offs v hv).1 h) (fun v hv h ↦ (offs v hv).2.1 h) lX₂ lY₂ o9.1 words₂
    o9.2.2.2.2.2.1 c178₂ c191₂ b1 b2) ?_
  rintro k₃ m₃ ⟨rows, okI, okB, st₃, F₃, hk₃⟩
  have W₃ : ∀ a, stitch33Writes n a → type33Writes n a := fun a h ↦ ((ty33W_facts n a).2.2.1 h).1
  have K₃ := keep33_low K₂ F₃ W₃ fun a h ↦ by have := ((ty33W_facts n a).2.2.1 h).2; omega
  refine ⟨uc, uu, oHU, fun v hv ↦ (hu v hv).1, oU, o9.runsOk (routeSet33_sub ctx L j _ p _),
    o9.2.2.2.1, rows, okI, okB, base₂.frame hSb F₃ W₃ K₃,
    (((F₁'.mono fun a h ↦ Or.inl (W₁ a h)).trans
      (F₂.mono fun a h ↦ Or.inl (ty31CW_type n 8 a h))).trans (F₃.mono W₃)), by omega⟩

public theorem ty35Rest_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    (hcU : K0.cU = 1000) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Rest m (Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m (1500 * n + 2350)) := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, sH⟩ := pre
  obtain ⟨K, -, c178, -, -⟩ := id base
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have h100 : 100 ≤ cg := by unfold c31Const at hcg; omega
  unfold ty33Rest

  refine MemSpec.bind (ty33Cls_spec K c178 qok l2 l7 cfacts cbd) ?_
  rintro k₁ m₁ ⟨words₁, c191₁, l7₁, l2₁, K₁, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ (fun a h ↦ (ty33ClsW_facts n a h).2.1) K₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1
  have sH₁ := slotWords33_staged_keep (sH ht) (Or.inl rfl) F₁ fun a h ↦ (ty33ClsW_facts n a h).1

  refine MemSpec.bind (ty35Conv4_spec hcg ht hp hSb base₁ sS₁ sH₁ words₁ qok l2₁ l7₁ cfacts
    cbd) ?_
  rintro k₂ m₂ ⟨oX, oY, oHA, oHB, routes, lX, lY, lA, lB, base₂, sH₂, words₂, c191₂, c175₂, F₂,
    hk₂⟩

  refine MemSpec.mono (ty35Fin_spec hcg hp hSb base₂ sH₂ words₂ c191₂ c175₂ routes lX lY lA lB) ?_
  rintro k₃ m₃ ⟨uc, uu, oHU, hun, oU, fHU, offHU, rows, okI, okB, base₃, F₃, hk₃⟩
  obtain ⟨fX, fY, fA, fB, offs⟩ := routes
  refine ⟨⟨o3, q, oX, oY, oHA, oHB, uc, uu, oHU, stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU⟩,
    rfl, rfl, ⟨ho3, ho3off, qok, fun _ ↦ fX, fun _ ↦ fY, fun _ ↦ fA, fun _ ↦ fB,
      fun _ v hv ↦ ⟨(offs v hv).1, (offs v hv).2.1,
        fun h ↦ ⟨((offs v hv).2.2 h).1, ((offs v hv).2.2 h).2, offHU v hv h⟩⟩,
      fun _ v hv ↦ by rw [hcU]; exact hun v hv, fun _ ↦ oU, fun _ ↦ fHU, okI, okB⟩,
    rows, base₃, ((F₁.mono fun a h ↦ (ty33ClsW_facts n a h).2.1).trans
      (F₂.mono fun a h ↦ Or.inl h)).trans F₃, ?_⟩
  have hs := Nat.mul_le_mul_right
    (∑ v ∈ L.piece p \ L.bd, (stitchRow33 ctx L j ((t : ℕ) + 1) p oX oY oHU v).length) h100
  have e : cv33SetCost = 200 := rfl
  unfold type33Cost type33Calls
  simp only [ht, ↓reduceIte]
  omega

public theorem ty35Tail_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {K0 : RoundConsts74}
    (hcU : K0.cU = 1000) {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (hcrow : 0 < (t : ℕ) → RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty33Tail m (Ty33Post cg K0 ctx L raw u j t p Sb prow o3 q m (1500 * n + 2400)) := by
  obtain ⟨-, -, -, -, ⟨K, -, -, c182, -⟩, -, -⟩ := id pre
  have hbig := word_big n
  have low := low_le_seg n
  have S := ty33_slots n
  have σ36 := K.static.sigma_eq
  have tlt := t.isLt
  unfold ty33Tail
  refine MemSpec.bind (subConstCell_spec (dst := 151) (aSlot := 182) (k := 1)
    (a := (t : ℕ) + 1) c182) ?_
  rintro k₀ m₀ ⟨hk₀, hm₀⟩
  have f₀ := frame_single hm₀ (by omega)
  have h151 : m₀ (BitVec.ofNat _ 151) =
      some (.word (BitVec.ofNat _ ((t : ℕ) + 1 - 1))) := by
    rw [hm₀]
    exact cellUpdate_same _ _ _
  have pre₀ := ty33Pre_cell151 pre hSb f₀
  rcases Nat.eq_zero_or_pos (t : ℕ) with h0 | hpos
  · refine MemSpec.iteCell_zero (by rw [h151, h0]; rfl) ?_
    refine MemSpec.mono (ty35Tail0_spec hcg h0 hp hSb pre₀) ?_
    intro k m' h
    have := ty33Post_lift (d := 10) (c' := 1500 * n + 2400) h f₀ (by unfold cv33SetCost; omega)
    rw [show k₀ + (k + 4) = k + 10 by omega]
    exact this
  · refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have canonC := ty33_canonC cfacts cbd
    have clist₀ := ty33_slotKeep f₀ clist (type74_cells K.static canonC) fun a h ↦ by omega
    refine MemSpec.mono (ty35Rest_spec hcg hcU hpos hp hSb pre₀ clist₀ cfacts cbd) ?_
    intro k m' h
    have := ty33Post_lift (d := 9) (c' := 1500 * n + 2400) h f₀ (by omega)
    rw [show k₀ + (k + 3) = k + 9 by omega]
    exact this

public theorem round35Type_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) :
    Round35TypeSpec round33Type (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  unfold Round35TypeSpec
  intro n ctx L raw u j t p Sb prow crow m npos hp K bLo bHi plist pfacts hcrow c178 c182 c181
  have hSb := ty33_hSb bLo bHi
  have base : Ty33Base ctx L raw u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have S := ty33_slots n
  unfold round33Type
  refine MemSpec.bind (ty35Front_spec hcg rep Cpos C1pos lin T npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, hk₁⟩
  have hcrow₁ : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [] := by
    intro h
    obtain ⟨clist, cfacts, cbd⟩ := hcrow h
    have cells := type74_cells K.static (ty33_canonC cfacts cbd)
    exact ⟨clist.of_same (s₁.mono (by omega) (by omega)), cfacts, cbd⟩
  refine MemSpec.mono (ty35Tail_spec (crow := crow) hcg rfl hp hSb pre hcrow₁) ?_
  rintro k₂ m₂ ⟨r, -, -, rok, l7, ⟨K₂, plist₂, -, -, -⟩, F₂, hk₂⟩
  refine ⟨r, rok, l7, plist₂, K₂, F₁.trans F₂, ?_⟩
  have hc : 3000 * (n + 1) ≤ cg * (n + 1) :=
    Nat.mul_le_mul_right _ (by unfold c31Const at hcg; omega)
  have e1 : stage33Cost n = 72 * n + 200 := rfl
  have e2 : cv33SetCost = 200 := rfl
  have e3 : q5TypedGlue74 = 200 := rfl
  omega

public theorem round35Type_constants (ε : ℝ) (hε : 0 < ε) :
    ∃ C C1 : ℝ, 0 < C ∧ 0 < C1 ∧ ∀ (T : ℕ → ℕ) (cg : ℕ), c31Const 450 300 ≤ cg →
      Round35TypeSpec round33Type (fun n ↦ queryConsts74 T C C1 ε n 1000) cg := by
  obtain ⟨C, C1, Cpos, C1pos, rep, lin⟩ := grow74QueryLoop_constantsC ε hε
  exact ⟨C, C1, Cpos, C1pos, fun T cg hcg ↦ round35Type_spec hcg rep Cpos.le C1pos lin T⟩

end Ports

end BeyondImp035Type

#print axioms BeyondImp035Type.ty35Front_spec
#print axioms BeyondImp035Type.ty35Tail0_spec
#print axioms BeyondImp035Type.ty35Conv4_spec
#print axioms BeyondImp035Type.ty35Fin_spec
#print axioms BeyondImp035Type.ty35Rest_spec
#print axioms BeyondImp035Type.ty35Tail_spec
#print axioms BeyondImp035Type.round35Type_spec
#print axioms BeyondImp035Type.round35Type_constants
