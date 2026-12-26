module

public import BeyondImp036TypeAudit
public import BeyondImp035TypeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp036RoundType

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec

section Param

@[expose] public def auxPar36 (i : ℕ) : SymPar33 := ⟨true, 0, i, true, i, i + 1, true⟩

public theorem auxPar36_eq (i : ℕ) : auxPar36 i = parH33 i := rfl

public theorem symPar33_aux36 {σ : ℕ} (t : Fin σ) : symPar33 (.auxiliary t) = auxPar36 t := rfl

@[expose] public def hLoop36N (bfs : Stmt) (i : ℕ) : Stmt :=
  .seq save36 (.seq svCtl36 (.seq acc36Init (.seq sCand36 (.seq ldG36
    (.seq (whileCell 183 (body36 bfs (auxPar36 i))) (.seq acc36Export rsCtl36))))))

@[expose] public def ty36RestN (bfs : Stmt) (i : ℕ) : Stmt :=
  .seq ty33Cls (.seq ty36Conv2 (.seq (hLoop36N bfs i) stitch33))

public theorem hLoop36N_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    hLoop36N bfs (t : ℕ) = hLoop36 bfs t := rfl

public theorem ty36RestN_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    ty36RestN bfs (t : ℕ) = ty36Rest bfs t := rfl

end Param

section Disp

@[expose] public def disp36 (scr cell : ℕ) (f : ℕ → Stmt) : ℕ → ℕ → Stmt
  | _, 0 => skipStmt
  | lo, c + 1 => .seq (subConstCell scr cell lo) (iteCell scr (f lo) (disp36 scr cell f (lo + 1) c))

public theorem disp36_spec {w scr cell i : ℕ} {f : ℕ → Stmt} :
    ∀ (c lo : ℕ) {m : Mem w} {Q : ℕ → Mem w → Prop}, Holds m cell i → lo ≤ i → i < lo + c →
      scr ≠ cell → scr < 2 ^ w → cell < 2 ^ w → lo + c ≤ 2 ^ w →
      (∀ (m' : Mem w) (d : ℕ), FrameOn (fun a ↦ a = scr) m m' → d ≤ 10 * c →
        MemSpec (f i) m' (fun k m'' ↦ Q (k + d) m'')) →
      MemSpec (disp36 scr cell f lo c) m Q := by
  intro c
  induction c with
  | zero => intro lo m Q _ h1 h2; omega
  | succ c ih =>
    intro lo m Q hc h1 h2 hne hs hcl hfit hf
    rw [disp36]
    refine MemSpec.bind (subConstCell_spec (dst := scr) (aSlot := cell) (k := lo) (a := i) hc
      hcl (by omega) hs h1) ?_
    rintro k₀ m₁ ⟨hk₀, hm₁⟩
    subst hk₀
    have f₁ : FrameOn (fun a ↦ a = scr) m m₁ := frame_single hm₁ hs
    rcases Nat.eq_or_lt_of_le h1 with e | lt
    · subst e
      refine MemSpec.iteCell_zero (by rw [hm₁, cellUpdate_same, Nat.sub_self]; rfl) ?_ hs
      refine MemSpec.mono (hf m₁ 10 f₁ (by omega)) ?_
      intro k m'' h
      rwa [show 6 + (k + 4) = k + 10 by omega]
    · have cell₁ : m₁ (BitVec.ofNat w scr) = some (.word (BitVec.ofNat w (i - lo))) := by
        rw [hm₁]; exact cellUpdate_same _ _ _
      refine MemSpec.iteCell_nonzero cell₁ (ofNat_word_ne_zero (by omega) (by omega)) ?_ hs
      have hc₁ : Holds m₁ cell i := by
        show m₁ (BitVec.ofNat w cell) = _
        rw [hm₁, cellUpdate_other _ _ hcl hs (Ne.symm hne)]
        exact hc
      refine ih (lo + 1) hc₁ (by omega) (by omega) hne hs hcl (by omega) ?_
      intro m' d F hd
      refine MemSpec.mono (hf m' (d + 9) (f₁.trans F) (by omega)) ?_
      intro k m'' h
      rwa [show 6 + (k + d + 3) = k + (d + 9) by omega]

end Disp

section Prog

@[expose] public def disp36Rest (bfs : Stmt) : Stmt := disp36 150 151 (ty36RestN bfs) 1 35

@[expose] public def ty36Tail (bfs : Stmt) : Stmt :=
  .seq (subConstCell 151 182 1) (iteCell 151 cv33T3d (disp36Rest bfs))

@[expose] public def round36Type (bfs : Stmt) : Stmt := .seq ty33Front (ty36Tail bfs)

@[expose] public def disp36Over : ℕ := 10 * 35

@[expose] public def round36TypeWrites (n a : ℕ) : Prop := type33Writes n a ∨ ty36RestWrites n a

public theorem round36TypeWrites_round31 (n a : ℕ) (h : round36TypeWrites n a) :
    round31Writes n a := by
  obtain ⟨-, -, -, -, -, -, ty, -⟩ := writes33_sub_round31 n a
  rcases h with h | h
  · exact ty h
  · exact ty36RestWrites_round31 n a h

public theorem glue36_type33 (n a : ℕ) (h : a = 150 ∨ a = 151) : type33Writes n a :=
  Or.inl (ty31_glueW n a (by omega))

end Prog

section Spec

variable {n : ℕ}

public theorem ty36Pre_glue {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m m' : Mem (wordWidth 96 n)}
    (pre : Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn (fun a ↦ a = 150 ∨ a = 151) m m') :
    Ty33Pre K0 ctx L raw u j t p Sb prow o3 q m' := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, sH⟩ := pre
  have S := ty33_slots n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have W : ∀ a, (a = 150 ∨ a = 151) → type33Writes n a := glue36_type33 n
  have WS : ∀ a, (a = 150 ∨ a = 151) → type31Writes n a ∨ classify33Writes n (lay33Route n) a :=
    fun a h ↦ Or.inl (ty31_glueW n a (by omega))
  have K' := keep33_low base.1 f W fun a h ↦ by omega
  exact ⟨ho3, ho3off, qok, ty33_slotKeep f l2 (type74_cells base.1.static (ty33_canonQ qok))
      fun a h ↦ by omega, base.frame hSb f W K',
    slotWords33_staged_keep sS (Or.inr rfl) f WS,
    fun h ↦ slotWords33_staged_keep (sH h) (Or.inl rfl) f WS⟩

@[expose] public noncomputable def round36TypeCost (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (r : Type36Run n) : ℕ :=
  stage33Cost n + (conv33Charge cg ctx L raw j p .previousFull
      (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
      cv33SetCost) + (r.q.cost + q5TypedGlue74) + 6 +
    if 0 < (t : ℕ) then 3 + disp36Over + ty36RestCost cg T ctx L raw Ps padS padD u j t p r.cum
    else 4 + (conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
      (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + cv33SetCost)

set_option maxHeartbeats 64000000 in

public theorem round36Type_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hdep : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
    (cur : Cur36 Ready ctx L raw padS u j m)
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
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃) :
    MemSpec (round36Type bfs) m fun k m' ↦ ∃ r : Type36Run n,
      r.Ok (queryConsts74 Tq C C1 ε n 1000) ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty33Base ctx L raw u j t p Sb prow m' ∧ Cur36 Ready ctx L raw padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      ((t : ℕ) = 0 → r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])) ∧
      (0 < (t : ℕ) →
        r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
        r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
        ∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
          BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
            (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      FrameOn (round36TypeWrites n) m m' ∧
      k ≤ round36TypeCost cg T ctx L raw Ps padS padD u j t p r := by
  have hSb := ty33_hSb bLo bHi
  have K := cur.keep
  have base : Ty33Base ctx L raw u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := K.static.sigma_eq
  have tlt := t.isLt
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  unfold round36Type

  refine MemSpec.bind (ty35Front_spec hcg rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, hk₁⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, c182₁, -⟩, -, -⟩ := id pre
  have hcrow₁ : 0 < (t : ℕ) → RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      (∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v)) ∧
      ∀ v ∈ L.piece p ∩ L.bd, crow v = [] := by
    intro h
    obtain ⟨clist, cfacts, cbd⟩ := hcrow h
    have cells := type74_cells K.static (ty33_canonC cfacts cbd)
    exact ⟨clist.of_same (s₁.mono (by omega) (by omega)), cfacts, cbd⟩

  have cur₁ := cur36_type33_frame hbfs cur F₁ K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183

  unfold ty36Tail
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
    have pre₀ := ty33Pre_cell151 pre hSb f₀
    refine MemSpec.iteCell_zero (by rw [h151, h0]; rfl) ?_
    refine MemSpec.mono (ty35Tail0_spec (cg := cg) hcg h0 hp hSb pre₀) ?_
    rintro k m' ⟨r, -, rq, rok, l7, base', F', hk'⟩
    have Fall : FrameOn (type33Writes n) m m' :=
      (F₁.trans (f₀.mono fun a h ↦ glue36_type33 n a (Or.inr h))).trans F'
    obtain ⟨K', -, -, -, -⟩ := id base'
    have hn0 : ¬ 0 < (t : ℕ) := by omega
    refine ⟨⟨r.o3, r.q, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], r.cum⟩,
      ⟨rok.o3, rok.o3_off, rok.q5, fun h ↦ absurd h hn0, fun h ↦ absurd h hn0,
        fun h ↦ absurd h hn0, fun h ↦ absurd h hn0, rok.cum, rok.cum_bd⟩, l7, base',
      cur36_type33_frame hbfs cur Fall K'.static K'.posClean,
      cell_keep_t33 Fall WT (by omega) (by omega) (Or.inl (by omega)) jc,
      cell_keep_t33 Fall WT (by omega) (by omega) (Or.inl (by omega)) c183,
      fun _ ↦ ⟨rfl, rfl, rfl⟩, fun h ↦ absurd h hn0, Fall.mono fun a h ↦ Or.inl h, ?_⟩
    subst rq hk₀
    unfold type33Cost type33Calls at hk'
    unfold round36TypeCost
    simp only [hn0, ↓reduceIte] at hk' ⊢
    omega
  ·
    refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    have h151' : Holds m₀ 151 (t : ℕ) := by
      show m₀ (BitVec.ofNat _ 151) = _
      rw [h151, Nat.add_sub_cancel]
    unfold disp36Rest
    refine disp36_spec 35 1 h151' (by omega) (by omega) (by decide) (by omega) (by omega)
      (by omega) ?_
    intro m' d F' hd
    rw [ty36RestN_eq bfs t]
    have Fg : FrameOn (fun a ↦ a = 150 ∨ a = 151) m₁ m' :=
      (f₀.mono fun a h ↦ Or.inr h).trans (F'.mono fun a h ↦ Or.inl h)
    have WG : ∀ a, (a = 150 ∨ a = 151) → type33Writes n a := glue36_type33 n
    have pre' := ty36Pre_glue pre hSb Fg
    obtain ⟨-, -, -, -, ⟨K', -, -, -, -⟩, -, -⟩ := id pre'
    have cur' := cur36_type33_frame hbfs cur₁ (Fg.mono WG) K'.static K'.posClean
    have jc' := cell_keep_t33 Fg WG (by omega) (by omega) (Or.inl (by omega)) jc₁
    have c183' := cell_keep_t33 Fg WG (by omega) (by omega) (Or.inl (by omega)) c183₁
    obtain ⟨clist, cfacts, cbd⟩ := hcrow₁ hpos
    have l7' := ty33_slotKeep Fg clist (type74_cells K₁.static (ty33_canonC cfacts cbd))
      fun a h ↦ by omega
    refine MemSpec.mono (ty36Rest_spec (Ps := Ps) (padD := padD) hcg hbfs hpos hp hpP hΔ hdep
      hpad hSb pre' l7' cfacts cbd cur' jc' c183') ?_
    rintro k m'' ⟨r, -, rq, rHU, rcum, rok, l7'', recs, base'', cur'', jc'', c183'', F'', hk''⟩
    refine ⟨r, rok, l7'', base'', cur'', jc'', c183'', fun h ↦ absurd h (by omega),
      fun _ ↦ ⟨rHU, rcum, recs⟩, ?_, ?_⟩
    · exact ((F₁.mono fun a h ↦ Or.inl h).trans (Fg.mono fun a h ↦ Or.inl (WG a h))).trans
        (F''.mono fun a h ↦ Or.inr h)
    · subst rq hk₀
      unfold round36TypeCost disp36Over
      simp only [hpos, ↓reduceIte]
      omega

end Spec

section Ledger

variable {n : ℕ}

@[expose] public noncomputable def round36TypeExtra (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (t : Fin ctx.σ) (p : Fin L.count) (r : Type36Run n) : ℕ :=
  stage33Cost n + cv33SetCost + (r.q.cost + q5TypedGlue74) + 6 +
    if 0 < (t : ℕ) then 3 + disp36Over + ty36Extra T ctx L u j t p r.cum
    else 4 + cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + cv33SetCost

public theorem round36Type_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (r : Type36Run n) :
    round36TypeCost cg T ctx L raw Ps padS padD u j t p r ≤
      type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv33Charge (cg + 3400) ctx L raw j p f I so ta) +
      round36TypeExtra cg T ctx L u j t p r := by
  have m1 := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p .previousFull
    (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t)
  by_cases ht : 0 < (t : ℕ)
  · have hR := ty36Rest_reconcile cg T ctx L hv raw Ps padS padD u j t p r.cum ht
    unfold round36TypeCost round36TypeExtra
    simp only [ht, ↓reduceIte]
    omega
  · have m3 := conv33Charge_mono (show cg ≤ cg + 3400 by omega) ctx L raw j p
      (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) (ordS33 ctx u j t) (ordC33 ctx u j t)
    unfold round36TypeCost round36TypeExtra type36Calls
    simp only [ht, ↓reduceIte]
    omega

end Ledger

end BeyondImp036RoundType

#print axioms BeyondImp036RoundType.auxPar36_eq
#print axioms BeyondImp036RoundType.symPar33_aux36
#print axioms BeyondImp036RoundType.hLoop36N_eq
#print axioms BeyondImp036RoundType.ty36RestN_eq
#print axioms BeyondImp036RoundType.disp36_spec
#print axioms BeyondImp036RoundType.round36TypeWrites_round31
#print axioms BeyondImp036RoundType.glue36_type33
#print axioms BeyondImp036RoundType.ty36Pre_glue
#print axioms BeyondImp036RoundType.round36Type_spec
#print axioms BeyondImp036RoundType.round36Type_reconcile
