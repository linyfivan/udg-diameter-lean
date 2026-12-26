module

public import BeyondImp037TypeRestAudit
public import BeyondImp036RoundTypeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp037RoundType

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
  BeyondImp037Loop BeyondImp037CallFam BeyondImp037TypeRest

section Prog

@[expose] public def hLoop37N (bfs : Stmt) (i : ℕ) : Stmt :=
  .seq save37 (.seq svCtl36 (.seq acc36Init (.seq sCand37 (.seq ldG36
    (.seq (whileCell 183 (body37 bfs (auxPar36 i))) (.seq acc36Export rsCtl36))))))

@[expose] public def ty37RestN (bfs : Stmt) (i : ℕ) : Stmt :=
  .seq ty33Cls (.seq ty37Conv2 (.seq (hLoop37N bfs i) stitch33))

public theorem hLoop37N_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    hLoop37N bfs (t : ℕ) = hLoop37 bfs t := rfl

public theorem ty37RestN_eq (bfs : Stmt) {σ : ℕ} (t : Fin σ) :
    ty37RestN bfs (t : ℕ) = ty37Rest bfs t := rfl

@[expose] public def disp37Rest (bfs : Stmt) : Stmt := disp36 150 151 (ty37RestN bfs) 1 35

@[expose] public def ty37Tail (bfs : Stmt) : Stmt :=
  .seq (subConstCell 151 182 1) (iteCell 151 cv37T3d (disp37Rest bfs))

@[expose] public def round37Type (bfs : Stmt) : Stmt := .seq ty37Front (ty37Tail bfs)

@[expose] public def roundTypeWith (front t3d : Stmt) (rest : ℕ → Stmt) : Stmt :=
  .seq front (.seq (subConstCell 151 182 1) (iteCell 151 t3d (disp36 150 151 rest 1 35)))

public theorem round37TypeProgs_eq (bfs : Stmt) :
    round36Type bfs = roundTypeWith ty33Front cv33T3d (ty36RestN bfs) ∧
    round37Type bfs = roundTypeWith ty37Front cv37T3d (ty37RestN bfs) ∧
    (∀ i : ℕ, ty36RestN bfs i = restWith ty36Conv2 (hLoop36N bfs i) ∧
      ty37RestN bfs i = restWith ty37Conv2 (hLoop37N bfs i)) :=
  ⟨rfl, rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

end Prog

section Spec

variable {n : ℕ}

public theorem ty37Pre_glue {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {Sb : ℕ} {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n}
    {m m' : Mem (wordWidth 96 n)}
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn (fun a ↦ a = 150 ∨ a = 151) m m') :
    Ty37Pre K0 ctx L u j t p Sb prow o3 q m' := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, sH⟩ := pre
  have S := ty33_slots n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have W : ∀ a, (a = 150 ∨ a = 151) → type33Writes n a := glue36_type33 n
  have WS : ∀ a, (a = 150 ∨ a = 151) → type31Writes n a ∨ classify33Writes n (lay33Route n) a :=
    fun a h ↦ Or.inl (ty31_glueW n a (by omega))
  have K' := keep37_low base.1 f W fun a h ↦ by omega
  exact ⟨ho3, ho3off, qok, ty33_slotKeep f l2 (type74_cells base.1.static (ty33_canonQ qok))
      fun a h ↦ by omega, base.frame hSb f W K',
    slotWords33_staged_keep sS (Or.inr rfl) f WS,
    fun h ↦ slotWords33_staged_keep (sH h) (Or.inl rfl) f WS⟩

@[expose] public noncomputable def round37TypeCost (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (r : Type36Run n) : ℕ :=
  stage33Cost n + (conv37Charge convCoef37 2 ctx L j p .previousFull
      (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
      cv33SetCost) + (r.q.cost + q5TypedGlue74) + 6 +
    if 0 < (t : ℕ) then 3 + disp36Over + ty37RestCost T ctx L Ps padS padD u j t p r.cum
    else 4 + (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
      (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + cv33SetCost)

@[expose] public def RoundType37Post (K0 : RoundConsts74) (cg : ℕ)
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb x₃ : ℕ)
    (prow : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)) (k : ℕ)
    (m' : Mem (wordWidth 96 n)) : Prop :=
  ∃ r : Type36Run n,
    r.Ok K0 ctx L u j p t ∧
    RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
    Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
    Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
    ((t : ℕ) = 0 → r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])) ∧
    (0 < (t : ℕ) →
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      ∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
    FrameOn (round36TypeWrites n) m m' ∧
    k ≤ round37TypeCost cg T ctx L Ps padS padD u j t p r

set_option maxHeartbeats 400000 in

public theorem disp37Rest_spec {K0 : RoundConsts74}
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {Ps : ℕ → Finset (Fin L.count)}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow o3 crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m₁ m₀ : Mem (wordWidth 96 n)}
    (hpos : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hdep : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (l7 : RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = [])
    (cur : Cur37 Ready ctx L padS u j m₁) (jc : Holds m₁ 176 (j : ℕ)) (c183 : Holds m₁ 183 x₃)
    (f₀ : FrameOn (fun a ↦ a = 151) m₁ m₀) (h151 : Holds m₀ 151 (t : ℕ)) :
    MemSpec (disp37Rest bfs) m₀ fun k m'' ↦ ∃ r : Type36Run n,
      r.o3 = o3 ∧ r.q = q ∧ r.Ok K0 ctx L u j p t ∧
      RowList74 m'' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m'' ∧ Cur37 Ready ctx L padS u j m'' ∧
      Holds m'' 176 (j : ℕ) ∧ Holds m'' 183 x₃ ∧
      r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
      r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
      (∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      FrameOn (round36TypeWrites n) m₁ m'' ∧
      k ≤ disp36Over + ty37RestCost T ctx L Ps padS padD u j t p r.cum := by
  have S := ty33_slots n
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := pre.2.2.2.2.1.1.static.sigma_eq
  have tlt := t.isLt
  unfold disp37Rest
  refine disp36_spec 35 1 h151 (by omega) (by omega) (by decide) (by omega) (by omega)
    (by omega) ?_
  intro m' d F' hd
  rw [ty37RestN_eq bfs t]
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
  refine MemSpec.mono (ty37Rest_spec (Ps := Ps) (padD := padD) (T := T) hbfs hpos hp hpP hΔ hdep
    hpad hSb pre' l7' cfacts cbd cur' jc' c183') ?_
  rintro k m'' ⟨r, ro3, rq, rHU, rcum, rok, l7'', recs, base'', cur'', jc'', c183'', F'', hk''⟩
  refine ⟨r, ro3, rq, rok, l7'', base'', cur'', jc'', c183'', rHU, rcum, recs,
    (Fg.mono fun a h ↦ Or.inl (WG a h)).trans (F''.mono fun a h ↦ Or.inr h), ?_⟩
  unfold disp36Over
  omega

set_option maxHeartbeats 400000 in

public theorem ty37TailOne_spec {cg : ℕ} {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m₁ m₀ : Mem (wordWidth 96 n)}
    (h0 : (t : ℕ) = 0) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m₁)
    (f₀ : FrameOn (fun a ↦ a = 151) m₁ m₀) :
    MemSpec cv37T3d m₀ fun k m' ↦ ∃ r : Type36Run n,
      r.o3 = o3 ∧ r.q = q ∧ r.Ok K0 ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ FrameOn (type33Writes n) m₁ m' ∧
      r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ []) ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
        (ordS33 ctx u j t) (ordC33 ctx u j t) +
        cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + cv33SetCost := by
  have pre₀ := ty37Pre_cell151 pre hSb f₀
  refine MemSpec.mono (ty37Tail0_spec (cg := cg) h0 hp hSb pre₀) ?_
  rintro k m' ⟨r, ro3, rq, rok, l7, base', F', hk'⟩
  have hn0 : ¬ 0 < (t : ℕ) := by omega
  refine ⟨⟨r.o3, r.q, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], r.cum⟩, ro3, rq,
    ⟨rok.o3, rok.o3_off, rok.q5, fun h ↦ absurd h hn0, fun h ↦ absurd h hn0,
      fun h ↦ absurd h hn0, fun h ↦ absurd h hn0, rok.cum, rok.cum_bd⟩, l7, base',
    (f₀.mono fun a h ↦ glue36_type33 n a (Or.inr h)).trans F', rfl, rfl, rfl, ?_⟩
  unfold type37Cost type33Calls at hk'
  simp only [hn0, ↓reduceIte] at hk'
  dsimp only
  rw [rq] at hk'
  omega

set_option maxHeartbeats 400000 in

public theorem round37Type_spec {cg : ℕ} {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (Tq : ℕ → ℕ) {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb x₃ : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hdep : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = [])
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
    (c181 : Holds m ctl74PieceBase Sb) (jc : Holds m 176 (j : ℕ)) (c183 : Holds m 183 x₃) :
    MemSpec (round37Type bfs) m fun k m' ↦ ∃ r : Type36Run n,
      r.Ok (queryConsts74 Tq C C1 ε n 1000) ctx L u j p t ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧ Cur37 Ready ctx L padS u j m' ∧
      Holds m' 176 (j : ℕ) ∧ Holds m' 183 x₃ ∧
      ((t : ℕ) = 0 → r.oX = (fun _ ↦ []) ∧ r.oY = (fun _ ↦ []) ∧ r.oHU = (fun _ ↦ [])) ∧
      (0 < (t : ℕ) →
        r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p) ∧
        r.cum = stitchRow33 ctx L j ((t : ℕ) + 1) p r.oX r.oY r.oHU ∧
        ∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
          BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
            (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      FrameOn (round36TypeWrites n) m m' ∧
      k ≤ round37TypeCost cg T ctx L Ps padS padD u j t p r := by
  show MemSpec (round37Type bfs) m
    (RoundType37Post (queryConsts74 Tq C C1 ε n 1000) cg Ready T ctx L Ps padS padD u j t p Sb x₃
      prow m)
  have hSb := ty33_hSb bLo bHi
  have K := cur.keep
  have base : Ty37Base ctx L u j t p Sb prow m := ⟨K, plist, c178, c182, c181⟩
  have hbig := word_big n
  have low := low_le_seg n
  have σ36 := K.static.sigma_eq
  have tlt := t.isLt
  have WT : ∀ a, type33Writes n a → type33Writes n a := fun a h ↦ h
  unfold round37Type

  refine MemSpec.bind (ty37Front_spec rep Cpos C1pos lin Tq npos hp base bLo bHi pfacts) ?_
  rintro k₁ m₁ ⟨o3, q, pre, s₁, F₁, hk₁⟩
  obtain ⟨-, -, -, -, ⟨K₁, -, -, c182₁, -⟩, -, -⟩ := id pre
  have cur₁ := cur37_type33_frame hbfs cur F₁ K₁.static K₁.posClean
  have jc₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) jc
  have c183₁ := cell_keep_t33 F₁ WT (by omega) (by omega) (Or.inl (by omega)) c183

  unfold ty37Tail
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
    rintro k m' ⟨r, -, rq, rok, l7, base', F', -, -, -, hk'⟩
    have Fall : FrameOn (type33Writes n) m m' := F₁.trans F'
    obtain ⟨K', -, -, -, -⟩ := id base'
    have hn0 : ¬ 0 < (t : ℕ) := by omega
    refine ⟨⟨r.o3, r.q, fun _ ↦ [], fun _ ↦ [], fun _ ↦ [], r.cum⟩,
      ⟨rok.o3, rok.o3_off, rok.q5, fun h ↦ absurd h hn0, fun h ↦ absurd h hn0,
        fun h ↦ absurd h hn0, fun h ↦ absurd h hn0, rok.cum, rok.cum_bd⟩, l7, base',
      cur37_type33_frame hbfs cur Fall K'.static K'.posClean,
      cell_keep_t33 Fall WT (by omega) (by omega) (Or.inl (by omega)) jc,
      cell_keep_t33 Fall WT (by omega) (by omega) (Or.inl (by omega)) c183,
      fun _ ↦ ⟨rfl, rfl, rfl⟩, fun h ↦ absurd h hn0, Fall.mono fun a h ↦ Or.inl h, ?_⟩
    subst rq hk₀
    unfold round37TypeCost
    simp only [hn0, ↓reduceIte]
    omega
  ·
    refine MemSpec.iteCell_nonzero h151 (ofNat_word_ne_zero (by omega) (by omega)) ?_
    have h151' : Holds m₀ 151 (t : ℕ) := by
      show m₀ (BitVec.ofNat _ 151) = _
      rw [h151, Nat.add_sub_cancel]
    obtain ⟨clist, cfacts, cbd⟩ := hcrow hpos
    have cells := type74_cells K.static (ty33_canonC cfacts cbd)
    have clist₁ : RowList74 m₁ (slotBase74 n 7) (L.pieceRows74 p crow) :=
      clist.of_same (s₁.mono (by have := ty33_slots n; omega) (by have := ty33_slots n; omega))
    refine MemSpec.mono (disp37Rest_spec (Ps := Ps) (padD := padD) (x₃ := x₃) hbfs hpos hp hpP
      hΔ hdep hpad hSb pre clist₁ cfacts cbd cur₁ jc₁ c183₁ f₀ h151') ?_
    rintro k m'' ⟨r, -, rq, rok, l7'', base'', cur'', jc'', c183'', rHU, rcum, recs, F'', hk''⟩
    refine ⟨r, rok, l7'', base'', cur'', jc'', c183'', fun h ↦ absurd h (by omega),
      fun _ ↦ ⟨rHU, rcum, recs⟩, (F₁.mono fun a h ↦ Or.inl h).trans F'', ?_⟩
    subst rq hk₀
    unfold round37TypeCost
    simp only [hpos, ↓reduceIte]
    omega

end Spec

section Ledger

variable {n : ℕ}

public theorem round37Type_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (r : Type36Run n) :
    round37TypeCost cg T ctx L Ps padS padD u j t p r ≤
      type36Calls ctx L ctx.Δ u j p t (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u)
        (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta) +
      round36TypeExtra cg T ctx L u j t p r := by
  have m1 := conv37Charge_mono (show convCoef37 ≤ convCoef37 + 3400 by omega) 2 ctx L j p
    .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t)
  by_cases ht : 0 < (t : ℕ)
  · have hR := ty37Rest_reconcile T ctx L hv Ps padS padD u j t p r.cum ht
    unfold round37TypeCost round36TypeExtra
    simp only [ht, ↓reduceIte]
    omega
  · have m3 := conv37Charge_mono (show convCoef37 ≤ convCoef37 + 3400 by omega) 2 ctx L j p
      (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) (ordS33 ctx u j t) (ordC33 ctx u j t)
    unfold round37TypeCost round36TypeExtra type36Calls
    simp only [ht, ↓reduceIte]
    omega

end Ledger

end BeyondImp037RoundType

#print axioms BeyondImp037RoundType.hLoop37N_eq
#print axioms BeyondImp037RoundType.ty37RestN_eq
#print axioms BeyondImp037RoundType.round37TypeProgs_eq
#print axioms BeyondImp037RoundType.ty37Pre_glue
#print axioms BeyondImp037RoundType.disp37Rest_spec
#print axioms BeyondImp037RoundType.ty37TailOne_spec
#print axioms BeyondImp037RoundType.round37Type_spec
#print axioms BeyondImp037RoundType.round37Type_reconcile
