module

public import BeyondImp037CallAudit
public import BeyondImp035TypeAudit
public import BeyondImp036TypeAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp037CallFam

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp033Classify BeyondImp033Route BeyondImp033Q5
  BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev BeyondImp033Expect BeyondImp033Call
  BeyondImp033Stitch BeyondImp033Type BeyondImp035Partition BeyondImp035RoundSpec
  BeyondImp035Step11 BeyondImp035Q5 BeyondImp035Spec BeyondImp037Views BeyondImp037Ledger
  BeyondImp037MaskedConv BeyondImp037ConvCharge BeyondImp037Call

section Progs

@[expose] public def cv37T1Of (conv : Stmt) : Stmt := .seq (cv33Set 0 0 0 2 0 0 1 0 4 181 238 false) conv

@[expose] public def cv37T3dOf (conv : Stmt) : Stmt := .seq (cv33Set 0 2 0 37 0 1 0 0 5 239 244 false) conv

@[expose] public def cv37T4Of (conv : Stmt) : Stmt := .seq (cv33Set 1 35 1 36 1 36 0 1 3 244 240 false) conv

@[expose] public def cv37T5Of (conv : Stmt) : Stmt := .seq (cv33Set 0 2 1 36 1 0 0 2 3 239 241 false) conv

@[expose] public def cv37P2Of (conv : Stmt) : Stmt := .seq (cv33Set 0 0 0 72 0 0 0 1 5 181 239 false) conv

@[expose] public def ty37FrontOf (conv : Stmt) : Stmt := .seq stage33 (.seq (cv37T1Of conv) q5TypedPiece74)

@[expose] public def ty37Conv2Of (conv : Stmt) : Stmt := .seq (cv37T4Of conv) (cv37T5Of conv)

@[expose] public def ty37Front : Stmt := ty37FrontOf maskedConv37

@[expose] public def ty37Conv2 : Stmt := ty37Conv2Of maskedConv37

public theorem ty37Progs_eq :
    (cv37T1 = cv37T1Of maskedConv37 ∧ cv33T1 = cv37T1Of (conv31Full c33Sel c33Sc)) ∧
    (cv37T3d = cv37T3dOf maskedConv37 ∧ cv33T3d = cv37T3dOf (conv31Full c33Sel c33Sc)) ∧
    (cv37T4 = cv37T4Of maskedConv37 ∧ cv33T4 = cv37T4Of (conv31Full c33Sel c33Sc)) ∧
    (cv37T5 = cv37T5Of maskedConv37 ∧ cv33T5 = cv37T5Of (conv31Full c33Sel c33Sc)) ∧
    (cv37P2 = cv37P2Of maskedConv37 ∧ cv33P2 = cv37P2Of (conv31Full c33Sel c33Sc)) ∧
    (ty33Front = .seq stage33 (.seq cv33T1 q5TypedPiece74) ∧
      ty37Front = .seq stage33 (.seq cv37T1 q5TypedPiece74)) ∧
    (BeyondImp036Type.ty36Conv2 = .seq cv33T4 cv33T5 ∧ ty37Conv2 = .seq cv37T4 cv37T5) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

end Progs

section Calls

variable {n : ℕ}

public theorem cv37T1Of_spec {conv : Stmt} {cv c : ℕ} (hM : MaskedConvSpec37 selWords33 conv cv c)
    {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec (cv37T1Of conv) m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) p (ordS33 ctx u j t) 1
        out m' ∧ Keep37 ctx L u j m' ∧ FrameOn (ty31CW n 1) m m' ∧
      k ≤ conv37Charge cv c ctx L j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
        (prevOrder33 ctx u j) (ordS33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have ht := t.isLt
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  refine MemSpec.mono (cv37CallOf_spec (sM := 0) (s0 := 0) (dM := 0) (d0 := 2) (fM := 0) (f0 := 0)
    (cM := 1) (c0 := 0) (bM := 4) (srcCell := 181) (dstCell := 238) (wrap := false)
    (src := bank74 j) (dst := 1) (kSo := 0) (kTa := slot33StageDst)
    (I := typedMembers33 ctx L ((t : ℕ) + 1) p) hM (f := .previousFull) trivial
    (Finset.filter_subset _ _) hp K.static K.dir (keep37_slotPrev K) stS K.posClean
    ⟨by decide, Or.inl rfl⟩ hSb hSb' list (fun v hv ↦ ⟨(rows v hv).1, (rows v hv).2.1⟩)
    (fun v hv ↦ (rows v (Finset.filter_subset _ _ hv)).2.2) ?_ c178 c182 (by simp) c181 d238
    (by decide) (by decide) (by simp) (by simp [slot33StageDst]) (by omega) (by decide)
    (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide) (by simp)) ?_
  · intro m' F c190 c191
    rw [cv33BaseVal_KW] at c191
    have e : 1 * ((t : ℕ) + 1) + 0 = (t : ℕ) + 1 := by ring
    rw [e] at c190
    exact ⟨_, _, selW33_typed (selW33_frame_low K.sel F fun a w ↦ by unfold cv33SetW at w; omega)
      σ36.le (by omega) c190 c191⟩
  · rintro k m' ⟨out, o, -, -, F, hk⟩
    exact ⟨out, o, o.keep K F, F, hk⟩

public theorem cv37T4Of_spec {conv : Stmt} {cv c : ℕ} (hM : MaskedConvSpec37 selWords33 conv cv c)
    {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cells : rowListCells (L.pieceRows74 p crow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
      LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec (cv37T4Of conv) m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 out m' ∧ Keep37 ctx L u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 3) m m' ∧
      k ≤ conv37Charge cv c ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d240 : Holds m 240 (slotBase74 n 3) := dB (.slot 3)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  refine MemSpec.mono (cv37CallOf_spec (sM := 1) (s0 := 35) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 1) (bM := 3) (srcCell := 244) (dstCell := 240) (wrap := false)
    (src := .slot 7) (dst := 3) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := 36 + ((t : ℕ) + 1)) hM (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep37_slotC K (prevType31 t))
    (keep37_slotC K t) K.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 7 = regionBase n (.slot 7) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d244 d240
    (by decide) (by decide) (by rw [eP]; omega) (by omega) (by rw [eP]; omega) (by omega)
    ?_ (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .x) (by decide) words F (by simpa [routeCode33] using c190) c191
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    have Fa := lay33_facts n
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 3 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv37T3dOf_spec {conv : Stmt} {cv c : ℕ}
    (hM : MaskedConvSpec37 selWords33 conv cv c) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L) (ht : (t : ℕ) = 0)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ L.piece p \ L.bd, LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec (cv37T3dOf conv) m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) p (ordC33 ctx u j t) 7 out m' ∧
      Keep37 ctx L u j m' ∧ FrameOn (ty31CW n 7) m m' ∧
      k ≤ conv37Charge cv c ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
        (ordS33 ctx u j t) (ordC33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  refine MemSpec.mono (cv37CallOf_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 37) (fM := 0)
    (f0 := 1) (cM := 0) (c0 := 0) (bM := 5) (srcCell := 239) (dstCell := 244) (wrap := false)
    (src := .slot 2) (dst := 7) (kSo := slot33StageDst) (kTa := 36 + ((t : ℕ) + 1))
    (I := L.piece p \ L.bd) hM (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    Finset.sdiff_subset hp K.static K.dir stS (keep37_slotC K t) K.posClean
    ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 2 = regionBase n (.slot 2) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d239 d244 (by decide) (by decide) (by simp [slot33StageDst])
    (by omega) (by decide) (by omega) (by simp [cv33FamVal, famIdx33, famIdx31]; omega)
    (by decide) (by simp)) ?_
  · intro m' F c190 c191
    rw [cv33BaseVal_BW] at c191
    rw [show 0 * ((t : ℕ) + 1) + 0 = 0 by ring] at c190
    exact ⟨_, _, selW33_interior (selW33_frame_low K.sel F fun a w ↦ by unfold cv33SetW at w; omega)
      c190 c191⟩
  · rintro k m' ⟨out, o, -, -, F, hk⟩
    exact ⟨out, o, o.keep K F, F, hk⟩

public theorem cv37T5Of_spec {conv : Stmt} {cv c : ℕ} (hM : MaskedConvSpec37 selWords33 conv cv c)
    {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec (cv37T5Of conv) m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 out m' ∧ Keep37 ctx L u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 4) m m' ∧
      k ≤ conv37Charge cv c ctx L j p (.typed ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d241 : Holds m 241 (slotBase74 n 4) := dB (.slot 4)
  refine MemSpec.mono (cv37CallOf_spec (sM := 0) (s0 := 2) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 0) (cM := 0) (c0 := 2) (bM := 3) (srcCell := 239) (dstCell := 241) (wrap := false)
    (src := .slot 2) (dst := 4) (kSo := slot33StageDst) (kTa := 36 + ((t : ℕ) + 1)) hM
    (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stS (keep37_slotC K t) K.posClean
    ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 2 = regionBase n (.slot 2) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d239 d241 (by decide) (by decide) (by simp [slot33StageDst])
    (by omega) (by decide) (by omega) (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide)
    (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .y) (by decide) words F (by simpa [routeCode33] using c190) c191
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 4 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv37P2Of_spec {conv : Stmt} {cv c : ℕ} (hM : MaskedConvSpec37 selWords33 conv cv c)
    {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count} {Sb τ : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ)
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec (cv37P2Of conv) m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j .previousFull (L.piece p ∩ L.bd) p (ordC33 ctx u j (lastType ctx)) 2
        out m' ∧ Keep37 ctx L u j m' ∧ FrameOn (ty31CW n 2) m m' ∧
      k ≤ conv37Charge cv c ctx L j p .previousFull (L.piece p ∩ L.bd)
        (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have eL : (((lastType ctx : Fin ctx.σ)) : ℕ) = ctx.σ - 1 := rfl
  refine MemSpec.mono (cv37CallOf_spec (sM := 0) (s0 := 0) (dM := 0) (d0 := 72) (fM := 0)
    (f0 := 0) (cM := 0) (c0 := 1) (bM := 5) (srcCell := 181) (dstCell := 239) (wrap := false)
    (src := bank74 j) (dst := 2) (kSo := 0) (kTa := 36 + (((lastType ctx : Fin ctx.σ) : ℕ) + 1))
    (I := L.piece p ∩ L.bd) hM (f := .previousFull) trivial Finset.inter_subset_left hp
    K.static K.dir (keep37_slotPrev K) (keep37_slotC K (lastType ctx)) K.posClean
    ⟨by decide, Or.inl rfl⟩ hSb hSb' list (fun v hv ↦ ⟨(rows v hv).1, (rows v hv).2.1⟩)
    (fun v hv ↦ (rows v (Finset.inter_subset_left hv)).2.2) ?_ c178 c182 (by simp) c181 d239
    (by decide) (by decide) (by simp) (by rw [eL]; omega) (by omega) (by rw [eL]; omega)
    (by simp [cv33FamVal, famIdx33, famIdx31]) (by decide) (by simp)) ?_
  · intro m' F c190 c191
    rw [cv33BaseVal_BW] at c191
    rw [show 0 * τ + 1 = 1 by ring] at c190
    exact ⟨_, _, selW33_boundary (selW33_frame_low K.sel F fun a w ↦ by unfold cv33SetW at w; omega)
      c190 c191⟩
  · rintro k m' ⟨out, o, -, -, F, hk⟩
    exact ⟨out, o, o.keep K F, F, hk⟩

public theorem cv37T1_spec {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec cv37T1 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) p (ordS33 ctx u j t) 1
        out m' ∧ Keep37 ctx L u j m' ∧ FrameOn (ty31CW n 1) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p .previousFull
        (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        cv33SetCost :=
  cv37T1Of_spec maskedConv37_meets K hp stS hSb hSb' list rows c178 c182 c181

public theorem cv37T4_spec {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cells : rowListCells (L.pieceRows74 p crow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
      LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv37T4 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 out m' ∧ Keep37 ctx L u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 3) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j t) + cv33SetCost :=
  cv37T4Of_spec maskedConv37_meets K hp ht words list cells canon lr c178 c182

public theorem cv37T3d_spec {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L) (ht : (t : ℕ) = 0)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ L.piece p \ L.bd, LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv37T3d m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) p (ordC33 ctx u j t) 7 out m' ∧
      Keep37 ctx L u j m' ∧ FrameOn (ty31CW n 7) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
        (ordS33 ctx u j t) (ordC33 ctx u j t) + cv33SetCost :=
  cv37T3dOf_spec maskedConv37_meets K hp ht stS list cells canon lr c178 c182

public theorem cv37T5_spec {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv37T5 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 out m' ∧ Keep37 ctx L u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 4) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        cv33SetCost :=
  cv37T5Of_spec maskedConv37_meets K hp stS words list cells canon lr c178 c182

public theorem cv37P2_spec {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count} {Sb τ : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep37 ctx L u j m) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ)
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec cv37P2 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j .previousFull (L.piece p ∩ L.bd) p (ordC33 ctx u j (lastType ctx)) 2
        out m' ∧ Keep37 ctx L u j m' ∧ FrameOn (ty31CW n 2) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd)
        (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) + cv33SetCost :=
  cv37P2Of_spec maskedConv37_meets K hp hSb hSb' list rows c178 c182 c181

end Calls

section Bundles

variable {n : ℕ}

@[expose] public def Ty37Base (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : ℕ) (p : Fin L.count) (Sb : ℕ) (prow : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop :=
  Keep37 ctx L u j m ∧ RowList74 m Sb (L.pieceRows74 p prow) ∧ Holds m ctl74Piece p ∧
    Holds m ctl74Item (t + 1) ∧ Holds m ctl74PieceBase Sb

public theorem ty37Base_of_ty33 {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : ℕ} {p : Fin L.count} {Sb : ℕ} {prow : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (h : Ty33Base ctx L raw u j t p Sb prow m) :
    Ty37Base ctx L u j t p Sb prow m :=
  ⟨keep37_of_keep33 h.1, h.2⟩

public theorem Ty37Base.frame {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : ℕ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : Ty37Base ctx L u j t p Sb prow m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (F : FrameOn W m m') (hW : ∀ a, W a → type33Writes n a) (K' : Keep37 ctx L u j m') :
    Ty37Base ctx L u j t p Sb prow m' := by
  obtain ⟨-, pl, c178, c182, c181⟩ := h
  have Fa := lay33_facts n
  have hbig := word_big n
  refine ⟨K', rowList_frame F pl fun a l u w ↦ ?_, holds_frame F c178 (by omega) fun w ↦ ?_,
    holds_frame F c182 (by omega) fun w ↦ ?_,
    holds_frame F c181 (by unfold ctl74PieceBase; omega) fun w ↦ ?_⟩
  · have := type33W_num n a (hW a w); omega
  · have := type33W_num n _ (hW _ w); unfold ctl74Piece at this; omega
  · have := type33W_num n _ (hW _ w); unfold ctl74Item at this; omega
  · have := type33W_num n _ (hW _ w); unfold ctl74PieceBase at this; omega

@[expose] public def Ty37Pre (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (Sb : ℕ)
    (prow : Fin n → List (ℕ × ℕ)) (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n)
    (m : Mem (wordWidth 96 n)) : Prop :=
  (∀ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, RunsOk31 (ordS33 ctx u j t)
    (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o3 v)) ∧
  (∀ v ∈ L.piece p, v ∉ typedMembers33 ctx L ((t : ℕ) + 1) p → o3 v = []) ∧
  q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
    ((t : ℕ) + 1) p (∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (o3 v).length) ∧
  RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
  Ty37Base ctx L u j t p Sb prow m ∧
  SlotWords33 m slot33StageDst (ordS33 ctx u j t) ∧
  (0 < (t : ℕ) → SlotWords33 m slot33StageSrc (ordH33 ctx u j t))

@[expose] public noncomputable def type37Cost (cg cv c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (t : Fin ctx.σ) (r : Type33Run n) : ℕ :=
  type33Calls ctx L u j p t (fun f I so ta ↦ conv37Charge cv c ctx L j p f I so ta) +
    r.q.cost + (if 0 < (t : ℕ) then ∑ v ∈ L.piece p \ L.bd, r.unionCost v else 0) +
    cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length

@[expose] public def Ty37Post (cg cv c : ℕ) (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count)
    (Sb : ℕ) (prow : Fin n → List (ℕ × ℕ)) (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n)
    (m : Mem (wordWidth 96 n)) (e : ℕ) (k : ℕ) (m' : Mem (wordWidth 96 n)) : Prop :=
  ∃ r : Type33Run n, r.o3 = o3 ∧ r.q = q ∧ r.Ok K ctx L u j p t ∧
    RowList74 m' (slotBase74 n 7) (L.pieceRows74 p r.cum) ∧
    Ty37Base ctx L u j t p Sb prow m' ∧ FrameOn (type33Writes n) m m' ∧
    k + conv37Charge cv c ctx L j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
      (prevOrder33 ctx u j) (ordS33 ctx u j t) + q.cost ≤ type37Cost cg cv c ctx L u j p t r + e

public theorem ty37Pre_cell151 {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {Sb : ℕ} {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n}
    {m m' : Mem (wordWidth 96 n)}
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (f : FrameOn (fun a ↦ a = 151) m m') : Ty37Pre K0 ctx L u j t p Sb prow o3 q m' := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, sH⟩ := pre
  have S := ty33_slots n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have W : ∀ a, a = 151 → type33Writes n a := fun a h ↦ Or.inl (ty31_glueW n a (Or.inr (Or.inl h)))
  have WS : ∀ a, a = 151 → type31Writes n a ∨ classify33Writes n (lay33Route n) a :=
    fun a h ↦ Or.inl (ty31_glueW n a (Or.inr (Or.inl h)))
  have K' := keep37_low base.1 f W fun a h ↦ by omega
  exact ⟨ho3, ho3off, qok, ty33_slotKeep f l2 (type74_cells base.1.static (ty33_canonQ qok))
      fun a h ↦ by omega, base.frame hSb f W K',
    slotWords33_staged_keep sS (Or.inr rfl) f WS,
    fun h ↦ slotWords33_staged_keep (sH h) (Or.inl rfl) f WS⟩

public theorem ty37Post_lift {cg cv c : ℕ} {K0 : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {Sb : ℕ} {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n}
    {m m₀ m' : Mem (wordWidth 96 n)} {e e' d k : ℕ}
    (h : Ty37Post cg cv c K0 ctx L u j t p Sb prow o3 q m₀ e k m')
    (f : FrameOn (fun a ↦ a = 151) m m₀) (he : e + d ≤ e') :
    Ty37Post cg cv c K0 ctx L u j t p Sb prow o3 q m e' (k + d) m' := by
  obtain ⟨r, e1, e2, ok, l7, base, fr, hk⟩ := h
  exact ⟨r, e1, e2, ok, l7, base,
    (f.mono fun a h ↦ Or.inl (ty31_glueW n a (Or.inr (Or.inl h)))).trans fr, by omega⟩

end Bundles

section TypeLevel

variable {n : ℕ}

public theorem ty37FrontOf_spec {conv : Stmt} {cv c : ℕ}
    (hM : MaskedConvSpec37 selWords33 conv cv c) {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (base : Ty37Base ctx L u j t p Sb prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) :
    MemSpec (ty37FrontOf conv) m fun k m' ↦ ∃ (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n),
      Ty37Pre (queryConsts74 T C C1 ε n 1000) ctx L u j t p Sb prow o3 q m' ∧
      Same (slotBase74 n 3) (regionBase n .query) m m' ∧
      FrameOn (type33Writes n) m m' ∧
      k ≤ stage33Cost n + (conv37Charge cv c ctx L j p .previousFull
        (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        cv33SetCost) + (q.cost + q5TypedGlue74) := by
  have hSb := ty33_hSb bLo bHi
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hbig := word_big n
  have bw := bank74_window n j
  obtain ⟨K, plist, c178, c182, c181⟩ := id base
  unfold ty37FrontOf

  refine MemSpec.bind (stage37_keep37 K c182) ?_
  rintro k₁ m₁ ⟨sS₁, sH₁, K₁, -, F₁, hk₁⟩
  have W₁ : ∀ a, stage33Writes n a → type33Writes n a := fun a h ↦ (ty33W_facts n a).2.2.2.2 h |>.1
  have base₁ := base.frame hSb F₁ W₁ K₁
  obtain ⟨-, plist₁, c178₁, c182₁, c181₁⟩ := id base₁

  refine MemSpec.bind (cv37T1Of_spec hM K₁ hp sS₁ (by unfold bankTable74 at bLo; omega) bHi
    plist₁ pfacts c178₁ c182₁ c181₁) ?_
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
  have K₃ := keep37_low K₂ F₃' W₃ fun a h ↦ by have := ((ty33W_facts n a).1 h).2; omega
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

public theorem ty37Tail0Of_spec {conv : Stmt} {cv c : ℕ}
    (hM : MaskedConvSpec37 selWords33 conv cv c) {cg : ℕ} {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : (t : ℕ) = 0) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m) :
    MemSpec (cv37T3dOf conv) m
      (Ty37Post cg cv c K0 ctx L u j t p Sb prow o3 q m cv33SetCost) := by
  obtain ⟨ho3, ho3off, qok, l2, base, sS, -⟩ := pre
  obtain ⟨K, -, c178, c182, -⟩ := id base
  have canon := ty33_canonQ qok
  have cells := type74_cells K.static canon
  refine MemSpec.mono (cv37T3dOf_spec hM K hp ht sS l2 cells canon (fun v hv ↦ ?_) c178 c182) ?_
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
  · unfold type37Cost type33Calls
    simp only [h0, ↓reduceIte]
    omega

public theorem ty37Conv2Of_spec {conv : Stmt} {cv c : ℕ}
    (hM : MaskedConvSpec37 selWords33 conv cv c) {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb sr : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty37Base ctx L u j t p Sb prow m)
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec (ty37Conv2Of conv) m fun k m' ↦ ∃ oX oY : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 oX m' ∧
      Cv37Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 oY m' ∧
      RowList74 m' (slotBase74 n 3) (L.pieceRows74 p oX) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      FrameOn (fun a ↦ ty31CW n 3 a ∨ ty31CW n 4 a) m m' ∧
      k ≤ conv37Charge cv c ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) + cv33SetCost +
        (conv37Charge cv c ctx L j p (.typed ((t : ℕ) + 1))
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
  unfold ty37Conv2Of

  refine MemSpec.bind (cv37T4Of_spec hM K hp ht words l7 cells7 canon7
    (fun v hv ↦ by rw [Nat.add_sub_cancel]; exact (cfacts v (routeSet33_sdiff hv)).2.2)
    c178 c182) ?_
  rintro k₁ m₁ ⟨oX, oXo, K₁, words₁, -, F₁, hk₁⟩
  have base₁ := base.frame hSb F₁ (WT 3) K₁
  obtain ⟨-, -, c178₁, c182₁, -⟩ := id base₁
  have sS₁ := slotWords33_staged_keep sS (Or.inr rfl) F₁ (WS 3)
  have l2₁ := rowList_frame F₁ l2 (ty31CW_off (by decide) cells2)
  have l7₁ := rowList_frame F₁ l7 (ty31CW_off (by decide) cells7)
  have cellsX := type74_cells K.static oXo.2.1

  refine MemSpec.mono (cv37T5Of_spec hM K₁ hp sS₁ words₁ l2₁ cells2 canon2 (fun v hv ↦ ?_)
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

public theorem ty37Front_spec {C C1 ε : ℝ}
    (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε)
    (T : ℕ → ℕ) {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (npos : 0 < n) (hp : p ∈ selected35 ctx L)
    (base : Ty37Base ctx L u j t p Sb prow m)
    (bLo : regionBase n (bank74 j) + bankTable74 n ≤ Sb)
    (bHi : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (pfacts : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v)) :
    MemSpec ty37Front m fun k m' ↦ ∃ (o3 : Fin n → List (ℕ × ℕ)) (q : Q5Run74 n),
      Ty37Pre (queryConsts74 T C C1 ε n 1000) ctx L u j t p Sb prow o3 q m' ∧
      Same (slotBase74 n 3) (regionBase n .query) m m' ∧
      FrameOn (type33Writes n) m m' ∧
      k ≤ stage33Cost n + (conv37Charge convCoef37 2 ctx L j p .previousFull
        (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        cv33SetCost) + (q.cost + q5TypedGlue74) :=
  ty37FrontOf_spec maskedConv37_meets rep Cpos C1pos lin T npos hp base bLo bHi pfacts

public theorem ty37Tail0_spec {cg : ℕ} {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow o3 : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : (t : ℕ) = 0) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (pre : Ty37Pre K0 ctx L u j t p Sb prow o3 q m) :
    MemSpec cv37T3d m
      (Ty37Post cg convCoef37 2 K0 ctx L u j t p Sb prow o3 q m cv33SetCost) :=
  ty37Tail0Of_spec maskedConv37_meets ht hp hSb pre

public theorem ty37Conv2_spec {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb sr : ℕ}
    {prow crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (ht : 0 < (t : ℕ)) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n .views ≤ Sb ∧
      Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n .piece)
    (base : Ty37Base ctx L u j t p Sb prow m)
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    MemSpec ty37Conv2 m fun k m' ↦ ∃ oX oY : Fin n → List (ℕ × ℕ),
      Cv37Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 oX m' ∧
      Cv37Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 oY m' ∧
      RowList74 m' (slotBase74 n 3) (L.pieceRows74 p oX) ∧
      RowList74 m' (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v) ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crow) ∧
      Ty37Base ctx L u j t p Sb prow m' ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      FrameOn (fun a ↦ ty31CW n 3 a ∨ ty31CW n 4 a) m m' ∧
      k ≤ conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) + cv33SetCost +
        (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
          cv33SetCost) :=
  ty37Conv2Of_spec maskedConv37_meets ht hp hSb base sS words qok l2 l7 cfacts cbd

end TypeLevel

end BeyondImp037CallFam

#print axioms BeyondImp037CallFam.ty37Progs_eq
#print axioms BeyondImp037CallFam.cv37T1Of_spec
#print axioms BeyondImp037CallFam.cv37T4Of_spec
#print axioms BeyondImp037CallFam.cv37T3dOf_spec
#print axioms BeyondImp037CallFam.cv37T5Of_spec
#print axioms BeyondImp037CallFam.cv37P2Of_spec
#print axioms BeyondImp037CallFam.cv37T1_spec
#print axioms BeyondImp037CallFam.cv37T4_spec
#print axioms BeyondImp037CallFam.cv37T3d_spec
#print axioms BeyondImp037CallFam.cv37T5_spec
#print axioms BeyondImp037CallFam.cv37P2_spec
#print axioms BeyondImp037CallFam.ty37Base_of_ty33
#print axioms BeyondImp037CallFam.Ty37Base.frame
#print axioms BeyondImp037CallFam.ty37Pre_cell151
#print axioms BeyondImp037CallFam.ty37Post_lift
#print axioms BeyondImp037CallFam.ty37FrontOf_spec
#print axioms BeyondImp037CallFam.ty37Tail0Of_spec
#print axioms BeyondImp037CallFam.ty37Conv2Of_spec
#print axioms BeyondImp037CallFam.ty37Front_spec
#print axioms BeyondImp037CallFam.ty37Tail0_spec
#print axioms BeyondImp037CallFam.ty37Conv2_spec
