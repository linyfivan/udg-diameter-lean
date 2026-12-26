module

public import BeyondImp033CallAudit
public import BeyondImp035SelAudit
import all BeyondImp033CallAudit

namespace BeyondImp035Call

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Layout BeyondImp033Conv
  BeyondImp033Sc BeyondImp033Sel BeyondImp033Classify BeyondImp033Route BeyondImp033Q5
  BeyondImp033Rep BeyondImp033Spec BeyondImp033Prev BeyondImp033Expect BeyondImp033Call
  BeyondImp035Partition BeyondImp035Conv BeyondImp035Sel

section Call

variable {n : ℕ}

public theorem cv35Call_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {j : Fin ctx.rounds}
    {f : RoundRowFamily} {so ta : Fin n ≃ Fin n} {kSo kTa : ℕ} {I : Finset (Fin n)}
    {p : Fin L.count} {src : Region74} {dst : Fin 10} {Ssrc : ℕ} {rowIn : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell τ : ℕ} {wrap : Bool}
    (hf : LegalFamily33 ctx.σ f) (hIP : I ⊆ L.piece p) (hp : p ∈ selected35 ctx L)
    (st : Static74 m ctx L) (dx : Dir31Extra m n)
    (ordS : SlotWords33 m kSo so) (ordT : SlotWords33 m kTa ta)
    (rep : RepReady33 ctx raw j m) (clean : CleanWords (lay31Pos n) n n m)
    (hsrc : ConvSource74 j src dst) (srcLo : regionBase n src ≤ Ssrc)
    (srcHi : Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n)
    (list : RowList74 m Ssrc (L.pieceRows74 p rowIn))
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowIn v) ∧
      ∀ x ∈ rowIn v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ I, LocalRuns so (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (rowIn v))
    (hsel : ∀ m' : Mem (wordWidth 96 n), FrameOn cv33SetW m m' →
      Holds m' ctl31ConvCenter (cM * τ + c0) → Holds m' ctl33SelBase (cv33BaseVal n bM) →
      selWords33 n ctx L p I m')
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ) (hτ : wrap = true → τ ≤ 36)
    (cS : Holds m srcCell Ssrc) (cD : Holds m dstCell (slotBase74 n dst))
    (hsc : srcCell < 256 ∧ srcCell ≠ 150 ∧ (srcCell < 185 ∨ 191 < srcCell))
    (hdc : dstCell < 256 ∧ dstCell ≠ 150 ∧ (dstCell < 185 ∨ 191 < dstCell))
    (eS : sM * τ + s0 = kSo) (eD : dM * τ + d0 = kTa) (hkS : kSo ≤ 72) (hkT : kTa ≤ 72)
    (eF : cv33FamVal fM f0 wrap τ = famIdx33 ctx.σ f)
    (small : sM ≤ 1 ∧ dM ≤ 1 ∧ fM ≤ 1 ∧ cM ≤ 1 ∧ bM ≤ 5 ∧ s0 < 256 ∧ d0 < 256 ∧ f0 < 256 ∧
      c0 < 256)
    (hwrap : wrap = true → τ = 36 → 36 ≤ fM * τ + f0) :
    MemSpec (.seq (cv33Set sM s0 dM d0 fM f0 cM c0 bM srcCell dstCell wrap)
        (conv31Full c33Sel c33Sc)) m fun k m' ↦
      ∃ out : Fin n → List (ℕ × ℕ), Cv33Out ctx L j f I p ta dst out m' ∧
        Holds m' ctl31ConvCenter (cM * τ + c0) ∧ Holds m' ctl33SelBase (cv33BaseVal n bM) ∧
        FrameOn (ty31CW n dst) m m' ∧
        k ≤ conv33Charge cg ctx L raw j p f I so ta + cv33SetCost := by
  have hbig := word_big n
  have low := low_le_seg n
  have Fa := lay33_facts n
  have σ36 := st.sigma_eq
  have top := repIdTop31 n
  obtain ⟨-, hsv, -⟩ := convSource_place n (j : ℕ) hsrc
  have c193 : Holds m 193 n := st.dirs.dir.1
  refine MemSpec.bind (cv33Set_spec (wrap := wrap) hsc hdc dx c193 c182 hτ cS cD small hwrap) ?_
  rintro k₁ m₁ ⟨h185, h186, h187, h188, h189, h190, h191, -, f₁, hk₁⟩
  have sub₁ : ∀ a, cv33SetW a → type31Writes n a := fun a h ↦ ty31_glueW n a h
  have st₁ := ty31_static st f₁ sub₁
  have dx₁ := ty31_dir dx f₁ sub₁
  have offW : ∀ a, 256 ≤ a → ¬ cv33SetW a := fun a h w ↦ by unfold cv33SetW at w; omega
  have ordS₁ := ordS.frame (by omega) f₁ fun a l u ↦ offW a (by
    obtain ⟨e, -⟩ := slot33_bounds n (show kSo ≤ 180 by omega); omega)
  have ordT₁ := ordT.frame (by omega) f₁ fun a l u ↦ offW a (by
    obtain ⟨e, -⟩ := slot33_bounds n (show kTa ≤ 180 by omega); omega)
  have hfi : famIdx33 ctx.σ f < 73 := by have := famIdx33_lt hf; omega
  have rep₁ := repWords33_frame hfi (rep.get hf) f₁ fun a l u ↦ offW a (by omega)
  have clean₁ := ty31_clean clean (f₁.same fun a l u ↦ offW a (by omega))
  have list₁ := rowList_frame f₁ list fun a l u ↦ offW a (by omega)
  have c178₁ : Holds m₁ ctl74Piece p :=
    holds_frame f₁ c178 (by unfold ctl74Piece; omega) (by unfold cv33SetW ctl74Piece; omega)
  have sel₁ := hsel m₁ f₁ h190 h191
  refine MemSpec.mono (maskedConv35_words ctx L raw j f (famIdx33 ctx.σ f) so ta kSo kTa I p src
    dst Ssrc rowIn m₁ hfi hkS hkT hIP hp st₁ dx₁ ordS₁ ordT₁ rep₁ clean₁ hsrc srcLo srcHi list₁
    canon lr (fun m' F ↦ selWords33_frame sel₁ F) c178₁ (by rw [← eS]; exact h185)
    (by rw [← eD]; exact h186) h187 h188 (by rw [← eF]; exact h189)) ?_
  rintro k₂ m₂ ⟨out, o1, o2, o3, o4, o5, o6, o7, o8, f₂, hk₂⟩
  refine ⟨out, ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩,
    holds_frame f₂ h190 (by unfold ctl31ConvCenter; omega)
      (fun w ↦ by have := conv31W_ctl w; unfold ctl31ConvCenter at this; omega),
    holds_frame f₂ h191 (by unfold ctl33SelBase; omega)
      (fun w ↦ by have := conv31W_ctl w; unfold ctl33SelBase at this; omega),
    (f₁.mono fun a h ↦ cv33SetW_ty31CW n dst a h).trans (f₂.mono fun a h ↦ Or.inl h), ?_⟩
  have := conv33Charge_mono hcg ctx L raw j p f I so ta
  omega

end Call

section Calls

variable {n : ℕ}

public theorem cv35T1_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {Sb : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec cv33T1 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p) p (ordS33 ctx u j t) 1
        out m' ∧ Keep33 ctx L raw u j m' ∧ FrameOn (ty31CW n 1) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
        (prevOrder33 ctx u j) (ordS33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have ht := t.isLt
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 0) (dM := 0) (d0 := 2) (fM := 0) (f0 := 0)
    (cM := 1) (c0 := 0) (bM := 4) (srcCell := 181) (dstCell := 238) (wrap := false)
    (src := bank74 j) (dst := 1) (kSo := 0) (kTa := slot33StageDst)
    (I := typedMembers33 ctx L ((t : ℕ) + 1) p) hcg (f := .previousFull) trivial
    (Finset.filter_subset _ _) hp K.static K.dir (keep33_slotPrev K) stS K.reps K.posClean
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

public theorem cv35T4_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cells : rowListCells (L.pieceRows74 p crow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
      LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T4 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x) p
        (ordC33 ctx u j t) 3 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 3) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d240 : Holds m 240 (slotBase74 n 3) := dB (.slot 3)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  refine MemSpec.mono (cv35Call_spec (sM := 1) (s0 := 35) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 1) (bM := 3) (srcCell := 244) (dstCell := 240) (wrap := false)
    (src := .slot 7) (dst := 3) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := 36 + ((t : ℕ) + 1)) hcg (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep33_slotC K (prevType31 t)) (keep33_slotC K t)
    K.reps K.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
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

public theorem cv35T3d_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L) (ht : (t : ℕ) = 0)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ L.piece p \ L.bd, LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T3d m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) p (ordC33 ctx u j t) 7 out m' ∧
      Keep33 ctx L raw u j m' ∧ FrameOn (ty31CW n 7) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
        (ordS33 ctx u j t) (ordC33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 37) (fM := 0)
    (f0 := 1) (cM := 0) (c0 := 0) (bM := 5) (srcCell := 239) (dstCell := 244) (wrap := false)
    (src := .slot 2) (dst := 7) (kSo := slot33StageDst) (kTa := 36 + ((t : ℕ) + 1))
    (I := L.piece p \ L.bd) hcg (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    Finset.sdiff_subset hp K.static K.dir stS (keep33_slotC K t) K.reps K.posClean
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

public theorem cv35T5_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L)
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
    MemSpec cv33T5 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y) p
        (ordC33 ctx u j t) 4 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 4) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d241 : Holds m 241 (slotBase74 n 4) := dB (.slot 4)
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 2) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 0) (cM := 0) (c0 := 2) (bM := 3) (srcCell := 239) (dstCell := 241) (wrap := false)
    (src := .slot 2) (dst := 4) (kSo := slot33StageDst) (kTa := 36 + ((t : ℕ) + 1)) hcg
    (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stS (keep33_slotC K t) K.reps K.posClean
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

public theorem cv35T6_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {crow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ))
    (stH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cells : rowListCells (L.pieceRows74 p crow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (crow v) ∧
      ∀ x ∈ crow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T6 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordH33 ctx u j t) 5 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 5) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordH33 ctx u j t) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d242 : Holds m 242 (slotBase74 n 5) := dB (.slot 5)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  refine MemSpec.mono (cv35Call_spec (sM := 1) (s0 := 35) (dM := 0) (d0 := 1) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 244) (dstCell := 242) (wrap := false)
    (src := .slot 7) (dst := 5) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := slot33StageSrc) hcg (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep33_slotC K (prevType31 t)) stH
    K.reps K.posClean ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 7 = regionBase n (.slot 7) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d244 d242 (by decide) (by decide) (by rw [eP]; omega)
    (by simp [slot33StageSrc]) (by rw [eP]; omega) (by decide) ?_ (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) words F (by simpa [routeCode33] using c190) c191
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 5 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv35T7_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {rowB : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (stH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB))
    (cells : rowListCells (L.pieceRows74 p rowB) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
      ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T7 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordH33 ctx u j t) 6 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 6) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordS33 ctx u j t) (ordH33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have d243 : Holds m 243 (slotBase74 n 6) := dB (.slot 6)
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 2) (dM := 0) (d0 := 1) (fM := 1)
    (f0 := 0) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 239) (dstCell := 243) (wrap := false)
    (src := .slot 2) (dst := 6) (kSo := slot33StageDst) (kTa := slot33StageSrc) hcg
    (f := .typed ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stS stH K.reps K.posClean
    ⟨by decide, Or.inr ⟨2, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 2 = regionBase n (.slot 2) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (by simp) d239 d243 (by decide) (by decide) (by simp [slot33StageDst])
    (by simp [slot33StageSrc]) (by decide) (by decide) (by simp [cv33FamVal, famIdx33, famIdx31])
    (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) words F (by simpa [routeCode33] using c190) c191
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 6 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv35T9_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count}
    {urow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L)
    (stH : SlotWords33 m slot33StageSrc (ordH33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (list : RowList74 m (slotBase74 n 7) (L.pieceRows74 p urow))
    (cells : rowListCells (L.pieceRows74 p urow) ≤ seg n)
    (canon : ∀ v ∈ L.piece p, CanonicalRuns (urow v) ∧
      ∀ x ∈ urow v, x.2 ≤ (pieceGround74 ctx L p).card)
    (lr : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      LocalRuns (ordH33 ctx u j t) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (urow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1)) :
    MemSpec cv33T9 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordC33 ctx u j t) 8 out m' ∧ Keep33 ctx L raw u j m' ∧
      RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m' ∧
      Holds m' ctl33SelBase (lay33Route n) ∧ FrameOn (ty31CW n 8) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordH33 ctx u j t) (ordC33 ctx u j t) +
        cv33SetCost := by
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d245 : Holds m 245 (slotBase74 n 8) := dB (.slot 8)
  have eF : cv33FamVal 1 37 true ((t : ℕ) + 1) = famIdx33 ctx.σ (.cumulative ((t : ℕ) + 1)) := by
    exact (cv33FamVal_T9 (by omega) (by omega)).2.trans
      (congrArg (fun s ↦ famIdx33 s (.cumulative ((t : ℕ) + 1))) σ36.symm)
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 1) (dM := 1) (d0 := 36) (fM := 1)
    (f0 := 37) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 244) (dstCell := 245) (wrap := true)
    (src := .slot 7) (dst := 8) (kSo := slot33StageSrc) (kTa := 36 + ((t : ℕ) + 1)) hcg
    (f := .cumulative ((t : ℕ) + 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir stH (keep33_slotC K t) K.reps K.posClean
    ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by rw [show slotBase74 n 7 = regionBase n (.slot 7) from rfl] at list; omega) list canon lr
    ?_ c178 c182 (fun _ ↦ by omega) d244 d245 (by decide) (by decide) (by simp [slot33StageSrc])
    (by omega) (by decide) (by omega) eF (by decide) (fun _ _ ↦ by omega)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) words F (by simpa [routeCode33] using c190) c191
  · rintro k m' ⟨out, o, -, c191, F, hk⟩
    refine ⟨out, o, o.keep K F, routeWords33_type31 words (by omega) (by omega)
      (F.mono fun a h ↦ ty31CW_type n 8 a h), by rwa [cv33BaseVal_route] at c191, F, hk⟩

public theorem cv35P2_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count} {Sb τ : ℕ}
    {prow : Fin n → List (ℕ × ℕ)} {m : Mem (wordWidth 96 n)}
    (K : Keep33 ctx L raw u j m) (hp : p ∈ selected35 ctx L)
    (hSb : regionBase n (bank74 j) ≤ Sb)
    (hSb' : Sb + rowListCells (L.pieceRows74 p prow) ≤ regionBase n (bank74 j) + seg n)
    (list : RowList74 m Sb (L.pieceRows74 p prow))
    (rows : ∀ v ∈ L.piece p, RunsOk31 (prevOrder33 ctx u j)
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (prow v))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item τ)
    (c181 : Holds m ctl74PieceBase Sb) :
    MemSpec cv33P2 m fun k m' ↦ ∃ out : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j .previousFull (L.piece p ∩ L.bd) p (ordC33 ctx u j (lastType ctx)) 2
        out m' ∧ Keep33 ctx L raw u j m' ∧ FrameOn (ty31CW n 2) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p .previousFull (L.piece p ∩ L.bd)
        (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx)) + cv33SetCost := by
  have σ36 := K.static.sigma_eq
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d239 : Holds m 239 (slotBase74 n 2) := dB (.slot 2)
  have eL : (((lastType ctx : Fin ctx.σ)) : ℕ) = ctx.σ - 1 := rfl
  refine MemSpec.mono (cv35Call_spec (sM := 0) (s0 := 0) (dM := 0) (d0 := 72) (fM := 0)
    (f0 := 0) (cM := 0) (c0 := 1) (bM := 5) (srcCell := 181) (dstCell := 239) (wrap := false)
    (src := bank74 j) (dst := 2) (kSo := 0) (kTa := 36 + (((lastType ctx : Fin ctx.σ) : ℕ) + 1))
    (I := L.piece p ∩ L.bd) hcg (f := .previousFull) trivial Finset.inter_subset_left hp
    K.static K.dir (keep33_slotPrev K) (keep33_slotC K (lastType ctx)) K.reps K.posClean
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

end Calls

end BeyondImp035Call

#print axioms BeyondImp035Call.cv35Call_spec
#print axioms BeyondImp035Call.cv35T1_spec
#print axioms BeyondImp035Call.cv35T3d_spec
#print axioms BeyondImp035Call.cv35T4_spec
#print axioms BeyondImp035Call.cv35T5_spec
#print axioms BeyondImp035Call.cv35T6_spec
#print axioms BeyondImp035Call.cv35T7_spec
#print axioms BeyondImp035Call.cv35T9_spec
#print axioms BeyondImp035Call.cv35P2_spec
