module

public import BeyondImp038EventBuildAudit
public import BeyondImp038SlotOutAudit
public import BeyondImp038TaggedDescAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038ReqPrep

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Spec BeyondImp033Conv BeyondImp033Layout
  BeyondImp036Partition
  BeyondImp036TwoBatch BeyondImp037ConvMath
  BeyondImp038PersistentOr BeyondImp038DenseOp BeyondImp038OpMachine BeyondImp038DenseTree
  BeyondImp038DenseCallSpec BeyondImp038PotentialBridge BeyondImp038DenseRows
  BeyondImp038EventBuild BeyondImp038SlotOut BeyondImp038TaggedDesc BeyondImp038SrcMachine
  BeyondImp038OrMachine BeyondImp038Arena BeyondImp038DescMachine BeyondImp033Order BeyondImp033Lsd
  BeyondImp035Partition BeyondImp035Conv31 BeyondImp033Call

variable {n : ℕ}

section Ranks

public theorem localRank_inj38 {ta : Fin n ≃ Fin n} {G : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ G) (hy : y ∈ G) (h : localRank ta G x = localRank ta G y) : x = y := by
  have ex := restrictAt_localRank ta G hx
  have ey := restrictAt_localRank ta G hy
  rw [← ex, ← ey]
  congr 1
  exact Fin.ext h

@[expose] public def tgtRanks38 (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) : List ℕ :=
  (restrictOrder so G).map (localRank ta G)

public theorem tgtRanks38_length (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) :
    (tgtRanks38 so ta G).length = G.card := by
  simp [tgtRanks38, restrictOrder_length]

public theorem tgtRanks38_getD (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) {k : ℕ}
    (hk : k < G.card) :
    (tgtRanks38 so ta G).getD k 0 = localRank ta G (restrictAt so G ⟨k, hk⟩) := by
  rw [List.getD_eq_getElem _ _ (by rw [tgtRanks38_length]; exact hk)]
  simp [tgtRanks38, restrictAt]

public theorem tgtRanks38_perm (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) :
    (tgtRanks38 so ta G).Perm (List.range G.card) := by
  have nd0 : (restrictOrder so G).Nodup :=
    (restrictOrder_sorted so G).imp fun h e ↦ by subst e; exact lt_irrefl _ h
  have nd : (tgtRanks38 so ta G).Nodup := by
    refine List.Nodup.map_on (fun x hx y hy e ↦ ?_) nd0
    exact localRank_inj38 ((mem_restrictOrder so G x).1 hx) ((mem_restrictOrder so G y).1 hy) e
  refine (List.perm_ext_iff_of_nodup nd List.nodup_range).2 fun c ↦ ?_
  rw [List.mem_range]
  unfold tgtRanks38
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact localRank_lt_card ta G ((mem_restrictOrder so G x).1 hx)
  · intro hc
    exact ⟨restrictAt ta G ⟨c, hc⟩, (mem_restrictOrder so G _).2 (restrictAt_mem ta G _),
      localRank_restrictAt ta G ⟨c, hc⟩⟩

end Ranks

section Req

variable (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
  (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G)

@[expose] public noncomputable def semCall38 (c : ℕ) : Call :=
  if h : c < (pieceGround74 ctx L p).card then
    allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
      (ctx.radius j) (restrictAt (ordC33 ctx u j t) (pieceGround74 ctx L p) ⟨c, h⟩)
  else ⟨fun _ ↦ false, fun _ ↦ false⟩

@[expose] public noncomputable def semA38 (c : ℕ) : ℕ → Bool := (semCall38 ctx L u j t p g c).v

@[expose] public noncomputable def semB38 (c : ℕ) : ℕ → Bool := (semCall38 ctx L u j t p g c).w

@[expose] public noncomputable def prepReq38 (crow rowB : Fin n → List (ℕ × ℕ)) : DenseReq38 :=
  ⟨nsH38 n, (pieceGround74 ctx L p).card,
    tgtRanks38 (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) (pieceGround74 ctx L p),
    tgtRanks38 (ordS33 ctx u j t) (ordC33 ctx u j t) (pieceGround74 ctx L p),
    List.range (pieceGround74 ctx L p).card,
    evOfRuns38 (grpSrc38 L p g crow), evOfRuns38 (grpSrc38 L p g rowB)⟩

variable {ctx L u j t p g}

theorem semCall38_of_lt {c : ℕ} (hc : c < (pieceGround74 ctx L p).card) :
    semCall38 ctx L u j t p g c =
      allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
        (ctx.radius j) (restrictAt (ordC33 ctx u j t) (pieceGround74 ctx L p) ⟨c, hc⟩) := by
  unfold semCall38; simp only [hc, ↓reduceDIte]

theorem semCall38_rank {x : Fin n} (hx : x ∈ pieceGround74 ctx L p) :
    semCall38 ctx L u j t p g (localRank (ordC33 ctx u j t) (pieceGround74 ctx L p) x) =
      allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
        (ctx.radius j) x := by
  rw [semCall38_of_lt (localRank_lt_card _ _ hx), restrictAt_localRank _ _ hx]

theorem groupRows_src38 {v : Fin n} (hv : v ∈ groupRows L p g) : v ∈ L.piece p \ L.bd := by
  have := mem_groupSites.1 ((groupRows_ok L p g).2 v hv)
  exact Finset.mem_sdiff.2 ⟨L.mem_piece.2 this.1, this.2.1⟩

theorem grpSrc38_canon {row : Fin n → List (ℕ × ℕ)} {ord : Fin n ≃ Fin n}
    {gr : Finset (Fin n)} {X : Fin n → Set (Fin n)}
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord gr (X v) (row v)) :
    ∀ r ∈ grpSrc38 L p g row, CanonicalRuns r := fun r hr ↦ by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
  exact (h v (groupRows_src38 hv)).1

theorem pre_grpSrc38_pad {row : Fin n → List (ℕ × ℕ)} {ord : Fin n ≃ Fin n}
    {gr : Finset (Fin n)} {X : Fin n → Set (Fin n)}
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord gr (X v) (row v)) (s : ℕ) {i : ℕ}
    (hi : (groupRows L p g).length ≤ i) :
    pre (evOfRuns38 (grpSrc38 L p g row)) (s + 1) i = false := by
  rw [Bool.eq_false_iff]
  intro hp
  rw [pre_evOfRuns38 (grpSrc38_canon h) s i,
    List.getD_eq_default _ _ (by rw [grpSrc38_length]; simpa [groupRows] using hi)] at hp
  obtain ⟨r, hr, -⟩ := hp
  simp at hr

theorem allowedCall38_v_clip {x : Fin n} (hx : x ∈ pieceGround74 ctx L p) {i : ℕ}
    (hi : i < (groupRows L p g).length) :
    (allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
      (ctx.radius j) x).v i =
      (open Classical in decide (x ∈ clipRow74 ctx L j p (.cumulative t.val) (groupRows L p g)[i])) := by
  simp only [allowedCall38, rowBit38, List.getElem?_eq_getElem hi]
  have := dense_pairColumn_eq_clip38 ctx L j p t (groupRows L p g)[i] hx
  exact congrArg Prod.fst this

theorem allowedCall38_w_clip {x : Fin n} (hx : x ∈ pieceGround74 ctx L p) {i : ℕ}
    (hi : i < (groupRows L p g).length) :
    (allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
      (ctx.radius j) x).w i =
      (open Classical in decide (x ∈ clipRow74 ctx L j p (.typed (t.val + 1)) (groupRows L p g)[i])) := by
  simp only [allowedCall38, rowBit38, List.getElem?_eq_getElem hi]
  have := dense_pairColumn_eq_clip38 ctx L j p t (groupRows L p g)[i] hx
  exact congrArg Prod.snd this

theorem allowedCall38_pad {x : Fin n} {i : ℕ} (hi : (groupRows L p g).length ≤ i) :
    (allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
      (ctx.radius j) x).v i = false ∧
    (allowedCall38 (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (groupRows L p g)
      (ctx.radius j) x).w i = false := by
  simp [allowedCall38, rowBit38, List.getElem?_eq_none hi]

public theorem cumRows36_runsOk38 (v : Fin n) :
    RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (cumRows36 ctx L u j t p v) := by
  classical
  obtain ⟨runs, hc, hst, hlr, -⟩ := exists_localRuns_canonical (ordC33 ctx u j t)
    (pieceGround74 ctx L p) (fun y ↦ decide (y ∈ clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v))
  have hX : ((pieceGround74 ctx L p : Set (Fin n)) ∩
      {y | decide (y ∈ clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) = true}) =
      clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨((mem_clipRow74_iff38 ctx L j p _ v y).1 h).2, h⟩⟩
  have ok : RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) runs := ⟨hc, hst, hX ▸ hlr⟩
  unfold cumRows36
  rw [canonRow36_eq ok]
  exact ok

public theorem preparedReq38_semantic (hn : 32 ≤ n) {crow rowB : Fin n → List (ℕ × ℕ)}
    (src : DenseSources38 ctx L u j t p crow rowB) :
    ReqOK38 (prepReq38 ctx L u j t p g crow rowB) (semA38 ctx L u j t p g)
        (semB38 ctx L u j t p g) ∧
      ∀ c ∈ (prepReq38 ctx L u j t p g crow rowB).ordU,
        (⟨semA38 ctx L u j t p g c, semB38 ctx L u j t p g c⟩ : Call) ∈ nsCalls38 ctx L t p g := by
  refine ⟨⟨tgtRanks38_perm _ _ _, tgtRanks38_perm _ _ _, List.Perm.refl _, ?_, ?_⟩, ?_⟩
  · intro k hk i _
    have hk' : k < (pieceGround74 ctx L p).card := by
      simpa [prepReq38, tgtRanks38_length] using hk
    have hx := restrictAt_mem (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p) ⟨k, hk'⟩
    have hkx := localRank_restrictAt (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      ⟨k, hk'⟩
    show semA38 ctx L u j t p g ((tgtRanks38 _ _ (pieceGround74 ctx L p)).getD k 0) i =
      pre (evOfRuns38 (grpSrc38 L p g crow)) (k + 1) i
    rw [tgtRanks38_getD _ _ _ hk', semA38, semCall38_rank hx]
    rcases Nat.lt_or_ge i (groupRows L p g).length with hi' | hi'
    · rw [allowedCall38_v_clip hx hi']
      have e := (evA38_spec ctx hn g src).2.2.1 _ hx i hi'
      rw [hkx] at e
      apply Bool.eq_iff_iff.2
      rw [e]; simp only [decide_eq_true_eq]
    · rw [(allowedCall38_pad hi').1, pre_grpSrc38_pad src.1 k hi']
  · intro k hk i _
    have hk' : k < (pieceGround74 ctx L p).card := by
      simpa [prepReq38, tgtRanks38_length] using hk
    have hx := restrictAt_mem (ordS33 ctx u j t) (pieceGround74 ctx L p) ⟨k, hk'⟩
    have hkx := localRank_restrictAt (ordS33 ctx u j t) (pieceGround74 ctx L p) ⟨k, hk'⟩
    show semB38 ctx L u j t p g ((tgtRanks38 _ _ (pieceGround74 ctx L p)).getD k 0) i =
      pre (evOfRuns38 (grpSrc38 L p g rowB)) (k + 1) i
    rw [tgtRanks38_getD _ _ _ hk', semB38, semCall38_rank hx]
    rcases Nat.lt_or_ge i (groupRows L p g).length with hi' | hi'
    · rw [allowedCall38_w_clip hx hi']
      have e := (evB38_spec ctx hn g src).2.2.1 _ hx i hi'
      rw [hkx] at e
      apply Bool.eq_iff_iff.2
      rw [e]; simp only [decide_eq_true_eq]
    · rw [(allowedCall38_pad hi').2, pre_grpSrc38_pad src.2 k hi']
  · intro c hc
    have hc' : c < (pieceGround74 ctx L p).card := by simpa [prepReq38] using hc
    rw [nsCalls38, mem_allowedCalls38]
    refine ⟨ctx.radius j, ?_, restrictAt (ordC33 ctx u j t) (pieceGround74 ctx L p) ⟨c, hc'⟩,
      restrictAt_mem _ _ _, ?_⟩
    · unfold radii38; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    · rw [semA38, semB38, semCall38_of_lt hc']

public theorem preparedReq38_union (crow rowB : Fin n → List (ℕ × ℕ)) :
    ∀ k < (List.range (pieceGround74 ctx L p).card).length,
      ∀ i < 2 ^ (prepReq38 ctx L u j t p g crow rowB).H,
        orV (semA38 ctx L u j t p g ((prepReq38 ctx L u j t p g crow rowB).ordU.getD k 0))
          (semB38 ctx L u j t p g ((prepReq38 ctx L u j t p g crow rowB).ordU.getD k 0)) i =
        bit (gR38 ctx L u j t p g) i ((List.range (pieceGround74 ctx L p).card).getD k 0) := by
  classical
  intro k hk i _
  have hk' : k < (pieceGround74 ctx L p).card := by simpa using hk
  have e1 : (prepReq38 ctx L u j t p g crow rowB).ordU.getD k 0 = k := by
    simp [prepReq38, hk']
  have e2 : (List.range (pieceGround74 ctx L p).card).getD k 0 = k := by simp [hk']
  rw [e1, e2]
  have hx := restrictAt_mem (ordC33 ctx u j t) (pieceGround74 ctx L p) ⟨k, hk'⟩
  have hkx := localRank_restrictAt (ordC33 ctx u j t) (pieceGround74 ctx L p) ⟨k, hk'⟩
  unfold orV semA38 semB38
  rw [semCall38_of_lt hk']
  rcases Nat.lt_or_ge i (groupRows L p g).length with hi | hi
  · rw [allowedCall38_v_clip hx hi, allowedCall38_w_clip hx hi]
    have hc := dense_cumulative_clip38 ctx L j p t (groupRows L p g)[i] hx
    rw [dense_pairColumn_eq_clip38 ctx L j p t _ hx] at hc
    simp only at hc
    rw [← hc]
    have hb : bit (gR38 ctx L u j t p g) i k =
        inRuns (cumRows36 ctx L u j t p (groupRows L p g)[i]) k := by
      unfold bit gR38
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    rw [hb]
    apply Bool.eq_iff_iff.2
    rw [decide_eq_true_iff, inRuns_iff, (cumRows36_runsOk38 _).2.2]
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage]
    rw [hkx]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
  · rw [(allowedCall38_pad hi).1, (allowedCall38_pad hi).2]
    unfold bit gR38
    rw [List.getD_eq_default _ _ (by simpa using hi)]
    simp [inRuns]

public theorem prepReq38_targetEvents (hn : 32 ≤ n) {crow rowB : Fin n → List (ℕ × ℕ)}
    (src : DenseSources38 ctx L u j t p crow rowB) {st : PState}
    (good : Good (nsCalls38 ctx L t p g) st) :
    taggedChanges38 (denseOp38 (prepReq38 ctx L u j t p g crow rowB) st).rows =
      targetEvents (gR38 ctx L u j t p g) (nsH38 n) (List.range (pieceGround74 ctx L p).card) := by
  obtain ⟨hok, hP⟩ := preparedReq38_semantic (g := g) hn src
  exact denseOp38_targetEvents hok hP good (fun i ↦ (gR38_canon ctx L u j t p g i).1)
    (by simp [prepReq38]) (preparedReq38_union crow rowB)

end Req

section Sel

variable (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G)

@[expose] public def selG38 (d : ℕ) : ℕ :=
  if h : L.pieceStart p + d < n then
    (if L.member ⟨L.pieceStart p + d, h⟩ ∈ groupSites L p g then 1 else 0)
  else 0

public theorem selG38_le (d : ℕ) : selG38 L p g d ≤ 1 := by
  unfold selG38; split_ifs <;> omega

@[expose] public def grpPos38 : List ℕ :=
  (groupRows L p g).map fun v ↦ (L.member.symm v : ℕ) - L.pieceStart p

variable {L p g}

theorem grpPos38_block {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ) {v : Fin n}
    (hs : v ∈ groupSites L p g) :
    L.pieceStart p ≤ (L.member.symm v : ℕ) ∧
      (L.member.symm v : ℕ) < L.pieceStart p + (L.piece p).card := by
  have h := (hv.member_pieceOf_eq_iff p (L.member.symm v)).1
  simp only [Equiv.apply_symm_apply] at h
  exact h (mem_groupSites.1 hs).1

theorem selG38_filter {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ) :
    (List.range (L.piece p).card).filter (fun d ↦ selG38 L p g d == 1) = grpPos38 L p g := by
  have PS := L.pieceStart_add_card_le p
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ fun d ↦ ?_
  · exact (List.pairwise_lt_range).filter _
  · unfold grpPos38
    rw [← cs33_groupSites_eq_groupRows38 hv p g, List.pairwise_map]
    have base : (cs33 L (groupSites L p g)).Pairwise
        (fun a b ↦ (L.member.symm a : ℕ) < L.member.symm b) := by
      unfold cs33
      refine List.Pairwise.filter _ ?_
      rw [List.pairwise_ofFn]
      intro i k hik
      simpa using hik
    refine base.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have := grpPos38_block hv ((mem_cs33 L _ a).1 ha)
    have := grpPos38_block hv ((mem_cs33 L _ b).1 hb)
    omega
  · rw [List.mem_filter, List.mem_range]
    unfold grpPos38
    rw [List.mem_map]
    constructor
    · rintro ⟨hd, hs⟩
      have hlt : L.pieceStart p + d < n := by omega
      unfold selG38 at hs
      simp only [hlt, ↓reduceDIte] at hs
      by_cases hm : L.member ⟨L.pieceStart p + d, hlt⟩ ∈ groupSites L p g
      · exact ⟨L.member ⟨L.pieceStart p + d, hlt⟩, (Finset.mem_sort _).2 hm, by simp⟩
      · simp [hm] at hs
    · rintro ⟨v, hv', rfl⟩
      have hs : v ∈ groupSites L p g := (Finset.mem_sort _).1 hv'
      have hb := grpPos38_block hv hs
      refine ⟨by omega, ?_⟩
      have hlt : L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p) < n := by omega
      unfold selG38
      simp only [hlt, ↓reduceDIte]
      have e : L.member ⟨L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p), hlt⟩ = v := by
        rw [show (⟨L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p), hlt⟩ : Fin n) =
          L.member.symm v from Fin.ext (by simp only; omega)]
        simp
      rw [e]; simp [hs]

public theorem selPre38_grpSrc38 {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ)
    (row : Fin n → List (ℕ × ℕ)) :
    selPre38 (selG38 L p g) (L.pieceRows74 p row) (L.piece p).card = grpSrc38 L p g row := by
  unfold selPre38
  rw [selG38_filter hv]
  unfold grpPos38 grpSrc38
  rw [List.map_map]
  refine List.map_congr_left fun v hv' ↦ ?_
  have hs : v ∈ groupSites L p g := (Finset.mem_sort _).1 hv'
  have hb := grpPos38_block hv hs
  simp only [Function.comp_apply]
  rw [List.getD_eq_getElem _ _ (by rw [L.pieceRows74_length]; omega), L.pieceRows74_getElem]
  congr 1
  rw [show (⟨L.pieceStart p + ((L.member.symm v : ℕ) - L.pieceStart p), _⟩ : Fin n) =
    L.member.symm v from Fin.ext (by simp only; omega)]
  simp

end Sel

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "oframe " "[" W:ident "] " o:term : tactic => `(tactic| (
  (repeat' refine Only.upd ?_ ?_ ?_) <;> first | exact $o | omega | (unfold $W; omega)))

@[expose] public def flagBody38 (Y : ℕ) : Stmt :=
  .seq (derefWordCell (Y + 1) 0 (Y + 7))
  (.seq (order74OpCells .add (Y + 8) (Y + 7) (Y + 3))
  (.seq (derefWordCell (Y + 8) 0 (Y + 8))
  (.seq (order74OpCells .eq (Y + 8) (Y + 8) (Y + 5))
  (.seq (order74OpCells .add (Y + 9) (Y + 7) (Y + 4))
  (.seq (derefWordCell (Y + 9) 0 (Y + 9))
  (.seq (order74OpCells .eq (Y + 9) (Y + 9) (Y + 6))
  (.seq (order74OpCells .mul (Y + 8) (Y + 8) (Y + 9))
  (.seq (storeWordDeref (Y + 8) (Y + 2) 0)
  (.seq (addConstCell (Y + 1) (Y + 1) 1)
  (.seq (addConstCell (Y + 2) (Y + 2) 1) (subConstCell Y Y 1)))))))))))

@[expose] public def flagLoop38 (Y : ℕ) : Stmt := whileCell Y (flagBody38 Y)

@[expose] public def FlagWr38 (F Y K x : ℕ) : Prop := (F ≤ x ∧ x < F + K) ∨ (Y ≤ x ∧ x < Y + 10)

section FlagLoop
variable {w : ℕ}

set_option maxHeartbeats 8000000 in

public theorem flagLoop38_spec {Y A F GB BB g K : ℕ} {xs gv bv : ℕ → ℕ} {m : Mem w}
    (hY : Y + 10 < 2 ^ w) (hFK : F + K < 2 ^ w) (hFY : F + K ≤ Y ∨ Y + 10 ≤ F) (hg : g < 2 ^ w)
    (rx : ∀ d < K, Holds m (A + d) (xs d)) (rg : ∀ d < K, Holds m (GB + xs d) (gv d))
    (rb : ∀ d < K, Holds m (BB + xs d) (bv d))
    (fit : ∀ d < K, A + d < 2 ^ w ∧ GB + xs d < 2 ^ w ∧ BB + xs d < 2 ^ w ∧ gv d < 2 ^ w ∧
      bv d < 2 ^ w)
    (off : ∀ d < K, ¬ FlagWr38 F Y K (A + d) ∧ ¬ FlagWr38 F Y K (GB + xs d) ∧
      ¬ FlagWr38 F Y K (BB + xs d))
    (y0 : Holds m Y K) (y1 : Holds m (Y + 1) A) (y2 : Holds m (Y + 2) F)
    (y3 : Holds m (Y + 3) GB) (y4 : Holds m (Y + 4) BB) (y5 : Holds m (Y + 5) g)
    (y6 : Holds m (Y + 6) 0) :
    MemSpec (flagLoop38 Y) m fun k m' =>
      (∀ d < K, Holds m' (F + d) (if gv d = g ∧ bv d = 0 then 1 else 0)) ∧
      Only (FlagWr38 F Y K) m m' ∧ k ≤ 85 * K + 3 := by
  unfold flagLoop38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun r m1 => r ≤ K ∧ Holds m1 Y (K - r) ∧ Holds m1 (Y + 1) (A + r) ∧
      Holds m1 (Y + 2) (F + r) ∧ Holds m1 (Y + 3) GB ∧ Holds m1 (Y + 4) BB ∧
      Holds m1 (Y + 5) g ∧ Holds m1 (Y + 6) 0 ∧
      (∀ d < r, Holds m1 (F + d) (if gv d = g ∧ bv d = 0 then 1 else 0)) ∧
      Only (FlagWr38 F Y K) m m1)
    (fun r => K - r) (fun r => 85 * (K - r)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using y0, by simpa using y1, by simpa using y2, y3, y4, y5, y6,
      fun d h => by omega, Only.refl _ _⟩) ?_
  · rintro r m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro r m1 u ⟨hr, a0, a1, a2, a3, a4, a5, a6, aw, o⟩ hu hz
    have hlt : r < K := by
      by_contra hc
      rw [show K - r = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    obtain ⟨f1, f2, f3, f4, f5⟩ := fit r hlt
    obtain ⟨o1, o2, o3⟩ := off r hlt
    have bx : Holds m1 (A + r) (xs r) := (o _ f1 o1).trans (rx r hlt)
    have bg : Holds m1 (GB + xs r) (gv r) := (o _ f2 o2).trans (rg r hlt)
    have bb : Holds m1 (BB + xs r) (bv r) := (o _ f3 o3).trans (rb r hlt)
    have q2 : ¬ (Y ≤ GB + xs r ∧ GB + xs r < Y + 10) := fun h => o2 (Or.inr h)
    have q3 : ¬ (Y ≤ BB + xs r ∧ BB + xs r < Y + 10) := fun h => o3 (Or.inr h)
    have q4 : ¬ (F ≤ BB + xs r ∧ BB + xs r < F + K) := fun h => o3 (Or.inl h)
    have q5 : ¬ (F ≤ GB + xs r ∧ GB + xs r < F + K) := fun h => o2 (Or.inl h)
    unfold flagBody38
    mstep derefWordCell_spec (p := A + r) (off := 0) a1 (by rw [Nat.add_zero]; exact bx)
    mstep order74AddCells_spec (a := xs r) (b := GB) (by hread) (by hread)
    mstep derefWordCell_spec (p := xs r + GB) (off := 0) (v := BitVec.ofNat w (gv r)) (by hread)
      (by rw [show xs r + GB + 0 = GB + xs r by omega]; hread)
    mstep order74OpCells_spec (op := .eq) (by hread) (by hread)
      (sl_eval_eq (a := gv r) (b := g) f4 hg)
    mstep order74AddCells_spec (a := xs r) (b := BB) (by hread) (by hread)
    mstep derefWordCell_spec (p := xs r + BB) (off := 0) (v := BitVec.ofNat w (bv r)) (by hread)
      (by rw [show xs r + BB + 0 = BB + xs r by omega]; hread)
    mstep order74OpCells_spec (op := .eq) (by hread) (by hread)
      (sl_eval_eq (a := bv r) (b := 0) f5 (by omega))
    mstep order74MulCells_spec (a := if gv r = g then 1 else 0) (b := if bv r = 0 then 1 else 0)
      (by hread) (by hread)
    mstep storeWordDeref_spec (p := F + r) (off := 0) (by hread) (by hread)
    mstep addConstCell_spec (a := A + r) (k := 1) (by hread)
    mstep addConstCell_spec (a := F + r) (k := 1) (by hread)
    mlast subConstCell_spec (a := K - r) (k := 1) (by hread)
    have e : (if gv r = g then 1 else 0) * (if bv r = 0 then 1 else 0) =
        (if gv r = g ∧ bv r = 0 then 1 else 0) := by
      split_ifs <;> simp_all
    refine ⟨r + 1, ⟨by omega, ?_, ?_, ?_, by hread, by hread, by hread, by hread,
      fun d hd => ?_, ?_⟩, by omega, by omega⟩
    · rw [show K - (r + 1) = K - r - 1 by omega]; hread
    · rw [show A + (r + 1) = A + r + 1 by omega]; hread
    · rw [show F + (r + 1) = F + r + 1 by omega]; hread
    · rcases Nat.lt_or_ge d r with h' | h'
      · have := aw d h'
        hread
      · obtain rfl : d = r := by omega
        rw [← e]
        hread
    · oframe [FlagWr38] o
  · rintro k m' ⟨r, ⟨hr, a0, -, -, -, -, -, -, aw, o⟩, hz, hk⟩
    have er : r = K := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < K - r) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst er
    exact ⟨aw, o, by simpa using hk⟩

end FlagLoop

@[expose] public def flagSetup38 (Y F : ℕ) (rest : Stmt) : Stmt :=
  .seq (addConstCell (Y + 7) 227 16) (.seq (addConstCell (Y + 8) 193 1)
  (.seq (bumpCell (Y + 9) (Y + 7) (Y + 8) 7) (.seq (order74OpCells .add (Y + 9) (Y + 9) 178)
  (.seq (derefWordCell (Y + 9) 0 (Y + 9))
  (.seq (bumpCell Y (Y + 7) (Y + 8) 8) (.seq (order74OpCells .add Y Y 178)
  (.seq (derefWordCell Y 0 Y)
  (.seq (bumpCell (Y + 1) (Y + 7) (Y + 8) 3) (.seq (order74OpCells .add (Y + 1) (Y + 1) (Y + 9))
  (.seq (storeConstCell F (Y + 2))
  (.seq (bumpCell (Y + 3) (Y + 7) (Y + 8) 5) (.seq (bumpCell (Y + 4) (Y + 7) (Y + 8) 2)
  (.seq (copyWordCell 181 (Y + 5)) (.seq (storeConstCell 0 (Y + 6)) rest))))))))))))))

@[expose] public def flagWrite38 (Y F : ℕ) : Stmt := flagSetup38 Y F (flagLoop38 Y)

public theorem flagWrite38_realFree (Y F : ℕ) : (flagWrite38 Y F).RealFree = true := rfl

set_option maxHeartbeats 16000000 in

public theorem flagWrite38_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count} {g : Fin L.G}
    (c178 : Holds m 178 p) (c181 : Holds m 181 g) {Y F : ℕ} (hY : 256 ≤ Y)
    (hYs : Y + 10 ≤ seg n) (hF : wsBase38 n ≤ F) (hFs : F + n < segBase n (wsSeg38 + 1)) :
    MemSpec (flagWrite38 Y F) m fun k m' =>
      (∀ d < (L.piece p).card, Holds m' (F + d) (selG38 L p g d)) ∧
      FrameOn (FlagWr38 F Y (L.piece p).card) m m' ∧ k ≤ 85 * (L.piece p).card + 120 := by
  obtain ⟨-, e38, e39, w39, s256⟩ := seg38_facts n
  obtain ⟨-, -, eS, -, -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have hbig := word_big n
  obtain ⟨cN, bN, gN⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have gLt : (g : ℕ) < n := g.isLt.trans_le gN
  have PS := L.pieceStart_add_card_le p
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dS : Holds m 227 (regionBase n .staticData) := dB .staticData
  have sv : ∀ q, stVec n q = 16 + q * (n + 1) := fun q ↦ rfl
  have r7 := st.pStart p
  have r8 := st.pSize p
  unfold wsBase38 at hF
  rw [e38] at hF
  rw [e39] at hFs
  set S := regionBase n .staticData with hS
  set ps := L.pieceStart p with hps
  set K := (L.piece p).card with hK
  have a7 : S + 16 + 7 * (n + 1) + (p : ℕ) + 0 = S + stVec n 7 + p := by rw [sv]; ring
  have a8 : S + 16 + 8 * (n + 1) + (p : ℕ) + 0 = S + stVec n 8 + p := by rw [sv]; ring
  rw [← a7] at r7
  rw [← a8] at r8
  have nn : n * (n + 1) ≤ n * n + 4 * n + 4 := by nlinarith
  unfold flagWrite38 flagSetup38
  mstep addConstCell_spec (a := S) (k := 16) (by hread)
  mstep addConstCell_spec (a := n) (k := 1) (by hread)
  mstep bumpCell_spec (mult := 7) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := S + 16 + 7 * (n + 1)) (b := p) (by hread) (by hread)
  mstep derefWordCell_spec (off := 0) (p := S + 16 + 7 * (n + 1) + p) (v := BitVec.ofNat _ ps)
    (by hread) (by hread)
  mstep bumpCell_spec (mult := 8) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := S + 16 + 8 * (n + 1)) (b := p) (by hread) (by hread)
  mstep derefWordCell_spec (off := 0) (p := S + 16 + 8 * (n + 1) + p) (v := BitVec.ofNat _ K)
    (by hread) (by hread)
  mstep bumpCell_spec (mult := 3) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep order74AddCells_spec (a := S + 16 + 3 * (n + 1)) (b := ps) (by hread) (by hread)
  mstep storeConstCell_spec (k := F) (dst := Y + 2)
  mstep bumpCell_spec (mult := 5) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep bumpCell_spec (mult := 2) (a := S + 16) (b := n + 1) (by hread) (by hread)
  mstep copyWordCell_spec (src := 181) (dst := Y + 5) (by hread)
  mstep storeConstCell_spec (k := 0) (dst := Y + 6)

  obtain ⟨xs, hxs⟩ : ∃ f : ℕ → ℕ,
      f = fun d ↦ if h : ps + d < n then (L.member ⟨ps + d, h⟩ : ℕ) else 0 := ⟨_, rfl⟩
  obtain ⟨gv, hgv⟩ : ∃ f : ℕ → ℕ,
      f = fun d ↦ if h : ps + d < n then (L.grpOf (L.member ⟨ps + d, h⟩) : ℕ) else 0 := ⟨_, rfl⟩
  obtain ⟨bv, hbv⟩ : ∃ f : ℕ → ℕ,
      f = fun d ↦ if h : ps + d < n then L.bdIndexSucc (L.member ⟨ps + d, h⟩) else 0 := ⟨_, rfl⟩
  have ex : ∀ d (h : ps + d < n), xs d = (L.member ⟨ps + d, h⟩ : ℕ) := fun d h ↦ by
    rw [hxs]; simp only [h, ↓reduceDIte]
  have eg : ∀ d (h : ps + d < n), gv d = (L.grpOf (L.member ⟨ps + d, h⟩) : ℕ) := fun d h ↦ by
    rw [hgv]; simp only [h, ↓reduceDIte]
  have eb : ∀ d (h : ps + d < n), bv d = L.bdIndexSucc (L.member ⟨ps + d, h⟩) := fun d h ↦ by
    rw [hbv]; simp only [h, ↓reduceDIte]
  have xsLt' : ∀ d < K, xs d < n := fun d hd ↦ by
    simp only [hxs, show ps + d < n by omega, ↓reduceDIte]; exact Fin.isLt _
  have bvLe : ∀ d, bv d ≤ n := fun d ↦ by
    simp only [hbv]; split_ifs
    · exact (bdIndexSucc_le74 L _).trans bN
    · omega
  have gvLt : ∀ d, gv d < n ∨ gv d = 0 := fun d ↦ by
    simp only [hgv]; split_ifs
    · exact Or.inl ((Fin.isLt _).trans_le gN)
    · exact Or.inr rfl
  have W1 : ∀ x, S ≤ x → x < S + seg n → ¬ FlagWr38 F Y K x := fun x h1 h2 hw ↦ by
    unfold FlagWr38 at hw; omega
  refine MemSpec.mono (flagLoop38_spec (Y := Y) (A := S + 16 + 3 * (n + 1) + ps) (F := F)
    (GB := S + 16 + 5 * (n + 1)) (BB := S + 16 + 2 * (n + 1)) (g := g) (K := K) (xs := xs)
    (gv := gv) (bv := bv) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    (by hread) (by hread) (by hread) (by hread) (by hread) (by hread) (by hread)) ?_
  · intro d hd
    have h : ps + d < n := by omega
    have := st.member ⟨ps + d, h⟩
    have e : S + 16 + 3 * (n + 1) + ps + d = S + stVec n 3 + (ps + d) := by rw [sv]; ring
    rw [ex d h, e]
    hread
  · intro d hd
    have h : ps + d < n := by omega
    have := st.grpOf (L.member ⟨ps + d, h⟩)
    have e : S + 16 + 5 * (n + 1) + (L.member ⟨ps + d, h⟩ : ℕ) =
      S + stVec n 5 + L.member ⟨ps + d, h⟩ := by rw [sv]; ring
    rw [ex d h, eg d h, e]
    hread
  · intro d hd
    have h : ps + d < n := by omega
    have := st.bdIdx (L.member ⟨ps + d, h⟩)
    have e : S + 16 + 2 * (n + 1) + (L.member ⟨ps + d, h⟩ : ℕ) =
      S + stVec n 2 + L.member ⟨ps + d, h⟩ := by rw [sv]; ring
    rw [ex d h, eb d h, e]
    hread
  · intro d hd
    have := xsLt' d hd
    have := bvLe d
    rcases gvLt d with h | h <;> refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · intro d hd
    have := xsLt' d hd
    exact ⟨W1 _ (by omega) (by omega), W1 _ (by omega) (by omega), W1 _ (by omega) (by omega)⟩
  rintro k m' ⟨fl, o, hk⟩
  refine ⟨fun d hd ↦ ?_, ?_, by omega⟩
  · have h : ps + d < n := by omega
    have hvP : L.member ⟨ps + d, h⟩ ∈ L.piece p :=
      L.mem_piece.2 ((st.valid.member_pieceOf_eq_iff p _).2 ⟨by simp only; omega, by simp only; omega⟩)
    have e := slTest38_val (g := g) hvP
    have fd := fl d hd
    rw [eg d h, eb d h] at fd
    simp only [Fin.val_inj] at fd
    rw [e] at fd
    unfold selG38
    have hh : L.pieceStart p + d < n := by omega
    simp only [hh, ↓reduceDIte]
    exact fd
  · refine FrameOn.trans ?_ o
    intro i fi wi
    unfold FlagWr38 at wi
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def rgBody38 (Y : ℕ) : Stmt :=
  .seq (derefWordCell (Y + 1) 0 (Y + 3))
  (.seq (order74OpCells .add (Y + 4) (Y + 3) (Y + 5))
  (.seq (derefWordCell (Y + 4) 0 (Y + 4))
  (.seq (storeWordDeref (Y + 4) (Y + 2) 0)
  (.seq (addConstCell (Y + 1) (Y + 1) 1)
  (.seq (addConstCell (Y + 2) (Y + 2) 1) (subConstCell Y Y 1))))))

@[expose] public def rankGather38 (Y : ℕ) : Stmt := whileCell Y (rgBody38 Y)

@[expose] public def idBody38 (Y : ℕ) : Stmt :=
  .seq (storeWordDeref (Y + 1) (Y + 2) 0)
  (.seq (addConstCell (Y + 1) (Y + 1) 1)
  (.seq (addConstCell (Y + 2) (Y + 2) 1) (subConstCell Y Y 1)))

@[expose] public def idFill38 (Y : ℕ) : Stmt := whileCell Y (idBody38 Y)

@[expose] public def OutWr38 (dst Y c K x : ℕ) : Prop := (dst ≤ x ∧ x < dst + K) ∨ (Y ≤ x ∧ x < Y + c)

section OrdLoops
variable {w : ℕ}

set_option maxHeartbeats 8000000 in

public theorem rankGather38_spec {Y lam dst RK : ℕ} {xs : List ℕ} {f : ℕ → ℕ} {m : Mem w}
    (hY : Y + 6 < 2 ^ w) (hD : dst + xs.length < 2 ^ w)
    (hDY : dst + xs.length ≤ Y ∨ Y + 6 ≤ dst)
    (rl : ∀ k (h : k < xs.length), Holds m (lam + k) xs[k])
    (rr : ∀ k (h : k < xs.length), Holds m (RK + xs[k]) (f xs[k]))
    (fit : ∀ k (h : k < xs.length), lam + k < 2 ^ w ∧ RK + xs[k] < 2 ^ w ∧ f xs[k] < 2 ^ w)
    (off : ∀ k (h : k < xs.length), ¬ OutWr38 dst Y 6 xs.length (lam + k) ∧
      ¬ OutWr38 dst Y 6 xs.length (RK + xs[k]))
    (y0 : Holds m Y xs.length) (y1 : Holds m (Y + 1) lam) (y2 : Holds m (Y + 2) dst)
    (y5 : Holds m (Y + 5) RK) :
    MemSpec (rankGather38 Y) m fun k m' =>
      OrdArr m' dst (xs.map f) ∧ Only (OutWr38 dst Y 6 xs.length) m m' ∧
      k ≤ 50 * xs.length + 3 := by
  unfold rankGather38
  set K := xs.length with hK
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun r m1 => r ≤ K ∧ Holds m1 Y (K - r) ∧ Holds m1 (Y + 1) (lam + r) ∧
      Holds m1 (Y + 2) (dst + r) ∧ Holds m1 (Y + 5) RK ∧
      (∀ k (h : k < K), k < r → Holds m1 (dst + k) (f xs[k])) ∧
      Only (OutWr38 dst Y 6 K) m m1)
    (fun r => K - r) (fun r => 50 * (K - r)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using y0, by simpa using y1, by simpa using y2, y5,
      fun k _ h => by omega, Only.refl _ _⟩) ?_
  · rintro r m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro r m1 u ⟨hr, a0, a1, a2, a5, aw, o⟩ hu hz
    have hlt : r < K := by
      by_contra hc
      rw [show K - r = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    obtain ⟨f1, f2, f3⟩ := fit r hlt
    obtain ⟨o1, o2⟩ := off r hlt
    have bl : Holds m1 (lam + r) xs[r] := (o _ f1 o1).trans (rl r hlt)
    have br : Holds m1 (RK + xs[r]) (f xs[r]) := (o _ f2 o2).trans (rr r hlt)
    have q1 : ¬ (Y ≤ lam + r ∧ lam + r < Y + 6) := fun h => o1 (Or.inr h)
    have q2 : ¬ (Y ≤ RK + xs[r] ∧ RK + xs[r] < Y + 6) := fun h => o2 (Or.inr h)
    unfold rgBody38
    mstep derefWordCell_spec (p := lam + r) (off := 0) a1 (by rw [Nat.add_zero]; exact bl)
    mstep order74AddCells_spec (a := xs[r]) (b := RK) (by hread) (by hread)
    mstep derefWordCell_spec (p := xs[r] + RK) (off := 0) (v := BitVec.ofNat w (f xs[r]))
      (by hread) (by rw [show xs[r] + RK + 0 = RK + xs[r] by omega]; hread)
    mstep storeWordDeref_spec (p := dst + r) (off := 0) (by hread) (by hread)
    mstep addConstCell_spec (a := lam + r) (k := 1) (by hread)
    mstep addConstCell_spec (a := dst + r) (k := 1) (by hread)
    mlast subConstCell_spec (a := K - r) (k := 1) (by hread)
    refine ⟨r + 1, ⟨by omega, ?_, ?_, ?_, by hread, fun k hk hk1 => ?_, ?_⟩, by omega, by omega⟩
    · rw [show K - (r + 1) = K - r - 1 by omega]; hread
    · rw [show lam + (r + 1) = lam + r + 1 by omega]; hread
    · rw [show dst + (r + 1) = dst + r + 1 by omega]; hread
    · rcases Nat.lt_or_ge k r with h' | h'
      · have := aw k hk h'
        hread
      · obtain rfl : k = r := by omega
        hread
    · oframe [OutWr38] o
  · rintro k m' ⟨r, ⟨hr, a0, -, -, -, aw, o⟩, hz, hk⟩
    have er : r = K := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < K - r) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst er
    refine ⟨fun k hk => ?_, o, by simpa using hk⟩
    rw [List.length_map] at hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
    exact aw k hk hk

set_option maxHeartbeats 4000000 in

public theorem idFill38_spec {Y dst K : ℕ} {m : Mem w} (hY : Y + 3 < 2 ^ w)
    (hD : dst + K < 2 ^ w) (hDY : dst + K ≤ Y ∨ Y + 3 ≤ dst)
    (y0 : Holds m Y K) (y1 : Holds m (Y + 1) 0) (y2 : Holds m (Y + 2) dst) :
    MemSpec (idFill38 Y) m fun k m' =>
      OrdArr m' dst (List.range K) ∧ Only (OutWr38 dst Y 3 K) m m' ∧ k ≤ 29 * K + 3 := by
  unfold idFill38
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun r m1 => r ≤ K ∧ Holds m1 Y (K - r) ∧ Holds m1 (Y + 1) r ∧
      Holds m1 (Y + 2) (dst + r) ∧ (∀ k < r, Holds m1 (dst + k) k) ∧
      Only (OutWr38 dst Y 3 K) m m1)
    (fun r => K - r) (fun r => 29 * (K - r)) (by omega) ?_ ?_ (g := 0)
    ⟨Nat.zero_le _, by simpa using y0, y1, by simpa using y2, fun k h => by omega,
      Only.refl _ _⟩) ?_
  · rintro r m1 ⟨-, h, -⟩
    exact ⟨_, h⟩
  · rintro r m1 u ⟨hr, a0, a1, a2, aw, o⟩ hu hz
    have hlt : r < K := by
      by_contra hc
      rw [show K - r = 0 by omega] at a0
      rw [a0] at hu
      exact hz (by simpa using (Value.word.inj (Option.some.inj hu)).symm)
    unfold idBody38
    mstep storeWordDeref_spec (p := dst + r) (off := 0) a1 a2
    mstep addConstCell_spec (a := r) (k := 1) (by hread)
    mstep addConstCell_spec (a := dst + r) (k := 1) (by hread)
    mlast subConstCell_spec (a := K - r) (k := 1) (by hread)
    refine ⟨r + 1, ⟨by omega, ?_, by hread, ?_, fun k hk => ?_, ?_⟩, by omega, by omega⟩
    · rw [show K - (r + 1) = K - r - 1 by omega]; hread
    · rw [show dst + (r + 1) = dst + r + 1 by omega]; hread
    · rcases Nat.lt_or_ge k r with h' | h'
      · have := aw k h'
        hread
      · obtain rfl : k = r := by omega
        hread
    · oframe [OutWr38] o
  · rintro k m' ⟨r, ⟨hr, a0, -, -, aw, o⟩, hz, hk⟩
    have er : r = K := by
      by_contra hc'
      rw [a0] at hz
      exact ofNat_word_ne_zero (by omega : 0 < K - r) (by omega)
        (Value.word.inj (Option.some.inj hz))
    subst er
    refine ⟨fun k hk => ?_, o, by simpa using hk⟩
    rw [List.length_range] at hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range]
    exact aw k hk

end OrdLoops

@[expose] public def ordHalf38 (Y src : ℕ) : Stmt :=
  .seq c31Prep (.seq (copyWordCell 175 Y) (.seq (bumpCell (Y + 1) 235 193 2)
  (.seq (copyWordCell src (Y + 2)) (.seq (bumpCell (Y + 5) 235 193 4)
  (.seq (addConstCell (Y + 5) (Y + 5) 2) (rankGather38 Y))))))

@[expose] public def rkF38 (ta : Fin n ≃ Fin n) (G : Finset (Fin n)) (x : ℕ) : ℕ :=
  if h : x < n then localRank ta G ⟨x, h⟩ else 0

public theorem map_rkF38 (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) :
    ((restrictOrder so G).map Fin.val).map (rkF38 ta G) = tgtRanks38 so ta G := by
  unfold tgtRanks38
  rw [List.map_map]
  refine List.map_congr_left fun x _ ↦ ?_
  simp [rkF38]

set_option maxHeartbeats 16000000 in

public theorem ordHalf38_spec {ctx : Section74Context n} {L : StaticData74 n}
    {p : Fin L.count} {m : Mem (wordWidth 96 n)} {k₁ k₂ : ℕ} {so ta : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (hk₁ : k₁ ≤ 72) (hk₂ : k₂ ≤ 72) (c185 : Holds m 185 k₁)
    (c186 : Holds m 186 k₂) (w₁ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₁ + r) (so.symm r))
    (w₂ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₂ + r) (ta.symm r)) {Y src D : ℕ}
    (hY : 256 ≤ Y) (hYs : Y + 6 ≤ seg n) (hsrc : 176 ≤ src ∧ src < Y) (csrc : Holds m src D)
    (hD : wsBase38 n ≤ D) (hDs : D + n < segBase n (wsSeg38 + 1)) :
    MemSpec (ordHalf38 Y src) m fun k m' =>
      OrdArr m' D (tgtRanks38 so ta (pieceGround74 ctx L p)) ∧
      Holds m' 175 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ c31PrepW n a ∨ OutWr38 D Y 6 (pieceGround74 ctx L p).card a) m m' ∧
      k ≤ 350 * n + 490 := by
  obtain ⟨-, e38, e39, w39, s256⟩ := seg38_facts n
  obtain ⟨f1, f2, f3, f4⟩ := c31_piece_facts n
  have ePc : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
  have hbig := word_big n
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  unfold wsBase38 at hD
  rw [e38] at hD
  rw [e39] at hDs
  unfold ordHalf38
  refine MemSpec.bind (c31Prep_spec35 st hp cp dir hk₁ hk₂ c185 c186 w₁ w₂) ?_
  rintro c₁ m₁ ⟨ps, pwA, -, c175, st₁, F₁, hc₁⟩
  obtain ⟨dN0, -, -, -, dB⟩ := st₁.dirs.dir
  have dN : Holds m₁ 193 n := dN0
  have dP : Holds m₁ 235 (regionBase n .piece) := dB .piece
  have cs₁ : Holds m₁ src D := holds_frame F₁ csrc (by omega) (by unfold c31PrepW; omega)
  set G := pieceGround74 ctx L p with hG
  set PC := regionBase n .piece with hPC
  mstep copyWordCell_spec (src := 175) (dst := Y) c175
  mstep bumpCell_spec (mult := 2) (a := PC) (b := n) (dst := Y + 1) (by hread) (by hread)
  mstep copyWordCell_spec (src := src) (dst := Y + 2) (by hread)
  mstep bumpCell_spec (mult := 4) (a := PC) (b := n) (dst := Y + 5) (by hread) (by hread)
  mstep addConstCell_spec (a := PC + 4 * n) (k := 2) (dst := Y + 5) (by hread)
  have lenX : ((restrictOrder so G).map Fin.val).length = G.card := by
    simp [restrictOrder_length]
  have xlt : ∀ k (h : k < ((restrictOrder so G).map Fin.val).length),
      ((restrictOrder so G).map Fin.val)[k] < n := fun k h ↦ by simp
  refine MemSpec.mono (rankGather38_spec (Y := Y) (lam := PC + 2 * n) (dst := D)
    (RK := PC + 4 * n + 2) (xs := (restrictOrder so G).map Fin.val) (f := rkF38 ta G)
    (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ (by rw [lenX]; hread) (by hread) (by hread)
    (by hread)) ?_
  · intro k hk
    have := pwA k hk
    hread
  · intro k hk
    have hx := xlt k hk
    have := ps.2 ⟨_, hx⟩
    unfold pieceRankB74 pieceMem74 at this
    rw [← hPC] at this
    have e : rkF38 ta G ((restrictOrder so G).map Fin.val)[k] = localRank ta G ⟨_, hx⟩ := by
      unfold rkF38; simp only [hx, ↓reduceDIte]
    rw [e]
    hread
  · intro k hk
    have hx := xlt k hk
    have : rkF38 ta G ((restrictOrder so G).map Fin.val)[k] ≤ n := by
      unfold rkF38; simp only [hx, ↓reduceDIte]
      exact (localRank_lt_card _ _ ((mem_restrictOrder so G _).1
        (by simp))).le.trans cardG
    refine ⟨by rw [lenX] at hk; omega, by omega, by omega⟩
  · intro k hk
    have hx := xlt k hk
    rw [lenX] at hk ⊢
    exact ⟨fun h ↦ by unfold OutWr38 at h; omega, fun h ↦ by unfold OutWr38 at h; omega⟩
  rintro k m' ⟨oa, o, hk⟩
  rw [lenX] at o hk
  rw [map_rkF38] at oa
  refine ⟨oa, ?_, ?_, ?_, by omega⟩
  · have := (o 175 (by omega) (by unfold OutWr38; omega))
    unfold Holds; rw [this]
    hread
  · refine st₁.of_frameOn (static74_fits n |>.trans' (by omega)) (W := OutWr38 D Y 6 G.card)
      ?_ ?_ ?_ ?_
    · refine FrameOn.trans ?_ o
      intro i fi wi
      unfold OutWr38 at wi
      simp (disch := omega) only [cellUpdate_other]
    · intro i h1 h2 _ hw; unfold OutWr38 at hw; unfold low74Dir at h1; unfold cstackBase at h2
      omega
    · intro i h1 h2 hw; unfold OutWr38 at hw
      obtain ⟨bI, bT, -, -, -⟩ := static74_bases n; omega
    · intro i h1 h2 hw; unfold OutWr38 at hw
      obtain ⟨-, -, bS, bB, -⟩ := static74_bases n; omega
  · refine (F₁.mono fun a h ↦ Or.inl h).trans (FrameOn.trans ?_ (o.mono fun a h ↦ Or.inr h))
    intro i fi wi
    simp only [not_or] at wi
    have := wi.2
    unfold OutWr38 at this
    simp (disch := omega) only [cellUpdate_other]

public theorem ordArr_frame38 {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {O : ℕ} {cs : List ℕ}
    (h : OrdArr m O cs) (f : FrameOn W m m') (fit : O + cs.length < 2 ^ wordWidth 96 n)
    (off : ∀ k < cs.length, ¬ W (O + k)) : OrdArr m' O cs :=
  fun k hk ↦ holds_frame f (h k hk) (by omega) (off k hk)

@[expose] public def ordBuild38 (Y : ℕ) : Stmt :=
  .seq (addConstCell 185 182 35) (.seq (addConstCell 186 182 36) (.seq (ordHalf38 Y 502)
  (.seq (storeConstCell 2 185) (.seq (ordHalf38 Y 503) (.seq (copyWordCell 175 Y)
  (.seq (storeConstCell 0 (Y + 1)) (.seq (copyWordCell 504 (Y + 2)) (idFill38 Y))))))))

public theorem ordBuild38_realFree (Y : ℕ) : (ordBuild38 Y).RealFree = true := rfl

@[expose] public def OrdBuildW38 (n Y OA OB OU N a : ℕ) : Prop :=
  c31PrepW n a ∨ a = 185 ∨ a = 186 ∨ (Y ≤ a ∧ a < Y + 6) ∨ (OA ≤ a ∧ a < OA + N) ∨
    (OB ≤ a ∧ a < OB + N) ∨ (OU ≤ a ∧ a < OU + N)

public theorem static_frame38 {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (f : FrameOn W m m')
    (hW : ∀ i, W i → i < 192 ∨ (256 ≤ i ∧ i < seg n) ∨ 4 * seg n ≤ i) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  obtain ⟨-, -, -, -, s256⟩ := seg38_facts n
  have := static74_fits n
  refine st.of_frameOn (by omega) f (fun i h1 h2 _ hw ↦ ?_) (fun i h1 h2 hw ↦ ?_)
    (fun i h1 h2 hw ↦ ?_)
  · unfold low74Dir at h1; unfold cstackBase at h2; have := hW i hw; omega
  · have := hW i hw; omega
  · have := hW i hw; omega

set_option maxHeartbeats 32000000 in

public theorem ordBuild38_spec {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (orders : OrdersReady33 ctx u j m)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t)) (c182 : Holds m 182 ((t : ℕ) + 1))
    (ht : 0 < (t : ℕ)) {Y OA OB OU : ℕ} (hY : 506 ≤ Y) (hYs : Y + 6 ≤ seg n)
    (c502 : Holds m 502 OA) (c503 : Holds m 503 OB) (c504 : Holds m 504 OU)
    (hA : wsBase38 n ≤ OA) (hAB : OA + n ≤ OB) (hBU : OB + n ≤ OU)
    (hU : OU + n < segBase n (wsSeg38 + 1)) :
    MemSpec (ordBuild38 Y) m fun k m' =>
      OrdArr m' OA (tgtRanks38 (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t)
        (pieceGround74 ctx L p)) ∧
      OrdArr m' OB (tgtRanks38 (ordS33 ctx u j t) (ordC33 ctx u j t) (pieceGround74 ctx L p)) ∧
      OrdArr m' OU (List.range (pieceGround74 ctx L p).card) ∧
      Holds m' 175 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (OrdBuildW38 n Y OA OB OU (pieceGround74 ctx L p).card) m m' ∧
      k ≤ 730 * n + 1020 := by
  obtain ⟨-, e38, e39, w39, s256⟩ := seg38_facts n
  obtain ⟨f1, f2, f3, f4⟩ := c31_piece_facts n
  have ePc : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
  have hbig := word_big n
  have hσ := st.sigma_eq
  have htσ : (t : ℕ) < 36 := by have := t.isLt; omega
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  set G := pieceGround74 ctx L p with hG
  have hA' := hA
  unfold wsBase38 at hA'
  rw [e38] at hA'
  rw [e39] at hU
  have wC2 : ∀ r : Fin n, Holds m (lay31OrdSlot n ((t : ℕ) + 1 + 36) + r)
      ((ordC33 ctx u j t).symm r) := fun r ↦ by
    have := (orders.2 t).2.1.1 r
    unfold lay33Ord ord33Slot at this
    rw [show (t : ℕ) + 1 + 36 = 36 + ((t : ℕ) + 1) by omega]
    exact this
  have sl1 := slot33_bounds n (k := (t : ℕ) + 1 + 36) (by omega)
  have sl0 := slot33_bounds n (k := (t : ℕ) + 1 + 35) (by omega)
  have sl2 := slot33_bounds n (k := slot33StageDst) (by decide)
  obtain ⟨st1, st2⟩ := slot33_top n
  have e29 : lay31Ord n = 29 * seg n := rfl
  have e30 : segBase n 30 = 30 * seg n := rfl
  set W := OrdBuildW38 n Y OA OB OU G.card with hW
  have Wsp : ∀ i, W i → i < 192 ∨ (256 ≤ i ∧ i < seg n) ∨
      4 * seg n ≤ i ∧ (i < 29 * seg n ∨ 38 * seg n ≤ i) := by
    intro i hw; rw [hW] at hw; unfold OrdBuildW38 c31PrepW at hw; omega
  have offSlot : ∀ a, 29 * seg n ≤ a → a < 30 * seg n → ¬ W a := fun a h1 h2 hw ↦ by
    have := Wsp a hw; omega
  have hWo : ∀ a, 176 ≤ a → a < 256 → a ≠ 185 → a ≠ 186 → ¬ W a := fun a h1 h2 h3 h4 hw ↦ by
    rw [hW] at hw; unfold OrdBuildW38 c31PrepW at hw; omega
  have hWc : ∀ a, 256 ≤ a → a < Y → ¬ W a := fun a h1 h2 hw ↦ by
    rw [hW] at hw; unfold OrdBuildW38 c31PrepW at hw; omega
  have oW : ∀ D c a, (D = OA ∨ D = OB ∨ D = OU) → c ≤ 6 → c31PrepW n a ∨ OutWr38 D Y c G.card a →
      W a := fun D c a hD hc h ↦ by
    rw [hW]; unfold OrdBuildW38
    rcases h with h | h
    · exact Or.inl h
    · unfold OutWr38 at h
      rcases hD with rfl | rfl | rfl <;> omega
  unfold ordBuild38
  mstep addConstCell_spec (a := (t : ℕ) + 1) (k := 35) (dst := 185) c182
  mstep addConstCell_spec (a := (t : ℕ) + 1) (k := 36) (dst := 186) (by hread)
  set m₂ := cellUpdate (cellUpdate m 185 (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 35))))
    186 (.word (BitVec.ofNat (wordWidth 96 n) ((t : ℕ) + 1 + 36))) with hm₂
  have F₀₂ : FrameOn W m m₂ := fun i fi wi ↦ by
    have a1 : i ≠ 185 := fun h ↦ wi (by rw [hW]; exact Or.inr (Or.inl h))
    have a2 : i ≠ 186 := fun h ↦ wi (by rw [hW]; exact Or.inr (Or.inr (Or.inl h)))
    rw [hm₂]; simp (disch := omega) only [cellUpdate_other]
  have st₂ : Static74 m₂ ctx L := static_frame38 st F₀₂ fun i h ↦ by have := Wsp i h; omega
  have dir₂ : Dir31Extra m₂ n := dir.of_frameOn F₀₂
    (fun i h1 h2 hw ↦ by have := Wsp i hw; omega) (by omega)
  have W02 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ W a → Holds m₂ a v :=
    fun a v h fa wa ↦ holds_frame F₀₂ h fa wa

  have wC1 : ∀ r : Fin n, Holds m₂ (lay31OrdSlot n ((t : ℕ) + 1 + 35) + r)
      ((ordC33 ctx u j (prevType31 t)).symm r) := fun r ↦ by
    refine W02 _ _ ?_ (by have := r.isLt; omega) (offSlot _ (by omega)
      (by have := r.isLt; omega))
    have := (orders.2 (prevType31 t)).2.1.1 r
    unfold lay33Ord ord33Slot at this
    rw [show (prevType31 t : ℕ) + 1 = t by simp [prevType31]; omega] at this
    rw [show (t : ℕ) + 1 + 35 = 36 + t by omega]
    exact this

  refine MemSpec.bind (ordHalf38_spec (k₁ := (t : ℕ) + 1 + 35) (k₂ := (t : ℕ) + 1 + 36)
    (so := ordC33 ctx u j (prevType31 t)) (ta := ordC33 ctx u j t) st₂ hp
    (W02 _ _ cp (by omega) (hWo _ (by omega) (by omega) (by omega) (by omega))) dir₂
    (by omega) (by omega) (by rw [hm₂]; hread) (by rw [hm₂]; hread) wC1
    (fun r ↦ W02 _ _ (wC2 r) (by have := r.isLt; omega)
      (offSlot _ (by omega) (by have := r.isLt; omega)))
    (Y := Y) (src := 502) (by omega) hYs (by omega)
    (W02 _ _ c502 (by omega) (hWc _ (by omega) (by omega)))
    hA (by omega)) ?_
  rintro k₃ m₃ ⟨oA, -, st₃, F₃, hk₃⟩
  have F₂₃ : FrameOn W m₂ m₃ := F₃.mono fun a h ↦ oW OA 6 a (Or.inl rfl) le_rfl h
  have c186₃ : Holds m₃ 186 ((t : ℕ) + 1 + 36) :=
    holds_frame F₃ (by rw [hm₂]; hread) (by omega) (by unfold c31PrepW OutWr38; omega)
  mstep storeConstCell_spec (k := 2) (dst := 185)
  set m₄ := cellUpdate m₃ 185 (.word (BitVec.ofNat (wordWidth 96 n) 2)) with hm₄
  have F₃₄ : FrameOn W m₃ m₄ := fun i fi wi ↦ by
    have a1 : i ≠ 185 := fun h ↦ wi (by rw [hW]; exact Or.inr (Or.inl h))
    rw [hm₄]; simp (disch := omega) only [cellUpdate_other]
  have F₃₄' : FrameOn (fun a ↦ a = 185) m₃ m₄ := fun i fi wi ↦ by
    rw [hm₄]; simp (disch := omega) only [cellUpdate_other]
  have F₀₄ : FrameOn W m m₄ := (F₀₂.trans F₂₃).trans F₃₄
  have st₄ : Static74 m₄ ctx L := static_frame38 st F₀₄ fun i h ↦ by have := Wsp i h; omega
  have dir₄ : Dir31Extra m₄ n := dir.of_frameOn F₀₄
    (fun i h1 h2 hw ↦ by have := Wsp i hw; omega) (by omega)
  have W04 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ W a → Holds m₄ a v :=
    fun a v h fa wa ↦ holds_frame F₀₄ h fa wa
  have c186₄ : Holds m₄ 186 ((t : ℕ) + 1 + 36) := by rw [hm₄]; hread

  refine MemSpec.bind (ordHalf38_spec (k₁ := slot33StageDst) (k₂ := (t : ℕ) + 1 + 36)
    (so := ordS33 ctx u j t) (ta := ordC33 ctx u j t) st₄ hp
    (W04 _ _ cp (by omega) (hWo _ (by omega) (by omega) (by omega) (by omega))) dir₄
    (by decide) (by omega) (by rw [hm₄]; hread) c186₄
    (fun r ↦ W04 _ _ (stS r) (by have := r.isLt; omega)
      (offSlot _ (by omega) (by have := r.isLt; omega)))
    (fun r ↦ W04 _ _ (wC2 r) (by have := r.isLt; omega)
      (offSlot _ (by omega) (by have := r.isLt; omega)))
    (Y := Y) (src := 503) (by omega) hYs (by omega)
    (W04 _ _ c503 (by omega) (hWc _ (by omega) (by omega)))
    (by unfold wsBase38; rw [e38]; omega) (by omega)) ?_
  rintro k₅ m₅ ⟨oB, c175₅, st₅, F₅, hk₅⟩
  have F₄₅ : FrameOn W m₄ m₅ := F₅.mono fun a h ↦ oW OB 6 a (Or.inr (Or.inl rfl)) le_rfl h
  have c504₅ : Holds m₅ 504 OU := holds_frame (F₀₄.trans F₄₅) c504 (by omega)
    (hWc _ (by omega) (by omega))
  mstep copyWordCell_spec (src := 175) (dst := Y) c175₅
  mstep storeConstCell_spec (k := 0) (dst := Y + 1)
  mstep copyWordCell_spec (src := 504) (dst := Y + 2) (by hread)
  refine MemSpec.mono (idFill38_spec (Y := Y) (dst := OU) (K := G.card) (by omega) (by omega)
    (by omega) (by hread) (by hread) (by hread)) ?_
  rintro k m' ⟨oU, o, hk⟩
  have F₅'' : FrameOn (fun a ↦ OutWr38 OU Y 6 G.card a) m₅ m' := by
    refine FrameOn.trans ?_ (o.mono fun a h ↦ by unfold OutWr38 at *; omega)
    intro i fi wi
    unfold OutWr38 at wi
    simp (disch := omega) only [cellUpdate_other]
  have F₅' : FrameOn W m₅ m' :=
    F₅''.mono fun a h ↦ oW OU 6 a (Or.inr (Or.inr rfl)) le_rfl (Or.inr h)
  have lA : (tgtRanks38 (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) G).length = G.card :=
    tgtRanks38_length _ _ _
  have lB : (tgtRanks38 (ordS33 ctx u j t) (ordC33 ctx u j t) G).length = G.card :=
    tgtRanks38_length _ _ _
  refine ⟨?_, ?_, oU, ?_, ?_, ((F₀₄.trans F₄₅).trans F₅'), by omega⟩
  · have V1 : FrameOn (fun a ↦ c31PrepW n a ∨ a = 185 ∨ OutWr38 OB Y 6 G.card a ∨
        OutWr38 OU Y 6 G.card a) m₃ m' :=
      ((F₃₄'.mono fun a h ↦ Or.inr (Or.inl h)).trans
        (F₅.mono fun a h ↦ by rcases h with h | h; exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]))
        |>.trans (F₅''.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))
    refine ordArr_frame38 oA V1 (by rw [lA]; omega) fun k hk ↦ ?_
    rw [lA] at hk
    unfold c31PrepW OutWr38
    omega
  · refine ordArr_frame38 oB F₅'' (by rw [lB]; omega) fun k hk ↦ ?_
    rw [lB] at hk
    intro hw
    unfold OutWr38 at hw
    omega
  · exact holds_frame F₅'' c175₅ (by omega) (by unfold OutWr38; omega)
  · exact static_frame38 st₅ F₅'' fun i h ↦ by unfold OutWr38 at h; omega

public theorem ordBuildW38_sub {Y OA OB OU N t g a : ℕ} (hY : 256 ≤ Y) (hYs : Y + 6 ≤ seg n)
    (hA : wsBase38 n ≤ OA) (hAB : OA + N ≤ OB) (hBU : OB + N ≤ OU)
    (hU : OU + N ≤ segBase n (wsSeg38 + 1)) (h : OrdBuildW38 n Y OA OB OU N a) :
    denseUnionWrites38 n t g a := by
  unfold OrdBuildW38 at h
  have cw : ∀ a, conv31Writes n 5 a → denseUnionWrites38 n t g a := fun a h ↦
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h)))))
  have cc : ∀ a, ctl31ConvSrcOrd ≤ a ∧ a ≤ ctl31Leg → denseUnionWrites38 n t g a := fun a h ↦
    Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h)))))
  have ws : ∀ a, wsBase38 n ≤ a → a < segBase n (wsSeg38 + 1) → denseUnionWrites38 n t g a :=
    fun a h1 h2 ↦ Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  rcases h with h | h | h | h | h | h | h
  · refine cw a ?_
    unfold c31PrepW at h
    unfold conv31Writes
    have e : legEnd74 n = regionBase n .leg + 31 * n + 29 := by
      unfold legEnd74 legDesc74; omega
    obtain ⟨-, -, -, f4⟩ := c31_piece_facts n
    omega
  · exact cc a (by unfold ctl31ConvSrcOrd ctl31Leg; omega)
  · exact cc a (by unfold ctl31ConvSrcOrd ctl31Leg; omega)
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl ⟨by unfold cstackBase; omega, by omega⟩))))
  · exact ws a (by omega) (by omega)
  · exact ws a (by omega) (by omega)
  · exact ws a (by omega) (by omega)

public theorem flagWr38_sub {F Y K t g a : ℕ} (hY : 256 ≤ Y) (hYs : Y + 10 ≤ seg n)
    (hF : wsBase38 n ≤ F) (hFs : F + K ≤ segBase n (wsSeg38 + 1)) (h : FlagWr38 F Y K a) :
    denseUnionWrites38 n t g a := by
  unfold FlagWr38 at h
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl (Or.inr (Or.inl (Or.inr (Or.inl ⟨by unfold cstackBase; omega, by omega⟩))))

public theorem prepReq38_ords (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G)
    (crow rowB : Fin n → List (ℕ × ℕ)) :
    (prepReq38 ctx L u j t p g crow rowB).ordA =
        tgtRanks38 (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) (pieceGround74 ctx L p) ∧
      (prepReq38 ctx L u j t p g crow rowB).ordB =
        tgtRanks38 (ordS33 ctx u j t) (ordC33 ctx u j t) (pieceGround74 ctx L p) ∧
      (prepReq38 ctx L u j t p g crow rowB).ordU = List.range (pieceGround74 ctx L p).card :=
  ⟨rfl, rfl, rfl⟩

public theorem flagWrite38_safe (U : Catalogue (wordWidth 96 n)) {ctx : Section74Context n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) {p : Fin L.count}
    {g : Fin L.G} (c178 : Holds m 178 p) (c181 : Holds m 181 g) {Y F : ℕ} (hY : 256 ≤ Y)
    (hYs : Y + 10 ≤ seg n) (hF : wsBase38 n ≤ F) (hFs : F + n < segBase n (wsSeg38 + 1)) :
    SafeAtG U (flagWrite38 Y F) m :=
  SafeAtG.of_realFree_memSpec (flagWrite38_realFree Y F)
    (flagWrite38_spec st c178 c181 hY hYs hF hFs)

public theorem ordBuild38_safe (U : Catalogue (wordWidth 96 n)) {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ}
    {p : Fin L.count} {m : Mem (wordWidth 96 n)}
    (st : Static74 m ctx L) (hp : p ∈ selected35 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (orders : OrdersReady33 ctx u j m)
    (stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t)) (c182 : Holds m 182 ((t : ℕ) + 1))
    (ht : 0 < (t : ℕ)) {Y OA OB OU : ℕ} (hY : 506 ≤ Y) (hYs : Y + 6 ≤ seg n)
    (c502 : Holds m 502 OA) (c503 : Holds m 503 OB) (c504 : Holds m 504 OU)
    (hA : wsBase38 n ≤ OA) (hAB : OA + n ≤ OB) (hBU : OB + n ≤ OU)
    (hU : OU + n < segBase n (wsSeg38 + 1)) :
    SafeAtG U (ordBuild38 Y) m :=
  SafeAtG.of_realFree_memSpec (ordBuild38_realFree Y)
    (ordBuild38_spec (u := u) (j := j) (t := t) st hp cp dir orders stS c182 ht hY hYs c502 c503
      c504 hA hAB hBU hU)

end BeyondImp038ReqPrep

#print axioms BeyondImp038ReqPrep.tgtRanks38_perm
#print axioms BeyondImp038ReqPrep.cumRows36_runsOk38
#print axioms BeyondImp038ReqPrep.preparedReq38_semantic
#print axioms BeyondImp038ReqPrep.preparedReq38_union
#print axioms BeyondImp038ReqPrep.prepReq38_targetEvents
#print axioms BeyondImp038ReqPrep.selPre38_grpSrc38
#print axioms BeyondImp038ReqPrep.flagLoop38_spec
#print axioms BeyondImp038ReqPrep.flagWrite38_spec
#print axioms BeyondImp038ReqPrep.flagWrite38_realFree
#print axioms BeyondImp038ReqPrep.flagWrite38_safe
#print axioms BeyondImp038ReqPrep.flagWr38_sub
#print axioms BeyondImp038ReqPrep.rankGather38_spec
#print axioms BeyondImp038ReqPrep.idFill38_spec
#print axioms BeyondImp038ReqPrep.map_rkF38
#print axioms BeyondImp038ReqPrep.ordHalf38_spec
#print axioms BeyondImp038ReqPrep.ordBuild38_spec
#print axioms BeyondImp038ReqPrep.ordBuild38_realFree
#print axioms BeyondImp038ReqPrep.ordBuild38_safe
#print axioms BeyondImp038ReqPrep.ordBuildW38_sub
#print axioms BeyondImp038ReqPrep.prepReq38_ords
