module

public import BeyondImp036BatchAudit
public import BeyondImp036AccAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036TwoBatch

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc

section Sem

variable {n : ℕ}

public theorem runsOk31_unique {ord : Fin n ≃ Fin n} {ground : Finset (Fin n)} {X : Set (Fin n)}
    {r₁ r₂ : List (ℕ × ℕ)} (h₁ : RunsOk31 ord ground X r₁) (h₂ : RunsOk31 ord ground X r₂) :
    r₁ = r₂ := by
  have key : ∀ {a b : List (ℕ × ℕ)}, RunsOk31 ord ground X a → RunsOk31 ord ground X b →
      runSet a ⊆ runSet b := by
    intro a b ha hb x hx
    obtain ⟨r, hr, h1, h2⟩ := hx
    have hxg : x < ground.card := lt_of_lt_of_le h2 (ha.2.1 r hr)
    have hy := restrictAt_mem ord ground ⟨x, hxg⟩
    have hly := localRank_restrictAt ord ground ⟨x, hxg⟩
    have hyX : restrictAt ord ground ⟨x, hxg⟩ ∈ X := by
      rw [ha.2.2]
      refine ⟨hy, ?_⟩
      show localRank ord ground (restrictAt ord ground ⟨x, hxg⟩) ∈ runSet a
      rw [hly]
      exact ⟨r, hr, h1, h2⟩
    rw [hb.2.2] at hyX
    have h3 : localRank ord ground (restrictAt ord ground ⟨x, hxg⟩) ∈ runSet b := hyX.2
    rwa [hly] at h3
  exact canonical_eq_of_runSet_eq h₁.1 h₂.1 (Set.Subset.antisymm (key h₁ h₂) (key h₂ h₁))

@[expose] public noncomputable def canonRow36 (ord : Fin n ≃ Fin n) (ground : Finset (Fin n))
    (X : Set (Fin n)) : List (ℕ × ℕ) := by
  classical
  exact if h : ∃ r, RunsOk31 ord ground X r then h.choose else []

public theorem canonRow36_eq {ord : Fin n ≃ Fin n} {ground : Finset (Fin n)} {X : Set (Fin n)}
    {r : List (ℕ × ℕ)} (h : RunsOk31 ord ground X r) : canonRow36 ord ground X = r := by
  have ex : ∃ r, RunsOk31 ord ground X r := ⟨r, h⟩
  unfold canonRow36
  simp only [ex, ↓reduceDIte]
  exact runsOk31_unique ex.choose_spec h

@[expose] public noncomputable def cumRows36 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (v : Fin n) :
    List (ℕ × ℕ) :=
  canonRow36 (ordC33 ctx u j t) (pieceGround74 ctx L p)
    (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v)

public theorem batch36Ok_hu_cum {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {I : Finset (Fin n)}
    {π : Fin n ≃ Fin n} {oA oB uu oU : Fin n → List (ℕ × ℕ)}
    (ok : Batch36Ok ctx L u j t p I π oA oB uu oU) :
    ∀ v ∈ I, oU v = cumRows36 ctx L u j t p v :=
  fun v hv ↦ (canonRow36_eq (ok.hu v hv)).symm

public theorem sum_len_batch36 {P I : Finset (Fin n)} {o U : Fin n → List (ℕ × ℕ)}
    (hIP : I ⊆ P) (off : ∀ v ∈ P, v ∉ I → o v = []) (on : ∀ v ∈ I, o v = U v) :
    ∑ v ∈ P, (o v).length = ∑ v ∈ I, (U v).length := by
  rw [← Finset.sum_subset hIP (fun v hP hn ↦ by rw [off v hP hn]; rfl)]
  exact Finset.sum_congr rfl fun v hv ↦ by rw [on v hv]

public theorem sum_len_le36 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {o : Fin n → List (ℕ × ℕ)}
    (h : ∀ v ∈ L.piece p, CanonicalRuns (o v) ∧ ∀ x ∈ o v, x.2 ≤ (pieceGround74 ctx L p).card) :
    ∑ v ∈ L.piece p, (o v).length ≤ n * (n + 1) := by
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have Gn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  calc ∑ v ∈ L.piece p, (o v).length ≤ ∑ _v ∈ L.piece p, (n + 1) :=
        Finset.sum_le_sum fun v hv ↦ by
          have := canonicalRuns_length_le (h v hv).1 (h v hv).2
          omega
    _ = (L.piece p).card * (n + 1) := by simp
    _ ≤ n * (n + 1) := Nat.mul_le_mul_right _ Pn

public theorem hBatch_disjoint36 (ctx : Section74Context n) (L : StaticData74 n) (D j τ : ℕ)
    (p : Fin L.count) {b₁ b₂ : Option (Fin L.G)} (h : b₁ ≠ b₂) :
    Disjoint (hBatch ctx L D j τ p b₁) (hBatch ctx L D j τ p b₂) :=
  (hBatch_partition ctx L D j τ p).2 b₁ b₂ h

public theorem pi36_dense_eq (ctx : Section74Context n) (L : StaticData74 n)
    {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hv : L.Valid point Δ) (t : Fin ctx.σ)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (j : ℕ)
    (u : Fin (ctx.Δ ^ 2) → Fin n) {p : Fin L.count} (hpP : p ∈ Ps j) {g : Fin L.G}
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) (hpad : padD j g u = []) :
    pi36 ctx L ctx.Δ t Ps padS padD j (some g) u =
      order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) hne u ctx.Δ).get := by
  have hE : denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g =
      hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) :=
    denseSet_eq_of_mem_denseEnum36 ctx L ctx.Δ hv j ((t : ℕ) + 1) hpP
      ((mem_denseEnum36 ctx L ctx.Δ j _ p g).2 hne)
  show denseOrd36 ctx L t j (denseSet ctx L ctx.Δ j ((t : ℕ) + 1) (Ps j) g) ctx.Δ u (padD j g u) = _
  rw [hE, hpad]
  unfold denseOrd36
  simp only [hne, ↓reduceDIte]
  rw [List.append_nil]

end Sem

section Save

variable {n : ℕ}

@[expose] public def save36 : Stmt :=
  .seq (cv33Set 1 35 1 35 1 36 0 3 3 244 238 false) (conv31Full c33Sel c33Sc)

public structure SavePre36 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crowP rowB : Fin n → List (ℕ × ℕ))
    (m : Mem (wordWidth 96 n)) : Prop where
  cur : Cur36 Ready ctx L raw padS u j m
  jc : Holds m 176 (j : ℕ)
  c178 : Holds m ctl74Piece p
  c182 : Holds m ctl74Item ((t : ℕ) + 1)
  stS : SlotWords33 m slot33StageDst (ordS33 ctx u j t)
  words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m
  l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crowP)
  canon7 : ∀ v ∈ L.piece p, CanonicalRuns (crowP v) ∧
    ∀ x ∈ crowP v, x.2 ≤ (pieceGround74 ctx L p).card
  lr7 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v) (crowP v)
  l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p rowB)
  canon2 : ∀ v ∈ L.piece p, CanonicalRuns (rowB v) ∧
    ∀ x ∈ rowB v, x.2 ≤ (pieceGround74 ctx L p).card
  lr2 : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
    LocalRuns (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (rowB v)

public theorem savePre36_of_ty35
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {K0 : RoundConsts74}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {sr : ℕ}
    {crow : Fin n → List (ℕ × ℕ)} {q : Q5Run74 n} {m : Mem (wordWidth 96 n)}
    (cur : Cur36 Ready ctx L raw padS u j m) (jc : Holds m 176 (j : ℕ))
    (c178 : Holds m ctl74Piece p) (c182 : Holds m ctl74Item ((t : ℕ) + 1))
    (sS : SlotWords33 m slot33StageDst (ordS33 ctx u j t))
    (words : RouteWords33 ctx L j ((t : ℕ) + 1) p (lay33Route n) m)
    (qok : q.Ok K0 ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v) (ordS33 ctx u j t)
      ((t : ℕ) + 1) p sr)
    (l2 : RowList74 m (slotBase74 n 2) (L.pieceRows74 p fun v ↦ if v ∈ L.bd then [] else q.out v))
    (l7 : RowList74 m (slotBase74 n 7) (L.pieceRows74 p crow))
    (cfacts : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordC33 ctx u j (prevType31 t))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (crow v))
    (cbd : ∀ v ∈ L.piece p ∩ L.bd, crow v = []) :
    SavePre36 Ready ctx L raw padS u j t p crow (fun v ↦ if v ∈ L.bd then [] else q.out v) m := by
  refine ⟨cur, jc, c178, c182, sS, words, l7, ty33_canonC cfacts cbd, fun v hv ↦ ?_, l2,
    ty33_canonQ qok, fun v hv ↦ ?_⟩
  · rw [Nat.add_sub_cancel]
    exact (cfacts v (routeSet33_sdiff hv)).2.2
  · have hv' := routeSet33_sdiff hv
    have hb : v ∉ L.bd := (Finset.mem_sdiff.mp hv').2
    simp only [hb, ↓reduceIte]
    exact BeyondImp033Q5.Q5Run74.Ok.rows_clip33 qok v hv'

set_option maxHeartbeats 8000000 in

public theorem save36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)}
    (pre : SavePre36 Ready ctx L raw padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (ht : 0 < (t : ℕ)) :
    MemSpec save36 m fun k m' ↦ ∃ crow : Fin n → List (ℕ × ℕ),
      Cv33Out ctx L j (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) p
        (ordC33 ctx u j (prevType31 t)) 1 crow m' ∧
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → crow v = []) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      RowList74 m' (slotBase74 n 7) (L.pieceRows74 p crowP) ∧
      FrameOn (ty31CW n 1) m m' ∧
      k ≤ conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost := by
  have K := pre.cur.keep
  have σ36 := K.static.sigma_eq
  have hlt := t.isLt
  have Fa := lay33_facts n
  have hbig := word_big n
  have S := ty33_slots n
  obtain ⟨-, -, -, -, dB⟩ := K.static.dirs.dir
  have d244 : Holds m 244 (slotBase74 n 7) := dB (.slot 7)
  have d238 : Holds m 238 (slotBase74 n 1) := dB (.slot 1)
  have eP : ((prevType31 t : Fin ctx.σ) : ℕ) = (t : ℕ) - 1 := rfl
  have cells7 := type74_cells K.static pre.canon7
  have cells2 := type74_cells K.static pre.canon2
  unfold save36
  refine MemSpec.mono (cv35Call_spec (sM := 1) (s0 := 35) (dM := 1) (d0 := 35) (fM := 1)
    (f0 := 36) (cM := 0) (c0 := 3) (bM := 3) (srcCell := 244) (dstCell := 238) (wrap := false)
    (src := .slot 7) (dst := 1) (kSo := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1))
    (kTa := 36 + (((prevType31 t : Fin ctx.σ) : ℕ) + 1)) hcg
    (f := .cumulative ((t : ℕ) + 1 - 1)) ⟨by omega, by omega⟩
    (routeSet33_sub ctx L j _ p _) hp K.static K.dir (keep33_slotC K (prevType31 t))
    (keep33_slotC K (prevType31 t)) K.reps K.posClean
    ⟨by decide, Or.inr ⟨7, rfl, by decide, by decide⟩⟩ le_rfl
    (by have e : slotBase74 n 7 = regionBase n (.slot 7) := rfl; omega) pre.l7 pre.canon7 pre.lr7
    ?_ pre.c178 pre.c182 (by simp) d244 d238 (by decide) (by decide) (by rw [eP]; omega)
    (by rw [eP]; omega) (by rw [eP]; omega) (by rw [eP]; omega) ?_ (by decide) (by simp)) ?_
  · intro m' F c190 c191
    exact selRoute33_cv33 (c := .h) (by decide) pre.words F (by simpa [routeCode33] using c190)
      c191
  · simp only [cv33FamVal, famIdx33, famIdx31, σ36, Bool.false_eq_true, false_and, ↓reduceIte,
      RoundRowFamily.cumulative.injEq]
    split_ifs <;> omega
  rintro k m' ⟨crow, o, -, -, F, hk⟩
  have W : ∀ a, ty31CW n 1 a → type31Writes n a := ty31CW_type n 1
  have K' := o.keep K F
  have cur' := cur36_type33_frame hbfs pre.cur (F.mono fun a h ↦ Or.inl (W a h)) K'.static
    K'.posClean
  have hIP := routeSet33_sub ctx L j ((t : ℕ) + 1) p .h
  have eqH : ∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v := fun v hv ↦
    runsOk31_unique (o.runsOk hIP v hv) ⟨(pre.canon7 v (hIP hv)).1, (pre.canon7 v (hIP hv)).2,
      pre.lr7 v hv⟩
  refine ⟨crow, o, eqH, o.2.2.2.1, ⟨cur', cell_keep_t31 F W (a := 176) (by omega) (by omega)
    (by omega) pre.jc, cell_keep_t31 F W (by unfold ctl74Piece; omega)
    (by unfold ctl74Piece; omega) (by unfold ctl74Piece; omega) pre.c178,
    cell_keep_t31 F W (by unfold ctl74Item; omega) (by unfold ctl74Item; omega)
    (by unfold ctl74Item; omega) pre.c182,
    slotWords33_staged_keep pre.stS (Or.inr rfl) F fun a h ↦ Or.inl (W a h),
    routeWords33_type31 pre.words (by omega) (by omega) (F.mono W), o.1, o.2.1, o.2.2.1,
    rowList_frame F pre.l2 (ty31CW_off (by decide) cells2), pre.canon2, pre.lr2⟩,
    rowList_frame F pre.l7 (ty31CW_off (by decide) cells7), F, hk⟩

end Save

section Load

variable {n : ℕ}

@[expose] public def ld36 (gC g : ℕ) : Stmt := storeConstCell g gC

@[expose] public def dBatch36 (bfs : Stmt) (sp : SymPar33) (gC g : ℕ) : Stmt :=
  .seq (ld36 gC g) (bt36Dense bfs sp gC)

set_option maxHeartbeats 4000000 in

public theorem cur36_cell_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur36 Ready ctx L raw padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → 176 < a ∧ a < 185) : Cur36 Ready ctx L raw padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have top := repIdTop31 n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := hW
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    have := off a h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ W a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := off a w
    omega
  refine ⟨?_, keep33_of_off c.keep F st' (fun a l u w ↦ by have := off a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)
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

public theorem batchPre36_cell
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → 176 < a ∧ a < 185 ∧ a ≠ 178 ∧ a ≠ 182) :
    BatchPre36 Ready ctx L raw padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  refine h.frame F (cur36_cell_frame hbfs h.cur F fun a w ↦ ⟨(hW a w).1, (hW a w).2.1⟩)
    (fun a w ↦ by have := hW a w; omega) (fun a l u w ↦ by have := hW a w; omega)
    (fun a l u w ↦ by have := hW a w; omega) (fun a l u w ↦ by have := hW a w; omega)

end Load

section Step

variable {n : ℕ}

@[expose] public noncomputable def dCost36 (cg : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) (uc : Fin n → ℕ) : ℕ :=
  conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
    conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) +
    conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) +
    3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
    ordCost33 T n ctx.Δ + 288 * (L.piece p).card + 57 * ctx.Δ + 800

public theorem grp_lt_n {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) (g : Fin L.G) : (g : ℕ) < n := by
  have := Fintype.card_le_of_surjective _ hv.grp_surj
  simp only [Fintype.card_fin] at this
  exact g.isLt.trans_le this

set_option maxHeartbeats 16000000 in

public theorem dBatch36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)} {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur) (cap : cur ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = []) (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) :
    MemSpec (dBatch36 bfs (symPar33 (.auxiliary t)) gC g) m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card a cur ∧ Holds m' gC g ∧
      FrameOn (fun x ↦ x = gC ∨ batch36Writes n x) m m' ∧
      k ≤ 3 + dCost36 cg T ctx L raw Ps padS padD u j t p g uc := by
  have st := pre.cur.keep.static
  have hbig := word_big n
  have gn := grp_lt_n st.valid g
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  unfold dBatch36 ld36
  refine MemSpec.bind (storeConstCell_spec (k := (g : ℕ)) (dst := gC) (by omega) (by omega)) ?_
  rintro k₁ m₁ ⟨rfl, rfl⟩
  have F₁ : FrameOn (fun x ↦ x = gC) m
      (cellUpdate m gC (.word (BitVec.ofNat (wordWidth 96 n) (g : ℕ)))) := by vr_frame
  have cgC : Holds (cellUpdate m gC (.word (BitVec.ofNat (wordWidth 96 n) (g : ℕ)))) gC g := by
    vr_val
  have pre₁ := batchPre36_cell hbfs pre F₁ fun x h ↦ by subst h; exact hgC
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦ by subst h; omega
  refine MemSpec.mono (batch36Dense_spec hcg hbfs pre₁ hp hpP ht hgC cgC hg hΔ hd hpad hne) ?_
  rintro k m' ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, g', F, hk⟩
  have acc' := acc₁.of_frame F (by omega) fun x l u h ↦
    (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, acc', g',
    (F₁.mono fun x h ↦ Or.inl h).trans (F.mono fun x h ↦ Or.inr h), ?_⟩
  unfold dCost36
  omega

public theorem batchPre36_acc
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)}
    (h : BatchPre36 Ready ctx L raw padS u j t p crow rowB m) (F : FrameOn (acc36W n) m m') :
    BatchPre36 Ready ctx L raw padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e1 : slotBase74 n 1 = 14 * seg n := rfl
  have e3 : slotBase74 n 3 = 16 * seg n := rfl
  refine h.frame F (cur36_acc_frame hbfs h.cur F)
    (fun a w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)
    (fun a l u w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)
    (fun a l u w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)
    (fun a l u w ↦ by unfold acc36W acc36W9 acc36W8 acc36Low at w; omega)

public theorem bor_acc {ctx : Section74Context n} {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : ℕ} {t : Fin ctx.σ} {b : Option (Fin L.G)} {m m' : Mem (wordWidth 96 n)}
    (h : BatchOrderReady36 ctx L Ps padS padD u j t b m) (F : FrameOn (acc36W n) m m') :
    BatchOrderReady36 ctx L Ps padS padD u j t b m' := by
  have Fa := lay33_facts n
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
  exact SlotWords33.frame h (by decide) F fun a l u w ↦ by
    unfold acc36W acc36W9 acc36W8 acc36Low at w; omega

end Step

section Two

variable {n : ℕ}

@[expose] public def twoBatch36 (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g₁ g₂ : ℕ) : Stmt :=
  .seq save36 (acc36Two (dBatch36 bfs (symPar33 (.auxiliary t)) gC g₁)
    (dBatch36 bfs (symPar33 (.auxiliary t)) gC g₂))

@[expose] public def twoBatch36Mid (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g₁ : ℕ) : Stmt :=
  .seq save36 (.seq acc36Init (.seq (dBatch36 bfs (symPar33 (.auxiliary t)) gC g₁)
    acc36Append))

@[expose] public def twoBatch36Writes (n gC a : ℕ) : Prop :=
  ty31CW n 1 a ∨ acc36W n a ∨ a = gC ∨ batch36Writes n a

public theorem twoBatch36Writes_off (n gC a : ℕ) (hgC : 176 < gC ∧ gC < 185)
    (h : twoBatch36Writes n gC a) :
    ¬ (slotBase74 n 0 ≤ a ∧ a < slotBase74 n 1) ∧
    ¬ (slotBase74 n 2 ≤ a ∧ a < slotBase74 n 5) ∧
    ¬ (lay33Route n ≤ a ∧ a < lay33BW n + n) ∧
    ¬ (segBase n 27 ≤ a ∧ a < segBase n 28) ∧
    (∀ s, s ≤ 180 → s ≠ slot33StageSrc → ¬ (lay31OrdSlot n s ≤ a ∧ a < lay31OrdSlot n s + n)) ∧
    ¬ (regionBase n .staticData ≤ a ∧ a < regionBase n .bfsWork) := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have LF := lay36_facts n
  have top := repIdTop31 n
  have le := legEnd74_le n
  obtain ⟨e8, e9, -, -, low, -, -⟩ := acc36_lay n
  have e0 : slotBase74 n 0 = 13 * seg n := rfl
  have e1 : slotBase74 n 1 = 14 * seg n := rfl
  have e2 : slotBase74 n 2 = 15 * seg n := rfl
  have e5 : slotBase74 n 5 = 18 * seg n := rfl
  have pv : regionBase n .piece = 11 * seg n := rfl
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have h1 : ∀ s, s ≤ 180 → lay31OrdSlot n s = 29 * seg n + s * (2 * n) ∧
      s * (2 * n) + 2 * n ≤ 362 * n := fun s hs ↦ slot33_bounds n hs
  rcases h with h | h | h | h
  · unfold ty31CW conv31Writes ctl31ConvSrcOrd ctl31Leg cstackBase at h
    refine ⟨by omega, by omega, by omega, by omega, fun s hs _ h' ↦ ?_, by omega⟩
    have := h1 s hs
    omega
  · unfold acc36W acc36W9 acc36W8 acc36Low at h
    refine ⟨by omega, by omega, by omega, by omega, fun s hs _ h' ↦ ?_, by omega⟩
    have := h1 s hs
    omega
  · subst h
    refine ⟨by omega, by omega, by omega, by omega, fun s hs _ h' ↦ ?_, by omega⟩
    have := h1 s hs
    omega
  · obtain ⟨o1, o2, o3, o4, o5, o6⟩ := batch36Writes_off n a h
    exact ⟨fun h' ↦ o1 ⟨h'.1, by omega⟩, fun h' ↦ o1 ⟨by omega, h'.2⟩, o3, o4, o5, o6⟩

public theorem cap_two36 {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {o₁ o₂ : Fin n → List (ℕ × ℕ)}
    (h₁ : ∀ v ∈ L.piece p, CanonicalRuns (o₁ v) ∧
      ∀ x ∈ o₁ v, x.2 ≤ (pieceGround74 ctx L p).card)
    (h₂ : ∀ v ∈ L.piece p, CanonicalRuns (o₂ v) ∧
      ∀ x ∈ o₂ v, x.2 ≤ (pieceGround74 ctx L p).card) :
    1 + 2 * (L.piece p).card + 3 * (∑ v ∈ L.piece p, (o₁ v).length +
      ∑ v ∈ L.piece p, (o₂ v).length) ≤ seg n := by
  have s₁ := sum_len_le36 h₁
  have s₂ := sum_len_le36 h₂
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  obtain ⟨-, -, -, quad, -, -, -⟩ := acc36_lay n
  have e1 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have e2 : n * (n + 1) = n * n + n := by ring
  omega

public theorem posRow36_restr_empty (L : StaticData74 n) (p : Fin L.count)
    (U : Fin n → List (ℕ × ℕ)) : posRow36 L p (restr36 ∅ U) = fun _ ↦ [] := by
  rw [show restr36 (∅ : Finset (Fin n)) U = fun _ ↦ [] from funext fun v ↦ by simp [restr36]]
  exact posRow36_nil L p

set_option maxHeartbeats 32000000 in

public theorem twoBatch36_mid_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g₁ : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : SavePre36 Ready ctx L raw padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg₁ : DenseGrp L ctx.Δ g₁) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad₁ : padD j g₁ u = []) (hne₁ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)).Nonempty) :
    MemSpec (twoBatch36Mid bfs t gC g₁) m fun k m' ↦
      ∃ (crow oA₁ oB₁ uu₁ oU₁ : Fin n → List (ℕ × ℕ)) (uc₁ : Fin n → ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) oA₁ oB₁ uu₁ oU₁ ∧
      (∀ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁), oU₁ v = cumRows36 ctx L u j t p v) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
          (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
          (cumRows36 ctx L u j t p v).length) ∧
      FrameOn (twoBatch36Writes n gC) m m' ∧
      k ≤ (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        (30 * (L.piece p).card + 78) +
        (3 + dCost36 cg T ctx L raw Ps padS padD u j t p g₁ uc₁) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold twoBatch36Mid
  refine MemSpec.bind (save36_spec hcg hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, -, eqH, -, pre₁, -, F₁, hk₁⟩
  refine MemSpec.bind (acc36Init_spec pre₁.cur.keep.static p pre₁.c178) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, F₂, hk₂⟩
  have pre₂ := batchPre36_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h)
  refine MemSpec.bind (dBatch36_spec hcg hbfs pre₂ acc₂ (by omega) hp hpP ht hgC hg₁ hΔ hd
    hpad₁ hne₁) ?_
  rintro k₃ m₃ ⟨oA₁, oB₁, uu₁, oU₁, uc₁, ok₁, -, l8₃, pre₃, -, acc₃, -, F₃, hk₃⟩
  have on₁ := batch36Ok_hu_cum ok₁
  have hI₁P := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)
  have sl₁ := sum_len_batch36 hI₁P ok₁.huOff on₁
  have rb₁ := runsBefore_pieceRows74 hv p oU₁
  have len₁ := L.pieceRows74_length p oU₁
  have cap₁ := cap_two36 ok₁.huCanon ok₁.huCanon
  refine MemSpec.mono (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len₁ l8₃ acc₃
    (by rw [rb₁]; omega)) ?_
  rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
  rw [rb₁] at acc₄ hk₄
  have pre₄ := batchPre36_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)
  have acc₄' := acc₄.congr (b := posRow36 L p (restr36
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) (cumRows36 ctx L u j t p))) fun s hs ↦ by
    have := accUpd36_batch hv p (J := ∅) (U := cumRows36 ctx L u j t p) ok₁.huOff on₁ hs
    rw [posRow36_restr_empty, Finset.empty_union] at this
    exact this
  rw [sl₁] at acc₄' hk₄
  refine ⟨crow, oA₁, oB₁, uu₁, oU₁, uc₁, eqH, pre₄, ok₁, on₁, acc₄', ?_, by omega⟩
  exact (((F₁.mono fun x h ↦ Or.inl h).trans
    (F₂.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₃.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₄.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))

set_option maxHeartbeats 64000000 in

public theorem twoBatch36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g₁ g₂ : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : SavePre36 Ready ctx L raw padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg₁ : DenseGrp L ctx.Δ g₁) (hg₂ : DenseGrp L ctx.Δ g₂) (hgg : g₁ ≠ g₂)
    (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad₁ : padD j g₁ u = []) (hpad₂ : padD j g₂ u = [])
    (hne₁ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)).Nonempty)
    (hne₂ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)).Nonempty) :
    MemSpec (twoBatch36 bfs t gC g₁ g₂) m fun k m' ↦
      ∃ (crow oA₁ oB₁ uu₁ oU₁ oA₂ oB₂ uu₂ oU₂ : Fin n → List (ℕ × ℕ)) (uc₁ uc₂ : Fin n → ℕ),

      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → crow v = []) ∧

      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      RowList74 m' (slotBase74 n 1) (L.pieceRows74 p crow) ∧
      SlotWords33 m' slot33StageDst (ordS33 ctx u j t) ∧
      Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g₂) m' ∧

      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) oA₁ oB₁ uu₁ oU₁ ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) oA₂ oB₂ uu₂ oU₂ ∧
      pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u = order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) hne₁ u ctx.Δ).get ∧
      pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u = order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) hne₂ u ctx.Δ).get ∧
      (∀ v ∈ L.piece p \ L.bd, uc₁ v ≤ 1000 * ((oA₁ v).length + (oB₁ v).length + 1)) ∧
      (∀ v ∈ L.piece p \ L.bd, uc₂ v ≤ 1000 * ((oA₂ v).length + (oB₂ v).length + 1)) ∧

      (∀ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁), oU₁ v = cumRows36 ctx L u j t p v) ∧
      (∀ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂), oU₂ v = cumRows36 ctx L u j t p v) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁) ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
            (cumRows36 ctx L u j t p v).length +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂),
            (cumRows36 ctx L u j t p v).length) ∧

      Disjoint (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
        (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁) ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (cumRows36 ctx L u j t p))) ∧
      FrameOn (twoBatch36Writes n gC) m m' ∧

      k ≤ (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        (30 * (L.piece p).card + 78) +
        (3 + dCost36 cg T ctx L raw Ps padS padD u j t p g₁ uc₁) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (3 + dCost36 cg T ctx L raw Ps padS padD u j t p g₂ uc₂) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (50 * (∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁),
            (cumRows36 ctx L u j t p v).length +
          ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂),
            (cumRows36 ctx L u j t p v).length) + 101 * (L.piece p).card + 75) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold twoBatch36 acc36Two

  refine MemSpec.bind (save36_spec hcg hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, -, eqH, offH, pre₁, -, F₁, hk₁⟩

  refine MemSpec.bind (acc36Init_spec pre₁.cur.keep.static p pre₁.c178) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, F₂, hk₂⟩
  have pre₂ := batchPre36_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (dBatch36_spec hcg hbfs pre₂ acc₂ (by omega) hp hpP ht hgC hg₁ hΔ hd
    hpad₁ hne₁) ?_
  rintro k₃ m₃ ⟨oA₁, oB₁, uu₁, oU₁, uc₁, ok₁, huc₁, l8₃, pre₃, -, acc₃, -, F₃, hk₃⟩
  have on₁ := batch36Ok_hu_cum ok₁
  have sl₁ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
    ok₁.huOff on₁
  have rb₁ := runsBefore_pieceRows74 hv p oU₁
  have len₁ := L.pieceRows74_length p oU₁
  have cap₁ := cap_two36 ok₁.huCanon ok₁.huCanon

  refine MemSpec.bind (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len₁ l8₃ acc₃
    (by rw [rb₁]; omega)) ?_
  rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
  rw [rb₁] at acc₄ hk₄
  have pre₄ := batchPre36_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (dBatch36_spec hcg hbfs pre₄ acc₄ (by omega) hp hpP ht hgC hg₂ hΔ hd
    hpad₂ hne₂) ?_
  rintro k₅ m₅ ⟨oA₂, oB₂, uu₂, oU₂, uc₂, ok₂, huc₂, l8₅, pre₅, bor₅, acc₅, -, F₅, hk₅⟩
  have on₂ := batch36Ok_hu_cum ok₂
  have sl₂ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂))
    ok₂.huOff on₂
  have rb₂ := runsBefore_pieceRows74 hv p oU₂
  have len₂ := L.pieceRows74_length p oU₂
  have cap₂ := cap_two36 ok₁.huCanon ok₂.huCanon

  refine MemSpec.bind (acc36Append_spec pre₅.cur.keep.static p pre₅.c178 len₂ l8₅ acc₅
    (by rw [rb₂]; omega)) ?_
  rintro k₆ m₆ ⟨acc₆, -, -, -, F₆, hk₆⟩
  rw [rb₂] at acc₆ hk₆
  have pre₆ := batchPre36_acc hbfs pre₅ (F₆.mono fun x h ↦ Or.inl h)
  have bor₆ := bor_acc bor₅ (F₆.mono fun x h ↦ Or.inl h)
  have acc₆' := acc₆.congr fun s hs ↦ accUpd36_two hv p ok₁.huOff on₁ ok₂.huOff on₂ hs

  refine MemSpec.mono (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆' (by omega)) ?_
  rintro k₇ m₇ ⟨list, acc₇, -, -, F₇, hk₇⟩
  have pre₇ := batchPre36_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have bor₇ := bor_acc bor₆ (F₇.mono fun x h ↦ Or.inr h)
  have gle := acc₇.2.1
  rw [sl₁, sl₂] at acc₇ gle
  rw [sl₁] at hk₄
  rw [sl₂] at hk₆
  refine ⟨crow, oA₁, oB₁, uu₁, oU₁, oA₂, oB₂, uu₂, oU₂, uc₁, uc₂, eqH, offH, pre₇, pre₇.l1,
    pre₇.stS, pre₇.cur.ready, pre₇.cur.draws, bor₇, ok₁, ok₂,
    pi36_dense_eq ctx L hv t Ps padS padD j u hpP hne₁ hpad₁,
    pi36_dense_eq ctx L hv t Ps padS padD j u hpP hne₂ hpad₂, huc₁, huc₂, on₁, on₂, acc₇,
    hBatch_disjoint36 ctx L ctx.Δ j ((t : ℕ) + 1) p (by simpa using hgg),
    by rw [pieceRows74_eq_glRows]; exact list, ?_, by omega⟩
  exact (((((((F₁.mono fun x h ↦ Or.inl h).trans
    (F₂.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₃.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₄.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₅.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₆.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₇.mono fun x h ↦ Or.inr (Or.inl (Or.inr h))))

public theorem hRoute36Calls_two_le {β : Type*} [DecidableEq β]
    (c : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ) (τ : ℕ)
    (H : Finset (Fin n)) (bat : Fin n → β) (π : β → Fin n ≃ Fin n) (oPrev oS oC : Fin n ≃ Fin n)
    {b₁ b₂ : β} (hb : b₁ ≠ b₂) (h₁ : b₁ ∈ H.image bat) (h₂ : b₂ ∈ H.image bat) :
    c (.cumulative (τ - 1)) H oPrev oPrev +
      (c (.cumulative (τ - 1)) (H.filter (bat · = b₁)) oPrev (π b₁) +
        c (.typed τ) (H.filter (bat · = b₁)) oS (π b₁) +
        c (.cumulative τ) (H.filter (bat · = b₁)) (π b₁) oC) +
      (c (.cumulative (τ - 1)) (H.filter (bat · = b₂)) oPrev (π b₂) +
        c (.typed τ) (H.filter (bat · = b₂)) oS (π b₂) +
        c (.cumulative τ) (H.filter (bat · = b₂)) (π b₂) oC) ≤
      hRoute36Calls c τ H bat π oPrev oS oC := by
  unfold hRoute36Calls
  have hs : ({b₁, b₂} : Finset β) ⊆ H.image bat :=
    Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 h₂)
  have := Finset.sum_le_sum_of_subset (f := fun b ↦
    c (.cumulative (τ - 1)) (H.filter (bat · = b)) oPrev (π b) +
      c (.typed τ) (H.filter (bat · = b)) oS (π b) +
      c (.cumulative τ) (H.filter (bat · = b)) (π b) oC) hs
  rw [Finset.sum_pair hb] at this
  omega

public theorem twoBatch36_ledger (cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) {g₁ g₂ : Fin L.G} (hgg : g₁ ≠ g₂)
    (hne₁ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)).Nonempty)
    (hne₂ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)).Nonempty) :
    conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j (prevType31 t)) +
      (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₁))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₁) u) (ordC33 ctx u j t)) +
      (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) +
        conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂)) (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) +
        conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g₂))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g₂) u) (ordC33 ctx u j t)) ≤
    hRoute36Calls (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta) ((t : ℕ) + 1)
      (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
      (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
      (ordS33 ctx u j t) (ordC33 ctx u j t) := by
  have mem : ∀ g : Fin L.G, (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
      some g ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ) := by
    rintro g ⟨v, hv⟩
    obtain ⟨h1, h2⟩ := (mem_hBatch ctx L ctx.Δ j _ p).1 hv
    exact Finset.mem_image.2 ⟨v, h1, h2⟩
  exact hRoute36Calls_two_le (fun f I so ta ↦ conv33Charge cg ctx L raw j p f I so ta)
    ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
    (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
    (ordS33 ctx u j t) (ordC33 ctx u j t) (by simpa using hgg) (mem g₁ hne₁) (mem g₂ hne₂)

end Two

section Mixed

variable {n : ℕ}

@[expose] public noncomputable def sCost36 (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (uc : Fin n → ℕ) : ℕ :=
  conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
    conv33Charge cg ctx L raw j p (.typed ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) +
    conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) (ordC33 ctx u j t) +
    3 * cv33SetCost + (∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1)) +
    36 * n + 144 * (L.piece p).card + 280

set_option maxHeartbeats 16000000 in

public theorem sBatch36_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {a : ℕ → List (ℕ × ℕ)} {cur : ℕ}
    (pre : BatchPre36 Ready ctx L raw padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card a cur) (cap : cur ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty) :
    MemSpec bt36Sparse m fun k m' ↦
      ∃ (oA oB uu oU : Fin n → List (ℕ × ℕ)) (uc : Fin n → ℕ),
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (pi36 ctx L ctx.Δ t Ps padS padD j none u) oA oB uu oU ∧
      (∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p oU) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t none m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card a cur ∧
      FrameOn (batch36Writes n) m m' ∧
      k ≤ sCost36 cg ctx L raw Ps padS padD u j t p uc := by
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  refine MemSpec.mono (batch36Sparse_spec (Ps := Ps) (padD := padD) hcg hbfs pre hp ht hΔ hne) ?_
  rintro k m' ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, F, hk⟩
  have acc' := acc.of_frame F (by omega) fun x l u h ↦
    (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
  refine ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre', bor, acc', F, ?_⟩
  unfold sCost36
  omega

@[expose] public def twoBatch36SD (bfs : Stmt) {σ : ℕ} (t : Fin σ) (gC g : ℕ) : Stmt :=
  .seq save36 (acc36Two bt36Sparse (dBatch36 bfs (symPar33 (.auxiliary t)) gC g))

set_option maxHeartbeats 64000000 in

public theorem twoBatch36SD_spec {cg : ℕ} (hcg : c31Const 450 300 ≤ cg)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {gC : ℕ} {g : Fin L.G} {m : Mem (wordWidth 96 n)}
    (pre : SavePre36 Ready ctx L raw padS u j t p crowP rowB m) (hp : p ∈ selected35 ctx L)
    (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hgC : 176 < gC ∧ gC < 185 ∧ gC ≠ 178 ∧ gC ≠ 182)
    (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n) (hd : depth33 ctx j < 2 ^ wordWidth 96 n)
    (hpad : padD j g u = [])
    (hne₀ : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty)
    (hne : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty) :
    MemSpec (twoBatch36SD bfs t gC g) m fun k m' ↦
      ∃ (crow oA₁ oB₁ uu₁ oU₁ oA₂ oB₂ uu₂ oU₂ : Fin n → List (ℕ × ℕ)) (uc₁ uc₂ : Fin n → ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      BatchPre36 Ready ctx L raw padS u j t p crow rowB m' ∧
      Ready n ctx m' ∧ DrawsAt33 ctx u m' ∧
      BatchOrderReady36 ctx L Ps padS padD u j t (some g) m' ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (pi36 ctx L ctx.Δ t Ps padS padD j none u) oA₁ oB₁ uu₁ oU₁ ∧
      Batch36Ok ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) oA₂ oB₂ uu₂ oU₂ ∧
      pi36 ctx L ctx.Δ t Ps padS padD j (some g) u = order33 ctx j (.auxiliary t)
        (denseSample36 L (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) hne u ctx.Δ).get ∧
      (∀ v ∈ L.piece p \ L.bd, uc₁ v ≤ 1000 * ((oA₁ v).length + (oB₁ v).length + 1)) ∧
      (∀ v ∈ L.piece p \ L.bd, uc₂ v ≤ 1000 * ((oA₂ v).length + (oB₂ v).length + 1)) ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
            (cumRows36 ctx L u j t p v).length +
          3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
            (cumRows36 ctx L u j t p v).length) ∧
      Disjoint (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none ∪
          hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)) (cumRows36 ctx L u j t p))) ∧
      FrameOn (twoBatch36Writes n gC) m m' ∧
      k ≤ (conv33Charge cg ctx L raw j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
        (30 * (L.piece p).card + 78) +
        sCost36 cg ctx L raw Ps padS padD u j t p uc₁ +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (3 + dCost36 cg T ctx L raw Ps padS padD u j t p g uc₂) +
        (50 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
          (cumRows36 ctx L u j t p v).length + 104 * (L.piece p).card + 80) +
        (50 * (∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
            (cumRows36 ctx L u j t p v).length +
          ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
            (cumRows36 ctx L u j t p v).length) + 101 * (L.piece p).card + 75) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have eSt : acc36Start n (L.piece p).card = acc36Base n + 1 + 2 * (L.piece p).card := rfl
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  unfold twoBatch36SD acc36Two
  refine MemSpec.bind (save36_spec hcg hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, -, eqH, -, pre₁, -, F₁, hk₁⟩
  refine MemSpec.bind (acc36Init_spec pre₁.cur.keep.static p pre₁.c178) ?_
  rintro k₂ m₂ ⟨acc₂, -, -, F₂, hk₂⟩
  have pre₂ := batchPre36_acc hbfs pre₁ (F₂.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (sBatch36_spec (Ps := Ps) (padD := padD) hcg hbfs pre₂ acc₂ (by omega) hp
    ht hΔ hne₀) ?_
  rintro k₃ m₃ ⟨oA₁, oB₁, uu₁, oU₁, uc₁, ok₁, huc₁, l8₃, pre₃, -, acc₃, F₃, hk₃⟩
  have on₁ := batch36Ok_hu_cum ok₁
  have sl₁ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none)
    ok₁.huOff on₁
  have rb₁ := runsBefore_pieceRows74 hv p oU₁
  have len₁ := L.pieceRows74_length p oU₁
  have cap₁ := cap_two36 ok₁.huCanon ok₁.huCanon
  refine MemSpec.bind (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len₁ l8₃ acc₃
    (by rw [rb₁]; omega)) ?_
  rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
  rw [rb₁] at acc₄ hk₄
  have pre₄ := batchPre36_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)

  refine MemSpec.bind (dBatch36_spec hcg hbfs pre₄ acc₄ (by omega) hp hpP ht hgC hg hΔ hd
    hpad hne) ?_
  rintro k₅ m₅ ⟨oA₂, oB₂, uu₂, oU₂, uc₂, ok₂, huc₂, l8₅, pre₅, bor₅, acc₅, -, F₅, hk₅⟩
  have on₂ := batch36Ok_hu_cum ok₂
  have sl₂ := sum_len_batch36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
    ok₂.huOff on₂
  have rb₂ := runsBefore_pieceRows74 hv p oU₂
  have len₂ := L.pieceRows74_length p oU₂
  have cap₂ := cap_two36 ok₁.huCanon ok₂.huCanon
  refine MemSpec.bind (acc36Append_spec pre₅.cur.keep.static p pre₅.c178 len₂ l8₅ acc₅
    (by rw [rb₂]; omega)) ?_
  rintro k₆ m₆ ⟨acc₆, -, -, -, F₆, hk₆⟩
  rw [rb₂] at acc₆ hk₆
  have pre₆ := batchPre36_acc hbfs pre₅ (F₆.mono fun x h ↦ Or.inl h)
  have bor₆ := bor_acc bor₅ (F₆.mono fun x h ↦ Or.inl h)
  have acc₆' := acc₆.congr fun s hs ↦ accUpd36_two hv p ok₁.huOff on₁ ok₂.huOff on₂ hs
  refine MemSpec.mono (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆' (by omega)) ?_
  rintro k₇ m₇ ⟨list, acc₇, -, -, F₇, hk₇⟩
  have pre₇ := batchPre36_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have bor₇ := bor_acc bor₆ (F₇.mono fun x h ↦ Or.inr h)
  have gle := acc₇.2.1
  rw [sl₁, sl₂] at acc₇ gle
  rw [sl₁] at hk₄
  rw [sl₂] at hk₆
  refine ⟨crow, oA₁, oB₁, uu₁, oU₁, oA₂, oB₂, uu₂, oU₂, uc₁, uc₂, eqH, pre₇, pre₇.cur.ready,
    pre₇.cur.draws, bor₇, ok₁, ok₂, pi36_dense_eq ctx L hv t Ps padS padD j u hpP hne hpad,
    huc₁, huc₂, acc₇, hBatch_disjoint36 ctx L ctx.Δ j ((t : ℕ) + 1) p (by simp),
    by rw [pieceRows74_eq_glRows]; exact list, ?_, by omega⟩
  exact (((((((F₁.mono fun x h ↦ Or.inl h).trans
    (F₂.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₃.mono fun x h ↦ Or.inr (Or.inr (Or.inr h)))).trans
    (F₄.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₅.mono fun x h ↦ h.elim (fun h ↦ Or.inr (Or.inr (Or.inl h)))
      (fun h ↦ Or.inr (Or.inr (Or.inr h))))).trans
    (F₆.mono fun x h ↦ Or.inr (Or.inl (Or.inl h)))).trans
    (F₇.mono fun x h ↦ Or.inr (Or.inl (Or.inr h))))

end Mixed

end BeyondImp036TwoBatch

#print axioms BeyondImp036TwoBatch.runsOk31_unique
#print axioms BeyondImp036TwoBatch.canonRow36_eq
#print axioms BeyondImp036TwoBatch.batch36Ok_hu_cum
#print axioms BeyondImp036TwoBatch.sum_len_batch36
#print axioms BeyondImp036TwoBatch.sum_len_le36
#print axioms BeyondImp036TwoBatch.hBatch_disjoint36
#print axioms BeyondImp036TwoBatch.pi36_dense_eq
#print axioms BeyondImp036TwoBatch.savePre36_of_ty35
#print axioms BeyondImp036TwoBatch.save36_spec
#print axioms BeyondImp036TwoBatch.cur36_cell_frame
#print axioms BeyondImp036TwoBatch.batchPre36_cell
#print axioms BeyondImp036TwoBatch.grp_lt_n
#print axioms BeyondImp036TwoBatch.dBatch36_spec
#print axioms BeyondImp036TwoBatch.batchPre36_acc
#print axioms BeyondImp036TwoBatch.bor_acc
#print axioms BeyondImp036TwoBatch.twoBatch36Writes_off
#print axioms BeyondImp036TwoBatch.cap_two36
#print axioms BeyondImp036TwoBatch.posRow36_restr_empty
#print axioms BeyondImp036TwoBatch.twoBatch36_mid_spec
#print axioms BeyondImp036TwoBatch.twoBatch36_spec
#print axioms BeyondImp036TwoBatch.hRoute36Calls_two_le
#print axioms BeyondImp036TwoBatch.twoBatch36_ledger
#print axioms BeyondImp036TwoBatch.sBatch36_spec
#print axioms BeyondImp036TwoBatch.twoBatch36SD_spec
