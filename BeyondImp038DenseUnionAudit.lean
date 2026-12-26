module

public import BeyondImp038ReqPrepAudit
public import BeyondImp038CallSetupAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DenseUnion

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp037Call
  BeyondImp037Batch BeyondImp037TwoBatch BeyondImp037Loop BeyondImp037ConvMath BeyondImp037Decode
  BeyondImp037Level BeyondImp037ConvReloc
  BeyondImp038Trie BeyondImp038PersistentOr BeyondImp038Dict BeyondImp038Arena
  BeyondImp038NsLayout BeyondImp038DenseOp BeyondImp038OpMachine
  BeyondImp038DenseTree BeyondImp038DenseColumns BeyondImp038PotentialBridge
  BeyondImp038Capacity BeyondImp038DenseCharge BeyondImp038DenseRows BeyondImp038DenseCallSpec
  BeyondImp038SrcMachine BeyondImp038OrMachine BeyondImp038DescMachine BeyondImp038TaggedDesc
  BeyondImp038EventStream BeyondImp038Dyn BeyondImp038DynOp BeyondImp038CallSetup
  BeyondImp038EventBuild BeyondImp038SlotOut BeyondImp038ReqPrep BeyondImp038DescSetup

variable {n : ℕ}

@[expose] public def DuW38 (n a : ℕ) : Prop :=
  a < 176 ∨ a = 185 ∨ a = 186 ∨ (256 ≤ a ∧ a < seg n) ∨ (11 * seg n ≤ a ∧ a < 12 * seg n) ∨
    (21 * seg n ≤ a ∧ a < 22 * seg n) ∨ (37 * seg n ≤ a ∧ a < 39 * seg n)

set_option maxHeartbeats 1000000 in

public theorem cur37_frame38
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → DuW38 n a) : Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have e33 : segBase n 33 = 33 * seg n := rfl
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := fun a w ↦ hW a w
  have st' : Static74 m' ctx L := static_frame38 c.keep.static F fun i h ↦ by
    have := off i h; unfold DuW38 at this; omega
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ W a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := off a w
    unfold DuW38 at this
    omega
  refine ⟨?_, keep37_of_off c.keep F st' (fun a l u w ↦ by have := off a w; unfold DuW38 at this; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := off a w; unfold DuW38 at this; omega)
      (fun a l u w ↦ by have := off a w; unfold DuW38 at this; omega),
    fun t ht ↦ ?_, c.draws.of_frame F fun a l u w ↦ by
      have := off a w; unfold DuW38 at this; omega⟩
  · have off' : ∀ a, (192 ≤ a ∧ a < 256) ∨ (seg n ≤ a ∧ a < 5 * seg n) → ¬ W a :=
      fun a ha w ↦ by have := off a w; unfold DuW38 at this; omega
    refine hbfs.ready_frame ctx m m' c.ready (F.same fun i l u ↦ off' i ?_)
      (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_) (F.same fun i l u ↦ off' i ?_)
    all_goals (try simp only [low74Dir, cstackBase] at l u)
    all_goals omega
  · have := t.isLt
    obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
    exact orderWords31_of_frame (by omega) (c.sparse t ht) F fun a l u ↦ slotOff _ a (by omega) l u

public theorem batchPre37_frame38
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre37 Ready ctx L padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → DuW38 n a) :
    BatchPre37 Ready ctx L padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have LF := lay36_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e' : lay31OrdSlot n slot33StageDst = 29 * seg n + 4 * n := by
    rw [e]; unfold slot33StageDst; ring
  refine h.frame F (cur37_frame38 hbfs h.cur F hW)
    (fun a w ↦ by have := hW a w; unfold DuW38 at this; omega)
    (fun a l u w ↦ by have := hW a w; unfold DuW38 at this; omega)
    (fun a l u w ↦ by have := hW a w; unfold DuW38 at this; omega)
    (fun a l u w ↦ by have := hW a w; unfold DuW38 at this; omega)

public theorem batchWords36_frame38 {L : StaticData74 n} {p : Fin L.count} {I : Finset (Fin n)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (h : BatchWords36 L p I m) (F : FrameOn W m m')
    (hW : ∀ a, W a → DuW38 n a) : BatchWords36 L p I m' := fun i hi ↦ by
  have LF := lay36_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have big := (seg38_facts n).2.2.2.1
  have := i.isLt
  refine holds_frame F (h i hi) (by omega) fun w ↦ ?_
  have := hW _ w
  unfold DuW38 at this
  omega

public theorem cacheFamilyOK38_frame_ns {ctx : Section74Context n} {L : StaticData74 n}
    {F : CacheFamily38} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : CacheFamilyOK38 ctx L F m) (Fr : FrameOn W m m')
    (hW : ∀ a, W a → a < segBase n arenaSeg38 ∨ InHeader38 n a ∨ InWs38 n a) :
    CacheFamilyOK38 ctx L F m' := by
  refine ⟨h.n32, h.sig, h.grp, h.ghost, fun t g hd ↦ ?_⟩
  obtain ⟨ht, hg⟩ := h.idx t g
  refine nsPhys38_frame h.n32 ht hg (h.phys t g hd) Fr fun a ha hw ↦ ?_
  obtain ⟨lo, -, -, nh, nw, -⟩ := inNs38_arena h.n32 ht hg ha
  rcases hW a hw with h1 | h1 | h1
  · omega
  · exact nh h1
  · exact nw h1

public theorem adjChg38_flatten_length (H : ℕ) :
    ∀ l : List (ℕ → Bool), (adjChg38 H l).flatten.length = hamAll H l
  | [] => rfl
  | [_] => rfl
  | v :: w :: rest => by
    simp only [adjChg38, hamAll, List.flatten_cons, List.length_append,
      adjChg38_flatten_length H (w :: rest)]

public theorem realEntries38_mono {rows : List (Fin n)} {s s' : PState} (h : Ext s s') :
    realEntries38 rows s ≤ realEntries38 rows s' := by
  unfold realEntries38
  exact (h.cache.filter _).length_le

public theorem groupRows_len_le38 (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G) :
    (groupRows L p g).length ≤ n :=
  (length_le_of_rowsOk (groupRows_ok L) p g).trans
    ((Finset.card_le_univ _).trans (by simp))

public theorem Lt_gR38 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) {H : ℕ}
    (hm : (groupRows L p g).length ≤ 2 ^ H) :
    Lt (gR38 ctx L u j t p g) (groupRows L p g).length
        (List.range (pieceGround74 ctx L p).card) = denseLU38 ctx L u j t p g := by
  rw [← glTot_targetRuns37 (fun i ↦ (gR38_canon ctx L u j t p g i).1) hm]
  have e : glTot (targetRuns (gR38 ctx L u j t p g) H (List.range (pieceGround74 ctx L p).card))
      (groupRows L p g).length =
      ((tRows (gR38 ctx L u j t p g) H (List.range (pieceGround74 ctx L p).card)
        (groupRows L p g).length).map List.length).sum := by
    unfold glTot tRows
    rw [List.map_map]
    rfl
  rw [e, tRows_gR38 ctx L u j t p g hm]
  have e2 := grpSrc38_sum L p g (cumRows36 ctx L u j t p)
  unfold grpSrc38 at e2
  rw [e2]
  exact denseLU38_eq_length ctx L u j t p g _ fun v _ ↦ cumRows36_runsOk38 v

public theorem LU38_prep (hn : 32 ≤ n) {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {g : Fin L.G}
    {crow rowB : Fin n → List (ℕ × ℕ)} (src : DenseSources38 ctx L u j t p crow rowB)
    {st : PState} (good : Good (nsCalls38 ctx L t p g) st) :
    LU38 (prepReq38 ctx L u j t p g crow rowB).H
        (ucols38 (prepReq38 ctx L u j t p g crow rowB) (semA38 ctx L u j t p g)
          (semB38 ctx L u j t p g)) = denseLU38 ctx L u j t p g := by
  obtain ⟨hok, hP⟩ := preparedReq38_semantic (g := g) hn src
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrows, -⟩ := denseOp38_spec _ _ _ st hok hP good
  have e1 := hamAll_sentinel_eq_two_LU38 (prepReq38 ctx L u j t p g crow rowB).H
    (ucols38 (prepReq38 ctx L u j t p g crow rowB) (semA38 ctx L u j t p g)
      (semB38 ctx L u j t p g))
  rw [← adjChg38_flatten_length, ← hrows, ← tc38_length, prepReq38_targetEvents hn src good] at e1
  have hm : (groupRows L p g).length ≤ 2 ^ nsH38 n := by
    have := groupRows_len_le38 L p g
    have := (zz38_facts hn).2.2.1
    unfold zz38 at this
    unfold nsH38
    omega
  rw [targetEvents_length (fun i ↦ (gR38_canon ctx L u j t p g i).1)
    (fun i hi ↦ gR38_pad ctx L u j t p g hi) hm, Lt_gR38 ctx L u j t p g hm] at e1
  omega

public theorem evLen_le38 {L : StaticData74 n} {p : Fin L.count} {g : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {ord : Fin n ≃ Fin n} {gr : Finset (Fin n)}
    {X : Fin n → Set (Fin n)} (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 ord gr (X v) (row v)) :
    (evOfRuns38 (grpSrc38 L p g row)).length ≤ n * (n + 1) := by
  rw [evOfRuns38_length, grpSrc38_sum]
  have hgr : gr.card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have each : ∀ v ∈ groupSites L p g, (row v).length ≤ (n + 1) / 2 := fun v hv ↦ by
    have hm := mem_groupSites.1 hv
    have ok := h v (by rw [Finset.mem_sdiff]; exact ⟨by simp [StaticData74.piece, hm.1], hm.2.1⟩)
    have := canonicalRuns_length_le ok.1 ok.2.1
    omega
  have hc : (groupSites L p g).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  calc 2 * ∑ v ∈ groupSites L p g, (row v).length
      ≤ 2 * ∑ _v ∈ groupSites L p g, (n + 1) / 2 := Nat.mul_le_mul_left _ (Finset.sum_le_sum each)
    _ = 2 * ((groupSites L p g).card * ((n + 1) / 2)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (n * ((n + 1) / 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ ≤ n * (n + 1) := by
      have : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le _ _
      calc 2 * (n * ((n + 1) / 2)) = n * (2 * ((n + 1) / 2)) := by ring
        _ ≤ n * (n + 1) := Nat.mul_le_mul_left _ this

public theorem evBoth_le38 (hn : 32 ≤ n) {ctx : Section74Context n} {L : StaticData74 n}
    {u : Draws33 ctx} {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} (g : Fin L.G)
    {crow rowB : Fin n → List (ℕ × ℕ)} (src : DenseSources38 ctx L u j t p crow rowB) :
    (evOfRuns38 (grpSrc38 L p g crow)).length + (evOfRuns38 (grpSrc38 L p g rowB)).length ≤
      4 * zz38 n ^ 2 := by
  have a := evLen_le38 (g := g) src.1
  have b := evLen_le38 (g := g) src.2
  have nz := (zz38_facts hn).2.2.1
  have : n * (n + 1) ≤ zz38 n * zz38 n := Nat.mul_le_mul (by omega) (by omega)
  have e : zz38 n ^ 2 = zz38 n * zz38 n := by ring
  omega

public theorem tailCost38 {ℓ n N mr LA LB LU SI Pc op Kp P Φ Φ' c1 c2 c5 c6 : ℕ}
    (h1 : c1 ≤ 24 * ℓ + 1090)
    (h2 : c2 ≤ 2 * (op + 4 + (46 * (N + 1) + 23 * (2 * LU) + 15)))
    (h5 : c5 ≤ (20 * (2 * LU) + 23) * (4 * ℓ) + 186 * (2 * LU) + 41 + (78 * LU + 3) +
      (64 * (mr + 1 + 2 * LU) + 3))
    (h6 : c6 ≤ 50 * SI + 250 * Pc + 223) (hSI : SI ≤ LU) (hPc : Pc ≤ n) (hmr : mr ≤ n)
    (hN : N ≤ n)
    (hop : op + Kp * (2 * Φ) ≤ 500000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) + Kp * (2 * Φ'))
    (hP : 4 * Kp ≤ P) (hΦ : Φ ≤ Φ') :
    c1 + (c2 + (162 + (4 + (4 + (c5 + c6))))) + P * Φ ≤
      1004000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) + P * Φ' := by
  set E := (ℓ + 1) ^ 2 with hE
  set s := 1 + n + LA + LB + LU with hs
  have E1 : ℓ + 1 ≤ E := by rw [hE]; nlinarith
  have X1 : E ≤ E * s := Nat.le_mul_of_pos_right _ (by omega)
  have X2 : s ≤ E * s := Nat.le_mul_of_pos_left _ (by omega)
  have XA : ℓ * LU ≤ E * s := Nat.mul_le_mul (by omega) (by omega)
  have e5 : (20 * (2 * LU) + 23) * (4 * ℓ) = 160 * (ℓ * LU) + 92 * ℓ := by ring
  have eP : P * Φ = 4 * Kp * Φ + (P - 4 * Kp) * Φ := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hP]
  have eP' : P * Φ' = 4 * Kp * Φ' + (P - 4 * Kp) * Φ' := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hP]
  have mΦ : (P - 4 * Kp) * Φ ≤ (P - 4 * Kp) * Φ' := Nat.mul_le_mul_left _ hΦ
  have k1 : Kp * (2 * Φ) = 2 * (Kp * Φ) := by ring
  have k2 : Kp * (2 * Φ') = 2 * (Kp * Φ') := by ring
  have k3 : 4 * Kp * Φ = 4 * (Kp * Φ) := by ring
  have k4 : 4 * Kp * Φ' = 4 * (Kp * Φ') := by ring
  have b1 : 500000 * E * s = 500000 * (E * s) := by ring
  have b2 : 1004000 * E * s = 1004000 * (E * s) := by ring
  rw [e5] at h5
  rw [k1, k2, b1] at hop
  rw [eP, eP', k3, k4, b2]
  generalize E * s = X at *
  generalize ℓ * LU = A at *
  generalize Kp * Φ = u at *
  generalize Kp * Φ' = u' at *
  generalize (P - 4 * Kp) * Φ = v at *
  generalize (P - 4 * Kp) * Φ' = v' at *
  omega

local macro "hread" : tactic => `(tactic| first
  | assumption
  | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_eq', Nat.add_zero,
      Nat.add_sub_cancel]) <;> first | rfl | assumption))

local macro "cread" : tactic => `(tactic| (simp only [callC38, Nat.reduceAdd]; hread))

@[expose] public def denseTail38 : Stmt :=
  .seq opDescFill38 (.seq (denseOpS38Dyn callD38) (.seq rgCtlSetup38 (.seq (copyWordCell 668 4)
    (.seq (copyWordCell 505 5) (.seq (regroup37 callC38) slotOut38)))))

public theorem denseTail38_realFree : denseTail38.RealFree = true := rfl

@[expose] public def TailW38 (n t g a : ℕ) : Prop :=
  a < 146 ∨ (512 ≤ a ∧ a < 673) ∨ InNs38 n t g a ∨ InHeader38 n a ∨
    (slotBase74 n 8 ≤ a ∧ a < slotBase74 n 9)

@[expose] public def PostW38 (n a : ℕ) : Prop :=
  a < 60 ∨ (640 ≤ a ∧ a < 673) ∨ InHeader38 n a ∨ (slotBase74 n 8 ≤ a ∧ a < slotBase74 n 9)

public theorem stride_le_seg38 (hn : 32 ≤ n) : stride38 n ≤ seg n := by
  obtain ⟨z, -, -, hs, -⟩ := zz38_facts hn
  rw [hs]; unfold stride38
  exact Nat.pow_le_pow_right (by omega) (by norm_num)

public theorem tailW38_sub (hn : 32 ≤ n) {t g a : ℕ} (ht : t < 36) (hg : g < zz38 n)
    (h : TailW38 n t g a) : DuW38 n a ∧ denseUnionWrites38 n t g a := by
  have S := acc36_lay n
  obtain ⟨e37, e38, -, -, s256⟩ := seg38_facts n
  have sb := seg_big38 n
  have st := stride_le_seg38 hn
  unfold TailW38 at h
  rcases h with h | h | h | h | h
  · exact ⟨Or.inl (by omega), scratch38_in_frame (Or.inl (by omega))⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))),
      scratch38_in_frame (Or.inr ⟨by omega, by omega⟩)⟩
  · have := inNs38_arena hn ht hg h
    exact ⟨by unfold DuW38; omega, Or.inr (Or.inl h)⟩
  · refine ⟨?_, Or.inr (Or.inr (Or.inl h))⟩
    unfold InHeader38 at h; unfold DuW38; omega
  · refine ⟨by unfold DuW38; omega, slW38_dense (Or.inr h)⟩

public structure TailPre38 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow rowB : Fin n → List (ℕ × ℕ))
    (g : Fin L.G) (F : CacheFamily38) (EA EB OA OB OU : ℕ) (m : Mem (wordWidth 96 n)) :
    Prop where
  pre : BatchPre37 Ready ctx L padS u j t p crow rowB m
  src : DenseSources38 ctx L u j t p crow rowB
  c181 : Holds m 181 g
  hg : DenseGrp L ctx.Δ g
  own : g ∈ q5PieceGroups L p
  words : BatchWords36 L p (hB38 ctx L j t p g) m
  cache : CacheFamilyOK38 ctx L F m
  calls : (F t g).a ≤ 5 * zz38 n
  w120 : Holds m 120 n
  w121 : Holds m 121 t
  w122 : Holds m 122 g
  w496 : Holds m 496 (nsH38 n)
  w497 : Holds m 497 (pieceGround74 ctx L p).card
  w498 : Holds m 498 EA
  w499 : Holds m 499 (evOfRuns38 (grpSrc38 L p g crow)).length
  w500 : Holds m 500 EB
  w501 : Holds m 501 (evOfRuns38 (grpSrc38 L p g rowB)).length
  w502 : Holds m 502 OA
  w503 : Holds m 503 OB
  w504 : Holds m 504 OU
  w505 : Holds m 505 (groupRows L p g).length
  eA : EvArr m EA (evOfRuns38 (grpSrc38 L p g crow))
  eB : EvArr m EB (evOfRuns38 (grpSrc38 L p g rowB))
  oA : OrdArr m OA (prepReq38 ctx L u j t p g crow rowB).ordA
  oB : OrdArr m OB (prepReq38 ctx L u j t p g crow rowB).ordB
  oU : OrdArr m OU (prepReq38 ctx L u j t p g crow rowB).ordU
  lA : InWsR38 n EA (2 * (evOfRuns38 (grpSrc38 L p g crow)).length)
  lB : InWsR38 n EB (2 * (evOfRuns38 (grpSrc38 L p g rowB)).length)
  lOA : InWsR38 n OA (pieceGround74 ctx L p).card
  lOB : InWsR38 n OB (pieceGround74 ctx L p).card
  lOU : InWsR38 n OU (pieceGround74 ctx L p).card

public theorem evArr_frame38 {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} {E : ℕ}
    {ev : List (ℕ × ℕ)} (h : EvArr m E ev) (f : FrameOn W m m')
    (fit : E + 2 * ev.length < 2 ^ wordWidth 96 n)
    (off : ∀ k < 2 * ev.length, ¬ W (E + k)) : EvArr m' E ev := fun i hi ↦
  ⟨holds_frame f (h i hi).1 (by omega) (off _ (by omega)),
    holds_frame f (h i hi).2 (by omega) (by have := off (2 * i + 1) (by omega); rwa [← Nat.add_assoc] at this)⟩

set_option maxHeartbeats 16000000 in

public theorem denseTail38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {EA EB OA OB OU : ℕ} {m : Mem (wordWidth 96 n)}
    (h : TailPre38 Ready ctx L padS u j t p crow rowB g F EA EB OA OB OU m) :
    MemSpec denseTail38 m fun k m' ↦ ∃ F' : CacheFamily38,
      CacheFamilyExt38 F F' t g ∧ CacheFamilyOK38 ctx L F' m' ∧
      OtherNamespacesUnchanged38 F F' t g ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hB38 ctx L j t p g) (cumRows36 ctx L u j t p))) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      Holds m' 181 g ∧
      FrameOn (TailW38 n t g) m m' ∧ FrameOn (denseUnionWrites38 n t g) m m' ∧
      k + potCoef38 62640 1 n * nsPot38 L p g (F t g).st ≤
        denseBase38 1004000 ctx L u j t p g + potCoef38 62640 1 n * nsPot38 L p g (F' t g).st := by

  have c := h.cache
  have hn := c.n32
  obtain ⟨ht, hg⟩ := c.idx t g
  have gh := c.ghost t g h.hg
  have ph := c.phys t g h.hg
  have hb := (nsHyp38_sat hn).1
  have hv := h.pre.cur.keep.static.valid
  obtain ⟨z64, lz, nz, eseg, ew, e2w⟩ := zz38_facts hn
  obtain ⟨e37, e38, e39, big, s256⟩ := seg38_facts n
  have S8 := acc36_lay n
  have sb := seg_big38 n
  have str := stride_le_seg38 hn
  have hNn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hN : (pieceGround74 ctx L p).card ≤ zz38 n := by omega
  have hmrn := groupRows_len_le38 L p g
  have hZ : 2 ^ nsH38 n = zz38 n := rfl
  have hmZ : (groupRows L p g).length ≤ 2 ^ nsH38 n := by rw [hZ]; omega
  obtain ⟨hok, hP⟩ := preparedReq38_semantic (g := g) hn h.src
  have good := gh.good p h.own
  have hE := evBoth_le38 hn g h.src
  have hQ := (denseOp38_cumulative38 hn (q := prepReq38 ctx L u j t p g crow rowB) hN le_rfl hE
    hok hP good gh.life h.calls).1
  have evA := evA38_spec ctx hn g h.src
  have evB := evB38_spec ctx hn g h.src
  have eT := prepReq38_targetEvents (g := g) hn h.src good
  have eLU := LU38_prep (g := g) hn h.src good
  have hR : ∀ i, CanonicalRuns (gR38 ctx L u j t p g i) := fun i ↦ (gR38_canon ctx L u j t p g i).1
  have hpad : ∀ i, (groupRows L p g).length ≤ i → gR38 ctx L u j t p g i = [] :=
    fun i hi ↦ gR38_pad ctx L u j t p g hi
  have hK2 := targetEvents_length hR hpad hmZ (List.range (pieceGround74 ctx L p).card)
  have hLt := Lt_gR38 ctx L u j t p g hmZ
  have lOA : (prepReq38 ctx L u j t p g crow rowB).ordA.length = (pieceGround74 ctx L p).card := by
    exact hok.permA.length_eq.trans List.length_range
  have lOB : (prepReq38 ctx L u j t p g crow rowB).ordB.length = (pieceGround74 ctx L p).card := by
    exact hok.permB.length_eq.trans List.length_range
  have lOU : (prepReq38 ctx L u j t p g crow rowB).ordU.length = (pieceGround74 ctx L p).card := by
    exact hok.permU.length_eq.trans List.length_range
  have wA := h.lA; have wB := h.lB; have wOA := h.lOA; have wOB := h.lOB; have wOU := h.lOU
  unfold InWsR38 wsBase38 at wA wB wOA wOB wOU

  unfold denseTail38
  refine MemSpec.bind (opDescFill38_spec hn (H := nsH38 n) le_rfl h.w120 h.w121 h.w122 h.w496
    h.w497 h.w498 h.w499 h.w500 h.w501 h.w502 h.w503 h.w504) ?_
  rintro c1 m1 ⟨desc1, o1, hc1⟩
  have ph1 := nsPhys38_frame hn ht hg ph o1 fun a ha hw ↦ by
    have := inNs38_arena hn ht hg ha; unfold SetupWin38 at hw; omega
  have mem1 : OpMem38 m1 n t g (prepReq38 ctx L u j t p g crow rowB) EA EB OA OB OU :=
    ⟨evArr_frame38 (ev := evOfRuns38 (grpSrc38 L p g crow)) h.eA o1 (by omega) fun k hk ↦ by unfold SetupWin38; omega,
     evArr_frame38 (ev := evOfRuns38 (grpSrc38 L p g rowB)) h.eB o1 (by omega) fun k hk ↦ by unfold SetupWin38; omega,
     ordArr_frame38 h.oA o1 (by omega) fun k hk ↦ by unfold SetupWin38; omega,
     ordArr_frame38 h.oB o1 (by omega) fun k hk ↦ by unfold SetupWin38; omega,
     ordArr_frame38 h.oU o1 (by omega) fun k hk ↦ by unfold SetupWin38; omega, ph1.2⟩
  have inp : OpInS38 n (prepReq38 ctx L u j t p g crow rowB) EA EB OA OB OU :=
    opInS38_of hn hN le_rfl ⟨⟨h.lA, h.lB, h.lOA, h.lOB, h.lOU, evA.1, evB.1,
      fun e he ↦ ⟨(evA.2.1 e he).1, (evA.2.1 e he).2.1⟩,
      fun e he ↦ ⟨(evB.2.1 e he).1, (evB.2.1 e he).2.1⟩, opIn38_fit38 hn hN le_rfl⟩,
      opHeaderFit38 hn hN le_rfl⟩

  refine MemSpec.bind (denseOpS38Dyn_spec hn ht hg hb le_rfl inp hok hP good mem1 ph1.1 gh.bud hQ
    (callD38_low n) desc1) ?_
  rintro c2 m2 ⟨cD', cC', -, -, cur, -, -, hcap, hs, rep2, -, bud2, vZ2, o2, desc2, hc2⟩

  rw [eT] at hs
  have el : (targetEvents (gR38 ctx L u j t p g) (nsH38 n)
      (List.range (pieceGround74 ctx L p).card)).length =
      (denseOp38 (prepReq38 ctx L u j t p g crow rowB) (F t g).st).rows.flatten.length := by
    rw [← eT, tc38_length]
  rw [← el] at cur hcap hc2
  rw [hK2, hLt] at cur hcap hc2
  have m505 : Holds m2 505 (groupRows L p g).length :=
    holds_frame o2 (holds_frame o1 h.w505 (by omega) (by unfold SetupWin38; omega)) (by omega)
      (by
        rintro (h' | h')
        · unfold InNs38 nsBase38 at h'; omega
        · unfold InHeader38 at h'; omega)
  have Hw : nsH38 n < wordWidth 96 n := by have := ell38 hn; unfold nsH38; rw [ew]; omega
  have H2 : 2 ^ nsH38 n < 2 ^ wordWidth 96 n := Nat.pow_lt_pow_right (by norm_num) Hw
  have cells : 1024 ≤ 2 ^ wordWidth 96 n := by omega
  have hcapZ : 2 * denseLU38 ctx L u j t p g ≤ ((pieceGround74 ctx L p).card + 1) * zz38 n := by
    rw [← hZ]; exact hcap
  have Kw : 2 * denseLU38 ctx L u j t p g < 2 ^ wordWidth 96 n := by
    have : ((pieceGround74 ctx L p).card + 1) * zz38 n ≤ (zz38 n + 1) * zz38 n :=
      Nat.mul_le_mul_right _ (by omega)
    have : (zz38 n + 1) * zz38 n < 2 ^ wordWidth 96 n := by
      rw [e2w]
      have e : (zz38 n + 1) * zz38 n = zz38 n ^ 2 + zz38 n := by ring
      have : zz38 n ^ 2 + zz38 n < zz38 n ^ 3 := by
        have : zz38 n ^ 3 = zz38 n * zz38 n ^ 2 := by ring
        have : 3 * zz38 n ^ 2 ≤ zz38 n * zz38 n ^ 2 := Nat.mul_le_mul_right _ (by omega)
        have : zz38 n ≤ zz38 n ^ 2 := Nat.le_self_pow (by norm_num) _
        have : 0 < zz38 n ^ 2 := by positivity
        omega
      have : zz38 n ^ 3 ≤ zz38 n ^ 96 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    omega

  refine MemSpec.bind (rgCtlSetup38_spec desc2 cur m505 Kw Hw H2 cells) ?_
  rintro c3 m3 ⟨s0, s1, s2, s3, s4, s5, s6, s7, p0, p1, p2, p3, q0, q1, q2, q3, q4, q5, q6, o3,
    rfl⟩
  have eNq : (prepReq38 ctx L u j t p g crow rowB).N = (pieceGround74 ctx L p).card := rfl
  have eHq : (prepReq38 ctx L u j t p g crow rowB).H = nsH38 n := rfl
  simp only [eNq, eHq] at s2 s3 s4 s5 s6 s7 p1 p2 p3 q4 q5 hs hcap hc2
  set N := (pieceGround74 ctx L p).card with hNdef
  set mr := (groupRows L p g).length with hmrdef
  set Sout := rgSout38 n N (nsH38 n) with hSout
  have hfit := rgHeaderFit38 hn hN (le_refl (nsH38 n))
  have hZ' : 2 ^ nsH38 n = zz38 n := rfl
  have hcapH : 2 * denseLU38 ctx L u j t p g ≤ (N + 1) * 2 ^ nsH38 n := hcap
  have hS37 : 37 * seg n ≤ Sout := by
    rw [hSout]; unfold rgSout38 rgOut38 rgB38 rgA38 opX38 opOB38 opB38 opO38; rw [e37]; omega

  have o23 : Only (fun a ↦ a = 4 ∨ a = 5 ∨ (640 ≤ a ∧ a < 673)) m2 m3 :=
    o3.mono fun a ha ↦ Or.inr (Or.inr ha)
  have m505' : Holds m3 505 mr := holds_frame o3 m505 (by omega) (by omega)

  mstep copyWordCell_spec q5
  mstep copyWordCell_spec (show Holds _ 505 mr by hread)
  have o25 := (o23.upd (v := .word (BitVec.ofNat _ Sout)) (Or.inl rfl) (by omega)).upd
    (v := .word (BitVec.ofNat _ mr)) (Or.inr (Or.inl rfl)) (by omega)

  have hK : (targetEvents (gR38 ctx L u j t p g) (nsH38 n) (List.range N)).length ≤
      (N + 1) * 2 ^ nsH38 n := by rw [hK2, hLt]; exact hcapH
  have hLle : Lt (gR38 ctx L u j t p g) mr (List.range N) ≤ (N + 1) * 2 ^ nsH38 n := by
    rw [hLt]; omega
  have lay := rgLay38 hn hN (le_refl (nsH38 n)) (callC38_low n N) hK hmZ hLle
  obtain ⟨keys, digits⟩ := rgKeys38 hn hN (mr := mr)
    (K := (targetEvents (gR38 ctx L u j t p g) (nsH38 n) (List.range N)).length)
    (by rw [← hZ']; exact hmZ) (by rw [← hZ']; exact hK)
  have evIn : Stream37 (cellUpdate (cellUpdate m3 4 (.word (BitVec.ofNat _ Sout))) 5
      (.word (BitVec.ofNat _ mr))) (opO38 n N) (opOB38 n N (nsH38 n))
      (targetEvents (gR38 ctx L u j t p g) (nsH38 n) (List.range N)) := fun i hi ↦ by
    obtain ⟨e1, e2⟩ := hs i hi
    have hi' : i < (N + 1) * 2 ^ nsH38 n := lt_of_lt_of_le hi hK
    unfold opOB38 opB38 opO38 at e2 ⊢
    unfold opO38 at e1
    rw [e37] at e1 e2 ⊢
    refine ⟨(o25 _ (by omega) (by omega)).trans e1, (o25 _ (by omega) (by omega)).trans e2⟩
  have p0' : Holds (cellUpdate (cellUpdate m3 4 (.word (BitVec.ofNat _ Sout))) 5
      (.word (BitVec.ofNat _ mr))) 654 (Lt (gR38 ctx L u j t p g) mr (List.range N)) := by
    have : 2 * denseLU38 ctx L u j t p g / 2 = Lt (gR38 ctx L u j t p g) mr (List.range N) := by
      rw [hLt]; omega
    rw [this] at p0
    hread
  rw [← hLt, ← hK2] at s0 q3 q4
  refine MemSpec.bind (regroup37_spec (R := gR38 ctx L u j t p g) (H := nsH38 n) (mr := mr)
    (μ := List.range N) hR hpad hmZ lay digits keys (by simp; omega) evIn (by cread) (by cread)
    (by cread) (by cread) (by cread) (by cread) (by cread) (by cread) p0' (by cread) (by cread)
    (by cread) (by cread) (by cread) (by cread) (by cread) (by cread) (by cread) (by cread)) ?_
  rintro c5 m6 ⟨rows6, same6, up6, hc5⟩

  have hA8 : opX38 n N (nsH38 n) + 8 ≤ Sout := by
    rw [hSout]; unfold rgSout38 rgOut38 rgB38 rgA38; omega
  have hOS : rgOut38 n N (nsH38 n) + 3 * ((N + 1) * 2 ^ nsH38 n) = Sout := by rw [hSout]; rfl
  have hRA : rgA38 n N (nsH38 n) = opX38 n N (nsH38 n) + 8 := rfl
  have F56 : Only (fun x ↦ (640 ≤ x ∧ x < 673) ∨ InHeader38 n x)
      (cellUpdate (cellUpdate m3 4 (.word (BitVec.ofNat _ Sout))) 5 (.word (BitVec.ofNat _ mr)))
      m6 := by
    intro i fi hi
    by_cases h640 : i < 640
    · exact same6 i fi (Nat.zero_le _) h640
    · have nh : ¬ InHeader38 n i := fun hh ↦ hi (Or.inr hh)
      have hX := fun x (a : opX38 n N (nsH38 n) ≤ x)
        (b : x < rgSout38 n N (nsH38 n) + 2 ^ nsH38 n + 1 + 3 * ((N + 1) * 2 ^ nsH38 n)) ↦
        rgRegion38_header hn hN (le_refl (nsH38 n)) a b
      rw [← hSout] at hX
      refine up6 i fi (by simp only [callC38]; omega) ?_ ?_
      · by_contra hc; exact nh (hX i (by omega) (by omega))
      · by_contra hc; exact nh (hX i (by omega) (by omega))

  have F16 : Only (TailW38 n t g) m m6 := by
    refine (o1.mono ?_).trans ((o2.mono ?_).trans ((o25.mono ?_).trans (F56.mono ?_)))
    · intro a ha; unfold SetupWin38 at ha; unfold TailW38
      rcases ha with ha | ha | ha
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · intro a ha; unfold TailW38
      rcases ha with ha | ha
      · exact Or.inr (Or.inr (Or.inl ha))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
    · intro a ha; unfold TailW38
      rcases ha with ha | ha | ha
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨by omega, ha.2⟩)
    · intro a ha; unfold TailW38
      rcases ha with ha | ha
      · exact Or.inr (Or.inl ⟨by omega, ha.2⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
  have F26 : Only (PostW38 n) m2 m6 := by
    refine (o25.mono ?_).trans (F56.mono ?_)
    · intro a ha; unfold PostW38
      rcases ha with ha | ha | ha
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ha)
    · intro a ha; unfold PostW38
      rcases ha with ha | ha
      · exact Or.inr (Or.inl ha)
      · exact Or.inr (Or.inr (Or.inl ha))
  have offT : ∀ a, 146 ≤ a → a < 512 → ¬ TailW38 n t g a := fun a h1 h2 hw ↦ by
    unfold TailW38 at hw
    rcases hw with hw | hw | hw | hw | hw
    · omega
    · omega
    · have := inNs38_arena hn ht hg hw; omega
    · unfold InHeader38 at hw; omega
    · omega

  have pre6 := batchPre37_frame38 hbfs h.pre F16 fun a ha ↦ (tailW38_sub hn ht hg ha).1
  have words6 := batchWords36_frame38 h.words F16 fun a ha ↦ (tailW38_sub hn ht hg ha).1
  have c181' : Holds m6 181 g := holds_frame F16 h.c181 (by omega) (offT 181 (by omega) (by omega))
  have c4 : Holds m6 4 Sout := by
    have e := same6 4 (by omega) (by omega) (by simp only [callC38]; omega)
    unfold Holds; rw [e]; hread
  have c5 : Holds m6 5 mr := by
    have e := same6 5 (by omega) (by omega) (by simp only [callC38]; omega)
    unfold Holds; rw [e]; hread
  rw [tRows_gR38 ctx L u j t p g hmZ] at rows6
  have hS9 : slotBase74 n 9 ≤ Sout := by rw [S8.2.1]; omega
  refine MemSpec.mono (slotOut38_spec (U := cumRows36 ctx L u j t p)
    ⟨pre6.cur.keep.static, words6, hB38_sub_groupSites ctx L j t p g, rows6, hS9,
      slCap38_cum ctx L u j t p _⟩ pre6.cur.keep.dir pre6.c178 c181' c4 c5) ?_
  rintro c6 m7 ⟨l8, F7, hc6⟩

  have F17 : Only (TailW38 n t g) m m7 := F16.trans (F7.mono fun a ha ↦ by
    unfold slW38 at ha; unfold TailW38
    rcases ha with ha | ha
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ha))))
  have F27 : Only (PostW38 n) m2 m7 := F26.trans (F7.mono fun a ha ↦ by
    unfold slW38 at ha; unfold PostW38
    rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr ha)))
  have Fd : FrameOn (denseUnionWrites38 n t g) m m7 :=
    F17.mono fun a ha ↦ (tailW38_sub hn ht hg ha).2

  let s' : NsGhost38 := ⟨(denseOp38 (prepReq38 ctx L u j t p g crow rowB) (F t g).st).st, cD', cC',
    (F t g).Q + 3 * ((denseOp38 (prepReq38 ctx L u j t p g crow rowB) (F t g).st).workA +
      (denseOp38 (prepReq38 ctx L u j t p g crow rowB) (F t g).st).workB +
      (denseOp38 (prepReq38 ctx L u j t p g crow rowB) (F t g).st).workOr), (F t g).a + 1⟩
  let F' : CacheFamily38 := fun t' g' ↦ if t' = (t : ℕ) ∧ g' = (g : ℕ) then s' else F t' g'
  have eF : F' t g = s' := by simp [F']
  have gh' : NsGhostOK38 ctx L t g (F' t g) := by
    rw [eF]
    exact (nsGhostOK38_step hn hv h.own gh h.calls rfl hN hE hok hP bud2).2
  have ph' : NsPhys38 n t g (F' t g) m7 := by
    rw [eF]
    exact nsPhys38_frame hn ht hg (s := s') ⟨rep2, vZ2⟩ F27 fun a ha hw ↦ by
      have := inNs38_arena hn ht hg ha
      unfold PostW38 at hw
      rcases hw with hw | hw | hw | hw
      · omega
      · omega
      · exact this.2.2.2.1 hw
      · omega
  have un : OtherNamespacesUnchanged38 F F' t g := fun t' g' hne ↦ by
    simp only [F']
    split_ifs with hc
    · exact absurd (by rw [hc.1, hc.2]) hne
    · rfl
  refine ⟨F', ⟨prepReq38 ctx L u j t p g crow rowB, by rw [eF], by rw [eF], by rw [eF]⟩,
    cacheFamilyOK38_update h.cache Fd un gh' ph', un, l8, ?_, ?_, F17, Fd, ?_⟩
  · exact batchPre37_frame38 hbfs h.pre F17 fun a ha ↦ (tailW38_sub hn ht hg ha).1
  · exact holds_frame F17 h.c181 (by omega) (offT 181 (by omega) (by omega))

  obtain ⟨-, hExt, -⟩ := denseOp38_spec (P := nsCalls38 ctx L t p g) _ _ _ (F t g).st hok hP good
  have hΦ := realEntries38_mono (rows := groupRows L p g) hExt
  have hev : (prepReq38 ctx L u j t p g crow rowB).evA.length +
      (prepReq38 ctx L u j t p g crow rowB).evB.length =
      2 * (denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g) := by
    have a := evA.2.2.2; have b := evB.2.2.2
    show (evOfRuns38 (grpSrc38 L p g crow)).length + (evOfRuns38 (grpSrc38 L p g rowB)).length = _
    omega
  have hop := denseOp38M_realPotential_poly (prepReq38 ctx L u j t p g crow rowB) _ _ (F t g).st
    le_rfl hNn hev hok hP good gh.stok le_rfl
  rw [eLU] at hop
  have hSI : ∑ v ∈ hB38 ctx L j t p g, (cumRows36 ctx L u j t p v).length ≤
      denseLU38 ctx L u j t p g := by
    rw [← denseLU38_eq_length ctx L u j t p g _ fun v _ ↦ cumRows36_runsOk38 v]
    exact Finset.sum_le_sum_of_subset (hB38_sub_groupSites ctx L j t p g)
  have hPc : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  rw [hK2, hLt] at hc5
  unfold denseBase38 nsPot38
  rw [eF]
  exact tailCost38 hc1 hc2 hc5 hc6 hSI hPc hmrn hNn hop (potCoef38_covers n) hΦ

local macro "oframe " "[" W:ident "] " o:term : tactic => `(tactic| (
  (repeat' refine Only.upd ?_ ?_ ?_) <;> first | exact $o | omega | (unfold $W; omega)))

@[expose] public def headPre38 : Stmt :=
  .seq (copyWordCell 193 120) (.seq (subConstCell 121 182 1) (.seq (copyWordCell 181 122)
  (.seq nsParams38 (.seq (copyWordCell 124 496) (.seq (storeConstCell 38 131)
  (.seq (wordOpCells .mul 132 131 129) (.seq (wordOpCells .add 502 132 120)
  (.seq (wordOpCells .add 503 502 120) (wordOpCells .add 504 503 120)))))))))

@[expose] public def headMid38 : Stmt :=
  .seq (copyWordCell 193 120) (.seq (subConstCell 121 182 1) (.seq (copyWordCell 181 122)
    (copyWordCell 175 497)))

@[expose] public def denseHead38P (n : ℕ) : Stmt :=
  .seq headPre38 (.seq (ordBuild38 676) (.seq headMid38 (flagWrite38 684 (wsBase38 n))))

public theorem denseHead38P_realFree (n : ℕ) : (denseHead38P n).RealFree = true := rfl

@[expose] public def HeadW38 (n a : ℕ) : Prop :=
  a < 176 ∨ a = 185 ∨ a = 186 ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .piece ≤ a ∧ a < regionBase n .piece + 11 * n + 2) ∨ InWs38 n a

public theorem headW38_sub {t g a : ℕ} (h : HeadW38 n a) :
    DuW38 n a ∧ denseUnionWrites38 n t g a ∧ (a < segBase n arenaSeg38 ∨ InHeader38 n a ∨
      InWs38 n a) := by
  obtain ⟨e37, e38, e39, -, s256⟩ := seg38_facts n
  have q := quadratic_le_seg n
  have LF := lay36_facts n
  unfold HeadW38 at h
  rcases h with h | h | h | h | h | h
  · exact ⟨Or.inl h, scratch38_in_frame (Or.inl h), Or.inl (by omega)⟩
  · exact ⟨Or.inr (Or.inl h), Or.inl (by
      subst h; exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by
        unfold ctl31ConvSrcOrd ctl31Leg; omega)))))), Or.inl (by omega)⟩
  · exact ⟨Or.inr (Or.inr (Or.inl h)), Or.inl (by
      subst h; exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (by
        unfold ctl31ConvSrcOrd ctl31Leg; omega)))))), Or.inl (by omega)⟩
  · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), scratch38_in_frame (Or.inr h), Or.inl (by omega)⟩
  · have ePc : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
    have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))), ?_, Or.inl (by omega)⟩
    exact ordBuildW38_sub (Y := 256) (OA := wsBase38 n) (OB := wsBase38 n) (OU := wsBase38 n)
      (N := 0) le_rfl (by omega) le_rfl (by omega) (by omega)
      (by unfold wsBase38; omega) (Or.inl (Or.inr h))
  · refine ⟨?_, Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr h)⟩
    unfold InWs38 wsBase38 at h; unfold DuW38; omega

set_option maxHeartbeats 4000000 in

public theorem headPre38_spec {t g : ℕ} {m : Mem (wordWidth 96 n)}
    (dN : Holds m 193 n) (c182 : Holds m 182 (t + 1)) (c181 : Holds m 181 g) :
    MemSpec headPre38 m fun k m' ↦
      Holds m' 496 (nsH38 n) ∧ Holds m' 502 (wsBase38 n + n) ∧
      Holds m' 503 (wsBase38 n + 2 * n) ∧ Holds m' 504 (wsBase38 n + 3 * n) ∧
      Only (fun a ↦ a < 176 ∨ (496 ≤ a ∧ a < 505)) m m' ∧ k ≤ 24 * nsH38 n + 185 := by
  obtain ⟨e37, e38, e39, big, s256⟩ := seg38_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have fit : 2 * (n + 2) ≤ 2 ^ wordWidth 96 n := by omega
  have cells : 256 ≤ 2 ^ wordWidth 96 n := by omega
  unfold headPre38
  mstep copyWordCell_spec dN
  mstep subConstCell_spec (a := t + 1) (k := 1) (by hread)
  mstep copyWordCell_spec (show Holds _ 181 g by hread)
  refine MemSpec.bind (nsParams38_spec (n := n) (t := t) (g := g) (by hread) (by hread) (by hread)
    fit cells) ?_
  rintro c1 m1 ⟨⟨l1, -, -, -, -, sg1, -⟩, o1, k1⟩
  have n1 : Holds m1 120 n := by
    unfold Holds; rw [o1 120 (by omega) (by unfold PWin38; omega)]; hread
  mstep copyWordCell_spec l1
  mstep storeConstCell_spec
  mstep mul38 (a := 38) (b := seg n) (v := wsBase38 n) (by hread) (by hread)
    (by unfold wsBase38; rw [e38])
  mstep add38 (a := wsBase38 n) (b := n) (v := wsBase38 n + n) (by hread) (by hread) rfl
  mstep add38 (a := wsBase38 n + n) (b := n) (v := wsBase38 n + 2 * n) (by hread) (by hread)
    (by ring)
  mlast add38 (a := wsBase38 n + 2 * n) (b := n) (v := wsBase38 n + 3 * n) (by hread) (by hread)
    (by ring)
  refine ⟨by hread, by hread, by hread, by hread, ?_, by unfold nsH38; omega⟩
  have o0 : Only (fun a ↦ a < 176 ∨ (496 ≤ a ∧ a < 505)) m
      (cellUpdate (cellUpdate (cellUpdate m 120 (.word (BitVec.ofNat _ n))) 121
        (.word (BitVec.ofNat _ (t + 1 - 1)))) 122 (.word (BitVec.ofNat _ g))) := by
    oframe [PWin38] (Only.refl _ m)
  have o01 := o0.trans (o1.mono fun a ha ↦ by unfold PWin38 at ha; omega)
  oframe [PWin38] o01

public theorem headMid38_spec {t g N : ℕ} {m : Mem (wordWidth 96 n)}
    (dN : Holds m 193 n) (c182 : Holds m 182 (t + 1)) (c181 : Holds m 181 g)
    (c175 : Holds m 175 N) :
    MemSpec headMid38 m fun k m' ↦
      Holds m' 120 n ∧ Holds m' 121 t ∧ Holds m' 122 g ∧ Holds m' 497 N ∧
      Only (fun a ↦ (120 ≤ a ∧ a < 123) ∨ a = 497) m m' ∧ k = 18 := by
  obtain ⟨e37, e38, e39, big, s256⟩ := seg38_facts n
  unfold headMid38
  mstep copyWordCell_spec dN
  mstep subConstCell_spec (a := t + 1) (k := 1) (by hread)
  mstep copyWordCell_spec (show Holds _ 181 g by hread)
  mlast copyWordCell_spec (show Holds _ 175 N by hread)
  exact ⟨by hread, by hread, by hread, by hread, by oframe [PWin38] (Only.refl _ m), rfl⟩

set_option maxHeartbeats 16000000 in

public theorem denseHead38_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m) :
    MemSpec (denseHead38P n) m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      BatchWords36 L p (hB38 ctx L j t p g) m' ∧ CacheFamilyOK38 ctx L F m' ∧ Holds m' 181 g ∧
      Holds m' 120 n ∧ Holds m' 121 t ∧ Holds m' 122 g ∧ Holds m' 496 (nsH38 n) ∧
      Holds m' 497 (pieceGround74 ctx L p).card ∧ Holds m' 502 (wsBase38 n + n) ∧
      Holds m' 503 (wsBase38 n + 2 * n) ∧ Holds m' 504 (wsBase38 n + 3 * n) ∧
      OrdArr m' (wsBase38 n + n) (prepReq38 ctx L u j t p g crow rowB).ordA ∧
      OrdArr m' (wsBase38 n + 2 * n) (prepReq38 ctx L u j t p g crow rowB).ordB ∧
      OrdArr m' (wsBase38 n + 3 * n) (prepReq38 ctx L u j t p g crow rowB).ordU ∧
      (∀ d < (L.piece p).card, Holds m' (wsBase38 n + d) (selG38 L p g d)) ∧
      FrameOn (HeadW38 n) m m' ∧ k ≤ 24 * nsH38 n + 815 * n + 1343 := by
  have hn := pre.cache.n32
  have st := pre.pre.cur.keep.static
  obtain ⟨dN0, -, -, -, -⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have c182 : Holds m 182 ((t : ℕ) + 1) := pre.pre.c182
  obtain ⟨e37, e38, e39, big, s256⟩ := seg38_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have sb := seg_big38 n
  have hPn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hGn : (pieceGround74 ctx L p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have ws1 : wsBase38 n = 38 * seg n := by unfold wsBase38; rw [e38]
  have ePc : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
  have lenA : (prepReq38 ctx L u j t p g crow rowB).ordA.length ≤ n := by
    show (tgtRanks38 _ _ (pieceGround74 ctx L p)).length ≤ n
    rw [tgtRanks38_length]; exact hGn
  have lenB : (prepReq38 ctx L u j t p g crow rowB).ordB.length ≤ n := by
    show (tgtRanks38 _ _ (pieceGround74 ctx L p)).length ≤ n
    rw [tgtRanks38_length]; exact hGn
  have lenU : (prepReq38 ctx L u j t p g crow rowB).ordU.length ≤ n := by
    show (List.range (pieceGround74 ctx L p).card).length ≤ n
    rw [List.length_range]; exact hGn
  have hsub : ∀ a, HeadW38 n a → DuW38 n a := fun a ha ↦ (headW38_sub (t := 0) (g := 0) ha).1
  unfold denseHead38P

  refine MemSpec.bind (headPre38_spec (t := t) (g := g) dN c182 pre.c181) ?_
  rintro c1 m1 ⟨h496, h502, h503, h504, o1, k1⟩
  have F1 : FrameOn (HeadW38 n) m m1 := o1.mono fun a ha ↦ by
    unfold HeadW38; rcases ha with ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have pre1 := batchPre37_frame38 hbfs pre.pre F1 hsub

  refine MemSpec.bind (ordBuild38_spec (Y := 676) pre1.cur.keep.static pre.hp pre1.c178
    pre1.cur.keep.dir pre1.cur.keep.orders pre1.stS pre1.c182 pre.ht (by norm_num) (by omega)
    h502 h503 h504 (by omega) (by omega) (by omega) (by rw [e39]; omega)) ?_
  rintro c2 m2 ⟨oA, oB, oU, h175, st2, F2, k2⟩
  have F2' : FrameOn (HeadW38 n) m1 m2 := F2.mono fun a ha ↦ by
    unfold OrdBuildW38 c31PrepW at ha; unfold HeadW38 InWs38
    rcases ha with (ha | ha) | ha | ha | ha | ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    all_goals exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold wsBase38 at *; omega,
      by rw [e39]; omega⟩))))
  have F12 := F1.trans F2'
  have pre2 := batchPre37_frame38 hbfs pre.pre F12 hsub
  have dN2 : Holds m2 193 n := holds_frame F12 dN (by omega) (by
    unfold HeadW38 InWs38 wsBase38; rw [e38]; omega)
  have c181' : Holds m2 181 g := holds_frame F12 pre.c181 (by omega) (by
    unfold HeadW38 InWs38 wsBase38; rw [e38]; omega)

  refine MemSpec.bind (headMid38_spec (t := t) (g := g) dN2 pre2.c182 c181' h175) ?_
  rintro c3 m3 ⟨h120, h121, h122, h497, o3, rfl⟩
  have F3 : FrameOn (HeadW38 n) m2 m3 := o3.mono fun a ha ↦ by
    unfold HeadW38; rcases ha with ha | ha
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have F13 := F12.trans F3
  have pre3 := batchPre37_frame38 hbfs pre.pre F13 hsub
  have c181'' : Holds m3 181 g := holds_frame F13 pre.c181 (by omega) (by
    unfold HeadW38 InWs38 wsBase38; rw [e38]; omega)

  refine MemSpec.mono (flagWrite38_spec pre3.cur.keep.static pre3.c178 c181'' (Y := 684)
    (F := wsBase38 n) (by norm_num) (by omega) le_rfl (by rw [ws1, e39]; omega)) ?_
  rintro c4 m4 ⟨fl, F4, k4⟩
  have F4' : FrameOn (HeadW38 n) m3 m4 := F4.mono fun a ha ↦ by
    unfold FlagWr38 at ha; unfold HeadW38 InWs38
    rcases ha with ha | ha
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha.1, by rw [e39]; omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  have F14 := F13.trans F4'
  have off4 : ∀ a, (wsBase38 n + (L.piece p).card ≤ a ∨ a < wsBase38 n) → (a < 684 ∨ 694 ≤ a) →
      ¬ FlagWr38 (wsBase38 n) 684 (L.piece p).card a := fun a h1 h2 hw ↦ by
    unfold FlagWr38 at hw; omega
  refine ⟨batchPre37_frame38 hbfs pre.pre F14 hsub,
    batchWords36_frame38 pre.scan.1 F14 hsub,
    cacheFamilyOK38_frame_ns pre.cache F14 fun a ha ↦ (headW38_sub (t := t) (g := g) ha).2.2,
    holds_frame F4 c181'' (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    holds_frame F4 h120 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    holds_frame F4 h121 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    holds_frame F4 h122 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    ?_, holds_frame F4 h497 (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num))),
    ?_, ?_, ?_, ?_, ?_, ?_, fl, F14, ?_⟩
  · have := holds_frame F2 h496 (by omega) (by unfold OrdBuildW38 c31PrepW; omega)
    have := holds_frame o3 this (by omega) (by omega)
    exact holds_frame F4 this (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · have := holds_frame F2 h502 (by omega) (by unfold OrdBuildW38 c31PrepW; omega)
    have := holds_frame o3 this (by omega) (by omega)
    exact holds_frame F4 this (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · have := holds_frame F2 h503 (by omega) (by unfold OrdBuildW38 c31PrepW; omega)
    have := holds_frame o3 this (by omega) (by omega)
    exact holds_frame F4 this (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · have := holds_frame F2 h504 (by omega) (by unfold OrdBuildW38 c31PrepW; omega)
    have := holds_frame o3 this (by omega) (by omega)
    exact holds_frame F4 this (by omega) (off4 _ (Or.inr (by omega)) (Or.inl (by norm_num)))
  · have := ordArr_frame38 oA o3 (by rw [tgtRanks38_length]; omega) fun k hk ↦ by
      rw [tgtRanks38_length] at hk; unfold wsBase38; rw [e38]; omega
    exact ordArr_frame38 this F4 (by omega) fun k hk ↦
      off4 _ (Or.inl (by omega)) (Or.inr (by rw [ws1]; omega))
  · have := ordArr_frame38 oB o3 (by rw [tgtRanks38_length]; omega) fun k hk ↦ by
      rw [tgtRanks38_length] at hk; unfold wsBase38; rw [e38]; omega
    exact ordArr_frame38 this F4 (by omega) fun k hk ↦
      off4 _ (Or.inl (by omega)) (Or.inr (by rw [ws1]; omega))
  · have := ordArr_frame38 oU o3 (by rw [List.length_range]; omega) fun k hk ↦ by
      rw [List.length_range] at hk; unfold wsBase38; rw [e38]; omega
    exact ordArr_frame38 this F4 (by omega) fun k hk ↦
      off4 _ (Or.inl (by omega)) (Or.inr (by rw [ws1]; omega))
  · omega

public theorem headLayout38 (n : ℕ) :
    (673 ≤ 676 ∧ 676 + 6 ≤ 684 ∧ 684 + 10 ≤ 704 ∧ 506 ≤ 676) ∧ 684 + 10 ≤ seg n ∧
      wsBase38 n + 3 * n + n < segBase n (wsSeg38 + 1) ∧
      wsBase38 n + n + n ≤ wsBase38 n + 2 * n ∧ wsBase38 n + 2 * n + n ≤ wsBase38 n + 3 * n := by
  obtain ⟨-, e38, e39, -, s256⟩ := seg38_facts n
  have q := quadratic_le_seg n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have sb := seg_big38 n
  unfold wsBase38
  rw [e38, e39]
  omega

public theorem denseTail38_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {EA EB OA OB OU : ℕ} {m : Mem (wordWidth 96 n)}
    (h : TailPre38 Ready ctx L padS u j t p crow rowB g F EA EB OA OB OU m) :
    SafeAtG U denseTail38 m :=
  SafeAtG.of_realFree_memSpec denseTail38_realFree (denseTail38_spec hbfs h)

public theorem denseHead38_safe
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) (U : Catalogue (wordWidth 96 n))
    {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m) :
    SafeAtG U (denseHead38P n) m :=
  SafeAtG.of_realFree_memSpec (denseHead38P_realFree n) (denseHead38_spec hbfs pre)

@[expose] public def HeadOut38 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow rowB : Fin n → List (ℕ × ℕ))
    (g : Fin L.G) (F : CacheFamily38) (m' : Mem (wordWidth 96 n)) : Prop :=
  BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
    BatchWords36 L p (hB38 ctx L j t p g) m' ∧ CacheFamilyOK38 ctx L F m' ∧ Holds m' 181 g ∧
    Holds m' 120 n ∧ Holds m' 121 t ∧ Holds m' 122 g ∧ Holds m' 496 (nsH38 n) ∧
    Holds m' 497 (pieceGround74 ctx L p).card ∧ Holds m' 502 (wsBase38 n + n) ∧
    Holds m' 503 (wsBase38 n + 2 * n) ∧ Holds m' 504 (wsBase38 n + 3 * n) ∧
    OrdArr m' (wsBase38 n + n) (prepReq38 ctx L u j t p g crow rowB).ordA ∧
    OrdArr m' (wsBase38 n + 2 * n) (prepReq38 ctx L u j t p g crow rowB).ordB ∧
    OrdArr m' (wsBase38 n + 3 * n) (prepReq38 ctx L u j t p g crow rowB).ordU ∧
    (∀ d < (L.piece p).card, Holds m' (wsBase38 n + d) (selG38 L p g d))

@[expose] public def DenseMidSpec38 (mid : ℕ → Stmt) (cm : ℕ) : Prop :=
  ∀ {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ}, BfsSeeds74 Ready bfs T →
  ∀ {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m₀ m : Mem (wordWidth 96 n)},
    DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m₀ →
    HeadOut38 Ready ctx L padS u j t p crow rowB g F m →
    MemSpec (mid n) m fun k m' ↦ ∃ EA EB : ℕ,
      TailPre38 Ready ctx L padS u j t p crow rowB g F EA EB (wsBase38 n + n)
        (wsBase38 n + 2 * n) (wsBase38 n + 3 * n) m' ∧
      FrameOn (HeadW38 n) m m' ∧
      k ≤ cm * (nsH38 n + 1) ^ 2 * (1 + n + denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g)

@[expose] public def denseUnion38P (mid : ℕ → Stmt) (n : ℕ) : Stmt :=
  .seq (denseHead38P n) (.seq (mid n) denseTail38)

public theorem denseUnion38P_realFree {mid : ℕ → Stmt} (hm : ∀ n, (mid n).RealFree = true)
    (n : ℕ) : (denseUnion38P mid n).RealFree = true := by
  simp [denseUnion38P, Stmt.RealFree, denseHead38P_realFree n, hm n, denseTail38_realFree]

public theorem unionCost38 {ℓ n LA LB LU cm P Φ Φ' kh km kt : ℕ}
    (hh : kh ≤ 24 * ℓ + 815 * n + 1343) (hm : km ≤ cm * (ℓ + 1) ^ 2 * (1 + n + LA + LB))
    (ht : kt + P * Φ ≤ 1004000 * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) + P * Φ') :
    kh + (km + kt) + P * Φ ≤
      (1006182 + cm) * (ℓ + 1) ^ 2 * (1 + n + LA + LB + LU) + P * Φ' := by
  set E := (ℓ + 1) ^ 2 with hE
  have E1 : ℓ + 1 ≤ E := by rw [hE]; nlinarith
  set s := 1 + n + LA + LB + LU
  have X1 : E ≤ E * s := Nat.le_mul_of_pos_right _ (by omega)
  have X2 : s ≤ E * s := Nat.le_mul_of_pos_left _ (by omega)
  have hm' : km ≤ cm * (E * s) := by
    refine hm.trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have b1 : 1004000 * E * s = 1004000 * (E * s) := by ring
  have b2 : (1006182 + cm) * E * s = 1006182 * (E * s) + cm * (E * s) := by ring
  rw [b1] at ht
  rw [b2]
  generalize E * s = X at *
  generalize cm * X = Y at *
  generalize P * Φ = u at *
  omega

set_option maxHeartbeats 4000000 in

public theorem denseUnion38P_spec_of_mid {mid : ℕ → Stmt} {cm : ℕ} (hmid : DenseMidSpec38 mid cm)
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n} {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {F : CacheFamily38} {m : Mem (wordWidth 96 n)}
    (pre : DenseCallPre38 Ready ctx L padS u j t p crow rowB g F m) :
    MemSpec (denseUnion38P mid n) m fun k m' ↦ ∃ F' : CacheFamily38,
      CacheFamilyExt38 F F' t g ∧ CacheFamilyOK38 ctx L F' m' ∧
      OtherNamespacesUnchanged38 F F' t g ∧
      RowList74 m' (slotBase74 n 8)
        (L.pieceRows74 p (restr36 (hB38 ctx L j t p g) (cumRows36 ctx L u j t p))) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      Holds m' 181 g ∧
      FrameOn (denseUnionWrites38 n t g) m m' ∧
      k + potCoef38 62640 1 n * nsPot38 L p g (F t g).st ≤
        denseBase38 (1006182 + cm) ctx L u j t p g +
          potCoef38 62640 1 n * nsPot38 L p g (F' t g).st := by
  unfold denseUnion38P
  refine MemSpec.bind (denseHead38_spec hbfs pre) ?_
  rintro kh m1 ⟨b1, w1, c1, h181, h120, h121, h122, h496, h497, h502, h503, h504, oA, oB, oU, fl,
    F1, k1⟩
  refine MemSpec.bind (hmid hbfs pre ⟨b1, w1, c1, h181, h120, h121, h122, h496, h497, h502, h503,
    h504, oA, oB, oU, fl⟩) ?_
  rintro km m2 ⟨EA, EB, tp, F2, k2⟩
  refine MemSpec.mono (denseTail38_spec hbfs tp) ?_
  rintro kt m3 ⟨F', ext, ok, un, rows, b3, c3, -, F3, cost⟩
  refine ⟨F', ext, ok, un, rows, b3, c3, ?_, ?_⟩
  · exact ((F1.trans F2).mono fun a ha ↦ (headW38_sub (t := t) (g := g) ha).2.1).trans F3
  · unfold denseBase38 at cost ⊢
    exact unionCost38 k1 k2 cost

end BeyondImp038DenseUnion

#print axioms BeyondImp038DenseUnion.cur37_frame38
#print axioms BeyondImp038DenseUnion.batchPre37_frame38
#print axioms BeyondImp038DenseUnion.batchWords36_frame38
#print axioms BeyondImp038DenseUnion.cacheFamilyOK38_frame_ns
#print axioms BeyondImp038DenseUnion.realEntries38_mono
#print axioms BeyondImp038DenseUnion.Lt_gR38
#print axioms BeyondImp038DenseUnion.LU38_prep
#print axioms BeyondImp038DenseUnion.evBoth_le38
#print axioms BeyondImp038DenseUnion.tailCost38
#print axioms BeyondImp038DenseUnion.tailW38_sub
#print axioms BeyondImp038DenseUnion.denseTail38_realFree
#print axioms BeyondImp038DenseUnion.denseTail38_spec
#print axioms BeyondImp038DenseUnion.headW38_sub
#print axioms BeyondImp038DenseUnion.headPre38_spec
#print axioms BeyondImp038DenseUnion.headMid38_spec
#print axioms BeyondImp038DenseUnion.denseHead38P_realFree
#print axioms BeyondImp038DenseUnion.denseHead38_spec
#print axioms BeyondImp038DenseUnion.headLayout38
#print axioms BeyondImp038DenseUnion.denseTail38_safe
#print axioms BeyondImp038DenseUnion.denseHead38_safe
#print axioms BeyondImp038DenseUnion.denseUnion38P_realFree
#print axioms BeyondImp038DenseUnion.unionCost38
#print axioms BeyondImp038DenseUnion.denseUnion38P_spec_of_mid
