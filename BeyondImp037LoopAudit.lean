module

public import BeyondImp037TwoBatchAudit
public import BeyondImp036LoopAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp037Loop

open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild BeyondImp035Partition
  BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp037Call
  BeyondImp037Views BeyondImp037Ledger BeyondImp037MaskedConv BeyondImp037ConvCharge
  BeyondImp037Batch BeyondImp037TwoBatch

section Progs

@[expose] public def dCandWith (calls bfs : Stmt) (sp : SymPar33) : Stmt :=
  .seq (scan36 (setTD 181) tstD) (iteCell 52 skipStmt
    (.seq (.seq smp36 (.seq ordCells36 (.seq (ord36Call bfs sp slot33StageSrc 189 190)
      (.seq (scan36 (setTD 181) tstD) calls)))) acc36Append))

@[expose] public def sCandWith (calls : Stmt) : Stmt :=
  .seq (stage33Copy 72 slot33StageSrc) (.seq (scan36 setTS tstS)
    (iteCell 52 skipStmt (.seq calls acc36Append)))

@[expose] public def bodyWith (calls bfs : Stmt) (sp : SymPar33) : Stmt :=
  .seq flag36 (.seq (iteCell 69 (dCandWith calls bfs sp) skipStmt)
    (.seq (addConstCell 181 181 1) (subConstCell 183 183 1)))

@[expose] public def hLoopWith (save calls bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq save (.seq svCtl36 (.seq acc36Init (.seq (sCandWith calls) (.seq ldG36
    (.seq (whileCell 183 (bodyWith calls bfs (symPar33 (.auxiliary t))))
      (.seq acc36Export rsCtl36))))))

@[expose] public def dCand37 (bfs : Stmt) (sp : SymPar33) : Stmt :=
  .seq (scan36 (setTD 181) tstD) (iteCell 52 skipStmt
    (.seq (.seq smp36 (.seq ordCells36 (.seq (ord36Call bfs sp slot33StageSrc 189 190)
      (.seq (scan36 (setTD 181) tstD) bt37Calls)))) acc36Append))

@[expose] public def sCand37 : Stmt :=
  .seq (stage33Copy 72 slot33StageSrc) (.seq (scan36 setTS tstS)
    (iteCell 52 skipStmt (.seq bt37Calls acc36Append)))

@[expose] public def body37 (bfs : Stmt) (sp : SymPar33) : Stmt :=
  .seq flag36 (.seq (iteCell 69 (dCand37 bfs sp) skipStmt)
    (.seq (addConstCell 181 181 1) (subConstCell 183 183 1)))

@[expose] public def hLoop37 (bfs : Stmt) {σ : ℕ} (t : Fin σ) : Stmt :=
  .seq save37 (.seq svCtl36 (.seq acc36Init (.seq sCand37 (.seq ldG36
    (.seq (whileCell 183 (body37 bfs (symPar33 (.auxiliary t)))) (.seq acc36Export rsCtl36))))))

public theorem loop37Progs_eq :
    (∀ (bfs : Stmt) (sp : SymPar33),
      dCand36 bfs sp = dCandWith bt36Calls bfs sp ∧ dCand37 bfs sp = dCandWith bt37Calls bfs sp) ∧
    (sCand36 = sCandWith bt36Calls ∧ sCand37 = sCandWith bt37Calls) ∧
    (∀ (bfs : Stmt) (sp : SymPar33),
      body36 bfs sp = bodyWith bt36Calls bfs sp ∧ body37 bfs sp = bodyWith bt37Calls bfs sp) ∧
    (∀ (bfs : Stmt) {σ : ℕ} (t : Fin σ),
      hLoop36 bfs t = hLoopWith save36 bt36Calls bfs t ∧
      hLoop37 bfs t = hLoopWith save37 bt37Calls bfs t) :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

end Progs

section Frame

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem cur37_misc_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (c : Cur37 Ready ctx L padS u j m) (F : FrameOn W m m')
    (hW : ∀ a, W a → misc36W n a) : Cur37 Ready ctx L padS u j m' := by
  have σ36 := c.keep.static.sigma_eq
  have Fa := lay33_facts n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have e32 : segBase n 32 = 32 * seg n := rfl
  have e33 : segBase n 33 = 33 * seg n := rfl
  obtain ⟨r1, r2, r3, r4⟩ := selW33_region n
  obtain ⟨bI, bT, bS, bB, bL⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have off := fun a w ↦ misc36_num n a (hW a w)
  have st' : Static74 m' ctx L := go31_static_of_frame c.keep.static (F.mono fun a h ↦ by
    have := off a h; omega)
  have slotOff : ∀ s a, s ≤ 180 → lay31OrdSlot n s ≤ a → a < lay31OrdSlot n s + 2 * n →
      ¬ W a := fun s a hs l u w ↦ by
    obtain ⟨e, b⟩ := slot33_bounds n hs
    have := off a w
    omega
  refine ⟨?_, keep37_of_off c.keep F st' (fun a l u w ↦ by have := off a w; omega)
      (fun s a gs l u ↦ slotOff s a (globalSlot33_facts gs).1 l u)
      (fun a l u w ↦ by have := off a w; omega)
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

public theorem batchPre37_misc
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : BatchPre37 Ready ctx L padS u j t p crow rowB m) (F : FrameOn W m m')
    (hW : ∀ a, W a → misc36W n a) :
    BatchPre37 Ready ctx L padS u j t p crow rowB m' := by
  have Fa := lay33_facts n
  have S := ty33_slots n
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  have off := fun a w ↦ misc36_num n a (hW a w)
  obtain ⟨e, b⟩ := slot33_bounds n (show slot33StageDst ≤ 180 by decide)
  have e' : lay31OrdSlot n slot33StageDst = 29 * seg n + 4 * n := by
    rw [e]; unfold slot33StageDst; ring
  refine h.frame F (cur37_misc_frame hbfs h.cur F hW) (fun a w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega)
    (fun a l u w ↦ by have := off a w; omega) (fun a l u w ↦ by have := off a w; omega)

end Frame

section Sem

variable {n : ℕ}

@[expose] public noncomputable def chg37 (c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (b : Option (Fin L.G)) : ℕ :=
  conv37Charge c 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b) (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t Ps padS padD j b u) +
    conv37Charge c 2 ctx L j p (.typed ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t Ps padS padD j b u) +
    conv37Charge c 2 ctx L j p (.cumulative ((t : ℕ) + 1))
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
      (pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j t)

@[expose] public noncomputable def candCost37 (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (y : ℕ) : ℕ :=
  if h : y < L.G then
    if DenseGrp L ctx.Δ ⟨y, h⟩ then
      if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some ⟨y, h⟩)).Nonempty then
        chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some ⟨y, h⟩) + ordCost33 T n ctx.Δ
      else 144 * (L.piece p).card + 198
    else 0
  else 0

@[expose] public noncomputable def spCost37 (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) : ℕ :=
  if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty then
    chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p none
  else 36 * n + 144 * (L.piece p).card + 278

public theorem conv37Charge_lin (a b c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    conv37Charge (a + b) c ctx L j p f I so ta =
      conv37Charge a c ctx L j p f I so ta + conv37Charge b c ctx L j p f I so ta := by
  unfold conv37Charge; ring

public theorem chg37_lin (a b : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (bb : Option (Fin L.G)) :
    chg37 (a + b) ctx L Ps padS padD u j t p bb =
      chg37 a ctx L Ps padS padD u j t p bb + chg37 b ctx L Ps padS padD u j t p bb := by
  unfold chg37; simp only [conv37Charge_lin]; ring

public theorem conv37Charge_mono {a b : ℕ} (h : a ≤ b) (c : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily)
    (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    conv37Charge a c ctx L j p f I so ta ≤ conv37Charge b c ctx L j p f I so ta := by
  unfold conv37Charge
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

public theorem conv37Charge_ge_leg (K c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    K * (legPieceCost37 ctx L j p f I so ta + n + 1) ≤ conv37Charge K c ctx L j p f I so ta := by
  unfold conv37Charge
  have hQ : 0 < (lg31 n + 1) ^ c := pow_pos (Nat.succ_pos _) c
  rw [show legPieceCost37 ctx L j p f I so ta + n + 1 = 1 + n + legPieceCost37 ctx L j p f I so ta
    by ring]
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right K hQ)

public theorem conv37Charge_ge (K c : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) (I : Finset (Fin n))
    (so ta : Fin n ≃ Fin n) :
    K * (n + 1) ≤ conv37Charge K c ctx L j p f I so ta := by
  have := conv37Charge_add 0 K c ctx L j p f I so ta
  rw [Nat.zero_add] at this
  omega

public theorem s11_le_conv37 {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
    (c : ℕ) {j : Fin ctx.rounds}
    {t : Fin ctx.σ} {p : Fin L.count} {I : Finset (Fin n)} {π : Fin n ≃ Fin n}
    {oA oB uu oU : Fin n → List (ℕ × ℕ)} (ok : Batch36Ok ctx L u j t p I π oA oB uu oU)
    (hI : I ⊆ L.piece p) (soA soB : Fin n ≃ Fin n) {uc : Fin n → ℕ}
    (huc : ∀ v ∈ L.piece p \ L.bd, uc v ≤ 1000 * ((oA v).length + (oB v).length + 1)) :
    ∑ v ∈ L.piece p \ L.bd, uc v + 1000 * ((L.piece p).card + 1) ≤
      conv37Charge 2000 c ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I soA π +
        conv37Charge 1000 c ctx L j p (.typed ((t : ℕ) + 1)) I soB π := by
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have sA : ∑ v ∈ L.piece p, (oA v).length =
      ∑ v ∈ I, ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) π v := by
    rw [← Finset.sum_subset hI fun v hP hn ↦ by rw [ok.haOff v hP hn]; rfl]
    exact Finset.sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ π v (ok.ha v hv)
  have sB : ∑ v ∈ L.piece p, (oB v).length =
      ∑ v ∈ I, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) π v := by
    rw [← Finset.sum_subset hI fun v hP hn ↦ by rw [ok.hbOff v hP hn]; rfl]
    exact Finset.sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ π v (ok.hb v hv)
  have hA : ∑ v ∈ I, ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) π v ≤
      legPieceCost37 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I soA π := by
    unfold legPieceCost37; omega
  have hB : ∑ v ∈ I, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) π v ≤
      legPieceCost37 ctx L j p (.typed ((t : ℕ) + 1)) I soB π := by
    unfold legPieceCost37; omega
  have s1 : ∑ v ∈ L.piece p \ L.bd, uc v ≤
      ∑ v ∈ L.piece p \ L.bd, 1000 * ((oA v).length + (oB v).length + 1) :=
    Finset.sum_le_sum huc
  have s2 : ∑ v ∈ L.piece p \ L.bd, 1000 * ((oA v).length + (oB v).length + 1) ≤
      ∑ v ∈ L.piece p, 1000 * ((oA v).length + (oB v).length + 1) :=
    Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have s3 : ∑ v ∈ L.piece p, 1000 * ((oA v).length + (oB v).length + 1) =
      1000 * ∑ v ∈ L.piece p, (oA v).length + 1000 * ∑ v ∈ L.piece p, (oB v).length +
        1000 * (L.piece p).card := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.card_eq_sum_ones, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  have cA := conv37Charge_ge_leg 2000 c ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I soA π
  have cB := conv37Charge_ge_leg 1000 c ctx L j p (.typed ((t : ℕ) + 1)) I soB π
  linarith

public theorem acc37Append_le_conv {ctx : Section74Context n} {L : StaticData74 n}
    (hv : L.Valid ctx.point ctx.Δ) (c : ℕ)
    (j : Fin ctx.rounds) (p : Fin L.count) (f : RoundRowFamily) {I : Finset (Fin n)}
    (so ta : Fin n ≃ Fin n) {o : Fin n → List (ℕ × ℕ)} (hI : I ⊆ L.piece p)
    (off : ∀ v ∈ L.piece p, v ∉ I → o v = [])
    (ok : ∀ v ∈ I, RunsOk31 ta (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (o v)) :
    50 * runsBefore (L.pieceRows74 p o) (L.pieceRows74 p o).length + 104 * (L.piece p).card +
      80 ≤ conv37Charge 104 c ctx L j p f I so ta := by
  rw [runsBefore_pieceRows74 hv]
  have e1 : ∑ v ∈ L.piece p, (o v).length = ∑ v ∈ I, (o v).length :=
    (Finset.sum_subset hI fun v hP hn ↦ by rw [off v hP hn]; rfl).symm
  have e2 : ∑ v ∈ I, (o v).length = ∑ v ∈ I, ch31Runs ctx L j p f ta v :=
    Finset.sum_congr rfl fun v hv' ↦ ch31_length_eq ctx L j p f ta v (ok v hv')
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hle : ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤ legPieceCost37 ctx L j p f I so ta := by
    unfold legPieceCost37; omega
  have g := conv37Charge_ge_leg 104 c ctx L j p f I so ta
  omega

end Sem

section Cand

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem cand37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {g : Fin L.G} {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ))
    (c181 : Holds m 181 g) (hg : DenseGrp L ctx.Δ g) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : padD j g u = []) :
    MemSpec (dCand37 bfs (symPar33 (.auxiliary t))) m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (J ∪ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (cumRows36 ctx L u j t p)))
        (cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g),
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 g ∧ FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m m' ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
      k ≤ (if (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty then
          chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p (some g) + ordCost33 T n ctx.Δ
        else 144 * (L.piece p).card + 198) := by
  set I := hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g) with hIdef
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hcur : cur ≤ acc36Base n + seg n := by omega
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  unfold dCand37
  refine MemSpec.bind (scanD36_spec st pre.cur.keep.dir pre.c178 pre.words (j := (j : ℕ))
    (τ := (t : ℕ) + 1) (gC := 181) ⟨by omega, by omega⟩ c181 hg) ?_
  rintro k₁ m₁ ⟨so, F₁, hk₁⟩
  have pre₁ := pre.local hbfs F₁ (scan36Writes_local n)
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181 (by omega) fun w ↦ by
    have := local36_num n _ (scan36Writes_local n _ w); omega
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦ by
    have := local36_num n x (scan36Writes_local n x h); omega
  have c52 := so.2.2
  unfold Holds at c52
  by_cases hne : I.Nonempty
  · have hc : 0 < I.card := Finset.card_pos.2 hne
    have hcn : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    refine MemSpec.iteCell_nonzero c52 (ofNat_word_ne_zero hc (lt_of_le_of_lt hcn (by omega))) ?_
    refine MemSpec.bind (bt37DenseRest_spec hbfs pre₁ hp hpP ht (gC := 181)
      ⟨by omega, by omega, by omega, by omega⟩ g₁ hg hΔ hd hpad hne so) ?_
    rintro k₂ m₂ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₂, -, g₂, F₂, hk₂⟩
    have acc₂ := acc₁.of_frame F₂ (by omega) fun x l u h ↦
      (batch36Writes_off n x h).2.1 ⟨by omega, by omega⟩
    have on := batch36Ok_hu_cum ok
    have hIP := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)
    have sl := sum_len_batch36 hIP ok.huOff on
    have rb := runsBefore_pieceRows74 hv p oU
    have len := L.pieceRows74_length p oU
    refine MemSpec.mono (acc36Append_spec pre₂.cur.keep.static p pre₂.c178 len l8 acc₂
      (by rw [rb, sl]; omega)) ?_
    rintro k₃ m₃ ⟨acc₃, -, -, -, F₃, hk₃⟩
    have a1 := acc37Append_le_conv hv 2 j p (.cumulative ((t : ℕ) + 1))
      (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u) (ordC33 ctx u j t) hIP ok.huOff ok.hu
    rw [rb, sl] at acc₃
    have pre₃ := batchPre37_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
    have acc₃' := acc₃.congr fun s hs ↦ accUpd36_batch hv p ok.huOff on hs
    refine ⟨pre₃, acc₃', holds_frame F₃ g₂ (by omega) (by unfold acc36W9 acc36Low; omega),
      ((F₁.mono fun a h ↦ Or.inl (Or.inl (scan36Writes_local n a h))).trans
        (F₂.mono fun a h ↦ Or.inl h)).trans (F₃.mono fun a h ↦ Or.inr (Or.inl h)),
      fun _ ↦ ⟨oA, oB, uu, oU, ok⟩, ?_⟩
    simp only [hne, ↓reduceIte]
    have a2 := s11_le_conv37 2 ok hIP (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) huc
    have a3 := conv37Charge_ge 1400 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I
      (ordC33 ctx u j (prevType31 t)) (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)
    have hn : 1 ≤ n := by
      obtain ⟨v, -⟩ := hne
      exact Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; exact v.elim0
    have hDD : ctx.Δ ≤ ctx.Δ ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    unfold chg37
    exact cand36_cost_absorb (by omega) hk₁ hk₂ hk₃ a2 a1 a3 Pn (hDD.trans hΔ) hn
      (by rw [show convCoef37 + 3400 = convCoef37 + 1400 + 2000 by ring, conv37Charge_lin,
          conv37Charge_lin])
      (by rw [show convCoef37 + 3400 = convCoef37 + 1000 + 2400 by ring, conv37Charge_lin,
            conv37Charge_lin]
          omega)
      (by rw [show convCoef37 + 3400 = convCoef37 + 104 + 3296 by ring, conv37Charge_lin,
            conv37Charge_lin]
          omega)
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have h0 : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).card = 0 := by
      rw [← hIdef, he]; rfl
    rw [h0] at c52
    refine MemSpec.iteCell_zero c52 ?_
    refine MemSpec.mono (skipStmt_spec m₁) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨pre₁, ?_, g₁, F₁.mono fun a h ↦ Or.inl (Or.inl (scan36Writes_local n a h)),
      fun h ↦ absurd h hne, ?_⟩
    · rw [he, Finset.union_empty, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
      exact acc₁
    · simp only [hne, ↓reduceIte]; omega

set_option maxHeartbeats 400000 in

public theorem sCand37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {J : Finset (Fin n)} {cur : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 J (cumRows36 ctx L u j t p))) cur)
    (cap : cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n)
    (hp : p ∈ selected35 ctx L) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n) :
    MemSpec sCand37 m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (J ∪ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (cumRows36 ctx L u j t p)))
        (cur + 3 * ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none,
          (cumRows36 ctx L u j t p v).length) ∧
      FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m m' ∧
      ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t Ps padS padD j none u)) ∧
      k ≤ spCost37 ctx L Ps padS padD u j t p := by
  set I := hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none with hIdef
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have Fa := lay33_facts n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hcur : cur ≤ acc36Base n + seg n := by omega
  have Pn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have σ36 := st.sigma_eq
  have c193 : Holds m 193 n := st.dirs.dir.1
  unfold sCand37
  refine MemSpec.bind (batchReady36_sparse (Ps := Ps) (padD := padD) t ht σ36 pre.cur.sparse
    pre.cur.keep.dir c193 pre.c182) ?_
  rintro k₁ m₁ ⟨bor, F₁, hk₁⟩
  have hF := fun a h ↦ stage36_frame n a h
  have K₁ := keep37_low pre.cur.keep F₁ (fun a h ↦ (hF a h).1) (fun a h ↦ (hF a h).2.1)
  have cur₁ := cur37_type33_frame hbfs pre.cur (F₁.mono fun a h ↦ (hF a h).1) K₁.static
    K₁.posClean
  have pre₁ := pre.frame F₁ cur₁ (fun a h ↦ ⟨(hF a h).2.2.1, (hF a h).2.2.2.1, (hF a h).2.2.2.2.1⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.1 ⟨l, u⟩) (fun a l u h ↦ (hF a h).2.2.2.2.2.2.1 ⟨l, u⟩)
    (fun a l u h ↦ (hF a h).2.2.2.2.2.2.2.1 ⟨l, u⟩)
  have acc₁ := acc.of_frame F₁ (by omega) fun x l u h ↦
    (batch36Writes_off n x (Or.inr (Or.inr (Or.inl h)))).2.1 ⟨by omega, by omega⟩
  refine MemSpec.bind (scanS36_spec pre₁.cur.keep.static pre₁.cur.keep.dir pre₁.c178 pre₁.words
    (j := (j : ℕ)) (τ := (t : ℕ) + 1) hΔ) ?_
  rintro k₂ m₂ ⟨so, F₂, hk₂⟩
  have off₂ : ∀ a, scan36Writes n a → local36Writes n a := scan36Writes_local n
  have pre₂ := pre₁.local hbfs F₂ off₂
  have bor₂ : BatchOrderReady36 ctx L Ps padS padD u j t none m₂ := by
    obtain ⟨e, -⟩ := slot33_bounds n (show slot33StageSrc ≤ 180 by decide)
    have e' : lay31OrdSlot n slot33StageSrc = 29 * seg n + 2 * n := by
      rw [e]; unfold slot33StageSrc; ring
    exact SlotWords33.frame bor (by decide) F₂ fun a l u w ↦ by
      have := local36_num n a (off₂ a w); omega
  have acc₂ := acc₁.of_frame F₂ (by omega) fun x l u h ↦ by
    have := local36_num n x (off₂ x h); omega
  have F₁₂ : FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m m₂ :=
    (F₁.mono fun a h ↦ Or.inl (Or.inr (Or.inr (Or.inl h)))).trans
      (F₂.mono fun a h ↦ Or.inl (Or.inl (off₂ a h)))
  have c52 := so.2.2
  unfold Holds at c52
  by_cases hne : I.Nonempty
  · have hc : 0 < I.card := Finset.card_pos.2 hne
    have hcn : I.card ≤ n := (Finset.card_le_univ _).trans (by simp)
    refine MemSpec.iteCell_nonzero c52 (ofNat_word_ne_zero hc (lt_of_le_of_lt hcn (by omega))) ?_
    refine MemSpec.bind (calls37_post hbfs pre₂ hp ht (hBatch_sub_H ctx L _ j _ p _) bor₂
      so.1) ?_
    rintro k₃ m₃ ⟨oA, oB, uu, oU, uc, ok, huc, l8, pre₃, -, F₃, hk₃⟩
    have acc₃ := acc₂.of_frame F₃ (by omega) fun x l u h ↦
      (batch36Writes_off n x (Or.inr (Or.inr (Or.inr h)))).2.1 ⟨by omega, by omega⟩
    have on := batch36Ok_hu_cum ok
    have hIP := hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none
    have sl := sum_len_batch36 hIP ok.huOff on
    have rb := runsBefore_pieceRows74 hv p oU
    have len := L.pieceRows74_length p oU
    refine MemSpec.mono (acc36Append_spec pre₃.cur.keep.static p pre₃.c178 len l8 acc₃
      (by rw [rb, sl]; omega)) ?_
    rintro k₄ m₄ ⟨acc₄, -, -, -, F₄, hk₄⟩
    have a1 := acc37Append_le_conv hv 2 j p (.cumulative ((t : ℕ) + 1))
      (pi36 ctx L ctx.Δ t Ps padS padD j none u) (ordC33 ctx u j t) hIP ok.huOff ok.hu
    rw [rb, sl] at acc₄
    have pre₄ := batchPre37_acc hbfs pre₃ (F₄.mono fun x h ↦ Or.inl h)
    have acc₄' := acc₄.congr fun s hs ↦ accUpd36_batch hv p ok.huOff on hs
    refine ⟨pre₄, acc₄', (F₁₂.trans (F₃.mono fun a h ↦ Or.inl (Or.inr (Or.inr (Or.inr h))))).trans
      (F₄.mono fun a h ↦ Or.inr (Or.inl h)), fun _ ↦ ⟨oA, oB, uu, oU, ok⟩, ?_⟩
    have a2 := s11_le_conv37 2 ok hIP (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) huc
    have a3 := conv37Charge_ge 1400 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) I
      (ordC33 ctx u j (prevType31 t)) (pi36 ctx L ctx.Δ t Ps padS padD j none u)
    have hn : 1 ≤ n := by
      obtain ⟨v, -⟩ := hne
      exact Nat.one_le_iff_ne_zero.2 fun h ↦ by subst h; exact v.elim0
    unfold spCost37
    simp only [← hIdef, hne, ↓reduceIte]
    unfold chg37
    exact sp36_cost_absorb (by omega) hk₁ hk₂ hk₃ hk₄ a2 a1 a3 Pn hn
      (by rw [show convCoef37 + 3400 = convCoef37 + 1400 + 2000 by ring, conv37Charge_lin,
          conv37Charge_lin])
      (by rw [show convCoef37 + 3400 = convCoef37 + 1000 + 2400 by ring, conv37Charge_lin,
            conv37Charge_lin]
          omega)
      (by rw [show convCoef37 + 3400 = convCoef37 + 104 + 3296 by ring, conv37Charge_lin,
            conv37Charge_lin]
          omega)
  · have he : I = ∅ := Finset.not_nonempty_iff_eq_empty.1 hne
    have h0 : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).card = 0 := by
      rw [← hIdef, he]; rfl
    rw [h0] at c52
    refine MemSpec.iteCell_zero c52 ?_
    refine MemSpec.mono (skipStmt_spec m₂) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨pre₂, ?_, F₁₂, fun h ↦ absurd h hne, ?_⟩
    · rw [he, Finset.union_empty, Finset.sum_empty, Nat.mul_zero, Nat.add_zero]
      exact acc₂
    · unfold spCost37
      simp only [← hIdef, hne, ↓reduceIte]
      omega

end Cand

section Body

variable {n : ℕ}

set_option maxHeartbeats 400000 in

public theorem body37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x i : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p x) (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p x,
        (cumRows36 ctx L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p + x)) (c183 : Holds m 183 (i + 1))
    (hx : x < L.pieceGrpCount p)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (body37 bfs (symPar33 (.auxiliary t))) m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1))
          (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' 181 (L.pieceGrpStart p + (x + 1)) ∧ Holds m' 183 i ∧
      FrameOn (fun a ↦ (40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183 ∨ batch36Writes n a ∨ acc36W n a)
        m m' ∧
      (∀ h : L.pieceGrpStart p + x < L.G,
        (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some ⟨L.pieceGrpStart p + x, h⟩)).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
          (some ⟨L.pieceGrpStart p + x, h⟩))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some ⟨L.pieceGrpStart p + x, h⟩) u)) ∧
      k ≤ 96 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + x) := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have LF := lay36_facts n
  obtain ⟨e8, e9, eB, quad, low, fit, eS⟩ := acc36_lay n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have hGle := hv.pieceGrp_le p
  have hG : L.pieceGrpStart p + x < L.G := by omega
  have Gn := st.sizes.2.2
  set g : Fin L.G := ⟨L.pieceGrpStart p + x, hG⟩ with hgdef
  set D := done36 ctx L j ((t : ℕ) + 1) p x with hD
  have hsucc := done36_succ ctx L j ((t : ℕ) + 1) p x hG
  have hdisj := done36_disj ctx L j ((t : ℕ) + 1) p x hG
  have hDH := done36_sub ctx L j ((t : ℕ) + 1) p x
  have hIH := hBatch_sub_H ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)
  have hHP := routeSet33_sub ctx L j ((t : ℕ) + 1) p .h
  have capU : acc36Start n (L.piece p).card + 3 * (∑ v ∈ D, (cumRows36 ctx L u j t p v).length +
      ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g), (cumRows36 ctx L u j t p v).length) ≤
      acc36Base n + seg n := by
    have := cap36 (u := u) (j := j) (t := t) (S := D ∪ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
      (some g)) (Finset.union_subset (hDH.trans hHP) (hIH.trans hHP))
    rwa [sum_union36 hdisj] at this
  have capD : acc36Start n (L.piece p).card + 3 * ∑ v ∈ D, (cumRows36 ctx L u j t p v).length ≤
      acc36Base n + seg n := cap36 (hDH.trans hHP)
  have c181' : Holds m 181 g := c181
  unfold body37
  refine MemSpec.bind (flag36_spec st hΔ c181') ?_
  rintro k₁ m₁ ⟨fl, F₁, hk₁⟩
  have W₁ : ∀ a, 40 ≤ a ∧ a < 70 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega, by omega,
    by omega⟩
  have pre₁ := batchPre37_misc hbfs pre F₁ W₁
  have acc₁ := acc36_misc acc F₁ rfl capD W₁
  have g₁ : Holds m₁ 181 g := holds_frame F₁ c181' (by omega) (by omega)
  have i₁ : Holds m₁ 183 (i + 1) := holds_frame F₁ c183 (by omega) (by omega)

  have mid : MemSpec (iteCell 69 (dCand37 bfs (symPar33 (.auxiliary t))) skipStmt) m₁
      fun k m' ↦
        BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
        AccAt36 m' (acc36Base n) (L.piece p).card
          (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (x + 1)) (cumRows36 ctx L u j t p)))
          (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
            (cumRows36 ctx L u j t p v).length) ∧
        Holds m' 181 g ∧ Holds m' 183 (i + 1) ∧
        FrameOn (fun a ↦ batch36Writes n a ∨ acc36W n a) m₁ m' ∧
        ((hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
          BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
            (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
        k ≤ 4 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + x) := by
    unfold Holds at fl
    rw [hsucc, sum_union36 hdisj]
    by_cases hdg : DenseGrp L ctx.Δ g
    · have hle : ¬ L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
      simp only [hle, ↓reduceIte] at fl
      refine MemSpec.iteCell_zero fl ?_
      refine MemSpec.mono (cand37_spec (Ps := Ps) (padD := padD) (T := T) hbfs pre₁ acc₁
        (by omega) hp hpP ht g₁ hdg hΔ hd (hpad g)) ?_
      rintro k m' ⟨pre', acc', g', F', rec, hk⟩
      have i' : Holds m' 183 (i + 1) := holds_frame F' i₁ (by omega) fun w ↦ by
        have := ctl36_off n 183 (by omega) (by omega); tauto
      refine ⟨pre', ?_, g', i', F', rec, ?_⟩
      · rw [Nat.mul_add, ← Nat.add_assoc]; exact acc'
      · unfold candCost37
        simp only [hG, ↓reduceDIte]
        rw [← hgdef]
        simp only [hdg, ↓reduceIte]
        omega
    · have hle : L.groupSize g * ctx.Δ ^ 2 ≤ n := by unfold DenseGrp at hdg; omega
      simp only [hle, ↓reduceIte] at fl
      have he := hBatch_some_empty ctx L (j : ℕ) ((t : ℕ) + 1) p hdg
      refine MemSpec.iteCell_nonzero fl (ofNat_word_ne_zero (by omega) (by omega)) ?_
      refine MemSpec.mono (skipStmt_spec m₁) ?_
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨pre₁, ?_, g₁, i₁, FrameOn.refl _ _, fun h ↦ by rw [he] at h; simp at h, ?_⟩
      · rw [he, Finset.union_empty, Finset.sum_empty, Nat.add_zero]; exact acc₁
      · unfold candCost37
        simp only [hG, ↓reduceDIte]
        rw [← hgdef]
        simp only [hdg, ↓reduceIte]
        omega
  refine MemSpec.bind mid ?_
  rintro k₂ m₂ ⟨pre₂, acc₂, g₂, i₂, F₂, rec, hk₂⟩
  have capD' : acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (x + 1),
      (cumRows36 ctx L u j t p v).length ≤ acc36Base n + seg n := by
    rw [hsucc, sum_union36 hdisj]; omega
  refine MemSpec.bind (addConstCell_spec (dst := 181) (k := 1) (a := L.pieceGrpStart p + x)
    g₂ (by omega) (by omega) (by omega)) ?_
  rintro k₃ m₃ ⟨rfl, rfl⟩
  have F₃ : FrameOn (fun a ↦ a = 181) m₂ (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) := by vr_frame
  have i₃ : Holds (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183 (i + 1) :=
    holds_frame F₃ i₂ (by omega) (by omega)
  unfold Holds at i₃
  refine MemSpec.mono (subConstCell_spec (dst := 183) (k := 1) (a := i + 1) i₃ (by omega)
    (by omega) (by omega) (by omega)) ?_
  rintro k₄ m₄ ⟨rfl, rfl⟩
  have F₄ : FrameOn (fun a ↦ a = 181 ∨ a = 183) m₂ (cellUpdate (cellUpdate m₂ 181
      (.word (BitVec.ofNat (wordWidth 96 n) (L.pieceGrpStart p + x + 1)))) 183
      (.word (BitVec.ofNat (wordWidth 96 n) (i + 1 - 1)))) := by vr_frame
  have W₄ : ∀ a, a = 181 ∨ a = 183 → misc36W n a := fun a h ↦ Or.inl ⟨by omega, by omega,
    by omega, by omega⟩
  refine ⟨batchPre37_misc hbfs pre₂ F₄ W₄, acc36_misc acc₂ F₄ rfl capD' W₄, by vr_val, by vr_val,
    ((F₁.mono fun a h ↦ Or.inl h).trans (F₂.mono fun a h ↦ Or.inr (Or.inr (Or.inr h)))).trans
      (F₄.mono fun a h ↦ Or.inr (by omega)), fun h hne ↦ rec hne, by omega⟩

set_option maxHeartbeats 400000 in

public theorem loop37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crow rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x₁ x₂ x₃ : ℕ}
    (pre : BatchPre37 Ready ctx L padS u j t p crow rowB m)
    (acc : AccAt36 m (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p 0) (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p 0,
        (cumRows36 ctx L u j t p v).length))
    (c181 : Holds m 181 (L.pieceGrpStart p)) (c183 : Holds m 183 (L.pieceGrpCount p))
    (s₁ : Holds m (sv36 n) x₁) (s₂ : Holds m (sv36 n + 1) x₂) (s₃ : Holds m (sv36 n + 2) x₃)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (whileCell 183 (body37 bfs (symPar33 (.auxiliary t)))) m fun k m' ↦
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      AccAt36 m' (acc36Base n) (L.piece p).card
        (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p)))
        (acc36Start n (L.piece p).card + 3 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
          (cumRows36 ctx L u j t p v).length) ∧
      Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
      FrameOn (loop36W n) m m' ∧
      (∀ g : Fin L.G, (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
          (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
      k ≤ ∑ y ∈ Finset.range (L.pieceGrpCount p),
          (100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + y)) + 3 := by
  have st := pre.cur.keep.static
  have hv := st.valid
  have hbig := word_big n
  have hGle := hv.pieceGrp_le p
  have Gn := st.sizes.2.2
  have eS := (sv36_eq n).1
  have big := (lay36_facts n).2.2.2.2.2.2.2.2.2.2
  have hseg := (lay36_facts n).2.2.2.2.2.2.2.2.2.1
  set cnt := L.pieceGrpCount p with hcnt
  set sg := L.pieceGrpStart p with hsg
  let Inv : ℕ → Mem (wordWidth 96 n) → ℕ → Prop := fun i m' a ↦
    i ≤ cnt ∧ BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
    AccAt36 m' (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 (done36 ctx L j ((t : ℕ) + 1) p (cnt - i))
        (cumRows36 ctx L u j t p)))
      (acc36Start n (L.piece p).card + 3 * ∑ v ∈ done36 ctx L j ((t : ℕ) + 1) p (cnt - i),
        (cumRows36 ctx L u j t p v).length) ∧
    Holds m' 181 (sg + (cnt - i)) ∧ Holds m' 183 i ∧
    Holds m' (sv36 n) x₁ ∧ Holds m' (sv36 n + 1) x₂ ∧ Holds m' (sv36 n + 2) x₃ ∧
    FrameOn (loop36W n) m m' ∧
    (∀ g : Fin L.G, (g : ℕ) < sg + (cnt - i) →
      (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty →
      BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g))
        (pi36 ctx L ctx.Δ t Ps padS padD j (some g) u)) ∧
    a ≤ ∑ y ∈ Finset.range (cnt - i),
      (100 + candCost37 T ctx L Ps padS padD u j t p (sg + y))
  have start : Inv cnt m 0 := by
    refine ⟨le_rfl, pre, ?_, ?_, c183, s₁, s₂, s₃, FrameOn.refl _ _, fun g hg _ ↦ ?_, by simp⟩
    · rw [Nat.sub_self]; exact acc
    · rw [Nat.sub_self, Nat.add_zero]; exact c181
    · rw [Nat.sub_self, Nat.add_zero] at hg
      exfalso
      obtain ⟨v, hv'⟩ := ‹(hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p (some g)).Nonempty›
      have := owned_of_nonempty hv (j : ℕ) ((t : ℕ) + 1) p ⟨v, hv'⟩
      omega
  refine MemSpec.mono (MemSpec.whileCell_acc (slot := 183) Inv (by omega)
    (fun i m' a h ↦ ⟨by have := h.1; omega, h.2.2.2.2.1⟩) ?_ start) ?_
  · rintro i m₁ a ⟨hi, pre₁, acc₁, c181₁, c183₁, s₁₁, s₂₁, s₃₁, F₁, rec₁, ha⟩
    have ex : cnt - i = cnt - (i + 1) + 1 := by omega
    refine MemSpec.mono (body37_spec (Ps := Ps) (padD := padD) (T := T) hbfs pre₁ acc₁ c181₁
      c183₁ (by omega) hp hpP ht hΔ hd hpad) ?_
    rintro k m₂ ⟨pre₂, acc₂, c181₂, c183₂, F₂, rec₂, hk⟩
    have off : ∀ q, q < 3 → ¬ loop36W n (sv36 n + q) := fun q hq w ↦
      sv36_loop_off n _ w ⟨by omega, by omega⟩
    have off0 : ¬ loop36W n (sv36 n) := fun w ↦ sv36_loop_off n _ w ⟨le_rfl, by omega⟩
    refine ⟨by omega, pre₂, ?_, ?_, c183₂, holds_frame F₂ s₁₁ (by omega) off0,
      holds_frame F₂ s₂₁ (by omega) (off 1 (by omega)),
      holds_frame F₂ s₃₁ (by omega) (off 2 (by omega)), F₁.trans F₂, fun g hg hne ↦ ?_, ?_⟩
    · rw [ex]; exact acc₂
    · rw [ex]; exact c181₂
    · rw [ex] at hg
      by_cases hgx : (g : ℕ) < sg + (cnt - (i + 1))
      · exact rec₁ g hgx hne
      · have e : g = ⟨sg + (cnt - (i + 1)), by omega⟩ := Fin.ext (by simp; omega)
        rw [e] at hne ⊢
        exact rec₂ _ hne
    · have hk' : k ≤ 96 + candCost37 T ctx L Ps padS padD u j t p
          (sg + (cnt - (i + 1))) := hk
      rw [ex, Finset.sum_range_succ]
      omega
  · rintro k m' ⟨a', ⟨-, pre', acc', -, -, s₁', s₂', s₃', F', rec', ha'⟩, hk⟩
    rw [Nat.sub_zero, done36_all hv] at acc'
    rw [Nat.sub_zero] at ha' rec'
    refine ⟨pre', acc', s₁', s₂', s₃', F', fun g hne ↦ rec' g ?_ hne, by omega⟩
    have := owned_of_nonempty hv (j : ℕ) ((t : ℕ) + 1) p hne
    omega

end Body

section Main

variable {n : ℕ}

@[expose] public noncomputable def hLoop37Cost (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n)
    (Ps : ℕ → Finset (Fin L.count)) (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) : ℕ :=
  (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
      (ordC33 ctx u j (prevType31 t)) + cv33SetCost) +
    50 + (30 * (L.piece p).card + 78) + spCost37 ctx L Ps padS padD u j t p + 120 +
    (∑ y ∈ Finset.range (L.pieceGrpCount p),
      (100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + y)) + 3) +
    (50 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length +
      101 * (L.piece p).card + 75) + 70

set_option maxHeartbeats 400000 in

public theorem hLoop37_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {ctx : Section74Context n}
    {L : StaticData74 n}
    {Ps : ℕ → Finset (Fin L.count)} {padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)}
    {padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)} {u : Draws33 ctx}
    {j : Fin ctx.rounds} {t : Fin ctx.σ} {p : Fin L.count} {crowP rowB : Fin n → List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} {x₂ x₃ : ℕ}
    (pre : SavePre37 Ready ctx L padS u j t p crowP rowB m)
    (c181 : Holds m 181 x₂) (c183 : Holds m 183 x₃)
    (hp : p ∈ selected35 ctx L) (hpP : p ∈ Ps j) (ht : 0 < (t : ℕ)) (hΔ : ctx.Δ ^ 2 ≤ n)
    (hd : depth33 ctx j < 2 ^ wordWidth 96 n) (hpad : ∀ g, padD j g u = []) :
    MemSpec (hLoop37 bfs t) m fun k m' ↦ ∃ crow : Fin n → List (ℕ × ℕ),
      (∀ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, crow v = crowP v) ∧
      (∀ v ∈ L.piece p, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h → crow v = []) ∧
      RowList74 m' (slotBase74 n 8) (L.pieceRows74 p
        (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) ∧
      (∀ b : Option (Fin L.G), (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty →
        BRec36 ctx L u j t p (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b)
          (pi36 ctx L ctx.Δ t Ps padS padD j b u)) ∧
      BatchPre37 Ready ctx L padS u j t p crow rowB m' ∧
      Holds m' convRCell74 (pieceGround74 ctx L p).card ∧ Holds m' 181 x₂ ∧ Holds m' 183 x₃ ∧
      Holds m' ctl31Leg (lay33Route n) ∧
      FrameOn (type36PortWrites n) m m' ∧
      k ≤ hLoop37Cost T ctx L Ps padS padD u j t p := by
  have st₀ := pre.cur.keep.static
  have hv := st₀.valid
  have hbig := word_big n
  have LF := lay36_facts n
  have hseg := LF.2.2.2.2.2.2.2.2.2.1
  have big := LF.2.2.2.2.2.2.2.2.2.2
  have eS := (sv36_eq n).1
  obtain ⟨e8, e9, eB, quad, low, fit, eS'⟩ := acc36_lay n
  have hHP : routeSet33 ctx L j ((t : ℕ) + 1) p .h ⊆ L.piece p := routeSet33_sub ctx L j _ p _
  have svOff : ∀ (W : ℕ → Prop), (∀ a, W a → batch36Writes n a ∨ acc36W n a ∨ ty31CW n 1 a ∨
      a < 256) → ∀ q, q < 3 → ¬ W (sv36 n + q) := fun W hW q hq w ↦
    sv36_off n _ (hW _ w) ⟨by omega, by omega⟩
  unfold hLoop37

  refine MemSpec.bind (save37_spec hbfs pre hp ht) ?_
  rintro k₁ m₁ ⟨crow, cv, eqH, offH, pre₁, -, F₁, hk₁⟩
  have g175 : Holds m₁ 175 (pieceGround74 ctx L p).card := cv.2.2.2.2.2.1
  have W₁ : ∀ a, ty31CW n 1 a → type31Writes n a := fun a h ↦ ty31CW_type n 1 a h
  have c181₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c181
  have c183₁ := cell_keep_t31 F₁ W₁ (by omega) (by omega) (Or.inl (by omega)) c183

  refine MemSpec.bind (svCtl36_spec pre₁.cur.keep.dir pre₁.cur.keep.static.dirs.dir.1 g175
    c181₁ c183₁) ?_
  rintro k₂ m₂ ⟨s₁, s₂, s₃, F₂, hk₂⟩
  have pre₂ := batchPre37_misc hbfs pre₁ F₂ fun a h ↦ by
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr (Or.inr h)

  refine MemSpec.bind (acc36Init_spec pre₂.cur.keep.static p pre₂.c178) ?_
  rintro k₃ m₃ ⟨acc₃, -, -, F₃, hk₃⟩
  have pre₃ := batchPre37_acc hbfs pre₂ (F₃.mono fun x h ↦ Or.inl h)
  have o₃ := svOff (acc36W9 n) fun a h ↦ Or.inr (Or.inl (Or.inl h))
  have s₁₃ := holds_frame F₃ s₁ (by omega) (by simpa using o₃ 0 (by omega))
  have s₂₃ := holds_frame F₃ s₂ (by omega) (o₃ 1 (by omega))
  have s₃₃ := holds_frame F₃ s₃ (by omega) (o₃ 2 (by omega))
  have acc₃' : AccAt36 m₃ (acc36Base n) (L.piece p).card
      (posRow36 L p (restr36 ∅ (cumRows36 ctx L u j t p))) (acc36Start n (L.piece p).card) := by
    rw [posRow36_restr_empty]; exact acc₃

  refine MemSpec.bind (sCand37_spec (Ps := Ps) (padD := padD) hbfs pre₃ acc₃'
    (cap36 (hBatch_sub_piece ctx L ctx.Δ j ((t : ℕ) + 1) p none)) hp ht hΔ) ?_
  rintro k₄ m₄ ⟨pre₄, acc₄, F₄, recS, hk₄⟩
  rw [Finset.empty_union, ← done36_zero hv (j : ℕ) ((t : ℕ) + 1) p] at acc₄
  have o₄ := svOff (fun a ↦ batch36Writes n a ∨ acc36W n a) fun a h ↦ by tauto
  have s₁₄ := holds_frame F₄ s₁₃ (by omega) (by simpa using o₄ 0 (by omega))
  have s₂₄ := holds_frame F₄ s₂₃ (by omega) (o₄ 1 (by omega))
  have s₃₄ := holds_frame F₄ s₃₃ (by omega) (o₄ 2 (by omega))

  refine MemSpec.bind (ldG36_spec pre₄.cur.keep.static pre₄.c178) ?_
  rintro k₅ m₅ ⟨g₅, n₅, F₅, hk₅⟩
  have W₅ : ∀ a, ((40 ≤ a ∧ a < 70) ∨ a = 181 ∨ a = 183) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₅ := batchPre37_misc hbfs pre₄ F₅ W₅
  have acc₅ := acc36_misc acc₄ F₅ rfl (cap36 (done36_sub ctx L j _ p 0 |>.trans hHP)) W₅
  have s₁₅ := holds_frame F₅ s₁₄ (by omega) (by omega)
  have s₂₅ := holds_frame F₅ s₂₄ (by omega) (by omega)
  have s₃₅ := holds_frame F₅ s₃₄ (by omega) (by omega)

  refine MemSpec.bind (loop37_spec (Ps := Ps) (padD := padD) (T := T) hbfs pre₅ acc₅
    (by simpa using g₅) n₅ s₁₅ s₂₅ s₃₅ hp hpP ht hΔ hd hpad) ?_
  rintro k₆ m₆ ⟨pre₆, acc₆, s₁₆, s₂₆, s₃₆, F₆, recD, hk₆⟩

  refine MemSpec.bind (acc36Export_spec pre₆.cur.keep.static p pre₆.c178 acc₆ (cap36 hHP)) ?_
  rintro k₇ m₇ ⟨list, -, -, -, F₇, hk₇⟩
  have pre₇ := batchPre37_acc hbfs pre₆ (F₇.mono fun x h ↦ Or.inr h)
  have o₇ := svOff (acc36W8 n) fun a h ↦ Or.inr (Or.inl (Or.inr h))
  have s₁₇ := holds_frame F₇ s₁₆ (by omega) (by simpa using o₇ 0 (by omega))
  have s₂₇ := holds_frame F₇ s₂₆ (by omega) (o₇ 1 (by omega))
  have s₃₇ := holds_frame F₇ s₃₆ (by omega) (o₇ 2 (by omega))

  refine MemSpec.mono (rsCtl36_spec pre₇.cur.keep.dir pre₇.cur.keep.static.dirs.dir.1 s₁₇ s₂₇
    s₃₇) ?_
  rintro k₈ m₈ ⟨r175, r181, r183, r191, F₈, hk₈⟩
  have W₈ : ∀ a, (a = 66 ∨ a = 175 ∨ a = 181 ∨ a = 183 ∨ a = 191) → misc36W n a := fun a h ↦
    Or.inl ⟨by omega, by omega, by omega, by omega⟩
  have pre₈ := batchPre37_misc hbfs pre₇ F₈ W₈
  have list₈ : RowList74 m₈ (slotBase74 n 8) (L.pieceRows74 p
      (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))) := by
    rw [pieceRows74_eq_glRows]
    exact RowList74.of_same list (F₈.same fun i li _ ↦ by omega)
  have glT : glTot (posRow36 L p (restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (cumRows36 ctx L u j t p))) (L.piece p).card =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length := by
    rw [glTot_posRow36 hv, ← Finset.sum_subset hHP fun v _ hv ↦ by simp [restr36, hv]]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [restr36, hv]
  rw [glT] at hk₇
  refine ⟨crow, eqH, offH, list₈, ?_, pre₈, r175, r181, r183, r191, ?_, ?_⟩
  · rintro (_ | g) hne
    · exact recS hne
    · exact recD g hne
  · have G₂ : FrameOn (type36PortWrites n) m₁ m₂ := F₂.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have G₃ : FrameOn (type36PortWrites n) m₂ m₃ := F₃.mono fun a h ↦
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    have G₄ : FrameOn (type36PortWrites n) m₃ m₄ := F₄.mono fun a h ↦ by
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    have G₅ : FrameOn (type36PortWrites n) m₄ m₅ := F₅.mono fun a h ↦ by
      rcases h with h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have G₆ : FrameOn (type36PortWrites n) m₅ m₆ := F₆.mono fun a h ↦ by
      rcases h with h | h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    have G₇ : FrameOn (type36PortWrites n) m₆ m₇ := F₇.mono fun a h ↦
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))
    have G₈ : FrameOn (type36PortWrites n) m₇ m₈ := F₈.mono fun a h ↦ by
      rcases h with h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    exact ((((((((F₁.mono fun a h ↦ Or.inl h).trans G₂).trans G₃).trans G₄).trans G₅).trans
      G₆).trans G₇).trans G₈)
  · unfold hLoop37Cost
    omega

end Main

section Ledger

variable {n : ℕ}

public theorem hLoop37_reconcile {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    hLoop37Cost T ctx L Ps padS padD u j t p ≤
      hRoute36Calls (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta)
        ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
        (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
        (ordS33 ctx u j t) (ordC33 ctx u j t) +
      hLoop36Extra T ctx L u j t p := by
  classical
  set C : Option (Fin L.G) → ℕ := fun b ↦ chg37 (convCoef37 + 3400) ctx L Ps padS padD u j t p b
    with hC
  set NE : Option (Fin L.G) → Prop := fun b ↦
    (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p b).Nonempty with hNE
  let Cg : Fin L.G → ℕ := fun g ↦ if NE (some g) then C (some g) else 0
  let Og : Fin L.G → ℕ := fun g ↦ if NE (some g) then ordCost33 T n ctx.Δ else 0
  have per : ∀ x ∈ Finset.range (L.pieceGrpCount p),
      100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + x) ≤
        (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
        (if hx : L.pieceGrpStart p + x < L.G then Og ⟨_, hx⟩ else 0) +
          (100 + 144 * (L.piece p).card + 198) := by
    intro x _
    unfold candCost37
    by_cases hx : L.pieceGrpStart p + x < L.G
    · simp only [hx, ↓reduceDIte, Cg, Og]
      by_cases hd : DenseGrp L ctx.Δ ⟨L.pieceGrpStart p + x, hx⟩
      · by_cases hn : NE (some ⟨L.pieceGrpStart p + x, hx⟩)
        · have hn' : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
              (some ⟨L.pieceGrpStart p + x, hx⟩)).Nonempty := hn
          simp only [hd, hn', hn, ↓reduceIte, hC]
          omega
        · have hn' : ¬ (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p
              (some ⟨L.pieceGrpStart p + x, hx⟩)).Nonempty := hn
          simp only [hd, hn', hn, ↓reduceIte]
          omega
      · simp only [hd, ↓reduceIte]
        omega
    · simp only [hx, ↓reduceDIte]
      omega
  have sumC : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) ≤
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g) := by
    rw [q5_sum_pieceGroups hv p Cg]
    calc ∑ g ∈ q5PieceGroups L p, Cg g ≤ ∑ g, Cg g :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g) := by
          rw [cand36, Finset.sum_filter]
  have sumO : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (if hx : L.pieceGrpStart p + x < L.G then Og ⟨_, hx⟩ else 0) ≤
      (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
    rw [q5_sum_pieceGroups hv p Og]
    calc ∑ g ∈ q5PieceGroups L p, Og g ≤ ∑ g, Og g :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
          rw [cand36, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have loopS : ∑ x ∈ Finset.range (L.pieceGrpCount p),
      (100 + candCost37 T ctx L Ps padS padD u j t p (L.pieceGrpStart p + x)) ≤
      ∑ x ∈ Finset.range (L.pieceGrpCount p),
        (if hx : L.pieceGrpStart p + x < L.G then Cg ⟨_, hx⟩ else 0) +
      ∑ x ∈ Finset.range (L.pieceGrpCount p),
        (if hx : L.pieceGrpStart p + x < L.G then Og ⟨_, hx⟩ else 0) +
      L.pieceGrpCount p * (100 + 144 * (L.piece p).card + 198) := by
    refine (Finset.sum_le_sum per).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
  have memS : ∀ b, NE b → b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ) := by
    rintro b ⟨v, hv'⟩
    obtain ⟨h1, h2⟩ := (mem_hBatch ctx L ctx.Δ j _ p).1 hv'
    exact Finset.mem_image.2 ⟨v, h1, h2⟩
  have imgS : ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g) =
      ∑ b ∈ (cand36 ctx L j ((t : ℕ) + 1) p).image some, C b :=
    (Finset.sum_image fun a _ b _ h ↦ Option.some_injective _ h).symm
  have notNone : none ∉ (cand36 ctx L j ((t : ℕ) + 1) p).image some := by simp
  have subS : (cand36 ctx L j ((t : ℕ) + 1) p).image some ⊆
      (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ) := by
    intro b hb
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hb
    exact memS _ (Finset.mem_filter.1 hg).2
  have batches : (if NE none then C none else 0) + ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, C (some g)
      ≤ ∑ b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ), C b := by
    rw [imgS]
    by_cases hn : NE none
    · simp only [hn, ↓reduceIte]
      rw [← Finset.sum_insert notNone]
      exact Finset.sum_le_sum_of_subset (Finset.insert_subset (memS none hn) subS)
    · simp only [hn, ↓reduceIte, Nat.zero_add]
      exact Finset.sum_le_sum_of_subset subS
  have sp : spCost37 ctx L Ps padS padD u j t p ≤
      (if NE none then C none else 0) + (36 * n + 144 * (L.piece p).card + 278) := by
    unfold spCost37
    by_cases hn : NE none
    · have hn' : (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty := hn
      simp only [hn, hn', ↓reduceIte, hC]; omega
    · have hn' : ¬ (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none).Nonempty := hn
      simp only [hn, hn', ↓reduceIte]; omega
  have save := conv37Charge_mono (show convCoef37 ≤ convCoef37 + 3400 by omega) 2 ctx L j p
    (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
    (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j (prevType31 t))
  have hR : hRoute36Calls (fun f I so ta ↦ conv37Charge (convCoef37 + 3400) 2 ctx L j p f I so ta)
      ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L ctx.Δ)
      (fun b ↦ pi36 ctx L ctx.Δ t Ps padS padD j b u) (ordC33 ctx u j (prevType31 t))
      (ordS33 ctx u j t) (ordC33 ctx u j t) =
      conv37Charge (convCoef37 + 3400) 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (ordC33 ctx u j (prevType31 t))
        (ordC33 ctx u j (prevType31 t)) +
      ∑ b ∈ (routeSet33 ctx L j ((t : ℕ) + 1) p .h).image (batchOf L ctx.Δ), C b := rfl
  rw [hR]
  unfold hLoop37Cost hLoop36Extra
  omega

end Ledger

end BeyondImp037Loop

#print axioms BeyondImp037Loop.loop37Progs_eq
#print axioms BeyondImp037Loop.cur37_misc_frame
#print axioms BeyondImp037Loop.batchPre37_misc
#print axioms BeyondImp037Loop.conv37Charge_lin
#print axioms BeyondImp037Loop.chg37_lin
#print axioms BeyondImp037Loop.conv37Charge_mono
#print axioms BeyondImp037Loop.conv37Charge_ge_leg
#print axioms BeyondImp037Loop.conv37Charge_ge
#print axioms BeyondImp037Loop.s11_le_conv37
#print axioms BeyondImp037Loop.acc37Append_le_conv
#print axioms BeyondImp037Loop.cand37_spec
#print axioms BeyondImp037Loop.sCand37_spec
#print axioms BeyondImp037Loop.body37_spec
#print axioms BeyondImp037Loop.loop37_spec
#print axioms BeyondImp037Loop.hLoop37_spec
#print axioms BeyondImp037Loop.hLoop37_reconcile
