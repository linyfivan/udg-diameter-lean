module

public import BeyondImp038NPCatalogueAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038NPRowSafe

open Finset BaselineAudit ImproveAudit UDG.Ram UDG.Spec BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Lsd BeyondImp033Order BeyondImp033Ord BeyondImp033Rep
  BeyondImp033Spec BeyondImp033Selw BeyondImp033Prev BeyondImp033Views BeyondImp037Param
  BeyondImp036OrdBuild BeyondImp036Order BeyondImp036Partition BeyondImp036Sparse
  BeyondImp036Driver BeyondImp037Views BeyondImp037Sparse BeyondImp037Call BeyondImp038Stage
  BeyondImp038Param BeyondImp038NPCatalogue

variable {n : ℕ}

public theorem rowEntryAtC_spec {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    {L : StaticData74 n} {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool}
    (h : RowEntryAtC ctx m L c P r k lo hi nbr) :
    MemSpec (rowReport bfs74 128) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun u ↦
        (reportedRow ctx nbr lo hi k c u).toNat) m' ∧
      Holds m' (128 + 1) (P + n) ∧ Holds m' (128 + 9) (r + 1) ∧
      BfsReady74 ctx.point m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = 128 + 1 ∨ (128 + 9 ≤ i ∧ i < 128 + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps (bfsSteps74 bs74CB) 153 n :=
  rowReport_spec bfs74_seeds c h.st h.ready (by norm_num) (by norm_num) h.rowsLo h.rowsFit h.hk
    h.loFit h.hiFit h.wpCell h.kCell h.nbrCell h.loCell h.hiCell h.cxCell h.rcCell

public theorem rowEntryAtC_of_hyps {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    {L : StaticData74 n} {P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m ctx L) (ready : BfsReady74 ctx.point m)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (128 + 1) P) (kCell : Holds m (128 + 2) k)
    (nbrCell : m (BitVec.ofNat _ (128 + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (128 + 4) lo) (hiCell : Holds m (128 + 5) hi)
    (cxCell : Holds m (128 + 8) (regionBase n .input + 1 + 2 * c))
    (rcCell : Holds m (128 + 9) r) :
    RowEntryAtC ctx m L c P r k lo hi nbr :=
  ⟨st, ready, rowsLo, rowsFit, hk, loFit, hiFit, wpCell, kCell, nbrCell, loCell, hiCell, cxCell,
    rcCell⟩

private theorem succ_of_cell {w a i : ℕ} {m : Mem w} {v : BitVec w} (h : Holds m a i)
    (cell : m (BitVec.ofNat w a) = some (.word v)) (nz : v ≠ 0) : ∃ i', i = i' + 1 := by
  rcases i with _ | i'
  · rw [h] at cell
    exact absurd (Value.word.inj (Option.some.inj cell)).symm (by simpa using nz)
  · exact ⟨i', rfl⟩

section Generic

variable {Cat : CatOf38} {ctxOf : CtxOf38}

public theorem rowReport_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n} {m : Mem (wordWidth 96 n)} {c : Fin n} {P r k lo hi : ℕ} {nbr : Bool}
    (h : RowEntryAtC (ctxOf point L) m L c P r k lo hi nbr) :
    SafeAtG (Cat point) (rowReport bfs74 128) m :=
  SafeAtG.unit fun σ hσ ↦ hrow point L σ c P r k lo hi nbr (by rw [hσ]; exact h)

set_option maxHeartbeats 400000 in

public theorem sym33Program_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (u : Draws33 (ctxOf point L)) (j : ℕ)
    (v : View33 (ctxOf point L).σ) (s : Fin ((ctxOf point L).Δ ^ 2))
    (st : Static74 m (ctxOf point L) L)
    (ready : BfsReady74 (ctxOf point L).point m)
    (draws : DrawsAt33 (ctxOf point L) u m)
    (hk : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (cells : SymCells33 (ctxOf point L) j v s m) :
    SafeAtG (Cat point) (sym33Program bfs74) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, eDr, e27, e28, -, -, hseg, hw37, eIn, -⟩ :=
    ord33_facts n
  obtain ⟨c147, c148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := cells
  obtain ⟨pA1, pA2, pB1, pB2⟩ := symPar33_le st.sigma_eq v
  have hs := s.isLt
  obtain ⟨cap, dr⟩ := draws
  have du := dr s
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  unfold sym33Program
  refine SafeAtG.bind (symSetA_spec (Pb := lay33OrdCtl n) (DR := lay33Draws n)
    (IN := regionBase n .input + 1) (s := s.val) hW (by omega) (by omega) (by omega) (by omega)
    c147 c148 q0 q1 q2 q7 q8 q11 q12 du)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.symSetA_gCheck) ?_
  rintro k1 m1 ⟨a129, a130, a131, a132, a133, a136, a137, f1, -⟩
  have st1 := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 := go31_ready_of_frame bfs74_seeds ready (f1.mono fun a h ↦ by omega)
  have hA : RowEntryAtC (ctxOf point L) m1 L (u s) (lay33BitA n) 0 (depth33 (ctxOf point L) j)
      (symPar33 v).loA (symPar33 v).hiA (symPar33 v).nbrA :=
    rowEntryAtC_of_hyps (u s) st1 rd1 (by omega) (by omega) hk (by omega) (by omega) a129 a130
      a131 a132 a133 a136 a137
  refine SafeAtG.bind (rowEntryAtC_spec hA) (rowReport_safeC hrow hA) ?_
  rintro k2 m2 ⟨-, -, r2, rd2, st2, f2, -⟩
  have fT2 : FrameOn (sym33W n) m m2 :=
    (f1.mono fun a h ↦ by unfold sym33W; omega).trans (f2.mono fun a h ↦ by unfold sym33W; omega)
  have R2 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ sym33W n a → Holds m2 a v :=
    fun a v h fa wa ↦ go31_holds_frame h fT2 fa wa
  have b130 : Holds m2 130 (depth33 (ctxOf point L) j) :=
    go31_holds_frame a130 f2 (by omega) (by omega)
  have b136 : Holds m2 136 (regionBase n .input + 1 + 2 * (u s : ℕ)) :=
    go31_holds_frame a136 f2 (by omega) (by omega)
  refine SafeAtG.bind (symSetB_spec (Pb := lay33OrdCtl n) hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by unfold sym33W; omega))
    ((fT2.read (by omega) (by unfold sym33W; omega)).trans q3)
    (R2 _ _ q4 (by omega) (by unfold sym33W; omega))
    (R2 _ _ q5 (by omega) (by unfold sym33W; omega))
    (R2 _ _ q9 (by omega) (by unfold sym33W; omega)))
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.symSetB_gCheck) ?_
  rintro k3 m3 ⟨c129, c131, c132, c133, f3, -⟩
  have st3 := go31_static_of_frame st2 (f3.mono fun a h ↦ by omega)
  have rd3 := go31_ready_of_frame bfs74_seeds rd2 (f3.mono fun a h ↦ by omega)
  have hB : RowEntryAtC (ctxOf point L) m3 L (u s) (lay33BitB n) (0 + 1)
      (depth33 (ctxOf point L) j) (symPar33 v).loB (symPar33 v).hiB (symPar33 v).nbrB :=
    rowEntryAtC_of_hyps (u s) st3 rd3 (by omega) (by omega) hk (by omega) (by omega) c129
      (go31_holds_frame b130 f3 (by omega) (by omega)) c131 c132 c133
      (go31_holds_frame b136 f3 (by omega) (by omega))
      (go31_holds_frame r2 f3 (by omega) (by omega))
  exact SafeAtG.seq (rowReport_safeC hrow hB) (P := fun _ ↦ True)
    (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.symScan_gCheck

set_option maxHeartbeats 400000 in

public theorem ord33Body_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    (u : Draws33 (ctxOf point L)) (j : ℕ) (v : View33 (ctxOf point L).σ) {k : ℕ}
    (_hk180 : k ≤ 180) (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    {m₀ m : Mem (wordWidth 96 n)} {i : ℕ}
    (inv : OrdInv33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L j v u k m₀
      (i + 1) m) :
    SafeAtG (Cat point) (ord33Body bfs74) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨hiK, c171, -, st, rd, dw, ⟨s0, sc⟩, -, -⟩ := inv
  have hi : i < (ctxOf point L).Δ ^ 2 := by omega
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  unfold ord33Body
  refine SafeAtG.bind (ordPre_spec (i := i) hW c171)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordPre_gCheck) ?_
  rintro c1 m1 ⟨-, d148, f1, -⟩
  have st1 := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 := go31_ready_of_frame bfs74_seeds rd (f1.mono fun a h ↦ by omega)
  have dw1 := dw.of_frame f1 fun a h1 h2 ↦ by omega
  have sc1 := sc.of_frame' f1 (fun a h ↦ by omega) d148
  exact SafeAtG.seq (sym33Program_safeC hrow u j v ⟨i, hi⟩ st1 rd1 dw1 hd sc1)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordBodyTail_gCheck

set_option maxHeartbeats 400000 in

public theorem ord33Program_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (u : Draws33 (ctxOf point L)) (j : ℕ)
    (v : View33 (ctxOf point L).σ) {k : ℕ} (hk180 : k ≤ 180)
    (st : Static74 m (ctxOf point L) L)
    (ready : BfsReady74 (ctxOf point L).point m)
    (draws : DrawsAt33 (ctxOf point L) u m)
    (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (cells : ∃ s, SymCells33 (ctxOf point L) j v s m)
    (ocells : OrdCells33 n ((ctxOf point L).Δ ^ 2) (lay31OrdSlot n k) m) :
    SafeAtG (Cat point) (ord33Program bfs74) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨eS, bS⟩ := slot33_bounds n hk180
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have hcap := draws.1
  have hK : (ctxOf point L).Δ ^ 2 < 2 ^ wordWidth 96 n := by omega
  obtain ⟨s0, sc⟩ := cells
  have sc' := sc
  obtain ⟨c147, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c13⟩ := sc'
  have oc' := ocells
  obtain ⟨c14, c15, c16, c17, c18⟩ := oc'
  unfold ord33Program
  refine SafeAtG.bind (ordInitA_spec hW (by omega) (by omega) c147 c13 c14)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordInitA_gCheck) ?_
  rintro k1 m1 ⟨d128, d129, f1, -⟩
  refine SafeAtG.bind (go31Iota_spec (K := n) (A := lay33X n) hW (by omega) (by omega) d128 d129)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.go31Iota_gCheck) ?_
  rintro k2 m2 ⟨iota, f2, -⟩
  have f12 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n)) m m2 :=
    (f1.mono fun a h ↦ by omega).trans f2
  have R2 : ∀ a val, Holds m a val → a < 2 ^ wordWidth 96 n → (a < 128 ∨ 131 ≤ a) →
      (a < lay33X n ∨ lay33X n + n ≤ a) → Holds m2 a val :=
    fun a val h fa h1 h2 ↦ go31_holds_frame h f12 fa (by omega)
  refine SafeAtG.bind (ordInitB_spec hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by omega) (by omega)) (R2 _ _ c14 (by omega) (by omega) (by omega))
    (R2 _ _ c15 (by omega) (by omega) (by omega)) (R2 _ _ c18 (by omega) (by omega) (by omega)))
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordInitB_gCheck) ?_
  rintro k3 m3 ⟨d172, d173, d171, f3, -⟩
  have f13 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n) ∨
      (171 ≤ a ∧ a < 174)) m m3 :=
    (f12.mono fun a h ↦ by omega).trans (f3.mono fun a h ↦ by omega)
  have wX3 : PositionWords (lay33X n)
      ((lsdFrom (symbol33 (ctxOf point L) j v) u ((ctxOf point L).Δ ^ 2)
        (List.finRange n)).map Fin.val) m3 := by
    rw [lsdFrom_of_le _ u le_rfl]
    refine posWords_frame f3 (posWords_of_fin (g := Fin.val) fun x ↦ iota x.val x.isLt) ?_
      fun a h1 h2 ↦ ?_
    · simp only [List.length_map, List.length_finRange]; omega
    · simp only [List.length_map, List.length_finRange] at h2; omega
  have inv0 : OrdInv33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L j v u k m
      ((ctxOf point L).Δ ^ 2) m3 := by
    refine ⟨le_rfl, d171, ⟨lay33X n, lay33Y n, Or.inl ⟨rfl, rfl⟩, d172, d173, wX3⟩,
      go31_static_of_frame st (f13.mono fun a h ↦ by omega),
      go31_ready_of_frame bfs74_seeds ready (f13.mono fun a h ↦ by omega),
      draws.of_frame f13 fun a h1 h2 ↦ by omega,
      ⟨s0, sc.of_frame f13 fun a h ↦ by omega⟩, ocells.of_frame f13 fun a h1 h2 ↦ by omega,
      f13.mono fun a h ↦ by unfold build33Writes; omega⟩
  refine SafeAtG.seq (P := fun _ ↦ True) ?_ (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordOut_gCheck
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i, OrdInv33 (fun _ ctx m ↦ BfsReady74 ctx.point m)
      (ctxOf point L) L j v u k m i m') (by omega)
    (fun m' ⟨i, h⟩ ↦ ⟨_, h.2.1⟩) ?_ ?_ ⟨_, inv0⟩
  · rintro m' w ⟨i, h⟩ cell nz
    obtain ⟨i', rfl⟩ := succ_of_cell h.2.1 cell nz
    exact (PostOn.of_memSpec (ord33Body_spec bfs74_seeds u j v hk180 hd h)).mono
      fun _ ⟨_, h', _⟩ ↦ ⟨i', h'⟩
  · rintro m' w ⟨i, h⟩ cell nz
    obtain ⟨i', rfl⟩ := succ_of_cell h.2.1 cell nz
    exact ord33Body_safeC hrow u j v hk180 hd h

set_option maxHeartbeats 400000 in

public theorem ord33Call_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds} {ans : ℕ}
    {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j
      ans m)
    (jc : Holds m 176 j) (v : View33 (ctxOf point L).σ) {p : SymPar33}
    (hp : symPar33 v = p) {k : ℕ} (hk : k ≤ 180) (_hprev : (j : ℕ) = 0 ∨ 1 ≤ k) :
    SafeAtG (Cat point) (ord33Call bfs74 p k) m := by
  have F := lay33_facts n
  have hLa : regionBase n .labels = 5 * seg n := rfl
  obtain ⟨eS, bS⟩ := slot33_bounds n hk
  obtain ⟨hk', -⟩ := vw31_hk rs.static rs.bits hn j
  unfold ord33Call
  refine SafeAtG.bind (ordSetup33_spec rs.static rs.dir jc v hp hk)
    (SafeAtG.of_realFree_check rfl (BeyondImp035NPOrdSafe.ordSetup33_gCheck p k)) ?_
  rintro k₁ m₁ ⟨sc, oc, f₁, -⟩
  have W₁ : ∀ a, ordSetup33W n a → a < 192 ∨ regionBase n .labels ≤ a := fun a h ↦ by
    unfold ordSetup33W at h; omega
  have st₁ := go31_static_of_frame rs.static (f₁.mono W₁)
  have ready₁ := go31_ready_of_frame bfs74_seeds rs.ready (f₁.mono W₁)
  have dw₁ : DrawsAt33 (ctxOf point L) u m₁ := rs.draws.of_frame f₁ fun a h1 h2 h ↦ by
    unfold ordSetup33W at h; omega
  have hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n := by
    rw [show depth33 (ctxOf point L) j = (ctxOf point L).E -
      4 * (ctxOf point L).Δ + j from radius_sub_one_toNat (ctxOf point L) j]
    exact hk'
  exact ord33Program_safeC hrow u j v hk st₁ ready₁ dw₁ hd ⟨0, sc⟩ oc

set_option maxHeartbeats 400000 in

public theorem vw33Type_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds} {ans : ℕ}
    {m : Mem (wordWidth 96 n)} (hn : 0 < n) (hσ : (ctxOf point L).σ = 36) {t : ℕ}
    (ht : t + 1 ≤ 36)
    (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j
      ans m)
    (jc : Holds m 176 j) :
    SafeAtG (Cat point) (vw33Type bfs74 t) m := by
  have htσ : t < (ctxOf point L).σ := by omega
  unfold vw33Type
  refine SafeAtG.bind (ord33Call_spec bfs74_seeds hn rs jc (.search ⟨t, htσ⟩) rfl
      (k := 108 + (t + 1)) (by omega) (Or.inr (by omega)))
    (ord33Call_safeC hrow hn rs jc (.search ⟨t, htσ⟩) rfl (k := 108 + (t + 1)) (by omega)
      (Or.inr (by omega))) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, -, -, -⟩
  split
  · exact ord33Call_safeC hrow hn rs₁ jc₁ (.cumulative ⟨t, htσ⟩) rfl (k := 36 + (t + 1))
      (by omega) (Or.inr (by omega))
  · refine SafeAtG.bind (ord33Call_spec bfs74_seeds hn rs₁ jc₁ (.cumulative ⟨t, htσ⟩) rfl
        (k := 36 + (t + 1)) (by omega) (Or.inr (by omega)))
      (ord33Call_safeC hrow hn rs₁ jc₁ (.cumulative ⟨t, htσ⟩) rfl (k := 36 + (t + 1))
        (by omega) (Or.inr (by omega))) ?_
    rintro k₂ m₂ ⟨rs₂, jc₂, -, -, -⟩
    exact ord33Call_safeC hrow hn rs₂ jc₂ (.auxiliary ⟨t, htσ⟩) rfl (k := 144 + (t + 1))
      (by omega) (Or.inr (by omega))

public theorem vw33Orders_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds} {ans : ℕ}
    (hn : 0 < n) (hσ : (ctxOf point L).σ = 36) :
    ∀ (t : ℕ), t ≤ 36 → ∀ (m : Mem (wordWidth 96 n)),
      RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j ans m →
      Holds m 176 j →
      SafeAtG (Cat point) (vw33Orders bfs74 t) m := by
  intro t
  induction t with
  | zero =>
    intro _ m _ _
    unfold vw33Orders
    exact SafeAtG.of_realFree_check rfl rfl
  | succ t ih =>
    intro ht m rs jc
    unfold vw33Orders
    refine SafeAtG.bind (vw33Orders_spec bfs74_seeds hn hσ t (by omega) m rs jc)
      (ih (by omega) m rs jc) ?_
    rintro k₀ m₀ ⟨rs₀, jc₀, -⟩
    exact vw33Type_safeC hrow hn hσ ht rs₀ jc₀

set_option maxHeartbeats 400000 in

public theorem vw33Init_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {raw : Fin ((ctxOf point L).rounds * ((2 * (ctxOf point L).σ + 1) * n)) → Bool}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds} {ans : ℕ}
    {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (rs : RoundState33 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L raw u j
      ans m)
    (jc : Holds m 176 j) :
    SafeAtG (Cat point) (vw33Init bfs74) m := by
  have big := word_big n
  obtain ⟨-, hjw⟩ := vw31_hk rs.static rs.bits hn j
  have hσ := rs.static.sigma_eq
  unfold vw33Init
  refine SafeAtG.iteCell (by omega) jc (fun h0 ↦ ?_)
    fun _ ↦ SafeAtG.of_realFree_check rfl rfl
  have hj0 : (j : ℕ) = 0 := by
    by_contra hne
    exact ofNat_word_ne_zero (Nat.pos_of_ne_zero hne) hjw h0
  exact ord33Call_safeC hrow hn rs jc .initial (symPar33_initial hσ) (k := 0) (by norm_num)
    (Or.inl hj0)

public theorem round37Views_safeC (hrow : RowRuleC Cat ctxOf) :
    ViewsSafeC Cat ctxOf (round37Views bfs74) := by
  intro n point L raw u j ans m hn jc rs
  have hσ := rs.static.sigma_eq
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  unfold round37Views
  refine SafeAtG.bind (vw33Init_spec bfs74_seeds hn (BeyondImp035Spec.RoundState35.toOld rs) jc)
    (vw33Init_safeC hrow hn (BeyondImp035Spec.RoundState35.toOld rs) jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, -⟩
  refine SafeAtG.bind (vw33Orders_spec bfs74_seeds hn hσ 36 le_rfl m₁ rs₁ jc₁)
    (vw33Orders_safeC hrow hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, -, -⟩
  exact SafeAtG.of_realFree_memSpec rfl (selw33Fill_spec rs₂.static rs₂.dir)

set_option maxHeartbeats 400000 in

public theorem sym36Program_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {B K : ℕ} (w : Fin K → Fin n) (j : ℕ)
    (v : View33 (ctxOf point L).σ) (s : Fin K)
    (st : Static74 m (ctxOf point L) L)
    (ready : BfsReady74 (ctxOf point L).point m)
    (sample : SampleAt36 n B K w m)
    (hk : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (cells : SymCells36 (ctxOf point L) j v B s m) :
    SafeAtG (Cat point) (sym33Program bfs74) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, -, -, eDr, e27, e28, -, -, hseg, hw37, eIn, -⟩ :=
    ord33_facts n
  obtain ⟨c147, c148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13⟩ := cells
  obtain ⟨pA1, pA2, pB1, pB2⟩ := symPar33_le st.sigma_eq v
  have hs := s.isLt
  have fitS := sample.fits
  obtain ⟨lB, cap, dr⟩ := sample
  have du := dr s
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  unfold sym33Program
  refine SafeAtG.bind (symSetA_spec (Pb := lay33OrdCtl n) (DR := B)
    (IN := regionBase n .input + 1) (s := s.val) hW (by omega) (by omega) lB (by omega)
    c147 c148 q0 q1 q2 q7 q8 q11 q12 du)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.symSetA_gCheck) ?_
  rintro k1 m1 ⟨a129, a130, a131, a132, a133, a136, a137, f1, -⟩
  have st1 := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 := go31_ready_of_frame bfs74_seeds ready (f1.mono fun a h ↦ by omega)
  have hA : RowEntryAtC (ctxOf point L) m1 L (w s) (lay33BitA n) 0 (depth33 (ctxOf point L) j)
      (symPar33 v).loA (symPar33 v).hiA (symPar33 v).nbrA :=
    rowEntryAtC_of_hyps (w s) st1 rd1 (by omega) (by omega) hk (by omega) (by omega) a129 a130
      a131 a132 a133 a136 a137
  refine SafeAtG.bind (rowEntryAtC_spec hA) (rowReport_safeC hrow hA) ?_
  rintro k2 m2 ⟨-, -, r2, rd2, st2, f2, -⟩
  have fT2 : FrameOn (sym33W n) m m2 :=
    (f1.mono fun a h ↦ by unfold sym33W; omega).trans (f2.mono fun a h ↦ by unfold sym33W; omega)
  have R2 : ∀ a v, Holds m a v → a < 2 ^ wordWidth 96 n → ¬ sym33W n a → Holds m2 a v :=
    fun a v h fa wa ↦ go31_holds_frame h fT2 fa wa
  have b130 : Holds m2 130 (depth33 (ctxOf point L) j) :=
    go31_holds_frame a130 f2 (by omega) (by omega)
  have b136 : Holds m2 136 (regionBase n .input + 1 + 2 * (w s : ℕ)) :=
    go31_holds_frame a136 f2 (by omega) (by omega)
  refine SafeAtG.bind (symSetB_spec (Pb := lay33OrdCtl n) hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by unfold sym33W; omega))
    ((fT2.read (by omega) (by unfold sym33W; omega)).trans q3)
    (R2 _ _ q4 (by omega) (by unfold sym33W; omega))
    (R2 _ _ q5 (by omega) (by unfold sym33W; omega))
    (R2 _ _ q9 (by omega) (by unfold sym33W; omega)))
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.symSetB_gCheck) ?_
  rintro k3 m3 ⟨c129, c131, c132, c133, f3, -⟩
  have st3 := go31_static_of_frame st2 (f3.mono fun a h ↦ by omega)
  have rd3 := go31_ready_of_frame bfs74_seeds rd2 (f3.mono fun a h ↦ by omega)
  have hB : RowEntryAtC (ctxOf point L) m3 L (w s) (lay33BitB n) (0 + 1)
      (depth33 (ctxOf point L) j) (symPar33 v).loB (symPar33 v).hiB (symPar33 v).nbrB :=
    rowEntryAtC_of_hyps (w s) st3 rd3 (by omega) (by omega) hk (by omega) (by omega) c129
      (go31_holds_frame b130 f3 (by omega) (by omega)) c131 c132 c133
      (go31_holds_frame b136 f3 (by omega) (by omega))
      (go31_holds_frame r2 f3 (by omega) (by omega))
  exact SafeAtG.seq (rowReport_safeC hrow hB) (P := fun _ ↦ True)
    (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.symScan_gCheck

set_option maxHeartbeats 400000 in

public theorem ord36Body_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n} {B K : ℕ}
    (w : Fin K → Fin n) (j : ℕ) (v : View33 (ctxOf point L).σ) {k : ℕ}
    (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    {m₀ m : Mem (wordWidth 96 n)} {i : ℕ}
    (inv : OrdInv36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L j v B K w k m₀
      (i + 1) m) :
    SafeAtG (Cat point) (ord33Body bfs74) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨hiK, c171, -, st, rd, dw, ⟨s0, sc⟩, -, -⟩ := inv
  have hi : i < K := by omega
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have lB := dw.1
  unfold ord33Body
  refine SafeAtG.bind (ordPre_spec (i := i) hW c171)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordPre_gCheck) ?_
  rintro c1 m1 ⟨-, d148, f1, -⟩
  have st1 := go31_static_of_frame st (f1.mono fun a h ↦ by omega)
  have rd1 := go31_ready_of_frame bfs74_seeds rd (f1.mono fun a h ↦ by omega)
  have dw1 : SampleAt36 n B K w m1 := dw.of_frame f1 fun a h1 h2 ↦ by omega
  have sc1 : SymCells36 (ctxOf point L) j v B i m1 := sc.of_frame' f1 (fun a h ↦ by omega) d148
  exact SafeAtG.seq (sym36Program_safeC hrow w j v ⟨i, hi⟩ st1 rd1 dw1 hd sc1)
    (P := fun _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordBodyTail_gCheck

set_option maxHeartbeats 400000 in

public theorem ord36Program_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {B K : ℕ} (w : Fin K → Fin n) (j : ℕ)
    (v : View33 (ctxOf point L).σ) {k : ℕ} (hk180 : k ≤ 180)
    (st : Static74 m (ctxOf point L) L)
    (ready : BfsReady74 (ctxOf point L).point m)
    (sample : SampleAt36 n B K w m) (hoff : ∀ a, B ≤ a → a < B + K → ¬ build33Writes n k a)
    (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (cells : ∃ s, SymCells36 (ctxOf point L) j v B s m)
    (ocells : OrdCells33 n K (lay31OrdSlot n k) m) :
    SafeAtG (Cat point) (ord33Program bfs74) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  obtain ⟨eS, bS⟩ := slot33_bounds n hk180
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have fitS := sample.fits
  have lB := sample.1
  obtain ⟨s0, sc⟩ := cells
  have sc' := sc
  obtain ⟨c147, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c13⟩ := sc'
  have oc' := ocells
  obtain ⟨c14, c15, c16, c17, c18⟩ := oc'
  have offB : ∀ W : ℕ → Prop, (∀ a, W a → build33Writes n k a) → ∀ a, B ≤ a → a < B + K → ¬ W a :=
    fun W hW' a l u h ↦ hoff a l u (hW' a h)
  unfold ord33Program
  refine SafeAtG.bind (ordInitA_spec hW (by omega) (by omega) c147 c13 c14)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordInitA_gCheck) ?_
  rintro k1 m1 ⟨d128, d129, f1, -⟩
  refine SafeAtG.bind (go31Iota_spec (K := n) (A := lay33X n) hW (by omega) (by omega) d128 d129)
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.go31Iota_gCheck) ?_
  rintro k2 m2 ⟨iota, f2, -⟩
  have f12 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n)) m m2 :=
    (f1.mono fun a h ↦ by omega).trans f2
  have R2 : ∀ a val, Holds m a val → a < 2 ^ wordWidth 96 n → (a < 128 ∨ 131 ≤ a) →
      (a < lay33X n ∨ lay33X n + n ≤ a) → Holds m2 a val :=
    fun a val h fa h1 h2 ↦ go31_holds_frame h f12 fa (by omega)
  refine SafeAtG.bind (ordInitB_spec hW (by omega) (by omega)
    (R2 _ _ c147 (by omega) (by omega) (by omega)) (R2 _ _ c14 (by omega) (by omega) (by omega))
    (R2 _ _ c15 (by omega) (by omega) (by omega)) (R2 _ _ c18 (by omega) (by omega) (by omega)))
    (SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordInitB_gCheck) ?_
  rintro k3 m3 ⟨d172, d173, d171, f3, -⟩
  have f13 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n) ∨
      (171 ≤ a ∧ a < 174)) m m3 :=
    (f12.mono fun a h ↦ by omega).trans (f3.mono fun a h ↦ by omega)
  have f13B : ∀ a, ((128 ≤ a ∧ a < 131) ∨ (lay33X n ≤ a ∧ a < lay33X n + n) ∨
      (171 ≤ a ∧ a < 174)) → build33Writes n k a := fun a h ↦ by unfold build33Writes; omega
  have wX3 : PositionWords (lay33X n)
      ((lsdFrom (symbol33 (ctxOf point L) j v) w K (List.finRange n)).map Fin.val) m3 := by
    rw [lsdFrom_of_le _ w le_rfl]
    refine posWords_frame f3 (posWords_of_fin (g := Fin.val) fun x ↦ iota x.val x.isLt) ?_
      fun a h1 h2 ↦ ?_
    · simp only [List.length_map, List.length_finRange]; omega
    · simp only [List.length_map, List.length_finRange] at h2; omega
  have inv0 : OrdInv36 (fun _ ctx m ↦ BfsReady74 ctx.point m) (ctxOf point L) L j v B K w k m
      K m3 := by
    refine ⟨le_rfl, d171, ⟨lay33X n, lay33Y n, Or.inl ⟨rfl, rfl⟩, d172, d173, wX3⟩,
      go31_static_of_frame st (f13.mono fun a h ↦ by omega),
      go31_ready_of_frame bfs74_seeds ready (f13.mono fun a h ↦ by omega),
      sample.of_frame f13 (offB _ f13B),
      ⟨s0, sc.of_frame f13 fun a h ↦ by omega⟩, ocells.of_frame f13 fun a h1 h2 ↦ by omega,
      f13.mono f13B⟩
  refine SafeAtG.seq (P := fun _ ↦ True) ?_ (fun _ _ _ _ _ _ _ _ ↦ trivial)
    fun _ _ ↦ SafeAtG.of_realFree_check rfl BeyondImp035NPOrdSafe.ordOut_gCheck
  refine SafeAtG.whileCell (Inv := fun m' ↦ ∃ i, OrdInv36 (fun _ ctx m ↦ BfsReady74 ctx.point m)
      (ctxOf point L) L j v B K w k m i m') (by omega)
    (fun m' ⟨i, h⟩ ↦ ⟨_, h.2.1⟩) ?_ ?_ ⟨_, inv0⟩
  · rintro m' x ⟨i, h⟩ cell nz
    obtain ⟨i', rfl⟩ := succ_of_cell h.2.1 cell nz
    exact (PostOn.of_memSpec (ord36Body_spec bfs74_seeds w j v hk180 hoff hd h)).mono
      fun _ ⟨_, h', _⟩ ↦ ⟨i', h'⟩
  · rintro m' x ⟨i, h⟩ cell nz
    obtain ⟨i', rfl⟩ := succ_of_cell h.2.1 cell nz
    exact ord36Body_safeC hrow w j v hd h

set_option maxHeartbeats 400000 in

public theorem ord36Call_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m (ctxOf point L) L)
    (dir : Dir31Extra m n) (ready : BfsReady74 (ctxOf point L).point m) {j : ℕ}
    (jc : Holds m 176 j) (v : View33 (ctxOf point L).σ) {p : SymPar33}
    (hp : symPar33 v = p) {k : ℕ} (hk : k ≤ 180)
    {B K : ℕ} (w : Fin K → Fin n) (sample : SampleAt36 n B K w m)
    (hoff : ∀ a, B ≤ a → a < B + K → ¬ build33Writes n k a)
    (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n) {cB cK : ℕ}
    (hcB : 176 ≤ cB ∧ cB < 256) (hcK : 176 ≤ cK ∧ cK < 256) (cb : Holds m cB B)
    (ck : Holds m cK K) :
    SafeAtG (Cat point) (ord36Call bfs74 p k cB cK) m := by
  obtain ⟨eBW, eLab, eA, eB, eD, eP, eX, eY, eDr, e27, e28, e29, eR, hseg, hw37, eIn, eOrd⟩ :=
    ord33_facts n
  have hW : 256 ≤ 2 ^ wordWidth 96 n := by omega
  have offB : ∀ W : ℕ → Prop, (∀ a, W a → build33Writes n k a) → ∀ a, B ≤ a → a < B + K → ¬ W a :=
    fun W hW' a l u h ↦ hoff a l u (hW' a h)
  unfold ord36Call
  refine SafeAtG.bind (ordSetup33_spec st dir jc v hp hk)
    (SafeAtG.of_realFree_check rfl (BeyondImp035NPOrdSafe.ordSetup33_gCheck p k)) ?_
  rintro k₁ m₁ ⟨sc, oc, f₁, -⟩
  have W₁ : ∀ a, ordSetup33W n a → a < 192 ∨ regionBase n .labels ≤ a := fun a h ↦ by
    unfold ordSetup33W at h; omega
  have st₁ := go31_static_of_frame st (f₁.mono W₁)
  have ready₁ := go31_ready_of_frame bfs74_seeds ready (f₁.mono W₁)
  have sm₁ := sample.of_frame f₁ (offB _ fun a h ↦ ordSetup33W_build n k a h)
  have K1 : ∀ a x, Holds m a x → 176 ≤ a → a < 256 → Holds m₁ a x := fun a x h l u ↦
    go31_holds_frame h f₁ (by omega) (by unfold ordSetup33W; omega)
  have sc' := sc
  obtain ⟨c147, -⟩ := sc'
  refine SafeAtG.bind (os36Patch_spec (Pb := lay33OrdCtl n) hW (by omega) (by omega)
    (by omega) (by omega) c147 (K1 _ _ cb hcB.1 hcB.2) (K1 _ _ ck hcK.1 hcK.2))
    (SafeAtG.of_realFree_check rfl (BeyondImp037NPOrdSafe.os36Patch_gCheck' cB cK)) ?_
  rintro k₂ m₂ ⟨p11, p18, f₂, -⟩
  have W₂ : ∀ a, (a = lay33OrdCtl n + 11 ∨ a = lay33OrdCtl n + 18) → build33Writes n k a :=
    fun a h ↦ by unfold build33Writes; omega
  have st₂ := go31_static_of_frame st₁ (f₂.mono fun a h ↦ by omega)
  have ready₂ := go31_ready_of_frame bfs74_seeds ready₁ (f₂.mono fun a h ↦ by omega)
  have sm₂ := sm₁.of_frame f₂ (offB _ W₂)
  have sc₂ : SymCells36 (ctxOf point L) j v B 0 m₂ := by
    obtain ⟨g147, g148, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, -, q12, q13⟩ := sc
    have R : ∀ a x, Holds m₁ a x → a < 2 ^ wordWidth 96 n → a ≠ lay33OrdCtl n + 11 →
        a ≠ lay33OrdCtl n + 18 → Holds m₂ a x := fun a x h fa n1 n2 ↦
      go31_holds_frame h f₂ fa (by omega)
    exact ⟨R _ _ g147 (by omega) (by omega) (by omega), R _ _ g148 (by omega) (by omega) (by omega),
      (f₂.read (by omega) (by omega)).trans q0, R _ _ q1 (by omega) (by omega) (by omega),
      R _ _ q2 (by omega) (by omega) (by omega), (f₂.read (by omega) (by omega)).trans q3,
      R _ _ q4 (by omega) (by omega) (by omega), R _ _ q5 (by omega) (by omega) (by omega),
      R _ _ q6 (by omega) (by omega) (by omega), R _ _ q7 (by omega) (by omega) (by omega),
      R _ _ q8 (by omega) (by omega) (by omega), R _ _ q9 (by omega) (by omega) (by omega),
      R _ _ q10 (by omega) (by omega) (by omega), p11, R _ _ q12 (by omega) (by omega) (by omega),
      R _ _ q13 (by omega) (by omega) (by omega)⟩
  have oc₂ : OrdCells33 n K (lay31OrdSlot n k) m₂ := by
    obtain ⟨o14, o15, o16, o17, -⟩ := oc
    exact ⟨go31_holds_frame o14 f₂ (by omega) (by omega),
      go31_holds_frame o15 f₂ (by omega) (by omega), go31_holds_frame o16 f₂ (by omega) (by omega),
      go31_holds_frame o17 f₂ (by omega) (by omega), p18⟩
  exact ord36Program_safeC hrow w j v hk st₂ ready₂ sm₂ hoff hd ⟨0, sc₂⟩ oc₂

public theorem ord36Call_safe_sparseC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (ctxOf point L).point m)
    (K : Keep37 (ctxOf point L) L u j m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (t : Fin (ctxOf point L).σ) (ht : 0 < (t : ℕ))
    (hK : (sparseSample36 L (ctxOf point L).Δ u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) (sparseSample36 L (ctxOf point L).Δ u).length
      (sparseSample36 L (ctxOf point L).Δ u).get m)
    (cb : Holds m 189 (lay36Sample n))
    (ck : Holds m 190 (sparseSample36 L (ctxOf point L).Δ u).length) :
    SafeAtG (Cat point)
      (ord36Call bfs74 (parH33 (t : ℕ)) (sparseSlot36 ((t : ℕ) + 1)) 189 190) m := by
  have σ36 := K.static.sigma_eq
  have htl := t.isLt
  obtain ⟨-, h108, -⟩ := sparseSlot36_facts (n := n) (τ := (t : ℕ) + 1) (by omega) (by omega)
  have hk : sparseSlot36 ((t : ℕ) + 1) ≤ 180 := by omega
  exact ord36Call_safeC hrow K.static K.dir rd jc (.auxiliary t) rfl hk _ sample
    (lay36Sample_off hK hk) hd ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ cb ck

set_option maxHeartbeats 400000 in

public theorem sc36Builds_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (ctxOf point L).point m)
    (K : Keep37 (ctxOf point L) L u j m) (dw : DrawsAt33 (ctxOf point L) u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (hK : (sparseSample36 L (ctxOf point L).Δ u).length ≤ n)
    (sample : SampleAt36 n (lay36Sample n) (sparseSample36 L (ctxOf point L).Δ u).length
      (sparseSample36 L (ctxOf point L).Δ u).get m)
    (cb : Holds m 189 (lay36Sample n))
    (ck : Holds m 190 (sparseSample36 L (ctxOf point L).Δ u).length)
    (s : ℕ) (hs : s ≤ 35) :
    SafeAtG (Cat point) (sc36Builds bfs74 s) m := by
  have σ36 := K.static.sigma_eq
  induction s with
  | zero => exact BeyondImp037NPSparseSafe.sc36Builds_zero_safe
  | succ s ih =>
    have hs1 : s + 1 < (ctxOf point L).σ := by omega
    refine SafeAtG.bind
      (sc37Builds_spec (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74_seeds rd K dw jc hd
        hK sample cb ck s (by omega))
      (ih (by omega)) ?_
    rintro c₁ m₁ ⟨-, rd₁, K₁, -, sm₁, cl₁, -, -⟩
    exact ord36Call_safe_sparseC hrow rd₁ K₁ (cl₁ _ _ (by norm_num) (by norm_num) jc) hd
      ⟨s + 1, hs1⟩ (by simp) hK sm₁ (cl₁ _ _ (by norm_num) (by norm_num) cb)
      (cl₁ _ _ (by norm_num) (by norm_num) ck)

set_option maxHeartbeats 400000 in

public theorem sparseCache36_safeC (hrow : RowRuleC Cat ctxOf) {point : Input n}
    {L : StaticData74 n}
    {u : Draws33 (ctxOf point L)} {j : Fin (ctxOf point L).rounds}
    {m : Mem (wordWidth 96 n)} (rd : BfsReady74 (ctxOf point L).point m)
    (K : Keep37 (ctxOf point L) L u j m) (dw : DrawsAt33 (ctxOf point L) u m)
    (jc : Holds m 176 (j : ℕ)) (hd : depth33 (ctxOf point L) j < 2 ^ wordWidth 96 n)
    (hΔ : (ctxOf point L).Δ ^ 2 ≤ n) :
    SafeAtG (Cat point) (sparseCache36 bfs74) m := by
  unfold sparseCache36
  refine SafeAtG.bind (sparseFilter36_spec K.static K.dir dw hΔ) sparseFilter36_safe ?_
  rintro k₁ m₁ ⟨sm₁, cb₁, ck₁, F₁, -⟩
  obtain ⟨rd₁, K₁, dw₁⟩ :=
    sf37_keep (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74_seeds rd K dw F₁
  have ks := (sf36_keeps (ctx := ctxOf point L) (L := L) F₁).2.2.2
  exact sc36Builds_safeC hrow rd₁ K₁ dw₁
    (ks _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) jc) hd
    ((sparseSample36_length_le _ _ _).trans hΔ) sm₁ cb₁ ck₁ 35 le_rfl

end Generic

public theorem viewsSafeC_of_row {Cat : CatOf38} {ctxOf : CtxOf38} (hrow : RowRuleC Cat ctxOf) :
    ViewsSafeC Cat ctxOf (round37Views bfs74) :=
  round37Views_safeC hrow

public theorem sparseSafeC_of_row {Cat : CatOf38} {ctxOf : CtxOf38} (hrow : RowRuleC Cat ctxOf) :
    SparseSafeC Cat ctxOf :=
  fun {_n} _point _L {_u _j _m} rd K dw jc hd hΔ _h32 ↦
    sparseCache36_safeC hrow rd K dw jc hd hΔ

public theorem viewsSafe37_viaRow :
    ViewsSafeC (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L)
      (round37Views bfs74) :=
  viewsSafeC_of_row rowRule37

public theorem sparseSafe37_viaRow :
    SparseSafeC (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L) :=
  sparseSafeC_of_row rowRule37

public theorem loop38SafeAt_main37Ctx_viaRow {C C1 ε : ℝ} (rep : Q3ContractC C ε)
    (Cpos : 0 ≤ C) (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Loop38SafeAt (fun point ↦ BaselineEntry37 point) (fun point L ↦ main37Ctx point L) :=
  loop38SafeAtC q5Rule37 viewsSafe37_viaRow sparseSafe37_viaRow rep Cpos C1pos lin

public theorem viewsSafe38 :
    ViewsSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      (round37Views bfs74) :=
  viewsSafeC_of_row rowRule38

public theorem sparseSafe38 :
    SparseSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L) :=
  sparseSafeC_of_row rowRule38

public theorem loop38SafeAt_main38Ctx {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Loop38SafeAt (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L) :=
  loop38SafeAt_main38Ctx_of viewsSafe38 sparseSafe38 rep Cpos C1pos lin

public theorem cont38RestSafe_main38 {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Cont38RestSafe (fun point ↦ BaselineEntry38 point) :=
  cont38RestSafe_main38_of viewsSafe38 sparseSafe38 rep Cpos C1pos lin

public theorem round38Driver_safe38 {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C)
    (C1pos : 0 < C1) (lin : CacheLinear C1 ε) :
    Round38DriverSafeC (fun point ↦ BaselineEntry38 point) (fun point L ↦ main38Ctx point L)
      BeyondImp038Driver.round38Driver :=
  round38Driver_safe38_of viewsSafe38 sparseSafe38 rep Cpos C1pos lin

end BeyondImp038NPRowSafe

#print axioms BeyondImp038NPRowSafe.rowEntryAtC_spec
#print axioms BeyondImp038NPRowSafe.rowEntryAtC_of_hyps
#print axioms BeyondImp038NPRowSafe.rowReport_safeC
#print axioms BeyondImp038NPRowSafe.sym33Program_safeC
#print axioms BeyondImp038NPRowSafe.ord33Body_safeC
#print axioms BeyondImp038NPRowSafe.ord33Program_safeC
#print axioms BeyondImp038NPRowSafe.ord33Call_safeC
#print axioms BeyondImp038NPRowSafe.vw33Type_safeC
#print axioms BeyondImp038NPRowSafe.vw33Orders_safeC
#print axioms BeyondImp038NPRowSafe.vw33Init_safeC
#print axioms BeyondImp038NPRowSafe.round37Views_safeC
#print axioms BeyondImp038NPRowSafe.sym36Program_safeC
#print axioms BeyondImp038NPRowSafe.ord36Body_safeC
#print axioms BeyondImp038NPRowSafe.ord36Program_safeC
#print axioms BeyondImp038NPRowSafe.ord36Call_safeC
#print axioms BeyondImp038NPRowSafe.ord36Call_safe_sparseC
#print axioms BeyondImp038NPRowSafe.sc36Builds_safeC
#print axioms BeyondImp038NPRowSafe.sparseCache36_safeC
#print axioms BeyondImp038NPRowSafe.viewsSafeC_of_row
#print axioms BeyondImp038NPRowSafe.sparseSafeC_of_row
#print axioms BeyondImp038NPRowSafe.viewsSafe37_viaRow
#print axioms BeyondImp038NPRowSafe.sparseSafe37_viaRow
#print axioms BeyondImp038NPRowSafe.loop38SafeAt_main37Ctx_viaRow
#print axioms BeyondImp038NPRowSafe.viewsSafe38
#print axioms BeyondImp038NPRowSafe.sparseSafe38
#print axioms BeyondImp038NPRowSafe.loop38SafeAt_main38Ctx
#print axioms BeyondImp038NPRowSafe.cont38RestSafe_main38
#print axioms BeyondImp038NPRowSafe.round38Driver_safe38
