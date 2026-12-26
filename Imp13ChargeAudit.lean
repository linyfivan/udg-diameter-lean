module

public import Imp13RoundSpecAudit
public import Imp11ViewStepAudit
public import Imp12BridgeAudit

namespace ImproveAudit

open Finset BaselineAudit UDG.Ram

section Union

variable {X : Type*}

public theorem ch31_runsFrom_or (p q : X → Bool) : ∀ (a b : Bool) (l : List X),
    runsFrom (fun x => p x || q x) (a || b) l ≤ runsFrom p a l + runsFrom q b l
  | a, b, [] => by simp [runsFrom]
  | a, b, x :: l => by
    have ih := ch31_runsFrom_or p q (p x) (q x) l
    rcases Bool.eq_false_or_eq_true (p x) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (q x) with hq | hq <;>
    cases a <;> cases b <;> simp [runsFrom, hp, hq] at ih ⊢ <;> omega

public theorem ch31_rowRuns_or (p q : X → Bool) (l : List X) :
    rowRuns (fun x => p x || q x) l ≤ rowRuns p l + rowRuns q l :=
  ch31_runsFrom_or p q false false l

public theorem ch31_rowRuns_false (l : List X) : rowRuns (fun _ => false) l = 0 := by
  unfold rowRuns
  induction l with
  | nil => rfl
  | cons a l ih => simp [runsFrom, ih]

end Union

section Row

variable {n : ℕ}

@[expose] public noncomputable def ch31Runs (ctx : Section74Context n) (L : StaticData74 n)
    (j : ℕ) (p : Fin L.count) (f : RoundRowFamily) (ord : Fin n ≃ Fin n) (v : Fin n) : ℕ :=
  rowRuns (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) f v x)
    (restrictOrder ord (pieceGround74 ctx L p))

public theorem ch31_length_eq (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (ord : Fin n ≃ Fin n) (v : Fin n)
    {row : List (ℕ × ℕ)} (h : RunsOk31 ord (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) row) :
    row.length = ch31Runs ctx L j p f ord v := by
  obtain ⟨hc, hst, hloc⟩ := h
  refine localRuns_length_eq_rowRuns _ ?_ hc hloc hst
  intro x hx
  simp [clipRow74, roundBallBit, hx]

public theorem ch31Runs_eq_term (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (s : Fin (2 * ctx.σ + 1))
    (hs : slotFamily ctx.σ s = f) (ord : Fin n ≃ Fin n) (v : Fin n) :
    ch31Runs ctx L j p f ord v =
      rowRuns (fun x => unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (s, v)) x &&
          decide (x ∈ pieceGround74 ctx L p))
        (((List.finRange n).map ord.symm).filter fun x => decide (x ∈ pieceGround74 ctx L p)) := by
  rw [rowRuns_clip_filter, ch31Runs, restrictOrder_eq_filter]
  congr 1
  funext x
  simp [unitRow, hs, Section74Context.graph]

public theorem ch31_sum_le_rows (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (f : RoundRowFamily) (s : Fin (2 * ctx.σ + 1))
    (hs : slotFamily ctx.σ s = f) (ord : Fin n ≃ Fin n) (C : Finset (Fin n))
    (rows : Finset (Fin ((2 * ctx.σ + 1) * n)))
    (hC : ∀ v ∈ C, finProdFinEquiv (s, v) ∈ rows) :
    ∑ v ∈ C, ch31Runs ctx L j p f ord v ≤
      ∑ i ∈ rows, rowRuns (fun x => unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x &&
          decide (x ∈ pieceGround74 ctx L p))
        (((List.finRange n).map ord.symm).filter fun x => decide (x ∈ pieceGround74 ctx L p)) := by
  set g : Fin ((2 * ctx.σ + 1) * n) → ℕ := fun i =>
    rowRuns (fun x => unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x &&
        decide (x ∈ pieceGround74 ctx L p))
      (((List.finRange n).map ord.symm).filter fun x => decide (x ∈ pieceGround74 ctx L p))
  have hinj : Set.InjOn (fun v : Fin n => finProdFinEquiv (s, v)) C := by
    intro a _ b _ h
    have := congrArg Prod.snd (finProdFinEquiv.injective h)
    exact this
  calc ∑ v ∈ C, ch31Runs ctx L j p f ord v
      = ∑ v ∈ C, g (finProdFinEquiv (s, v)) :=
        sum_congr rfl fun v _ => ch31Runs_eq_term ctx L j p f s hs ord v
    _ = ∑ i ∈ C.image (fun v : Fin n => finProdFinEquiv (s, v)), g i := (sum_image hinj).symm
    _ ≤ ∑ i ∈ rows, g i := sum_le_sum_of_subset fun i hi => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        exact hC v hv

public theorem ch31Runs_cumulative_zero (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n) (v : Fin n) :
    ch31Runs ctx L j p (.cumulative 0) ord v = 0 := by
  unfold ch31Runs
  simp only [roundBallBit, roundBallRow_cumulative_zero, Set.mem_empty_iff_false, decide_false]
  exact ch31_rowRuns_false _

public theorem ch31Runs_cumulative_succ (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (k : ℕ) (ord : Fin n ≃ Fin n) (v : Fin n) :
    ch31Runs ctx L j p (.cumulative (k + 1)) ord v ≤
      ch31Runs ctx L j p (.cumulative k) ord v + ch31Runs ctx L j p (.typed (k + 1)) ord v := by
  unfold ch31Runs
  have e : (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (k + 1)) v x) =
      fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative k) v x ||
        roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (k + 1)) v x := by
    funext x
    rw [Bool.eq_iff_iff]
    simp only [roundBallBit, Bool.or_eq_true, decide_eq_true_eq]
    rw [roundBallRow_cumulative_succ]
    rfl
  rw [e]
  exact ch31_rowRuns_or _ _ _

public theorem ch31Runs_boundary (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (p : Fin L.count) (ord : Fin n ≃ Fin n) (s : Fin n) :
    ch31Runs ctx L j p (.cumulative ctx.σ) ord s ≤ ch31Runs ctx L j p .previousFull ord s +
      (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
  have hr : 0 < ctx.radius j := by
    have := (Section74Context.r0_spec ctx).2.1
    unfold Section74Context.radius
    omega
  have hall := roundBallRow_allTypes ctx.graph ctx.kind ctx.cover hr s
  unfold ch31Runs
  have hcongr : rowRuns (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j)
        (.cumulative ctx.σ) s x) (restrictOrder ord (pieceGround74 ctx L p)) =
      rowRuns (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull s x ||
        decide (x ∈ boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)))
        (restrictOrder ord (pieceGround74 ctx L p)) := by
    unfold rowRuns
    refine runsFrom_congr false _ fun x hx => ?_
    have xg : x ∈ pieceGround74 ctx L p := (mem_restrictOrder _ _ x).mp hx
    have ins := Set.ext_iff.mp
      (signedBall_boundary_insert ctx.graph (ctx.radius j) s ↑(pieceGround74 ctx L p)) x
    simp only [Set.mem_union, Set.mem_inter_iff, Finset.mem_coe, xg, and_true] at ins
    have hmem : x ∈ boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p) ↔
        x ∈ signedDistanceLayer ctx.graph (ctx.radius j) s := by
      unfold boundaryInsertions
      simp [xg]
    rw [Bool.eq_iff_iff]
    simp only [roundBallBit, hall, Bool.or_eq_true, decide_eq_true_eq, hmem]
    simp only [roundBallRow]
    exact ins.symm
  rw [hcongr]
  exact (step13_runs_le _ (cg_restrictOrder_nodup _ _) _ _).2

end Row

section Legs

variable {n : ℕ}

public theorem ch31_tgt_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (p : Fin L.count) :
    ∑ i ∈ leg.rows ctx L p, rowRuns (fun x => unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x &&
          decide (x ∈ pieceGround74 ctx L p))
        (((List.finRange n).map (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx))).symm).filter
          fun x => decide (x ∈ pieceGround74 ctx L p)) ≤
      legPieceCost31 ctx L raw u j leg p := by
  rw [legPieceCost31_eq, map_gordOrder31]
  unfold legTgt31
  omega

public theorem ch31_src_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (o : RoundOrder ctx.σ)
    (hsrc : leg.source ctx = some o) (p : Fin L.count) :
    ∑ i ∈ leg.rows ctx L p, rowRuns (fun x => unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x &&
          decide (x ∈ pieceGround74 ctx L p))
        (((List.finRange n).map (gordOrder31 ctx raw u (roundSlot31 ctx j o)).symm).filter
          fun x => decide (x ∈ pieceGround74 ctx L p)) ≤
      legPieceCost31 ctx L raw u j leg p := by
  rw [legPieceCost31_eq, map_gordOrder31]
  unfold legSrc31
  simp only [hsrc]
  omega

public theorem ch31_leg_tgt_runs (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (p : Fin L.count) (f : RoundRowFamily)
    (s : Fin (2 * ctx.σ + 1)) (hs : slotFamily ctx.σ s = f)
    (C : Finset (Fin n)) (hC : ∀ v ∈ C, finProdFinEquiv (s, v) ∈ leg.rows ctx L p) :
    ∑ v ∈ C, ch31Runs ctx L j p f (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx))) v ≤
      legPieceCost31 ctx L raw u j leg p :=
  (ch31_sum_le_rows ctx L j p f s hs _ C _ hC).trans (ch31_tgt_le ctx L raw u j leg p)

public theorem ch31_leg_src_runs (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (o : RoundOrder ctx.σ)
    (hsrc : leg.source ctx = some o) (p : Fin L.count) (f : RoundRowFamily)
    (s : Fin (2 * ctx.σ + 1)) (hs : slotFamily ctx.σ s = f)
    (C : Finset (Fin n)) (hC : ∀ v ∈ C, finProdFinEquiv (s, v) ∈ leg.rows ctx L p) :
    ∑ v ∈ C, ch31Runs ctx L j p f (gordOrder31 ctx raw u (roundSlot31 ctx j o)) v ≤
      legPieceCost31 ctx L raw u j leg p :=
  (ch31_sum_le_rows ctx L j p f s hs _ C _ hC).trans (ch31_src_le ctx L raw u j leg o hsrc p)

public theorem ch31_leg_tgt_length (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (p : Fin L.count) (s : Fin (2 * ctx.σ + 1))
    (hs : slotFamily ctx.σ s = leg.family) (C : Finset (Fin n))
    (hC : ∀ v ∈ C, finProdFinEquiv (s, v) ∈ leg.rows ctx L p) (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ C, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (leg.target ctx)))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p leg.family v) (row v)) :
    ∑ v ∈ C, (row v).length ≤ legPieceCost31 ctx L raw u j leg p := by
  rw [sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (h v hv)]
  exact ch31_leg_tgt_runs ctx L raw u j leg p _ s hs C hC

public theorem ch31_slot0 (σ : ℕ) : slotFamily σ ⟨0, by omega⟩ = .previousFull := by
  simp [slotFamily]

public theorem ch31_slotTyped {σ : ℕ} (t : Fin σ) :
    slotFamily σ ⟨t.val + 1, by omega⟩ = .typed (t.val + 1) := by
  have := t.isLt
  simp [slotFamily, show t.val + 1 ≤ σ by omega]

public theorem ch31_slotCum {σ t : ℕ} (h0 : 0 < t) (ht : t < σ) :
    slotFamily σ ⟨σ + t, by omega⟩ = .cumulative t := by
  unfold slotFamily
  simp only [show ¬ (σ + t = 0) by omega, show ¬ (σ + t ≤ σ) by omega, ↓reduceIte]
  congr 1
  omega

public theorem ch31_mem_famRows (σ : ℕ) (s : Fin (2 * σ + 1)) (f : RoundRowFamily)
    (hs : slotFamily σ s = f) (v : Fin n) : finProdFinEquiv (s, v) ∈ famRows σ n f := by
  unfold famRows
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [roundTag_local, hs]⟩

public theorem ch31_mem_rows_step3 (ctx : Section74Context n) (L : StaticData74 n) (t : Fin ctx.σ)
    (p : Fin L.count) {v : Fin n} (hv : v ∈ L.piece p) :
    finProdFinEquiv ((⟨0, by omega⟩ : Fin (2 * ctx.σ + 1)), v) ∈ (RoundLeg.step3 t).rows ctx L p := by
  show _ ∈ (famRows ctx.σ n .previousFull).filter _
  rw [Finset.mem_filter, roundCenter_local]
  exact ⟨ch31_mem_famRows _ _ _ (ch31_slot0 _) v, L.mem_piece.mp hv⟩

public theorem ch31_mem_rows_step9 (ctx : Section74Context n) (L : StaticData74 n) (t : Fin ctx.σ)
    (h0 : 0 < t.val) (p : Fin L.count) {v : Fin n} (hv : v ∈ L.piece p \ L.bd) :
    finProdFinEquiv ((⟨ctx.σ + t.val, by omega⟩ : Fin (2 * ctx.σ + 1)), v) ∈
      (RoundLeg.step9 t).rows ctx L p := by
  obtain ⟨vP, vb⟩ := Finset.mem_sdiff.mp hv
  show _ ∈ (famRows ctx.σ n (.cumulative t.val)).filter _
  rw [Finset.mem_filter, roundCenter_local]
  exact ⟨ch31_mem_famRows _ _ _ (ch31_slotCum h0 t.isLt) v, L.mem_piece.mp vP, vb⟩

public theorem ch31_mem_rows_step10 (ctx : Section74Context n) (L : StaticData74 n) (t : Fin ctx.σ)
    (p : Fin L.count) {v : Fin n} (hv : v ∈ L.piece p \ L.bd) :
    finProdFinEquiv ((⟨t.val + 1, by omega⟩ : Fin (2 * ctx.σ + 1)), v) ∈
      (RoundLeg.step10 t).rows ctx L p := by
  obtain ⟨vP, vb⟩ := Finset.mem_sdiff.mp hv
  show _ ∈ (famRows ctx.σ n (.typed (t.val + 1))).filter _
  rw [Finset.mem_filter, roundCenter_local]
  exact ⟨ch31_mem_famRows _ _ _ (ch31_slotTyped t) v, L.mem_piece.mp vP, vb⟩

public theorem ch31_mem_rows_step13 (ctx : Section74Context n) (L : StaticData74 n)
    (p : Fin L.count) {v : Fin n} (hv : v ∈ L.piece p ∩ L.bd) :
    finProdFinEquiv ((⟨0, by omega⟩ : Fin (2 * ctx.σ + 1)), v) ∈
      (RoundLeg.step13 : RoundLeg ctx.σ).rows ctx L p := by
  obtain ⟨vP, vb⟩ := Finset.mem_inter.mp hv
  show _ ∈ (famRows ctx.σ n .previousFull).filter _
  rw [Finset.mem_filter, roundCenter_local]
  exact ⟨ch31_mem_famRows _ _ _ (ch31_slot0 _) v, L.mem_piece.mp vP, vb⟩

end Legs

section Facts

variable {n : ℕ}

public theorem ch31_o3_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (o3 : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t)))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull v) (o3 v)) :
    ∑ v ∈ L.piece p, (o3 v).length ≤ legPieceCost31 ctx L raw u j (.step3 t) p :=
  ch31_leg_tgt_length ctx L raw u j (.step3 t) p ⟨0, by omega⟩ (ch31_slot0 _) (L.piece p)
    (fun _ hv => ch31_mem_rows_step3 ctx L t p hv) o3 h

public theorem ch31_q5out_le (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L)
    (t : Fin ctx.σ) (srcRuns : ℕ) (q : Q5Run74 n)
    (hq : q.Ok K ctx L (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
      (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t))) ((t : ℕ) + 1) p srcRuns) :
    ∑ v ∈ L.piece p \ L.bd, (q.out v).length ≤ legPieceCost31 ctx L raw u j (.step10 t) p := by
  have hrow : ∀ v ∈ L.piece p \ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.search t))) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (q.out v) := by
    intro v hv
    obtain ⟨hc, hst, hloc⟩ := hq.rows v hv
    refine ⟨hc, hst, ?_⟩
    rw [if_q5TypedRow_eq ctx L hL (j : ℕ) (fun p' v ↦ clipRow74 ctx L j p' .previousFull v)
      (fun _ _ _ _ => rfl) _ hp hv] at hloc
    exact hloc
  rw [sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (hrow v hv)]
  exact ch31_leg_src_runs ctx L raw u j (.step10 t) (.search t) rfl p _ ⟨t.val + 1, by omega⟩
    (ch31_slotTyped t) _ (fun _ hv => ch31_mem_rows_step10 ctx L t p hv)

public theorem ch31_o9_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (o9 : Fin n → List (ℕ × ℕ))
    (h : 0 < (t : ℕ) → ∀ v ∈ L.piece p \ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t)))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative t) v) (o9 v))
    (hzero : (t : ℕ) = 0 → ∀ v, o9 v = []) :
    ∑ v ∈ L.piece p \ L.bd, (o9 v).length ≤ legPieceCost31 ctx L raw u j (.step9 t) p := by
  by_cases h0 : (t : ℕ) = 0
  · simp [hzero h0]
  · exact ch31_leg_tgt_length ctx L raw u j (.step9 t) p ⟨ctx.σ + t.val, by omega⟩
      (ch31_slotCum (by omega) t.isLt) _
      (fun _ hv => ch31_mem_rows_step9 ctx L t (by omega) p hv) o9 (h (by omega))

public theorem ch31_o10_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (o10 : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux t)))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (o10 v)) :
    ∑ v ∈ L.piece p \ L.bd, (o10 v).length ≤ legPieceCost31 ctx L raw u j (.step10 t) p :=
  ch31_leg_tgt_length ctx L raw u j (.step10 t) p ⟨t.val + 1, by omega⟩ (ch31_slotTyped t) _
    (fun _ hv => ch31_mem_rows_step10 ctx L t p hv) o10 h

public theorem ch31_o13_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (o13 : Fin n → List (ℕ × ℕ))
    (h : ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) :
    ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length ≤ legPieceCost31 ctx L raw u j .step13 p :=
  ch31_leg_tgt_length ctx L raw u j .step13 p ⟨0, by omega⟩ (ch31_slot0 _) _
    (fun _ hv => ch31_mem_rows_step13 ctx L p hv) o13 h

public theorem ch31_next_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (next : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) :
    ∑ v ∈ L.piece p, (next v).length ≤
      legPieceCost31 ctx L raw u j (.step9 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j (.step10 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j .step13 p +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
  set ord := gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))) with hord
  have hσ : ctx.σ - 1 + 1 = ctx.σ := by have := ctx.sigmaPos; omega
  have hlen : ∀ v ∈ L.piece p, (next v).length = ch31Runs ctx L j p (.cumulative ctx.σ) ord v :=
    fun v hv => ch31_length_eq ctx L j p _ _ v (h v hv)
  have hsplit : ∑ v ∈ L.piece p, (next v).length =
      ∑ v ∈ L.piece p \ L.bd, (next v).length + ∑ v ∈ L.piece p ∩ L.bd, (next v).length := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hcum : ∀ v, ch31Runs ctx L j p (.cumulative ctx.σ) ord v ≤
      ch31Runs ctx L j p (.cumulative (ctx.σ - 1)) ord v +
        ch31Runs ctx L j p (.typed (ctx.σ - 1 + 1)) ord v := by
    intro v
    have e : (RoundRowFamily.cumulative ctx.σ) = .cumulative (ctx.σ - 1 + 1) := by rw [hσ]
    rw [e]
    exact ch31Runs_cumulative_succ ctx L j p (ctx.σ - 1) ord v
  have h10 : ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.typed (ctx.σ - 1 + 1)) ord v ≤
      legPieceCost31 ctx L raw u j (.step10 (lastType ctx)) p :=
    ch31_leg_tgt_runs ctx L raw u j (.step10 (lastType ctx)) p _
      ⟨(lastType ctx).val + 1, by have := (lastType ctx).isLt; omega⟩
      (ch31_slotTyped (lastType ctx)) _ (fun _ hv => ch31_mem_rows_step10 ctx L _ p hv)
  have h9 : ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.cumulative (ctx.σ - 1)) ord v ≤
      legPieceCost31 ctx L raw u j (.step9 (lastType ctx)) p := by
    by_cases h0 : ctx.σ - 1 = 0
    · rw [h0]
      simp [ch31Runs_cumulative_zero]
    · have hl : 0 < (lastType ctx).val := by simp only [lastType]; omega
      exact ch31_leg_tgt_runs ctx L raw u j (.step9 (lastType ctx)) p _
        ⟨ctx.σ + (lastType ctx).val, by have := (lastType ctx).isLt; omega⟩
        (ch31_slotCum hl (lastType ctx).isLt) _
        (fun _ hv => ch31_mem_rows_step9 ctx L _ hl p hv)
  have hI : ∑ v ∈ L.piece p \ L.bd, (next v).length ≤
      legPieceCost31 ctx L raw u j (.step9 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j (.step10 (lastType ctx)) p :=
    calc ∑ v ∈ L.piece p \ L.bd, (next v).length
        = ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.cumulative ctx.σ) ord v :=
          sum_congr rfl fun v hv => hlen v (Finset.sdiff_subset hv)
      _ ≤ ∑ v ∈ L.piece p \ L.bd, (ch31Runs ctx L j p (.cumulative (ctx.σ - 1)) ord v +
            ch31Runs ctx L j p (.typed (ctx.σ - 1 + 1)) ord v) := sum_le_sum fun v _ => hcum v
      _ = _ := sum_add_distrib
      _ ≤ _ := Nat.add_le_add h9 h10
  have h13 : ∑ s ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull ord s ≤
      legPieceCost31 ctx L raw u j .step13 p :=
    ch31_leg_tgt_runs ctx L raw u j .step13 p _ ⟨0, by omega⟩ (ch31_slot0 _) _
      (fun _ hv => ch31_mem_rows_step13 ctx L p hv)
  have hB : ∑ s ∈ L.piece p ∩ L.bd, (next s).length ≤
      legPieceCost31 ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card :=
    calc ∑ s ∈ L.piece p ∩ L.bd, (next s).length
        = ∑ s ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p (.cumulative ctx.σ) ord s :=
          sum_congr rfl fun v hv => hlen v (Finset.inter_subset_left hv)
      _ ≤ ∑ s ∈ L.piece p ∩ L.bd, (ch31Runs ctx L j p .previousFull ord s +
            (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card) :=
          sum_le_sum fun s _ => ch31Runs_boundary ctx L j p ord s
      _ = _ := sum_add_distrib
      _ ≤ _ := Nat.add_le_add_right h13 _
  rw [hsplit]
  omega

public theorem ch31_ins_piece_le (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (P : Fin L.count) :
    ∑ s ∈ L.piece P ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L P)).card ≤
      ∑ i ∈ pieceRowsBoundary ctx L .previousFull P,
        ((boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ).filter
          (fun x => x ∈ pieceGround74 ctx L P)).card := by
  set g : Fin ((2 * ctx.σ + 1) * n) → ℕ := fun i =>
    ((boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ).filter
      (fun x => x ∈ pieceGround74 ctx L P)).card
  set idx : Fin n → Fin ((2 * ctx.σ + 1) * n) :=
    fun v => finProdFinEquiv ((⟨0, by omega⟩ : Fin (2 * ctx.σ + 1)), v)
  have hinj : Set.InjOn idx ↑(L.piece P ∩ L.bd) := by
    intro a _ b _ e
    have := congrArg Prod.snd (finProdFinEquiv.injective e)
    exact this
  calc ∑ s ∈ L.piece P ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L P)).card
      = ∑ s ∈ L.piece P ∩ L.bd, g (idx s) := sum_congr rfl fun s _ => by
        simp only [g, idx, roundCenter_local]
        congr 1
        ext x
        simp only [boundaryInsertions, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
    _ = ∑ i ∈ (L.piece P ∩ L.bd).image idx, g i := (sum_image hinj).symm
    _ ≤ ∑ i ∈ pieceRowsBoundary ctx L .previousFull P, g i := sum_le_sum_of_subset fun i hi => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        exact ch31_mem_rows_step13 ctx L P hv

public theorem ch31_ins_le (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) :
    ∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card ≤
      insertWork ctx L j := by
  unfold insertWork
  exact sum_le_sum fun P _ => ch31_ins_piece_le ctx L j P

end Facts

section Combined

variable {n : ℕ}

public theorem ch31_runFacts (K : RoundConsts74) (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type31Run n)
    (o13 next : Fin L.count → Fin n → List (ℕ × ℕ))
    (hok : ∀ p ∈ largePieces74 ctx L, ∀ t, (tr p t).Ok K ctx L raw u j p t)
    (h13 : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 p s))
    (hnx : ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next p v)) :
    (∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p, ((tr p t).o3 v).length ≤
      legPieceCost31 ctx L raw u j (.step3 t) p) ∧
    (∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr p t).q.out v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p) ∧
    (∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr p t).o9 v).length ≤
      legPieceCost31 ctx L raw u j (.step9 t) p) ∧
    (∀ p ∈ largePieces74 ctx L, ∀ t, ∑ v ∈ L.piece p \ L.bd, ((tr p t).o10 v).length ≤
      legPieceCost31 ctx L raw u j (.step10 t) p) ∧
    (∀ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd, (fun p s ↦ (o13 p s).length) p s ≤
      legPieceCost31 ctx L raw u j .step13 p) ∧
    (∀ p ∈ largePieces74 ctx L, ∑ v ∈ L.piece p, (next p v).length ≤
      legPieceCost31 ctx L raw u j (.step9 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j (.step10 (lastType ctx)) p +
        legPieceCost31 ctx L raw u j .step13 p +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card) ∧
    (∑ p ∈ largePieces74 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card ≤
        insertWork ctx L j) :=
  ⟨fun p hp t ↦ ch31_o3_le ctx L raw u j p t _ (hok p hp t).o3,
    fun p hp t ↦ ch31_q5out_le K ctx L hL raw u j hp t _ _ (hok p hp t).q5,
    fun p hp t ↦ ch31_o9_le ctx L raw u j p t _ (hok p hp t).o9 (hok p hp t).o9_zero,
    fun p hp t ↦ ch31_o10_le ctx L raw u j p t _ (hok p hp t).o10,
    fun p hp ↦ ch31_o13_le ctx L raw u j p (o13 p) (h13 p hp),
    fun p hp ↦ ch31_next_le ctx L raw u j p (next p) (hnx p hp),
    ch31_ins_le ctx L j⟩

public theorem ch31_round31Charge_adequate (K : RoundConsts74) {cg cgP cgV cgD : ℕ}
    (hcg : 4 * cgP + cgD + 570 ≤ cg) (hcgV : cgV ≤ cg) (ctx : Section74Context n)
    (L : StaticData74 n) (hL : L.Valid ctx.point ctx.Δ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws31 ctx) (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type31Run n)
    (o13 next : Fin L.count → Fin n → List (ℕ × ℕ)) (bdCost : Fin L.count → Fin n → ℕ)
    (kP : Fin L.count → ℕ) (kV kD : ℕ)
    (hok : ∀ p ∈ largePieces74 ctx L, ∀ t, (tr p t).Ok K ctx L raw u j p t)
    (hbd : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd, bdCost p s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (o13 p s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hkP : ∀ p ∈ largePieces74 ctx L, kP p ≤
      ∑ t : Fin ctx.σ, type31Cost cgP ctx L raw u j p t (tr p t) +
        conv31Charge cgP ctx L raw u j .step13 p + ∑ s ∈ L.piece p ∩ L.bd, bdCost p s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next p v).length))
    (hkV : kV ≤ views31Charge K.T cgV ctx raw j)
    (hkD : kD ≤ cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1))))
    (h13 : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 p s))
    (hnx : ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p,
      RunsOk31 (gordOrder31 ctx raw u (roundSlot31 ctx j (.aux (lastType ctx))))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next p v)) :
    kV + ∑ p ∈ largePieces74 ctx L, kP p + kD ≤ round31Charge K cg ctx L raw u j := by
  obtain ⟨ho3, hout, ho9, ho10, ho13, hnext, hins⟩ :=
    ch31_runFacts K ctx L hL raw u j tr o13 next hok h13 hnx
  exact round31Charge_adequate K hcg hcgV ctx L raw u j tr (fun p s ↦ (o13 p s).length) bdCost
    next kP kV kD hok hbd hkP hkV hkD ho3 hout ho9 ho10 ho13 hnext hins

end Combined

end ImproveAudit

#print axioms ImproveAudit.ch31_runsFrom_or
#print axioms ImproveAudit.ch31_rowRuns_or
#print axioms ImproveAudit.ch31_rowRuns_false
#print axioms ImproveAudit.ch31_length_eq
#print axioms ImproveAudit.ch31Runs_eq_term
#print axioms ImproveAudit.ch31_sum_le_rows
#print axioms ImproveAudit.ch31Runs_cumulative_zero
#print axioms ImproveAudit.ch31Runs_cumulative_succ
#print axioms ImproveAudit.ch31Runs_boundary
#print axioms ImproveAudit.ch31_tgt_le
#print axioms ImproveAudit.ch31_src_le
#print axioms ImproveAudit.ch31_leg_tgt_runs
#print axioms ImproveAudit.ch31_leg_src_runs
#print axioms ImproveAudit.ch31_leg_tgt_length
#print axioms ImproveAudit.ch31_slot0
#print axioms ImproveAudit.ch31_slotTyped
#print axioms ImproveAudit.ch31_slotCum
#print axioms ImproveAudit.ch31_mem_famRows
#print axioms ImproveAudit.ch31_mem_rows_step3
#print axioms ImproveAudit.ch31_mem_rows_step9
#print axioms ImproveAudit.ch31_mem_rows_step10
#print axioms ImproveAudit.ch31_mem_rows_step13
#print axioms ImproveAudit.ch31_o3_le
#print axioms ImproveAudit.ch31_q5out_le
#print axioms ImproveAudit.ch31_o9_le
#print axioms ImproveAudit.ch31_o10_le
#print axioms ImproveAudit.ch31_o13_le
#print axioms ImproveAudit.ch31_next_le
#print axioms ImproveAudit.ch31_ins_piece_le
#print axioms ImproveAudit.ch31_ins_le
#print axioms ImproveAudit.ch31_runFacts
#print axioms ImproveAudit.ch31_round31Charge_adequate
