module

public import BeyondImp038CostSumAudit
public import BeyondImp038DriverAudit
public import BeyondImp038RetainedRunsAudit
public import BeyondImp037WrapAudit
public import BeyondImp036WrapAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace BeyondImp038RestCharge

open scoped BigOperators
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035DriverRd BeyondImp033Charge
  BeyondImp033Bridge BeyondImp035Charge BeyondImp036Runs BeyondImp036Ledger
  BeyondImp036Piece BeyondImp036Driver BeyondImp036Sparse BeyondImp036Wrap
  BeyondImp037Call BeyondImp037Views BeyondImp037Ledger BeyondImp037ConvCharge BeyondImp037Loop
  BeyondImp037TypeRest BeyondImp037RoundType BeyondImp037Piece BeyondImp037Driver
  BeyondImp037Total BeyondImp037Wrap
  BeyondImp038FullSave BeyondImp038DenseCharge BeyondImp038DenseCand BeyondImp038Type
  BeyondImp038Piece BeyondImp038Driver BeyondImp038CostSum BeyondImp038RetainedRuns
  BeyondImp038Param

variable {n : ℕ}

section Reconcile

@[expose] public noncomputable def type38RestCost (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count)
    (crow : Fin n → List (ℕ × ℕ)) (r : Type36Run n) : ℕ :=
  stage33Cost n + (conv37Charge convCoef37 2 ctx L j p .previousFull
      (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t) +
      cv33SetCost) + (r.q.cost + q5TypedGlue74) +
    (6 + if 0 < (t : ℕ) then 3 + disp36Over +
      ((94 * (L.piece p).card + 200) +
        (conv37Charge convCoef37 2 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) + cv33SetCost) +
        (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
          cv33SetCost) +
        (save38Cost L p crow +
          spCost37 ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j t p +
          hLoop38Extra ctx L u j t p) +
        (100 * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + 406 * (L.piece p).card + 150))
    else 4 + (conv37Charge convCoef37 2 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
      (ordS33 ctx u j t) (ordC33 ctx u j t) +
      cg * ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + cv33SetCost))

public theorem type38_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ)) (r : Type36Run n) :
    round38TypeCost cg ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j t p crow r ≤
      type38RestCost cg ctx L u j t p crow r +
        if 0 < (t : ℕ) then ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, denseCall38 ctx L u j t p g
        else 0 := by
  have h := hLoop38U_reconcile ctx L hv (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j t p crow
  unfold round38TypeCost ty38TailCost ty38URestCost type38RestCost
  by_cases ht : 0 < (t : ℕ)
  · simp only [ht, ↓reduceIte]
    omega
  · simp only [ht, ↓reduceIte]
    omega

@[expose] public noncomputable def piece38Rest (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count)
    (X : Piece36Run ctx) : ℕ :=
  ∑ t : Fin ctx.σ, type38RestCost cg ctx L u j t p (prevCum38 X.tr t) (X.tr t) +
    conv37Charge convCoef37 2 ctx L j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
      (ordC33 ctx u j (lastType ctx)) +
    ∑ s ∈ L.piece p ∩ L.bd, X.bdCost s +
    cg * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (X.next v).length)

@[expose] public noncomputable def pieceDense38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) : ℕ :=
  ∑ t ∈ posTypes38 ctx, ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, denseCall38 ctx L u j t p g

public theorem piece38_reconcile {point : Fin n → ℝ × ℝ} (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (p : Fin L.count) (X : Piece36Run ctx) :
    piece38Bound cg ctx L u j p X ≤ piece38Rest cg ctx L u j p X + pieceDense38 ctx L u j p := by
  have h1 := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin ctx.σ))) ↦
    type38_reconcile cg ctx L hv u j t p (prevCum38 X.tr t) (X.tr t)
  rw [Finset.sum_add_distrib] at h1
  have e : ∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then
      ∑ g ∈ cand36 ctx L j ((t : ℕ) + 1) p, denseCall38 ctx L u j t p g else 0) =
      pieceDense38 ctx L u j p := by
    unfold pieceDense38 posTypes38
    rw [Finset.sum_filter]
  rw [e] at h1
  unfold piece38Bound piece38Cost piece38Rest
  omega

@[expose] public noncomputable def rest38 (cgV cgP : ℕ) (T : ℕ → ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (D : Fin L.count → Piece36Run ctx) : ℕ :=
  views37Det T cgV ctx j + sparseCache36Cost T ctx +
    ∑ p ∈ selected35 ctx L, (piece38Rest cgP ctx L u j p (D p) + rdGlue31 L j p) +
    (101 * L.count + 72 * n + 216)

public theorem round38MachineCost_reconcile {point : Fin n → ℝ × ℝ} (cgV cgP : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx) :
    round38MachineCost cgV cgP T ctx L u j D ≤
      rest38 cgV cgP T ctx L u j D + denseRound38 ctx L u j (selected35 ctx L) := by
  have h := Finset.sum_le_sum fun p (_ : p ∈ selected35 ctx L) ↦
    Nat.add_le_add_right (piece38_reconcile cgP ctx L hv u j p (D p)) (rdGlue31 L j p)
  have e : ∑ p ∈ selected35 ctx L, (piece38Rest cgP ctx L u j p (D p) + pieceDense38 ctx L u j p +
      rdGlue31 L j p) = ∑ p ∈ selected35 ctx L, (piece38Rest cgP ctx L u j p (D p) +
        rdGlue31 L j p) + denseRound38 ctx L u j (selected35 ctx L) := by
    have e2 : ∑ p ∈ selected35 ctx L, pieceDense38 ctx L u j p =
        denseRound38 ctx L u j (selected35 ctx L) := by
      unfold pieceDense38 denseRound38
      exact Finset.sum_comm
    rw [← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [e] at h
  unfold round38MachineCost rest38
  omega

end Reconcile

section Runs

@[expose] public noncomputable def type38Runs (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) : ℕ :=
  runCharge36 ctx L j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
      (prevOrder33 ctx u j) (ordS33 ctx u j t) +
    if 0 < (t : ℕ) then
      runCharge36 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
          (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t) +
        runCharge36 ctx L j p (.typed ((t : ℕ) + 1)) (routeSet33 ctx L j ((t : ℕ) + 1) p .y)
          (ordS33 ctx u j t) (ordC33 ctx u j t) +
        (3 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
            ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j (prevType31 t)) v +
          ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
            ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v +
          ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
            ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v) +
        batchRuns ctx L p j ((t : ℕ) + 1) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (batchOf L ctx.Δ) (pi36R ctx L j u t)
    else
      runCharge36 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd) (ordS33 ctx u j t)
        (ordC33 ctx u j t)

@[expose] public noncomputable def dRuns38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) : ℕ :=
  batchRuns ctx L p j ((t : ℕ) + 1)
    ((routeSet33 ctx L j ((t : ℕ) + 1) p .h).filter (fun v => ¬ batchOf L ctx.Δ v = none))
    (batchOf L ctx.Δ) (pi36R ctx L j u t)

public theorem routeSet33_h_le_one (ctx : Section74Context n) (L : StaticData74 n) (j τ : ℕ)
    (p : Fin L.count) (hτ : τ ≤ 1) : routeSet33 ctx L j τ p .h = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  obtain ⟨-, hb, hr⟩ := (mem_routeSet33 ctx L j τ p).mp hv
  have h := ((route33_eq_iff ctx L j τ p hb).2.2.2).mp hr
  have e : τ - 1 = 0 := by omega
  rw [e] at h
  obtain ⟨⟨x, hx⟩, -⟩ := h
  simp [clipRow74] at hx

public theorem type36Runs_split38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) :
    type36Runs ctx L u j p t (pi36R ctx L j u t) =
      type38Runs ctx L u j p t + dRuns38 ctx L u j p t := by
  unfold type36Runs type36Calls type38Runs
  by_cases ht : 0 < (t : ℕ)
  · rw [ite_eq_left ht, ite_eq_left ht, hRoute36Calls_runs_eq]
    have hb : batchRuns ctx L p j ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
        (batchOf L ctx.Δ) (pi36R ctx L j u t) =
        batchRuns ctx L p j ((t : ℕ) + 1) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (batchOf L ctx.Δ) (pi36R ctx L j u t) + dRuns38 ctx L u j p t := by
      unfold dRuns38 batchRuns hBatch
      exact (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hb]
    ring
  · rw [ite_eq_right ht, ite_eq_right ht]
    have h0 : dRuns38 ctx L u j p t = 0 := by
      unfold dRuns38 batchRuns
      rw [routeSet33_h_le_one ctx L j ((t : ℕ) + 1) p (by omega)]
      simp
    rw [h0]
    rfl

@[expose] public noncomputable def piece38Runs (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) : ℕ :=
  ∑ t : Fin ctx.σ, type38Runs ctx L u j p t +
    (∑ v ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (prevOrder33 ctx u j) v +
      ∑ v ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) v)

public theorem piece36Runs_split38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) :
    piece36Runs ctx L ctx.Δ u j p (pi36R ctx L j u) =
      piece38Runs ctx L u j p + ∑ t : Fin ctx.σ, dRuns38 ctx L u j p t := by
  rw [piece36Runs_split]
  unfold piece38Runs
  rw [Finset.sum_congr rfl fun t _ ↦ type36Runs_split38 ctx L u j p t, Finset.sum_add_distrib]
  ring

public theorem sum_piece38Runs_le_sharp (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    ∑ p ∈ selected35 ctx L, piece38Runs ctx L u j p ≤
      4 * ordinaryRuns36 ctx j u + ∑ t : Fin ctx.σ, sparseHRuns38 ctx L j t (selected35 ctx L) u +
        bdUpdates35 ctx L j := by
  have h := piece36Runs_sum_le_sharp ctx L ctx.Δ u j (pi36R ctx L j u)
  rw [Finset.sum_congr rfl fun p _ ↦ piece36Runs_split38 ctx L u j p, Finset.sum_add_distrib,
    Finset.sum_comm] at h
  have hs : ∀ t : Fin ctx.σ, hRunsRound ctx L ctx.Δ j t (selected35 ctx L) (pi36R ctx L j u t) =
      sparsePieceRuns38 ctx L ctx.Δ j t (selected35 ctx L) (pi36R ctx L j u t) +
        ∑ p ∈ selected35 ctx L, dRuns38 ctx L u j p t := fun t ↦
    hRunsRound_eq_sparse_add_dense38 ctx L ctx.Δ j t (selected35 ctx L) (pi36R ctx L j u t)
  rw [Finset.sum_congr rfl fun t _ ↦ hs t, Finset.sum_add_distrib] at h
  have hsp : ∑ t : Fin ctx.σ, sparsePieceRuns38 ctx L ctx.Δ j t (selected35 ctx L)
      (pi36R ctx L j u t) ≤ ∑ t : Fin ctx.σ, sparseHRuns38 ctx L j t (selected35 ctx L) u :=
    Finset.sum_le_sum fun t _ ↦
      sparsePieceRuns38_le ctx L ctx.Δ j t (selected35 ctx L) (pi36R ctx L j u t)
  omega

public theorem sum_piece38Runs_le (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    ∑ p ∈ selected35 ctx L, piece38Runs ctx L u j p ≤
      4 * retainedRuns38 ctx L j u + bdUpdates35 ctx L j := by
  have h := sum_piece38Runs_le_sharp ctx L u j
  unfold retainedRuns38
  omega

end Runs

section Records

public theorem type38Runs_pos (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (ht : 0 < (t : ℕ)) :
    ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p,
        ch31Runs ctx L j p .previousFull (ordS33 ctx u j t) v +
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
        ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j t) v +
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
        ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v +
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
        ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v +
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
        ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v +
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
        ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
      type38Runs ctx L u j p t := by
  unfold type38Runs
  rw [ite_eq_left ht]
  simp only [runCharge36]
  omega

public theorem type38Runs_zero (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (ht : ¬ 0 < (t : ℕ)) :
    ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p,
        ch31Runs ctx L j p .previousFull (ordS33 ctx u j t) v +
      ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v +
      ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
      type38Runs ctx L u j p t := by
  unfold type38Runs
  rw [ite_eq_right ht]
  simp only [runCharge36]
  omega

variable {K : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
  {j : Fin ctx.rounds} {p : Fin L.count} {t : Fin ctx.σ} {r : Type36Run n}

public theorem w38_o3 (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length ≤ type38Runs ctx L u j p t := by
  have e : ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length =
      ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p,
        ch31Runs ctx L j p .previousFull (ordS33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (hr.o3 v hv)
  rw [e]
  by_cases ht : 0 < (t : ℕ)
  · have := type38Runs_pos ctx L u j p t ht
    omega
  · have := type38Runs_zero ctx L u j p t ht
    omega

public theorem w38_q (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length ≤ type38Runs ctx L u j p t := by
  classical
  have rows : ∀ v ∈ L.piece p \ L.bd, RunsOk31 (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (r.q.out v) := fun v hv =>
    ⟨(hr.q5.rows v hv).1, (hr.q5.rows v hv).2.1, Q5Run74.Ok.rows_clip33 hr.q5 v hv⟩
  by_cases h0 : 0 < (t : ℕ)
  · have hsub : routeSet33 ctx L j ((t : ℕ) + 1) p .y ∪ routeSet33 ctx L j ((t : ℕ) + 1) p .h ⊆
        L.piece p \ L.bd := Finset.union_subset (routeSet_sub _) (routeSet_sub _)
    have hzero : ∀ v ∈ L.piece p \ L.bd,
        v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .y ∪ routeSet33 ctx L j ((t : ℕ) + 1) p .h →
        (r.q.out v).length = 0 := by
      intro v hv hn
      have hvb := Finset.mem_sdiff.mp hv
      have hE : clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v = ∅ := by
        by_contra hne
        have hne' : (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v).Nonempty :=
          Set.nonempty_iff_ne_empty.mpr hne
        apply hn
        by_cases ha : (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) v).Nonempty
        · exact Finset.mem_union_right _ ((mem_routeSet33 ctx L j _ p).mpr ⟨hvb.1, hvb.2,
            ((route33_eq_iff ctx L j _ p hvb.2).2.2.2).mpr ⟨ha, hne'⟩⟩)
        · exact Finset.mem_union_left _ ((mem_routeSet33 ctx L j _ p).mpr ⟨hvb.1, hvb.2,
            ((route33_eq_iff ctx L j _ p hvb.2).2.2.1).mpr
              ⟨Set.not_nonempty_iff_eq_empty.mp ha, hne'⟩⟩)
      exact len_zero_of_empty (rows v hv) hE
    have hdisj : Disjoint (routeSet33 ctx L j ((t : ℕ) + 1) p .y)
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) :=
      (route33_partition ctx L j ((t : ℕ) + 1) p).2 .y .h (by decide)
    have e1 : ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y, (r.q.out v).length +
          ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (r.q.out v).length := by
      rw [← Finset.sum_union hdisj]
      exact (Finset.sum_subset hsub hzero).symm
    have eY : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y, (r.q.out v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (rows v (routeSet_sub _ hv))
    have eH : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (r.q.out v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (rows v (routeSet_sub _ hv))
    rw [e1, eY, eH]
    have := type38Runs_pos ctx L u j p t h0
    omega
  · have e : ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length =
        ∑ v ∈ L.piece p \ L.bd,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (rows v hv)
    rw [e]
    have := type38Runs_zero ctx L u j p t h0
    omega

public theorem w38_cum (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ L.piece p \ L.bd, (r.cum v).length ≤ type38Runs ctx L u j p t := by
  classical
  have len : ∀ v ∈ L.piece p \ L.bd, (r.cum v).length =
      ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v := fun v hv =>
    ch31_length_eq ctx L j p _ _ v (hr.cum v hv)
  by_cases h0 : 0 < (t : ℕ)
  · have hsub : (routeSet33 ctx L j ((t : ℕ) + 1) p .x ∪ routeSet33 ctx L j ((t : ℕ) + 1) p .y) ∪
        routeSet33 ctx L j ((t : ℕ) + 1) p .h ⊆ L.piece p \ L.bd :=
      Finset.union_subset (Finset.union_subset (routeSet_sub _) (routeSet_sub _)) (routeSet_sub _)
    have hzero : ∀ v ∈ L.piece p \ L.bd,
        v ∉ (routeSet33 ctx L j ((t : ℕ) + 1) p .x ∪ routeSet33 ctx L j ((t : ℕ) + 1) p .y) ∪
          routeSet33 ctx L j ((t : ℕ) + 1) p .h → (r.cum v).length = 0 := by
      intro v hv hn
      have hvb := Finset.mem_sdiff.mp hv
      have hz : route33 ctx L j ((t : ℕ) + 1) p v = .zero := by
        cases hc : route33 ctx L j ((t : ℕ) + 1) p v with
        | zero => rfl
        | x => exact absurd (Finset.mem_union_left _ (Finset.mem_union_left _
            ((mem_routeSet33 ctx L j _ p).mpr ⟨hvb.1, hvb.2, hc⟩))) hn
        | y => exact absurd (Finset.mem_union_left _ (Finset.mem_union_right _
            ((mem_routeSet33 ctx L j _ p).mpr ⟨hvb.1, hvb.2, hc⟩))) hn
        | h => exact absurd (Finset.mem_union_right _
            ((mem_routeSet33 ctx L j _ p).mpr ⟨hvb.1, hvb.2, hc⟩)) hn
      obtain ⟨ea, eb⟩ := ((route33_eq_iff ctx L j _ p hvb.2).1).mp hz
      have hE : clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v = ∅ := by
        rw [route33_union_clip_eq ctx L j ((t : ℕ) + 1) p v, ea, eb, Set.union_empty]
      exact len_zero_of_empty (hr.cum v hv) hE
    have part := route33_partition ctx L j ((t : ℕ) + 1) p
    have dXY : Disjoint (routeSet33 ctx L j ((t : ℕ) + 1) p .x)
        (routeSet33 ctx L j ((t : ℕ) + 1) p .y) := part.2 .x .y (by decide)
    have dXYH : Disjoint (routeSet33 ctx L j ((t : ℕ) + 1) p .x ∪
        routeSet33 ctx L j ((t : ℕ) + 1) p .y) (routeSet33 ctx L j ((t : ℕ) + 1) p .h) :=
      Finset.disjoint_union_left.mpr ⟨part.2 .x .h (by decide), part.2 .y .h (by decide)⟩
    have e1 : ∑ v ∈ L.piece p \ L.bd, (r.cum v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x, (r.cum v).length +
          ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y, (r.cum v).length +
          ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (r.cum v).length := by
      rw [← Finset.sum_union dXY, ← Finset.sum_union dXYH]
      exact (Finset.sum_subset hsub hzero).symm
    have eX : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x, (r.cum v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .x,
          ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => by
        rw [len v (routeSet_sub _ hv)]
        exact (ch31Runs_congr_clip ctx L j p _ (route33_X_clip_eq ctx L j ((t : ℕ) + 1) p
          ((mem_routeSet33 ctx L j _ p).mp hv).2.2)).symm
    have eY : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y, (r.cum v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .y,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => by
        rw [len v (routeSet_sub _ hv)]
        exact (ch31Runs_congr_clip ctx L j p _ (route33_Y_clip_eq ctx L j ((t : ℕ) + 1) p
          ((mem_routeSet33 ctx L j _ p).mp hv).2.2)).symm
    have eH : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (r.cum v).length =
        ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
          ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => len v (routeSet_sub _ hv)
    rw [e1, eX, eY, eH]
    have := type38Runs_pos ctx L u j p t h0
    omega
  · have e0 : (t : ℕ) = 0 := by omega
    have e : ∑ v ∈ L.piece p \ L.bd, (r.cum v).length =
        ∑ v ∈ L.piece p \ L.bd,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => by
        rw [len v hv]
        exact ch31Runs_congr_clip ctx L j p _ (by
          rw [e0]; exact clipRow74_cum_one ctx L j p v)
    rw [e]
    have := type38Runs_zero ctx L u j p t h0
    omega

public theorem w38_export (hr : r.Ok K ctx L u j p t) (ht : 0 < (t : ℕ))
    (hHU : r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))
    :
    ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length ≤
      type38Runs ctx L u j p t := by
  have e : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
        ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => by
      have h1 : cumRows36 ctx L u j t p v = r.oHU v := by
        rw [hHU]; simp [restr36, hv]
      rw [h1]
      exact ch31_length_eq ctx L j p _ _ v (hr.oHU ht v hv)
  rw [e]
  have := type38Runs_pos ctx L u j p t ht
  omega

public theorem w38_o13 (o13 : Fin n → List (ℕ × ℕ))
    (h13 : ∀ s ∈ L.piece p ∩ L.bd, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) :
    ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length ≤ piece38Runs ctx L u j p := by
  have e : ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length = ∑ s ∈ L.piece p ∩ L.bd,
      ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) s :=
    Finset.sum_congr rfl fun s hs => ch31_length_eq ctx L j p _ _ s (h13 s hs)
  rw [e]
  unfold piece38Runs
  omega

public theorem w38_next (tr : Fin ctx.σ → Type36Run n) (hok : ∀ t, (tr t).Ok K ctx L u j p t)
    (next : Fin n → List (ℕ × ℕ))
    (hint : ∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v)
    (hnx : ∀ v ∈ L.piece p, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) :
    ∑ v ∈ L.piece p, (next v).length ≤ piece38Runs ctx L u j p +
      ∑ s ∈ L.piece p ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
  classical
  have hsplit : ∑ v ∈ L.piece p, (next v).length =
      ∑ v ∈ L.piece p \ L.bd, (next v).length + ∑ v ∈ L.piece p ∩ L.bd, (next v).length := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hI : ∑ v ∈ L.piece p \ L.bd, (next v).length ≤
      type38Runs ctx L u j p (lastType ctx) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hint v hv]]
    exact w38_cum (hok (lastType ctx))
  have hB : ∑ s ∈ L.piece p ∩ L.bd, (next s).length ≤
      ∑ s ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) s +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [ch31_length_eq ctx L j p _ _ s (hnx s (Finset.inter_subset_left hs))]
    exact ch31Runs_boundary ctx L j p _ s
  have hlast : type38Runs ctx L u j p (lastType ctx) ≤
      ∑ t : Fin ctx.σ, type38Runs ctx L u j p t :=
    Finset.single_le_sum (f := fun t => type38Runs ctx L u j p t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  rw [hsplit]
  unfold piece38Runs
  omega

end Records

section TypeBound

@[expose] public def kapM38 (n : ℕ) : ℕ := (convCoef37 + 3400) * (lg31 n + 1) ^ 2

public theorem conv37Charge_le_kap (c : ℕ) (hc : c ≤ convCoef37 + 3400)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) (p : Fin L.count)
    (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    conv37Charge c 2 ctx L j p f I so ta ≤
      kapM38 n * (1 + n + (pieceGround74 ctx L p).card) +
        kapM38 n * runCharge36 ctx L j p f I so ta := by
  refine (conv37Charge_mono hc 2 ctx L j p f I so ta).trans (le_of_eq ?_)
  unfold conv37Charge legPieceCost37 runCharge36 kapM38
  ring

@[expose] public noncomputable def sparseRows38 (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) : ℕ :=
  3 * ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j (prevType31 t)) v +
    ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v +
    ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
      ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v +
    batchRuns ctx L p j ((t : ℕ) + 1) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
      (batchOf L ctx.Δ) (pi36R ctx L j u t)

public theorem spCost37_le (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) :
    spCost37 ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) u j t p ≤
      3 * (kapM38 n * (1 + n + (pieceGround74 ctx L p).card)) +
        kapM38 n * sparseRows38 ctx L u j p t + (36 * n + 144 * (L.piece p).card + 278) := by
  unfold spCost37
  split_ifs with hne
  · unfold chg37
    have c1 := conv37Charge_le_kap (convCoef37 + 3400) le_rfl ctx L j p
      (.cumulative ((t : ℕ) + 1 - 1)) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
      (ordC33 ctx u j (prevType31 t))
      (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j none u)
    have c2 := conv37Charge_le_kap (convCoef37 + 3400) le_rfl ctx L j p
      (.typed ((t : ℕ) + 1)) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordS33 ctx u j t)
      (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j none u)
    have c3 := conv37Charge_le_kap (convCoef37 + 3400) le_rfl ctx L j p
      (.cumulative ((t : ℕ) + 1)) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
      (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j none u)
      (ordC33 ctx u j t)
    have hsub := hBatch_sub_H ctx L ctx.Δ j ((t : ℕ) + 1) p none
    have s1 := Finset.sum_le_sum_of_subset (f := fun v ↦
      ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j (prevType31 t)) v) hsub
    have s2 := Finset.sum_le_sum_of_subset (f := fun v ↦
      ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v) hsub
    have s3 := Finset.sum_le_sum_of_subset (f := fun v ↦
      ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v) hsub
    have eB : batchRuns ctx L p j ((t : ℕ) + 1) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
        (batchOf L ctx.Δ) (pi36R ctx L j u t) =
        ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none, ch31Runs ctx L j p
            (.cumulative ((t : ℕ) + 1 - 1))
            (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j
              none u) v +
          ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none, ch31Runs ctx L j p
            (.typed ((t : ℕ) + 1))
            (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j
              none u) v +
          ∑ v ∈ hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none, ch31Runs ctx L j p
            (.cumulative ((t : ℕ) + 1))
            (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j
              none u) v := by
      unfold batchRuns
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [((mem_hBatch ctx L ctx.Δ j _ p).1 hv).2]
      rfl
    have hr : runCharge36 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none) (ordC33 ctx u j (prevType31 t))
          (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j
            none u) +
        runCharge36 ctx L j p (.typed ((t : ℕ) + 1)) (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (ordS33 ctx u j t)
          (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j
            none u) +
        runCharge36 ctx L j p (.cumulative ((t : ℕ) + 1))
          (hBatch ctx L ctx.Δ j ((t : ℕ) + 1) p none)
          (pi36 ctx L ctx.Δ t (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j
            none u) (ordC33 ctx u j t) ≤ sparseRows38 ctx L u j p t := by
      unfold runCharge36 sparseRows38
      rw [eB]
      omega
    have m := Nat.mul_le_mul_left (kapM38 n) hr
    rw [Nat.mul_add, Nat.mul_add] at m
    omega
  · omega

public theorem sum_cum_piece38 {K : RoundConsts74} {ctx : Section74Context n}
    {L : StaticData74 n} {u : Draws33 ctx} {j : Fin ctx.rounds} {p : Fin L.count}
    {t : Fin ctx.σ} {r : Type36Run n} (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ L.piece p, (r.cum v).length ≤ type38Runs ctx L u j p t := by
  classical
  have hsplit : ∑ v ∈ L.piece p, (r.cum v).length =
      ∑ v ∈ L.piece p \ L.bd, (r.cum v).length + ∑ v ∈ L.piece p ∩ L.bd, (r.cum v).length := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have h0 : ∑ v ∈ L.piece p ∩ L.bd, (r.cum v).length = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [hr.cum_bd v hv]; rfl
  have := w38_cum hr
  omega

public theorem type38RestCost_le {point : Fin n → ℝ × ℝ} (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (crow : Fin n → List (ℕ × ℕ))
    (r : Type36Run n) (hrec : Type38Rec K ctx L (fun _ ↦ selected35 ctx L) (fun _ _ ↦ [])
      (fun _ _ _ ↦ []) u j p t r) (Rp : ℕ)
    (hcrow : 0 < (t : ℕ) → ∑ v ∈ L.piece p, (crow v).length ≤ Rp) :
    type38RestCost cg ctx L u j t p crow r ≤
      kapM38 n * ((if 0 < (t : ℕ) then 7 else 2) * (1 + n + (pieceGround74 ctx L p).card)) +
        (kapM38 n + K.Qg + K.Ag + cg + 150) * type38Runs ctx L u j p t +
        50 * (if 0 < (t : ℕ) then Rp else 0) + 4000 * (n + 1) + geo33 K L p +
        denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) := by
  have hr := hrec.ok
  have hq := hr.q5.cost_le
  have htg := hr.q5.targets_le
  have w1 := w38_o3 hr
  have w2 := w38_q hr
  have w4 := w38_cum hr
  have hP : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hG : L.pieceGrpCount p ≤ (L.piece p).card := rc74_pieceGrpCount_le L p
  have m1 := Nat.mul_le_mul_left K.Qg w2
  have m1' := Nat.mul_le_mul_left K.Qg htg
  have m2 := Nat.mul_le_mul_left K.Ag w1
  have m4 := Nat.mul_le_mul_left cg w4
  have c1 := conv37Charge_le_kap convCoef37 (by omega) ctx L j p .previousFull
    (typedMembers33 ctx L ((t : ℕ) + 1) p) (prevOrder33 ctx u j) (ordS33 ctx u j t)
  have z1 := Nat.zero_le (K.cU * (L.piece p).card)
  have z2 := Nat.zero_le (cg * type38Runs ctx L u j p t)
  have z3 := Nat.zero_le (denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198))
  have z4 := Nat.zero_le (K.Qg * type38Runs ctx L u j p t)
  have z5 := Nat.zero_le (K.Ag * type38Runs ctx L u j p t)
  by_cases ht : 0 < (t : ℕ)
  · have w5 := w38_export hr ht (hrec.hu ht)
    have hc := hcrow ht
    have c2 := conv37Charge_le_kap convCoef37 (by omega) ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t)) (ordC33 ctx u j t)
    have c3 := conv37Charge_le_kap convCoef37 (by omega) ctx L j p (.typed ((t : ℕ) + 1))
      (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t)
    have sp := spCost37_le ctx L u j t p
    have hR : kapM38 n * runCharge36 ctx L j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
          (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        kapM38 n * runCharge36 ctx L j p (.cumulative ((t : ℕ) + 1 - 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .x) (ordC33 ctx u j (prevType31 t))
          (ordC33 ctx u j t) +
        kapM38 n * runCharge36 ctx L j p (.typed ((t : ℕ) + 1))
          (routeSet33 ctx L j ((t : ℕ) + 1) p .y) (ordS33 ctx u j t) (ordC33 ctx u j t) +
        kapM38 n * sparseRows38 ctx L u j p t = kapM38 n * type38Runs ctx L u j p t := by
      unfold type38Runs sparseRows38
      rw [ite_eq_left ht]
      ring
    have hs := save38Cost_eq hv p crow
    unfold type38RestCost hLoop38Extra
    simp only [ht, ↓reduceIte]
    rw [hs]
    unfold geo33 stage33Cost cv33SetCost q5TypedGlue74 disp36Over
    nlinarith
  · have c4 := conv37Charge_le_kap convCoef37 (by omega) ctx L j p (.typed ((t : ℕ) + 1))
      (L.piece p \ L.bd) (ordS33 ctx u j t) (ordC33 ctx u j t)
    have hR : kapM38 n * runCharge36 ctx L j p .previousFull (typedMembers33 ctx L ((t : ℕ) + 1) p)
          (prevOrder33 ctx u j) (ordS33 ctx u j t) +
        kapM38 n * runCharge36 ctx L j p (.typed ((t : ℕ) + 1)) (L.piece p \ L.bd)
          (ordS33 ctx u j t) (ordC33 ctx u j t) = kapM38 n * type38Runs ctx L u j p t := by
      unfold type38Runs
      rw [ite_eq_right ht]
      ring
    unfold type38RestCost
    simp only [ht, ↓reduceIte]
    unfold geo33 stage33Cost cv33SetCost q5TypedGlue74
    linarith

end TypeBound

section Piece

public theorem piece38Rest_le {point : Fin n → ℝ × ℝ} (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (X : Piece36Run ctx)
    (hok : Piece38Ok K ctx L u j p X) :
    piece38Rest cg ctx L u j p X ≤
      kapM38 n * (piece36BaseCount ctx.σ * (1 + n + (pieceGround74 ctx L p).card)) +
        (kapM38 n + K.Qg + K.Ag + 2 * cg + 420) * piece38Runs ctx L u j p +
        ctx.σ * (4000 * (n + 1)) + ctx.σ * geo33 K L p +
        ctx.σ * (denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198)) +
        (cg + 570 * (lg31 n + 1) + 76) *
          ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
        (cg + 510) * ((ctx.σ + 1) * (n + 1)) := by
  obtain ⟨hrec, h13, hbd, hint, hnx⟩ := hok
  have hT : ∑ t : Fin ctx.σ, type38RestCost cg ctx L u j t p (prevCum38 X.tr t) (X.tr t) ≤
      kapM38 n * ((∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then 7 else 2)) *
          (1 + n + (pieceGround74 ctx L p).card)) +
        (kapM38 n + K.Qg + K.Ag + cg + 150) * ∑ t : Fin ctx.σ, type38Runs ctx L u j p t +
        50 * ∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then type38Runs ctx L u j p (prevType31 t) else 0) +
        ctx.σ * (4000 * (n + 1)) + ctx.σ * geo33 K L p +
        ctx.σ * (denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198)) := by
    calc ∑ t : Fin ctx.σ, type38RestCost cg ctx L u j t p (prevCum38 X.tr t) (X.tr t)
        ≤ ∑ t : Fin ctx.σ, (kapM38 n * ((if 0 < (t : ℕ) then 7 else 2) *
              (1 + n + (pieceGround74 ctx L p).card)) +
            (kapM38 n + K.Qg + K.Ag + cg + 150) * type38Runs ctx L u j p t +
            50 * (if 0 < (t : ℕ) then type38Runs ctx L u j p (prevType31 t) else 0) +
            4000 * (n + 1) + geo33 K L p +
            denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198)) :=
          Finset.sum_le_sum fun t _ ↦ type38RestCost_le K cg ctx L hv u j t p _ _ (hrec t) _
            (fun _ ↦ sum_cum_piece38 (hrec (prevType31 t)).ok)
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  have hprev := ch33_sum_prev_le ctx (fun t ↦ type38Runs ctx L u j p t)
  have hbase : piece36BaseCount ctx.σ = ∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then 7 else 2) + 1 := rfl
  have c2 := conv37Charge_le_kap convCoef37 (by omega) ctx L j p .previousFull
    (L.piece p ∩ L.bd) (prevOrder33 ctx u j) (ordC33 ctx u j (lastType ctx))
  have hPR : piece38Runs ctx L u j p = ∑ t : Fin ctx.σ, type38Runs ctx L u j p t +
      runCharge36 ctx L j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
        (ordC33 ctx u j (lastType ctx)) := rfl
  have hB : ∑ s ∈ L.piece p ∩ L.bd, X.bdCost s ≤
      76 * ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
        220 * ∑ s ∈ L.piece p ∩ L.bd, (X.o13 s).length +
        570 * (∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
            (lg31 n + 1)) +
        510 * (L.piece p ∩ L.bd).card := by
    calc ∑ s ∈ L.piece p ∩ L.bd, X.bdCost s
        ≤ ∑ s ∈ L.piece p ∩ L.bd, (76 * (boundaryInsertions ctx.graph (ctx.radius j) s
            Finset.univ).card + 220 * (X.o13 s).length +
            570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
              (Nat.clog 2 (n + 2) + 1)) + 510) := Finset.sum_le_sum hbd
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            smul_eq_mul]
          ring
  have hIB : ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card ≤
      ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card :=
    Finset.sum_le_sum fun s _ ↦
      boundaryInsertions_card_le_univ ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)
  have h5 := w38_o13 X.o13 h13
  have h6 := w38_next X.tr (fun t ↦ (hrec t).ok) X.next hint hnx
  have hbdn : (L.piece p ∩ L.bd).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hX : n ≤ (ctx.σ + 1) * (n + 1) :=
    calc n ≤ 1 * (n + 1) := by omega
      _ ≤ (ctx.σ + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have hRt : ∑ t : Fin ctx.σ, type38Runs ctx L u j p t ≤ piece38Runs ctx L u j p := by
    rw [hPR]; omega
  have hP2 : runCharge36 ctx L j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
      (ordC33 ctx u j (lastType ctx)) ≤ piece38Runs ctx L u j p := by
    rw [hPR]; omega
  have M1 := Nat.mul_le_mul_left (K.Qg + K.Ag + cg + 200) hRt
  have M2 := Nat.mul_le_mul_left 220 h5
  have M3 := Nat.mul_le_mul_left cg h6
  have M4 := Nat.mul_le_mul_left (570 * (lg31 n + 1)) hIB
  have M5 := Nat.mul_le_mul_left 510 (hbdn.trans hX)
  have M6 := Nat.mul_le_mul_left 50 hprev
  have eK : kapM38 n * ∑ t : Fin ctx.σ, type38Runs ctx L u j p t +
      kapM38 n * runCharge36 ctx L j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
        (ordC33 ctx u j (lastType ctx)) = kapM38 n * piece38Runs ctx L u j p := by
    rw [hPR]; ring
  have eI : 570 * (∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (lg31 n + 1)) = 570 * (lg31 n + 1) * ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
    rw [← Finset.sum_mul]
    ring
  have z1 := Nat.zero_le (type38Runs ctx L u j p (lastType ctx))
  unfold piece38Rest
  rw [hbase]
  nlinarith

public theorem sum_piece38Rest_le {point : Fin n → ℝ × ℝ} (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L, Piece38Ok K ctx L u j p (D p)) :
    ∑ p ∈ selected35 ctx L, piece38Rest cg ctx L u j p (D p) ≤
      kapM38 n * (piece36BaseCount ctx.σ * ((selected35 ctx L).card * (n + 1))) +
        kapM38 n * (piece36BaseCount ctx.σ *
          ∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card) +
        (kapM38 n + K.Qg + K.Ag + 2 * cg + 420) *
          ∑ p ∈ selected35 ctx L, piece38Runs ctx L u j p +
        4000 * ((selected35 ctx L).card * (ctx.σ * (n + 1))) + geoFix35 K ctx L +
        ctx.σ * ∑ p ∈ selected35 ctx L, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
        (cg + 570 * (lg31 n + 1) + 76) * bdUpdates35 ctx L j +
        (selected35 ctx L).card * ((cg + 510) * ((ctx.σ + 1) * (n + 1))) := by
  have hE := Finset.sum_le_sum fun p hp ↦ piece38Rest_le K cg ctx L hv u j p (D p) (hD p hp)
  refine hE.trans (le_of_eq ?_)
  have hgeo : ctx.σ * ∑ p ∈ selected35 ctx L, geo33 K L p = geoFix35 K ctx L := by
    unfold geoFix35 geo33; rfl
  have hbd : ∑ p ∈ selected35 ctx L, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s univ).card = bdUpdates35 ctx L j := by
    unfold bdUpdates35; rfl
  rw [← hgeo, ← hbd]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    smul_eq_mul]
  ring

end Piece

section Round

public theorem kapM38_le_pow {cg cgP c : ℕ} (hcg : 2 * cgP + 76100 ≤ cg) (hc : 2 ≤ c) (n : ℕ) :
    kapM38 n + 2 * cgP + 420 ≤ cg * (lg31 n + 1) ^ c := by
  have hl2 : (lg31 n + 1) ^ 2 ≤ (lg31 n + 1) ^ c := Nat.pow_le_pow_right (by omega) hc
  have h1 : 1 ≤ (lg31 n + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have m1 := Nat.mul_le_mul_left cg hl2
  have m2 := Nat.mul_le_mul_right ((lg31 n + 1) ^ 2) hcg
  unfold kapM38 convCoef37
  nlinarith

public theorem views38_le (T T' : ℕ → ℕ) {cgV cg : ℕ} (hcV : cgV + 175 ≤ cg)
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (j : ℕ)
    (hT : 2 * ordCost33 T n (ctx.Δ ^ 2) ≤ ordCost33 T' n (ctx.Δ ^ 2)) :
    views37Det T cgV ctx j + sparseCache36Cost T ctx ≤ views37Det T' cg ctx j := by
  have hS := sparseCache36_le_views37Det T (cg := cg - cgV) (by omega) ctx hσ j
  have e : cg = cgV + (cg - cgV) := by omega
  have m := Nat.mul_le_mul_left (views33OrderCount ctx.σ j) hT
  unfold views37Det at hS ⊢
  rw [e]
  nlinarith

public theorem dense38Over_le {point : Fin n → ℝ × ℝ} (K : RoundConsts74) {cg c : ℕ}
    (hcg : 66 ≤ cg) (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ) :
    ctx.σ * ∑ p ∈ selected35 ctx L, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) ≤
      (denseGroups L ctx.Δ).card * denseUnit37 K cg c ctx.σ n ctx.Δ := by
  have h1 : ∑ p ∈ selected35 ctx L, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) ≤
      (∑ p ∈ selected35 ctx L, denseOwned36 L ctx.Δ p) * (144 * n + 198) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_left _ ?_
    have : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
    omega
  have h2 := Nat.mul_le_mul_right (144 * n + 198)
    (sum_denseOwned36_le L hv ctx.Δ (selected35 ctx L))
  have hl : 1 ≤ (lg31 n + 1) ^ c := Nat.one_le_pow _ _ (by omega)
  have h3 : 144 * n + 198 ≤ 3 * (cg * (lg31 n + 1) ^ c * (n + 1)) := by
    have m := Nat.mul_le_mul_left cg hl
    nlinarith
  have h4 : ctx.σ * (144 * n + 198) ≤ denseUnit37 K cg c ctx.σ n ctx.Δ := by
    have m := Nat.mul_le_mul_left ctx.σ h3
    have e : denseUnit37 K cg c ctx.σ n ctx.Δ =
        ctx.σ * (3 * (cg * (lg31 n + 1) ^ c * (n + 1))) +
          (3 * ctx.σ * (round37Coef K cg c n * n) + ctx.σ * denseOrdUnit36 K.T cg n ctx.Δ) := by
      unfold denseUnit37; ring
    omega
  have m1 := Nat.mul_le_mul_left ctx.σ (h1.trans h2)
  have m2 := Nat.mul_le_mul_left (denseGroups L ctx.Δ).card h4
  nlinarith

public theorem rest38_le_det {point : Fin n → ℝ × ℝ} (K K' : RoundConsts74) {cgV cgP cg c : ℕ}
    {T : ℕ → ℕ} (hG : K.Qg + K.Ag ≤ K'.Qg + K'.Ag + K'.cU)
    (hcg : 2 * cgP + 76100 ≤ cg) (hcV : cgV + 175 ≤ cg) (hcP : 200 ≤ cgP) (hc : 2 ≤ c)
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (L : StaticData74 n)
    (hv : L.Valid point ctx.Δ) (hgeo : geoFix35 K ctx L ≤ geoFix35 K' ctx L)
    (hT : 2 * ordCost33 T n (ctx.Δ ^ 2) ≤ ordCost33 K'.T n (ctx.Δ ^ 2))
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L, Piece38Ok K ctx L u j p (D p)) :
    rest38 cgV cgP T ctx L u j D ≤
      roundDet37 K' cg c ctx L j + 5 * round37Coef K' cg c n * retainedRuns38 ctx L j u := by
  have h646 : cgP + 646 ≤ cg := by omega
  have h5510 : cgP + 5510 ≤ cg := by omega
  have hBD : cgP + 570 * (lg31 n + 1) + 76 ≤ cg * (lg31 n + 1) := by
    have m := Nat.mul_le_mul_right (lg31 n + 1) h646
    nlinarith
  have hYc : cgP + 4510 + 1000 * (lg31 n + 1) ≤ cg * (lg31 n + 1) := by
    have m := Nat.mul_le_mul_right (lg31 n + 1) h5510
    nlinarith
  have hk := kapM38_le_pow (cgP := cgP) hcg hc n
  have hW : kapM38 n + K.Qg + K.Ag + 2 * cgP + 420 ≤ round37Coef K' cg c n := by
    unfold round37Coef
    have h := Nat.add_le_add hk hG
    calc kapM38 n + K.Qg + K.Ag + 2 * cgP + 420
        = kapM38 n + 2 * cgP + 420 + (K.Qg + K.Ag) := by ring
      _ ≤ _ := h
  have hκ : kapM38 n ≤ round37Coef K' cg c n :=
    le_trans (by linarith) hW
  have hκ' : kapM38 n ≤ cg * (lg31 n + 1) ^ c :=
    le_trans (by linarith) hk
  have hS := sum_piece38Rest_le K cgP ctx L hv u j D hD
  have hPR := sum_piece38Runs_le ctx L u j
  have M1 := Nat.mul_le_mul_right
    (piece36BaseCount ctx.σ * ((selected35 ctx L).card * (n + 1))) hκ'
  have M2 := Nat.mul_le_mul_right
    (piece36BaseCount ctx.σ * ∑ p ∈ selected35 ctx L, (pieceGround74 ctx L p).card) hκ
  have M3 := Nat.mul_le_mul hW hPR
  have hl1 : 1 ≤ lg31 n + 1 := by omega
  have M4 := Nat.mul_le_mul_right (bdUpdates35 ctx L j) hBD
  have hY1 : (selected35 ctx L).card * (ctx.σ * (n + 1)) ≤ wY37 ctx L := by
    unfold wY37
    have h1 : (selected35 ctx L).card * ctx.σ ≤ ((selected35 ctx L).card + 1) * (ctx.σ + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have m := Nat.mul_le_mul_right (n + 1) h1
    have e1 : (selected35 ctx L).card * (ctx.σ * (n + 1)) =
        (selected35 ctx L).card * ctx.σ * (n + 1) := by ring
    have e2 : (ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) =
        ((selected35 ctx L).card + 1) * (ctx.σ + 1) * (n + 1) := by ring
    omega
  have hZ := wZ37_le cgP ctx L
  have hGl := wGlue37_le ctx L hv j
  have M5 := Nat.mul_le_mul_right (wY37 ctx L) hYc
  have hDn := dense38Over_le K' (cg := cg) (c := c) (by omega) ctx L hv
  have hV := views38_le T K'.T hcV ctx hσ j hT
  have eG : ∑ p ∈ selected35 ctx L, (piece38Rest cgP ctx L u j p (D p) + rdGlue31 L j p) =
      ∑ p ∈ selected35 ctx L, piece38Rest cgP ctx L u j p (D p) +
        ∑ p ∈ selected35 ctx L, rdGlue31 L j p := Finset.sum_add_distrib
  have eY : wY37 ctx L = (ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) := rfl
  unfold wGlue37 at hGl
  unfold rest38 roundDet37
  rw [eG]
  rw [eY] at hY1 hZ hGl M5
  have z := Nat.zero_le (round37Coef K' cg c n * retainedRuns38 ctx L j u)
  linarith

end Round

section Corollary

public theorem hruns_rest38 (ctx : Section74Context n) (L : StaticData74 n) (hn : 0 < n)
    (hΔ : 1 ≤ ctx.Δ) (hv : L.Valid ctx.point ctx.Δ) :
    ∀ t : Tab38 ctx, uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          (fun (_ : Tab38 ctx) (u : Draws33 ctx) (j : Fin ctx.rounds) ↦
            retainedRuns38 ctx L j u) t u j else 0) : ℕ) : ℝ)) ≤
      BeyondImp038Ledger.runsBound38 ctx.σ n ctx.Δ :=
  hruns_retained38 ctx L hn hΔ hv

public theorem queryConsts74_Qg_T (T T' : ℕ → ℕ) (C C1 ε : ℝ) (n cU : ℕ) :
    (queryConsts74 T C C1 ε n cU).Qg = (queryConsts74 T' C C1 ε n cU).Qg := rfl

public theorem queryConsts74_Ag_T (T T' : ℕ → ℕ) (C C1 ε : ℝ) (n cU : ℕ) :
    (queryConsts74 T C C1 ε n cU).Ag = (queryConsts74 T' C C1 ε n cU).Ag := rfl

public theorem geoFix35_queryConsts74_T (T T' : ℕ → ℕ) (C C1 ε : ℝ) (n cU : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) :
    geoFix35 (queryConsts74 T C C1 ε n cU) ctx L = geoFix35 (queryConsts74 T' C C1 ε n cU) ctx L :=
  rfl

public theorem ordCost33_bfs_double (cB n K : ℕ) (hK : 1 ≤ K) :
    2 * ordCost33 (bfsSteps74 cB) n K ≤ ordCost33 (bfsSteps74 (2 * cB + 1000)) n K := by
  have hl : n + 1 ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have m1 := Nat.mul_le_mul_left K hl
  have m2 : n + 1 ≤ K * (n + 1) := Nat.le_mul_of_pos_left _ hK
  have m3 : K ≤ K * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  unfold ordCost33 ordBodyCost33 symCost33 rowSteps bfsSteps74
  nlinarith

public theorem as38_rest_expected_asymptotic {ε : ℝ} (hε : 0 < ε) (cgP cp a : ℕ)
    (hcP : 200 ≤ cgP) {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p38Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ →
      ∀ (Ds : Tab38 ctx → Draws33 ctx → Fin ctx.rounds → Fin L.count → Piece36Run ctx)
        (ch : Tab38 ctx → Draws33 ctx → Fin ctx.rounds → ℕ)
        (Φ : Tab38 ctx → Draws33 ctx → ℕ → ℕ),
      (∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds → ∀ p ∈ selected35 ctx L,
        Piece38Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε' n 1000) ctx L u j p (Ds t u j p)) →
      (∀ t u (j : Fin ctx.rounds), (j : ℕ) < ctx.activeRounds →
        ch t u j + BeyondImp038Ledger.potCoef38 cp a n * Φ t u j ≤
          rest38 cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds t u j) +
            denseRound38 ctx L u j (selected35 ctx L) +
            BeyondImp038Ledger.potCoef38 cp a n * Φ t u (j + 1)) →
      (∀ t u, Φ t u 0 = 0) →
      (∀ t u, Φ t u ctx.activeRounds ≤ BeyondImp038Ledger.potMax38 ctx.σ n ctx.Δ) →
      ∀ t : Tab38 ctx,
      uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then ch t u j else 0) : ℕ) : ℝ)) ≤
        Cl * (n : ℝ) ^ ((15 : ℝ) / 8 + ε) := by
  obtain ⟨Cl, hCl, h⟩ := as38_dense_expected_asymptotic hε (2 * bs74CB + 1000) 1000
    (2 * cgP + 403318) 2 cp a (by omega) le_rfl hC hC1
  refine ⟨Cl, hCl, fun ε' h0 h1 n hn ctx L hσ hΔ hB hv Ds ch Φ hD hstep hΦ0 hΦ t ↦ ?_⟩
  have hΔ1 : 1 ≤ ctx.Δ := hΔ ▸ p38Delta_pos hn
  have hΔ2 : 1 ≤ ctx.Δ ^ 2 := Nat.one_le_pow _ _ hΔ1
  refine h ε' h0 h1 n hn ctx L hσ hΔ hB hv (selected35 ctx L) ch
    (fun t u j ↦ rest38 cgV33 cgP (bfsSteps74 bs74CB) ctx L u j (Ds t u j))
    (fun _ u j ↦ retainedRuns38 ctx L j u) Φ hstep hΦ0 hΦ ?_
    (hruns_rest38 ctx L (by omega) hΔ1 hv) t
  intro t u j hj
  have e1 := queryConsts74_Qg_T (bfsSteps74 bs74CB) (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000
  have e2 := queryConsts74_Ag_T (bfsSteps74 bs74CB) (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000
  have hG : (queryConsts74 (bfsSteps74 bs74CB) C C1 ε' n 1000).Qg +
      (queryConsts74 (bfsSteps74 bs74CB) C C1 ε' n 1000).Ag ≤
      (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000).Qg +
        (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000).Ag +
        (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000).cU := by
    rw [e1, e2]
    exact Nat.le_add_right _ _
  have hgeo : geoFix35 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε' n 1000) ctx L ≤
      geoFix35 (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000) ctx L :=
    le_of_eq (geoFix35_queryConsts74_T _ _ C C1 ε' n 1000 ctx L)
  have hcV : cgV33 + 175 ≤ 2 * cgP + 403318 := by unfold cgV33; omega
  have hcg : 2 * cgP + 76100 ≤ 2 * cgP + 403318 := by omega
  have hσ22 : 22 ≤ ctx.σ := by omega
  exact rest38_le_det (queryConsts74 (bfsSteps74 bs74CB) C C1 ε' n 1000)
    (queryConsts74 (bfsSteps74 (2 * bs74CB + 1000)) C C1 ε' n 1000)
    (cgV := cgV33) (cgP := cgP) (cg := 2 * cgP + 403318) (c := 2)
    hG hcg hcV hcP le_rfl ctx hσ22 L hv
    hgeo (ordCost33_bfs_double bs74CB n (ctx.Δ ^ 2) hΔ2) u j (Ds t u j) (hD t u j hj)

end Corollary

#print axioms round38MachineCost_reconcile
#print axioms sum_piece38Runs_le
#print axioms type38RestCost_le
#print axioms piece38Rest_le
#print axioms rest38_le_det
#print axioms hruns_rest38
#print axioms ordCost33_bfs_double
#print axioms as38_rest_expected_asymptotic

end BeyondImp038RestCharge
