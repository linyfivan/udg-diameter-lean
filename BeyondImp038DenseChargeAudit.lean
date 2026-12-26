module

public import BeyondImp038DenseTreeAudit
public import BeyondImp036RunsAudit
public import BeyondImp036AccAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038DenseCharge

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Charge BeyondImp033Layout BeyondImp036Runs BeyondImp036Acc BeyondImp038DenseTree

section Defs

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : ℕ)

@[expose] public def posTypes38 : Finset (Fin ctx.σ) := univ.filter fun t ↦ 0 < (t : ℕ)

public theorem mem_posTypes38 {t : Fin ctx.σ} : t ∈ posTypes38 ctx ↔ 0 < (t : ℕ) := by
  simp [posTypes38]

@[expose] public noncomputable def denseLA38 (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) : ℕ :=
  ∑ v ∈ groupSites L p g,
    ch31Runs ctx L j p (.cumulative (t : ℕ)) (ordC33 ctx u j (prevType31 t)) v

@[expose] public noncomputable def denseLB38 (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) : ℕ :=
  ∑ v ∈ groupSites L p g, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v

@[expose] public noncomputable def denseLU38 (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G) : ℕ :=
  ∑ v ∈ groupSites L p g, ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v

@[expose] public noncomputable def denseCharge38 (Ps : Finset (Fin L.count))
    (Gs : Finset (Fin L.G)) : ℕ :=
  ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, ∑ g ∈ Gs,
    (denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g)

@[expose] public noncomputable def saveRuns38 (Ps : Finset (Fin L.count)) : ℕ :=
  ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, ∑ v ∈ L.piece p,
    ch31Runs ctx L j p (.cumulative (t : ℕ)) (ordC33 ctx u j (prevType31 t)) v

end Defs

section Mult

variable {n : ℕ}

public theorem sum_groupSites_le_piece (L : StaticData74 n) (p : Fin L.count)
    (Gs : Finset (Fin L.G)) (f : Fin n → ℕ) :
    ∑ g ∈ Gs, ∑ v ∈ groupSites L p g, f v ≤ ∑ v ∈ L.piece p, f v := by
  rw [← sum_biUnion]
  · exact sum_le_sum_of_subset (biUnion_subset.mpr fun g _ v hv ↦
      L.mem_piece.mpr (mem_groupSites.mp hv).1)
  · intro g _ g' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro v hv hv'
    exact hne ((mem_groupSites.mp hv).2.2.symm.trans (mem_groupSites.mp hv').2.2)

public theorem sum_dense_le_global (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (Ps : Finset (Fin L.count)) (Gs : Finset (Fin L.G)) (f : RoundRowFamily)
    (ord : Fin n ≃ Fin n) :
    ∑ p ∈ Ps, ∑ g ∈ Gs, ∑ v ∈ groupSites L p g, ch31Runs ctx L j p f ord v ≤
      ∑ v, globalRuns33 ctx j f ord v :=
  (sum_le_sum fun p _ ↦ sum_groupSites_le_piece L p Gs _).trans
    (ch33_runs_pieces_le ctx L j Ps L.piece (fun _ _ ↦ subset_rfl) univ
      (fun _ _ ↦ subset_univ _) f ord)

end Mult

section Orders

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : ℕ)

public theorem runsCumulative33_prev (t : Fin ctx.σ) (ht : 0 < (t : ℕ)) :
    ∑ v, globalRuns33 ctx j (.cumulative (t : ℕ)) (ordC33 ctx u j (prevType31 t)) v =
      runsCumulative33 ctx j u (prevType31 t) := by
  have e : ((prevType31 t : Fin ctx.σ) : ℕ) + 1 = (t : ℕ) := by
    simp only [prevType31]; omega
  unfold runsCumulative33 ordC33
  rw [e]

public theorem dense_type_le (Ps : Finset (Fin L.count)) (Gs : Finset (Fin L.G)) (t : Fin ctx.σ)
    (ht : 0 < (t : ℕ)) :
    ∑ p ∈ Ps, ∑ g ∈ Gs,
        (denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g) ≤
      runsCumulative33 ctx j u (prevType31 t) + runsSearch33 ctx j u t +
        runsCumulative33 ctx j u t := by
  simp only [sum_add_distrib]
  have hA : ∑ p ∈ Ps, ∑ g ∈ Gs, denseLA38 ctx L u j t p g ≤
      runsCumulative33 ctx j u (prevType31 t) :=
    (sum_dense_le_global ctx L j Ps Gs _ _).trans (le_of_eq (runsCumulative33_prev ctx u j t ht))
  have hB : ∑ p ∈ Ps, ∑ g ∈ Gs, denseLB38 ctx L u j t p g ≤ runsSearch33 ctx j u t :=
    (sum_dense_le_global ctx L j Ps Gs _ _).trans
      (by unfold runsSearch33 ordS33; exact Nat.le_add_left _ _)
  have hU : ∑ p ∈ Ps, ∑ g ∈ Gs, denseLU38 ctx L u j t p g ≤ runsCumulative33 ctx j u t :=
    (sum_dense_le_global ctx L j Ps Gs _ _).trans
      (by unfold runsCumulative33 ordC33; exact le_rfl)
  omega

public theorem sum_posTypes_prev_le (c : Fin ctx.σ → ℕ) :
    ∑ t ∈ posTypes38 ctx, c (prevType31 t) ≤ ∑ t, c t := by
  have h := ch33_sum_prev_le ctx c
  unfold posTypes38
  rw [sum_filter]
  omega

public theorem sum_posTypes_le (c : Fin ctx.σ → ℕ) : ∑ t ∈ posTypes38 ctx, c t ≤ ∑ t, c t :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

public theorem card_posTypes38_le : (posTypes38 ctx).card ≤ ctx.σ :=
  (card_filter_le _ _).trans (by simp)

public theorem denseCharge38_le (Ps : Finset (Fin L.count)) (Gs : Finset (Fin L.G)) :
    denseCharge38 ctx L u j Ps Gs ≤
      ∑ t, runsSearch33 ctx j u t + 2 * ∑ t, runsCumulative33 ctx j u t := by
  unfold denseCharge38
  have h1 : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, ∑ g ∈ Gs,
      (denseLA38 ctx L u j t p g + denseLB38 ctx L u j t p g + denseLU38 ctx L u j t p g) ≤
      ∑ t ∈ posTypes38 ctx, (runsCumulative33 ctx j u (prevType31 t) + runsSearch33 ctx j u t +
        runsCumulative33 ctx j u t) :=
    sum_le_sum fun t ht ↦ dense_type_le ctx L u j Ps Gs t ((mem_posTypes38 ctx).mp ht)
  rw [sum_add_distrib, sum_add_distrib] at h1
  have h2 := sum_posTypes_prev_le ctx (runsCumulative33 ctx j u)
  have h3 := sum_posTypes_le ctx (runsSearch33 ctx j u)
  have h4 := sum_posTypes_le ctx (runsCumulative33 ctx j u)
  omega

public theorem denseCharge38_le_ordinary (Ps : Finset (Fin L.count)) (Gs : Finset (Fin L.G)) :
    denseCharge38 ctx L u j Ps Gs ≤ 2 * ordinaryRuns36 ctx j u := by
  have h := denseCharge38_le ctx L u j Ps Gs
  unfold ordinaryRuns36
  rw [sum_add_distrib]
  omega

public theorem saveRuns38_le (Ps : Finset (Fin L.count)) :
    saveRuns38 ctx L u j Ps ≤ ∑ t, runsCumulative33 ctx j u t := by
  unfold saveRuns38
  have h : ∀ t ∈ posTypes38 ctx, ∑ p ∈ Ps, ∑ v ∈ L.piece p,
      ch31Runs ctx L j p (.cumulative (t : ℕ)) (ordC33 ctx u j (prevType31 t)) v ≤
      runsCumulative33 ctx j u (prevType31 t) := fun t ht ↦
    (ch33_runs_pieces_le ctx L j Ps L.piece (fun _ _ ↦ subset_rfl) univ
      (fun _ _ ↦ subset_univ _) _ _).trans
      (le_of_eq (runsCumulative33_prev ctx u j t ((mem_posTypes38 ctx).mp ht)))
  exact (sum_le_sum h).trans (sum_posTypes_prev_le ctx _)

public theorem denseCharge38_add_save_le (Ps : Finset (Fin L.count)) (Gs : Finset (Fin L.G)) :
    denseCharge38 ctx L u j Ps Gs + saveRuns38 ctx L u j Ps ≤
        ∑ t, runsSearch33 ctx j u t + 3 * ∑ t, runsCumulative33 ctx j u t ∧
      denseCharge38 ctx L u j Ps Gs + saveRuns38 ctx L u j Ps ≤ 3 * ordinaryRuns36 ctx j u := by
  have h := denseCharge38_le ctx L u j Ps Gs
  have hs := saveRuns38_le ctx L u j Ps
  refine ⟨by omega, ?_⟩
  unfold ordinaryRuns36
  rw [sum_add_distrib]
  omega

public theorem denseCharge38_selected_le (D : ℕ) :
    denseCharge38 ctx L u j (BeyondImp035Partition.selected35 ctx L)
        (BeyondImp036Partition.denseGroups L D) ≤
        ∑ t, runsSearch33 ctx j u t + 2 * ∑ t, runsCumulative33 ctx j u t ∧
      denseCharge38 ctx L u j (BeyondImp035Partition.selected35 ctx L)
        (BeyondImp036Partition.denseGroups L D) ≤ 2 * ordinaryRuns36 ctx j u :=
  ⟨denseCharge38_le ctx L u j _ _, denseCharge38_le_ordinary ctx L u j _ _⟩

end Orders

section Length

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : ℕ)

public theorem denseLA38_eq_length (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G)
    (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ groupSites L p g, RunsOk31 (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative (t : ℕ)) v) (row v)) :
    ∑ v ∈ groupSites L p g, (row v).length = denseLA38 ctx L u j t p g :=
  sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ _ v (h v hv)

public theorem denseLB38_eq_length (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G)
    (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ groupSites L p g, RunsOk31 (ordS33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.typed ((t : ℕ) + 1)) v) (row v)) :
    ∑ v ∈ groupSites L p g, (row v).length = denseLB38 ctx L u j t p g :=
  sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ _ v (h v hv)

public theorem denseLU38_eq_length (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G)
    (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ groupSites L p g, RunsOk31 (ordC33 ctx u j t) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p (.cumulative ((t : ℕ) + 1)) v) (row v)) :
    ∑ v ∈ groupSites L p g, (row v).length = denseLU38 ctx L u j t p g :=
  sum_congr rfl fun v hv ↦ ch31_length_eq ctx L j p _ _ v (h v hv)

public theorem piece_glTot_le {Δ : ℕ} (hv : L.Valid ctx.point Δ) (p : Fin L.count)
    (f : RoundRowFamily) (ord : Fin n ≃ Fin n) (row : Fin n → List (ℕ × ℕ))
    (h : ∀ v ∈ L.piece p, RunsOk31 ord (pieceGround74 ctx L p) (clipRow74 ctx L j p f v) (row v) ∨
      row v = []) :
    glTot (posRow36 L p row) (L.piece p).card ≤ ∑ v ∈ L.piece p, ch31Runs ctx L j p f ord v := by
  rw [glTot_posRow36 hv]
  refine sum_le_sum fun v hv' ↦ ?_
  rcases h v hv' with h | h
  · exact (ch31_length_eq ctx L j p _ _ v h).le
  · rw [h]; exact Nat.zero_le _

public theorem sum_card_piece_le (Ps : Finset (Fin L.count)) :
    ∑ p ∈ Ps, (L.piece p).card ≤ n := by
  have h := ch33_sum_pieces_le L Ps L.piece (fun _ _ ↦ subset_rfl) univ
    (fun _ _ ↦ subset_univ _) (fun _ ↦ 1)
  simpa using h

public theorem saveCost38_le {Δ : ℕ} (hv : L.Valid ctx.point Δ) (Ps : Finset (Fin L.count))
    (rowA : Fin ctx.σ → Fin L.count → Fin n → List (ℕ × ℕ))
    (h : ∀ t ∈ posTypes38 ctx, ∀ p ∈ Ps, ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (prevType31 t)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p (.cumulative (t : ℕ)) v) (rowA t p v) ∨ rowA t p v = []) :
    ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps,
        (36 * ((L.piece p).card + 1) + 50 * glTot (posRow36 L p (rowA t p)) (L.piece p).card +
          55) ≤
      50 * ∑ t, runsCumulative33 ctx j u t + ctx.σ * (36 * n + 91 * Ps.card) := by
  have hg : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, glTot (posRow36 L p (rowA t p)) (L.piece p).card ≤
      saveRuns38 ctx L u j Ps :=
    sum_le_sum fun t ht ↦ sum_le_sum fun p hp ↦
      piece_glTot_le ctx L j hv p _ _ _ (h t ht p hp)
  have hs := saveRuns38_le ctx L u j Ps
  have hhead : ∀ t ∈ posTypes38 ctx, ∑ p ∈ Ps, (36 * ((L.piece p).card + 1) + 55) ≤
      36 * n + 91 * Ps.card := by
    intro t _
    have hc := sum_card_piece_le L Ps
    have e : ∑ p ∈ Ps, (36 * ((L.piece p).card + 1) + 55) =
        36 * ∑ p ∈ Ps, (L.piece p).card + 91 * Ps.card := by
      simp only [mul_add, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
      ring
    omega
  have hH : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, (36 * ((L.piece p).card + 1) + 55) ≤
      ctx.σ * (36 * n + 91 * Ps.card) :=
    (sum_le_sum hhead).trans (by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_posTypes38_le ctx))
  have e : ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps,
        (36 * ((L.piece p).card + 1) + 50 * glTot (posRow36 L p (rowA t p)) (L.piece p).card +
          55) =
      ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, (36 * ((L.piece p).card + 1) + 55) +
        50 * ∑ t ∈ posTypes38 ctx, ∑ p ∈ Ps, glTot (posRow36 L p (rowA t p)) (L.piece p).card := by
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ sum_congr rfl fun p _ ↦ ?_
    ring
  omega

end Length

end BeyondImp038DenseCharge

#print axioms BeyondImp038DenseCharge.sum_groupSites_le_piece
#print axioms BeyondImp038DenseCharge.sum_dense_le_global
#print axioms BeyondImp038DenseCharge.runsCumulative33_prev
#print axioms BeyondImp038DenseCharge.dense_type_le
#print axioms BeyondImp038DenseCharge.sum_posTypes_prev_le
#print axioms BeyondImp038DenseCharge.denseCharge38_le
#print axioms BeyondImp038DenseCharge.denseCharge38_le_ordinary
#print axioms BeyondImp038DenseCharge.saveRuns38_le
#print axioms BeyondImp038DenseCharge.denseCharge38_add_save_le
#print axioms BeyondImp038DenseCharge.denseCharge38_selected_le
#print axioms BeyondImp038DenseCharge.denseLA38_eq_length
#print axioms BeyondImp038DenseCharge.denseLB38_eq_length
#print axioms BeyondImp038DenseCharge.denseLU38_eq_length
#print axioms BeyondImp038DenseCharge.piece_glTot_le
#print axioms BeyondImp038DenseCharge.sum_card_piece_le
#print axioms BeyondImp038DenseCharge.saveCost38_le
