module

public import BeyondImp033ChargeAudit
public import BeyondImp035SpecAudit

set_option linter.unusedSectionVars false

namespace BeyondImp035Charge

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Prev BeyondImp033Layout BeyondImp033Q5 BeyondImp033Conv
  BeyondImp033Charge BeyondImp035Partition BeyondImp035Spec

section Ports

variable {n : ℕ}

public theorem p2_target_le35 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ P ∈ selected35 ctx L, ∑ v ∈ L.piece P ∩ L.bd,
        ch31Runs ctx L j P .previousFull (ordC33 ctx u j (lastType ctx)) v ≤
      runsCumulative33 ctx j u (lastType ctx) + bdUpdates35 ctx L j := by
  classical
  set ord := ordC33 ctx u j (lastType ctx) with hord
  have hπ : ((List.finRange n).map ord.symm).Nodup :=
    (List.nodup_finRange n).map ord.symm.injective
  have hdisj : ((selected35 ctx L : Finset (Fin L.count)) : Set (Fin L.count)).PairwiseDisjoint
      (fun P => L.piece P ∩ L.bd) := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x ha hb
    exact hab ((L.mem_piece.mp (mem_inter.mp ha).1).symm.trans
      (L.mem_piece.mp (mem_inter.mp hb).1))
  have hr := radius74_pos ctx j
  have hnew : ∀ i ∈ (univ : Finset (Fin n)), ∀ x,
      roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.σ) i x =
        (roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull i x ||
          decide (x ∈ boundaryInsertions ctx.graph (ctx.radius j) i univ)) := by
    intro i _ x
    have hall := roundBallRow_allTypes ctx.graph ctx.kind ctx.cover hr i
    have ins := Set.ext_iff.mp (signedBall_boundary_insert ctx.graph (ctx.radius j) i Set.univ) x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, and_true] at ins
    rw [Bool.eq_iff_iff]
    simp only [roundBallBit, hall, Bool.or_eq_true, decide_eq_true_eq, mem_boundaryInsertions,
      Finset.mem_univ, true_and]
    simp only [roundBallRow]
    exact ins.symm
  have key := sum_piece_localRuns_insert_le (selected35 ctx L)
    (fun P => pieceGround74 ctx L P) (fun P => L.piece P ∩ L.bd) univ
    (fun s x => roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull s x)
    (fun s x => roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.σ) s x)
    (fun s => boundaryInsertions ctx.graph (ctx.radius j) s univ)
    ((List.finRange n).map ord.symm) hπ (fun P _ => subset_univ _) hdisj hnew
  have hσ : (lastType ctx).val + 1 = ctx.σ := by
    have := ctx.sigmaPos
    simp only [lastType]
    omega
  have lhs : ∀ P v, ch31Runs ctx L j P .previousFull ord v =
      rowRuns (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) .previousFull v x &&
          decide (x ∈ pieceGround74 ctx L P))
        (((List.finRange n).map ord.symm).filter fun x => decide (x ∈ pieceGround74 ctx L P)) := by
    intro P v
    rw [rowRuns_clip_filter, ch31Runs, restrictOrder_eq_filter]
  simp only [lhs]
  refine key.trans ?_
  unfold totalRuns runsCumulative33 bdUpdates35 globalRuns33
  rw [hσ]
  exact le_refl _

@[expose] public noncomputable def src35A (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) : ℕ :=
  ∑ P ∈ selected35 ctx L, ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) P,
    ch31Runs ctx L j P .previousFull (prevOrder33 ctx u j) v

public theorem src35A_sum_le (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ t : Fin ctx.σ, src35A ctx L u j t ≤ runsInitial33 ctx j u := by
  unfold src35A
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun P _ => ch33_sum_typed_le ctx L P _).trans ?_
  exact ch33_runs_pieces_le ctx L j (selected35 ctx L) (fun P => L.piece P)
    (fun _ _ => Finset.Subset.refl _) univ (fun _ _ => Finset.subset_univ _) .previousFull
    (prevOrder33 ctx u j)

public theorem type_runs_le35 (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) :
    ∑ P ∈ selected35 ctx L, type33Calls ctx L u j P t (fun f I so ta ↦
        ∑ v ∈ I, ch31Runs ctx L j P f so v + ∑ v ∈ I, ch31Runs ctx L j P f ta v) ≤
      src35A ctx L u j t + 3 * runsSearch33 ctx j u t + 3 * runsCumulative33 ctx j u t +
        3 * runsAux33 ctx j u t +
        2 * (if 0 < (t : ℕ) then runsCumulative33 ctx j u (prevType31 t) else 0) := by
  classical
  set Ps := selected35 ctx L with hPs
  have subTM : ∀ P ∈ Ps, typedMembers33 ctx L ((t : ℕ) + 1) P ⊆ L.piece P :=
    fun P _ => Finset.filter_subset _ _
  have subR : ∀ c, ∀ P ∈ Ps, routeSet33 ctx L j ((t : ℕ) + 1) P c ⊆ L.piece P :=
    fun c P _ v hv => ((mem_routeSet33 ctx L j ((t : ℕ) + 1) P).mp hv).1
  have subI : ∀ P ∈ Ps, L.piece P \ L.bd ⊆ L.piece P := fun P _ => Finset.sdiff_subset
  have toU : ∀ (I : Fin L.count → Finset (Fin n)), ∀ P ∈ Ps, I P ⊆ (univ : Finset (Fin n)) :=
    fun I P _ => Finset.subset_univ _

  have h1 : ∑ P ∈ Ps, ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) P,
      ch31Runs ctx L j P .previousFull (ordS33 ctx u j t) v ≤ runsSearch33 ctx j u t :=
    le_trans (ch33_runs_pieces_le ctx L j Ps _ subTM (typeCenters33 ctx t)
      (fun P _ v hv => by
        simp only [typedMembers33, Finset.mem_filter] at hv
        simp only [typeCenters33, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hv.2) .previousFull (ordS33 ctx u j t))
      (by unfold runsSearch33 ordS33; exact Nat.le_add_right _ _)

  have hS : ∀ I : Fin L.count → Finset (Fin n), (∀ P ∈ Ps, I P ⊆ L.piece P) →
      ∑ P ∈ Ps, ∑ v ∈ I P, ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v ≤
        runsSearch33 ctx j u t := fun I hI =>
    le_trans (ch33_runs_pieces_le ctx L j Ps I hI univ (toU I) _ _)
      (by unfold runsSearch33 ordS33; exact Nat.le_add_left _ _)

  have hC : ∀ I : Fin L.count → Finset (Fin n), (∀ P ∈ Ps, I P ⊆ L.piece P) →
      ∑ P ∈ Ps, ∑ v ∈ I P, ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
        runsCumulative33 ctx j u t := fun I hI =>
    le_trans (ch33_runs_pieces_le ctx L j Ps I hI univ (toU I) _ _)
      (by unfold runsCumulative33 ordC33; exact le_refl _)
  by_cases h0 : 0 < (t : ℕ)
  · have e : ((prevType31 t : Fin ctx.σ) : ℕ) + 1 = (t : ℕ) + 1 - 1 := by
      simp only [prevType31]; omega
    have hCp : ∀ I : Fin L.count → Finset (Fin n), (∀ P ∈ Ps, I P ⊆ L.piece P) →
        ∑ P ∈ Ps, ∑ v ∈ I P, ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1 - 1))
          (ordC33 ctx u j (prevType31 t)) v ≤ runsCumulative33 ctx j u (prevType31 t) :=
      fun I hI => le_trans (ch33_runs_pieces_le ctx L j Ps I hI univ (toU I) _ _)
        (by unfold runsCumulative33 ordC33; rw [e])
    have hXt : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .x,
        ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j t) v ≤
          runsCumulative33 ctx j u t :=
      le_trans (route33_X_sum_le ctx L j ((t : ℕ) + 1) Ps (ordC33 ctx u j t))
        (by unfold runsCumulative33 ordC33; exact le_refl _)
    have hYt : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .y,
        ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
          runsCumulative33 ctx j u t :=
      le_trans (route33_Y_sum_le ctx L j ((t : ℕ) + 1) Ps (ordC33 ctx u j t))
        (by unfold runsCumulative33 ordC33; exact le_refl _)
    have hHA : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
        ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1 - 1)) (ordH33 ctx u j t) v ≤
          runsAux33 ctx j u t :=
      le_trans (route33_H_sum_le ctx L j ((t : ℕ) + 1) Ps _ (ordH33 ctx u j t))
        (by unfold runsAux33 ordH33; exact Nat.le_add_right_of_le (Nat.le_add_right _ _))
    have hHB : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
        ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordH33 ctx u j t) v ≤
          runsAux33 ctx j u t :=
      le_trans (route33_H_sum_le ctx L j ((t : ℕ) + 1) Ps _ (ordH33 ctx u j t))
        (by unfold runsAux33 ordH33; exact Nat.le_add_right_of_le (Nat.le_add_left _ _))
    have hHU : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
        ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordH33 ctx u j t) v ≤
          runsAux33 ctx j u t :=
      le_trans (route33_H_sum_le ctx L j ((t : ℕ) + 1) Ps _ (ordH33 ctx u j t))
        (by unfold runsAux33 ordH33; exact Nat.le_add_left _ _)
    simp only [type33Calls, ite_eq_left h0, Finset.sum_add_distrib]
    have B := add_le_add (add_le_add (le_refl (src35A ctx L u j t)) h1)
      (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (hCp _ (subR .x)) hXt)
        (add_le_add (hS _ (subR .y)) hYt))
        (add_le_add (hCp _ (subR .h)) hHA))
        (add_le_add (hS _ (subR .h)) hHB))
        (add_le_add hHU (hC _ (subR .h))))
    refine le_trans B ?_
    omega
  · have e0 : (t : ℕ) = 0 := by omega
    have hD : ∑ P ∈ Ps, ∑ v ∈ L.piece P \ L.bd,
        ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
          runsCumulative33 ctx j u t := by
      have eq : ∀ P, ∀ v, ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v =
          ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v := fun P v =>
        ch31Runs_congr_clip ctx L j P (ordC33 ctx u j t) (by
          rw [e0]; exact (clipRow74_cum_one ctx L j P v).symm)
      simp only [eq]
      exact hC _ subI
    simp only [type33Calls, ite_eq_right h0, Finset.sum_add_distrib]
    have B := add_le_add (add_le_add (le_refl (src35A ctx L u j t)) h1)
      (add_le_add (hS _ subI) hD)
    refine le_trans B ?_
    omega

public theorem piece35Runs_sum_le (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    ∑ P ∈ selected35 ctx L, piece33Runs ctx L u j P ≤
      5 * runs33 ctx j u + bdUpdates35 ctx L j := by
  classical
  have hP2s : ∑ P ∈ selected35 ctx L, ∑ v ∈ L.piece P ∩ L.bd,
      ch31Runs ctx L j P .previousFull (prevOrder33 ctx u j) v ≤ runsInitial33 ctx j u :=
    ch33_runs_pieces_le ctx L j (selected35 ctx L) (fun P => L.piece P ∩ L.bd)
      (fun _ _ => Finset.inter_subset_left) univ (fun _ _ => Finset.subset_univ _) .previousFull
      (prevOrder33 ctx u j)
  have hP2t := p2_target_le35 ctx L u j
  have hA := src35A_sum_le ctx L u j
  have hprev := ch33_sum_prev_le ctx (fun t => runsCumulative33 ctx j u t)
  have hT := Finset.sum_le_sum (s := (univ : Finset (Fin ctx.σ)))
    fun t _ => type_runs_le35 ctx L u j t
  simp only [piece33Runs, piece33Calls, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine le_trans (add_le_add hT (add_le_add hP2s hP2t)) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold runs33
  simp only [Finset.sum_add_distrib]
  omega

public theorem round35Charge_adequate (K : RoundConsts74) {cg cgP cgV cgD : ℕ}
    (hcgL : 3 * cgP + 220 ≤ cg) (hcgB : cgP + 646 ≤ cg) (hcgD : cgP + cgD + 510 ≤ cg)
    (hcgV : cgV ≤ cg) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type33Run n)
    (o13 : Fin L.count → Fin n → List (ℕ × ℕ)) (bdCost : Fin L.count → Fin n → ℕ)
    (next : Fin L.count → Fin n → List (ℕ × ℕ)) (kP : Fin L.count → ℕ) (kV kD : ℕ)
    (hok : ∀ p ∈ selected35 ctx L, ∀ t, (tr p t).Ok K ctx L u j p t)
    (h13 : ∀ p ∈ selected35 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 p s))
    (hbd : ∀ p ∈ selected35 ctx L, ∀ s ∈ L.piece p ∩ L.bd, bdCost p s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (o13 p s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hint : ∀ p ∈ selected35 ctx L, ∀ v ∈ L.piece p \ L.bd,
      next p v = (tr p (lastType ctx)).cum v)
    (hnx : ∀ p ∈ selected35 ctx L, ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next p v))
    (hkP : ∀ p ∈ selected35 ctx L,
      kP p ≤ ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr p t) +
        conv33Charge cgP ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost p s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next p v).length))
    (hkV : kV ≤ views33Charge K.T cgV ctx raw j)
    (hkD : kD ≤ cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1)))) :
    kV + ∑ p ∈ selected35 ctx L, kP p + kD ≤ round35Charge K cg ctx L raw u j := by
  have hP : ∑ p ∈ selected35 ctx L, kP p ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 2 * cgP + 220) *
          ∑ p ∈ selected35 ctx L, piece33LegCost ctx L raw u j p +
        (selected35 ctx L).card *
          (cgP * (lg31 n + 1) * (piece33CallCount ctx.σ * (n + 1))) +
        (cgP + 570 * (lg31 n + 1) + 76) * bdUpdates35 ctx L j +
        (selected35 ctx L).card * ((cgP + 510) * ((ctx.σ + 1) * (n + 1))) +
        geoFix35 K ctx L := by
    calc ∑ p ∈ selected35 ctx L, kP p
        ≤ ∑ p ∈ selected35 ctx L,
            ((cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 2 * cgP + 220) *
                piece33LegCost ctx L raw u j p +
              cgP * (lg31 n + 1) * (piece33CallCount ctx.σ * (n + 1)) +
              (cgP + 570 * (lg31 n + 1) + 76) * ∑ s ∈ L.piece p ∩ L.bd,
                (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
              (cgP + 510) * ((ctx.σ + 1) * (n + 1)) + ctx.σ * geo33 K L p) :=
          sum_le_sum fun p hp ↦ piece33Cost_le K cgP ctx L raw u j p (tr p) (o13 p) (bdCost p)
            (next p) (kP p) (hok p hp) (h13 p hp) (hbd p hp) (hint p hp) (hnx p hp) (hkP p hp)
      _ = _ := by
          unfold bdUpdates35 geoFix35 geo33
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
          ring
  have hV := hkV.trans (views33Charge_mono K.T hcgV ctx raw j)
  rw [round35Charge_eq]
  unfold round35Det round33Coef
  exact adequate33_arith hcgL hcgB hcgD hP hV hkD

public theorem round35Charge_adequate' (K : RoundConsts74) {cg cgP cgV cgD : ℕ}
    (hcg : 3 * cgP + cgD + 646 ≤ cg) (hcgV : cgV ≤ cg) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type33Run n)
    (o13 : Fin L.count → Fin n → List (ℕ × ℕ)) (bdCost : Fin L.count → Fin n → ℕ)
    (next : Fin L.count → Fin n → List (ℕ × ℕ)) (kP : Fin L.count → ℕ) (kV kD : ℕ)
    (hok : ∀ p ∈ selected35 ctx L, ∀ t, (tr p t).Ok K ctx L u j p t)
    (h13 : ∀ p ∈ selected35 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 p s))
    (hbd : ∀ p ∈ selected35 ctx L, ∀ s ∈ L.piece p ∩ L.bd, bdCost p s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (o13 p s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hint : ∀ p ∈ selected35 ctx L, ∀ v ∈ L.piece p \ L.bd,
      next p v = (tr p (lastType ctx)).cum v)
    (hnx : ∀ p ∈ selected35 ctx L, ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next p v))
    (hkP : ∀ p ∈ selected35 ctx L,
      kP p ≤ ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr p t) +
        conv33Charge cgP ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost p s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next p v).length))
    (hkV : kV ≤ views33Charge K.T cgV ctx raw j)
    (hkD : kD ≤ cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1)))) :
    kV + ∑ p ∈ selected35 ctx L, kP p + kD ≤ round35Charge K cg ctx L raw u j :=
  have h := adequate33_consts hcg
  round35Charge_adequate K h.1 h.2.1 h.2.2 hcgV ctx L raw u j tr o13 bdCost next kP kV kD hok h13
    hbd hint hnx hkP hkV hkD

public theorem round35Charge_le_runs33 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round35Charge K cg ctx L raw u j ≤
      round33Coef K cg n * (5 * runs33 ctx j u + bdUpdates35 ctx L j +
          piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card +
          ∑ P ∈ selected35 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
          ∑ P ∈ selected35 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v)) +
        round35Det K cg ctx L j + views33Charge K.T cg ctx raw j := by
  have hsum : ∑ P ∈ selected35 ctx L, piece33LegCost ctx L raw u j P =
      piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card +
        ∑ P ∈ selected35 ctx L,
          piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
        ∑ P ∈ selected35 ctx L, piece33Runs ctx L u j P +
        ∑ P ∈ selected35 ctx L,
          piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) := by
    simp only [piece33LegCost_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hr := piece35Runs_sum_le ctx L u j
  have hle : ∑ P ∈ selected35 ctx L, piece33LegCost ctx L raw u j P ≤
      5 * runs33 ctx j u + bdUpdates35 ctx L j +
          piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card +
          ∑ P ∈ selected35 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
          ∑ P ∈ selected35 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) := by
    rw [hsum]
    omega
  have hm := Nat.mul_le_mul_left (round33Coef K cg n) hle
  rw [round35Charge_eq]
  omega

end Ports

end BeyondImp035Charge

#print axioms BeyondImp035Charge.p2_target_le35
#print axioms BeyondImp035Charge.src35A
#print axioms BeyondImp035Charge.src35A_sum_le
#print axioms BeyondImp035Charge.type_runs_le35
#print axioms BeyondImp035Charge.piece35Runs_sum_le
#print axioms BeyondImp035Charge.round35Charge_adequate
#print axioms BeyondImp035Charge.round35Charge_adequate'
#print axioms BeyondImp035Charge.round35Charge_le_runs33
