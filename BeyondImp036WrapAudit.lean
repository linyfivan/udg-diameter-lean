module

public import BeyondImp036DriverAudit
public import BeyondImp036LedgerAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Wrap

open scoped ENNReal
open Finset BaselineAudit ImproveAudit UDG.Ram BeyondImp033Lsd BeyondImp033Layout
  BeyondImp033Expect BeyondImp033Order BeyondImp033Ord BeyondImp033Spec BeyondImp033Views
  BeyondImp033Call BeyondImp033Conv BeyondImp033Rep BeyondImp033Sel BeyondImp033Selw
  BeyondImp033Driver BeyondImp033Sc BeyondImp033Route BeyondImp033Classify BeyondImp033Type
  BeyondImp033Stitch BeyondImp036Order BeyondImp036Partition BeyondImp036OrdBuild
  BeyondImp035Partition BeyondImp035Call BeyondImp035Step11 BeyondImp035RoundSpec BeyondImp033Q5
  BeyondImp036Batch BeyondImp036Acc BeyondImp036TwoBatch BeyondImp036Loop BeyondImp036Call
  BeyondImp033Prev BeyondImp036Type BeyondImp035Type BeyondImp035Q5 BeyondImp035Spec
  BeyondImp036RoundType BeyondImp033Piece BeyondImp035DriverRd BeyondImp033Charge
  BeyondImp033Bridge BeyondImp033Ledger BeyondImp035Ledger BeyondImp036Runs BeyondImp036Ledger
  BeyondImp036Piece BeyondImp036Driver BeyondImp036Sparse BeyondImp035Driver31 UDG.Spec

section Cache

variable {n : ℕ}

public theorem sparseCache36_le_views (T : ℕ → ℕ) {cg : ℕ} (hcg : 175 ≤ cg)
    (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) :
    sparseCache36Cost T ctx ≤ views33Charge T cg ctx raw j := by
  have hc : 3 * ctx.σ - 1 ≤ views33OrderCount ctx.σ j := by
    unfold views33OrderCount; omega
  have ho : 4 * ctx.Δ ^ 2 ≤ ordCost33 T n (ctx.Δ ^ 2) := by
    unfold ordCost33
    nlinarith [Nat.zero_le (ordBodyCost33 T n)]
  have h1 : 65 * (ordCost33 T n (ctx.Δ ^ 2) + cg) ≤
      views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : views33OrderCount ctx.σ j * (ordCost33 T n (ctx.Δ ^ 2) + cg) ≤
      views33Charge T cg ctx raw j := by
    unfold views33Charge; omega
  unfold sparseCache36Cost
  omega

end Cache

section Runs

variable {n : ℕ}

@[expose] public noncomputable def type36Runs (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ)
    (π : Option (Fin L.G) → Fin n ≃ Fin n) : ℕ :=
  type36Calls ctx L ctx.Δ u j p t π (runCharge36 ctx L j p)

public theorem type36Runs_pos (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (π : Option (Fin L.G) → Fin n ≃ Fin n)
    (ht : 0 < (t : ℕ)) :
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
      type36Runs ctx L u j p t π := by
  unfold type36Runs type36Calls
  rw [ite_eq_left ht, hRoute36Calls_runs_eq]
  simp only [runCharge36]
  omega

public theorem type36Runs_zero (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (π : Option (Fin L.G) → Fin n ≃ Fin n)
    (ht : ¬ 0 < (t : ℕ)) :
    ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p,
        ch31Runs ctx L j p .previousFull (ordS33 ctx u j t) v +
      ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v +
      ∑ v ∈ L.piece p \ L.bd, ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
      type36Runs ctx L u j p t π := by
  unfold type36Runs type36Calls
  rw [ite_eq_right ht]
  simp only [runCharge36]
  omega

public theorem piece36Runs_split (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece36Runs ctx L ctx.Δ u j p π = ∑ t : Fin ctx.σ, type36Runs ctx L u j p t (π t) +
      (∑ v ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (prevOrder33 ctx u j) v +
        ∑ v ∈ L.piece p ∩ L.bd,
          ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) v) := rfl

public theorem piece36Runs_le_legCost (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (p : Fin L.count) (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece36Runs ctx L ctx.Δ u j p π ≤ piece36LegCost ctx L ctx.Δ raw u j p π := by
  rw [piece36LegCost_eq]
  omega

variable {K : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
  {j : Fin ctx.rounds} {p : Fin L.count} {t : Fin ctx.σ} {r : Type36Run n}

public theorem w36_o3 (hr : r.Ok K ctx L u j p t) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length ≤ type36Runs ctx L u j p t π := by
  have e : ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length =
      ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p,
        ch31Runs ctx L j p .previousFull (ordS33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (hr.o3 v hv)
  rw [e]
  by_cases ht : 0 < (t : ℕ)
  · have := type36Runs_pos ctx L u j p t π ht
    omega
  · have := type36Runs_zero ctx L u j p t π ht
    omega

public theorem w36_q (hr : r.Ok K ctx L u j p t) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length ≤ type36Runs ctx L u j p t π := by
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
    have := type36Runs_pos ctx L u j p t π h0
    omega
  · have e : ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length =
        ∑ v ∈ L.piece p \ L.bd,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (rows v hv)
    rw [e]
    have := type36Runs_zero ctx L u j p t π h0
    omega

public theorem w36_cum (hr : r.Ok K ctx L u j p t) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ v ∈ L.piece p \ L.bd, (r.cum v).length ≤ type36Runs ctx L u j p t π := by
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
    have := type36Runs_pos ctx L u j p t π h0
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
    have := type36Runs_zero ctx L u j p t π h0
    omega

public theorem w36_export (hr : r.Ok K ctx L u j p t) (ht : 0 < (t : ℕ))
    (hHU : r.oHU = restr36 (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (cumRows36 ctx L u j t p))
    (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length ≤
      type36Runs ctx L u j p t π := by
  have e : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (cumRows36 ctx L u j t p v).length =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
        ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => by
      have h1 : cumRows36 ctx L u j t p v = r.oHU v := by
        rw [hHU]; simp [restr36, hv]
      rw [h1]
      exact ch31_length_eq ctx L j p _ _ v (hr.oHU ht v hv)
  rw [e]
  have := type36Runs_pos ctx L u j p t π ht
  omega

public theorem w36_o13 (o13 : Fin n → List (ℕ × ℕ))
    (h13 : ∀ s ∈ L.piece p ∩ L.bd, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s))
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length ≤ piece36Runs ctx L ctx.Δ u j p π := by
  have e : ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length = ∑ s ∈ L.piece p ∩ L.bd,
      ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) s :=
    Finset.sum_congr rfl fun s hs => ch31_length_eq ctx L j p _ _ s (h13 s hs)
  rw [e, piece36Runs_split]
  omega

public theorem w36_next (tr : Fin ctx.σ → Type36Run n) (hok : ∀ t, (tr t).Ok K ctx L u j p t)
    (next : Fin n → List (ℕ × ℕ))
    (hint : ∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v)
    (hnx : ∀ v ∈ L.piece p, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v))
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ v ∈ L.piece p, (next v).length ≤ piece36Runs ctx L ctx.Δ u j p π +
      ∑ s ∈ L.piece p ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
  classical
  have hsplit : ∑ v ∈ L.piece p, (next v).length =
      ∑ v ∈ L.piece p \ L.bd, (next v).length + ∑ v ∈ L.piece p ∩ L.bd, (next v).length := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hI : ∑ v ∈ L.piece p \ L.bd, (next v).length ≤
      type36Runs ctx L u j p (lastType ctx) (π (lastType ctx)) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hint v hv]]
    exact w36_cum (hok (lastType ctx)) _
  have hB : ∑ s ∈ L.piece p ∩ L.bd, (next s).length ≤
      ∑ s ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) s +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [ch31_length_eq ctx L j p _ _ s (hnx s (Finset.inter_subset_left hs))]
    exact ch31Runs_boundary ctx L j p _ s
  have hlast : type36Runs ctx L u j p (lastType ctx) (π (lastType ctx)) ≤
      ∑ t : Fin ctx.σ, type36Runs ctx L u j p t (π t) :=
    Finset.single_le_sum (f := fun t => type36Runs ctx L u j p t (π t)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  rw [hsplit, piece36Runs_split]
  omega

end Runs

section Extra

variable {n : ℕ}

public theorem round36TypeExtra_le (K : RoundConsts74) (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (ctx.Δ ^ 2) → Fin n) → List (Fin n)) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) (p : Fin L.count) (r : Type36Run n)
    (hrec : Type36Rec K ctx L Ps padS padD u j p t r) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    round36TypeExtra cg T ctx L u j t p r ≤
      (K.Qg + K.Ag + cg + 150) * type36Runs ctx L u j p t π + 4000 * (n + 1) + geo33 K L p +
        denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
        (cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ := by
  obtain ⟨hr, -, hpos⟩ := hrec
  set R := type36Runs ctx L u j p t π with hR
  have hq := hr.q5.cost_le
  have htg := hr.q5.targets_le
  have h1 := w36_o3 hr π
  have h2 := w36_q hr π
  have h4 := w36_cum hr π
  have hP : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hG : L.pieceGrpCount p ≤ (L.piece p).card := rc74_pieceGrpCount_le L p
  have m1 := Nat.mul_le_mul_left K.Qg h2
  have m1' := Nat.mul_le_mul_left K.Qg htg
  have m2 := Nat.mul_le_mul_left K.Ag h1
  have m4 := Nat.mul_le_mul_left cg h4
  have z1 := Nat.zero_le (K.cU * (L.piece p).card)
  have z2 := Nat.zero_le (K.Qg * R)
  have z3 := Nat.zero_le (K.Ag * R)
  have z4 := Nat.zero_le (cg * R)
  have z5 := Nat.zero_le (denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198))
  have z6 := Nat.zero_le ((cand36 ctx L j ((t : ℕ) + 1) p).card * ordCost33 T n ctx.Δ)
  by_cases ht : 0 < (t : ℕ)
  · have h5 := w36_export hr ht (hpos ht).1 π
    unfold round36TypeExtra ty36Extra hLoop36ExtraR
    simp only [ht, ↓reduceIte]
    unfold geo33 stage33Cost cv33SetCost q5TypedGlue74 disp36Over
    nlinarith
  · unfold round36TypeExtra
    simp only [ht, ↓reduceIte]
    unfold geo33 stage33Cost cv33SetCost q5TypedGlue74
    nlinarith

public theorem piece36Extra_le (K : RoundConsts74) (cg : ℕ) (T : ℕ → ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx) (j : Fin ctx.rounds)
    (p : Fin L.count) (X : Piece36Run ctx) (hok : Piece36Ok K ctx L u j p X)
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) :
    piece36Extra cg T ctx L u j p X.tr X.bdCost X.next ≤
      (K.Qg + K.Ag + 2 * cg + 370) * piece36Runs ctx L ctx.Δ u j p π +
        ctx.σ * (4000 * (n + 1)) + ctx.σ * geo33 K L p +
        ctx.σ * (denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198)) +
        (∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card) * ordCost33 T n ctx.Δ +
        (cg + 570 * (lg31 n + 1) + 76) *
          ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
        (cg + 510) * ((ctx.σ + 1) * (n + 1)) := by
  obtain ⟨hrec, h13, hbd, hint, hnx⟩ := hok
  set a1 := K.Qg + K.Ag + cg + 150 with ha1
  set PR := piece36Runs ctx L ctx.Δ u j p π with hPR
  set C0 := 4000 * (n + 1) with hC0
  set G := geo33 K L p with hG
  set dO := denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) with hdO
  set oΔ := ordCost33 T n ctx.Δ with hoΔ
  set IW := ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card with hIW
  set BD := ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s univ).card with hBD
  have hT : ∑ t : Fin ctx.σ, round36TypeExtra cg T ctx L u j t p (X.tr t) ≤
      a1 * ∑ t : Fin ctx.σ, type36Runs ctx L u j p t (π t) + ctx.σ * C0 + ctx.σ * G +
        ctx.σ * dO + (∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card) * oΔ := by
    calc ∑ t : Fin ctx.σ, round36TypeExtra cg T ctx L u j t p (X.tr t)
        ≤ ∑ t : Fin ctx.σ, (a1 * type36Runs ctx L u j p t (π t) + C0 + G + dO +
            (cand36 ctx L j ((t : ℕ) + 1) p).card * oΔ) :=
          Finset.sum_le_sum fun t _ ↦
            round36TypeExtra_le K cg T ctx L _ _ _ u j t p (X.tr t) (hrec t) (π t)
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hRt : ∑ t : Fin ctx.σ, type36Runs ctx L u j p t (π t) ≤ PR := by
    rw [hPR, piece36Runs_split]
    omega
  have hB : ∑ s ∈ L.piece p ∩ L.bd, X.bdCost s ≤
      76 * BD + 220 * ∑ s ∈ L.piece p ∩ L.bd, (X.o13 s).length + 570 * (IW * (lg31 n + 1)) +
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
  have hIB : IW ≤ BD := Finset.sum_le_sum fun s _ ↦
    boundaryInsertions_card_le_univ ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)
  have h5 := w36_o13 X.o13 h13 π
  have h6 := w36_next X.tr (fun t ↦ (hrec t).1) X.next hint hnx π
  have hbdn : (L.piece p ∩ L.bd).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hX : n ≤ (ctx.σ + 1) * (n + 1) :=
    calc n ≤ 1 * (n + 1) := by omega
      _ ≤ (ctx.σ + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have M1 := Nat.mul_le_mul_left a1 hRt
  have M2 := Nat.mul_le_mul_left 220 h5
  have M3 : cg * ∑ v ∈ L.piece p, (X.next v).length ≤ cg * PR + cg * BD := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (h6.trans (Nat.add_le_add_left hIB _))
  have M4 : 570 * (IW * (lg31 n + 1)) ≤ 570 * (lg31 n + 1) * BD := by
    rw [mul_comm IW, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hIB
  have M5 := Nat.mul_le_mul_left 510 (hbdn.trans hX)
  unfold piece36Extra
  nlinarith

end Extra

section Dense

variable {n : ℕ}

public theorem sum_denseOwned36_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (L : StaticData74 n)
    (hv : L.Valid point Δ) (D : ℕ) (S : Finset (Fin L.count)) :
    ∑ p ∈ S, denseOwned36 L D p ≤ (denseGroups L D).card := by
  classical
  have disj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (q5PieceGroups L) := by
    intro p _ p' _ hpp'
    refine Finset.disjoint_left.2 fun g h h' ↦ hpp' ?_
    obtain ⟨v, hg, hp⟩ := (mem_q5PieceGroups' hv p g).1 h
    exact hp.symm.trans ((mem_q5PieceGroups hv p' g).1 h' v hg)
  have dj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint
      (fun p ↦ (q5PieceGroups L p).filter (DenseGrp L D)) := by
    intro p _ p' _ hpp'
    exact (disj (Set.mem_univ p) (Set.mem_univ p') hpp').mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  calc ∑ p ∈ S, denseOwned36 L D p ≤ ∑ p : Fin L.count, denseOwned36 L D p :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (Finset.univ.biUnion (fun p ↦ (q5PieceGroups L p).filter (DenseGrp L D))).card :=
        (Finset.card_biUnion (by simpa using dj)).symm
    _ ≤ (denseGroups L D).card := Finset.card_le_card fun g hg ↦ by
        obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hg
        simp only [denseGroups, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (Finset.mem_filter.1 hp).2

public theorem sum_cand36_le {point : Fin n → ℝ × ℝ} (ctx : Section74Context n)
    (L : StaticData74 n) (hv : L.Valid point ctx.Δ) (j τ : ℕ) (S : Finset (Fin L.count)) :
    ∑ p ∈ S, (cand36 ctx L j τ p).card ≤ (denseGroups L ctx.Δ).card := by
  classical
  have disj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (q5PieceGroups L) := by
    intro p _ p' _ hpp'
    refine Finset.disjoint_left.2 fun g h h' ↦ hpp' ?_
    obtain ⟨v, hg, hp⟩ := (mem_q5PieceGroups' hv p g).1 h
    exact hp.symm.trans ((mem_q5PieceGroups hv p' g).1 h' v hg)
  have own : ∀ p, cand36 ctx L j τ p ⊆ q5PieceGroups L p ∩ denseGroups L ctx.Δ := by
    intro p g hg
    have hne := (Finset.mem_filter.1 hg).2
    refine Finset.mem_inter.2 ⟨?_, ?_⟩
    · have := owned_of_nonempty hv j τ p hne
      simp only [q5PieceGroups, Finset.mem_filter, Finset.mem_univ, true_and]
      exact this
    · simp only [denseGroups, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hd
      rw [hBatch_some_empty ctx L j τ p hd] at hne
      simp at hne
  have dj : (Set.univ : Set (Fin L.count)).PairwiseDisjoint (cand36 ctx L j τ) := by
    intro p _ p' _ hpp'
    exact (disj (Set.mem_univ p) (Set.mem_univ p') hpp').mono
      (fun g hg ↦ (Finset.mem_inter.1 (own p hg)).1) (fun g hg ↦ (Finset.mem_inter.1 (own p' hg)).1)
  calc ∑ p ∈ S, (cand36 ctx L j τ p).card ≤ ∑ p : Fin L.count, (cand36 ctx L j τ p).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = (Finset.univ.biUnion (cand36 ctx L j τ)).card :=
        (Finset.card_biUnion (by simpa using dj)).symm
    _ ≤ (denseGroups L ctx.Δ).card := Finset.card_le_card fun g hg ↦ by
        obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 hg
        exact (Finset.mem_inter.1 (own p hp)).2

public theorem dense36_le {point : Fin n → ℝ × ℝ} (T : ℕ → ℕ) {cg : ℕ} (hcg : 198 ≤ cg)
    (ctx : Section74Context n) (L : StaticData74 n) (hv : L.Valid point ctx.Δ)
    (j : Fin ctx.rounds) (S : Finset (Fin L.count)) :
    ctx.σ * ∑ p ∈ S, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
        (∑ p ∈ S, ∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card) *
          ordCost33 T n ctx.Δ ≤
      ctx.σ * (denseGroups L ctx.Δ).card * denseOrdUnit36 T cg n ctx.Δ := by
  set d := (denseGroups L ctx.Δ).card
  have hO : ∑ p ∈ S, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) ≤
      d * (144 * n + 198) :=
    calc ∑ p ∈ S, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198)
        ≤ ∑ p ∈ S, denseOwned36 L ctx.Δ p * (144 * n + 198) :=
          Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_left _ (by
            have : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
            omega)
      _ = (∑ p ∈ S, denseOwned36 L ctx.Δ p) * (144 * n + 198) := by rw [Finset.sum_mul]
      _ ≤ d * (144 * n + 198) := Nat.mul_le_mul_right _ (sum_denseOwned36_le L hv ctx.Δ S)
  have hC : ∑ p ∈ S, ∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card ≤ ctx.σ * d :=
    calc ∑ p ∈ S, ∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card
        = ∑ t : Fin ctx.σ, ∑ p ∈ S, (cand36 ctx L j ((t : ℕ) + 1) p).card := Finset.sum_comm
      _ ≤ ∑ _t : Fin ctx.σ, d := Finset.sum_le_sum fun t _ ↦ sum_cand36_le ctx L hv j _ S
      _ = ctx.σ * d := by simp
  have hΔ : ordCost33 T n ctx.Δ ≤ ordCost33 T n (ctx.Δ ^ 2) :=
    ordCost33_mono T n (Nat.le_self_pow (by norm_num) _)
  have hn : 144 * n + 198 ≤ cg * (ctx.Δ ^ 2 + n + 1) := by nlinarith
  have e1 := Nat.mul_le_mul_left ctx.σ hO
  have e2 := Nat.mul_le_mul hC hΔ
  have e3 := Nat.mul_le_mul_left (ctx.σ * d) hn
  unfold denseOrdUnit36
  nlinarith

end Dense

section Wrap

variable {n : ℕ}

public theorem wrap36_arith {c P l SΛ SC SR E1 Y BU GF V V0 CA D0 D1 Q G Gl SE M3 Z : ℕ}
    (hc : 2 * P + 4000 ≤ c) (hl : 1 ≤ l) (hQ : Q ≤ G) (hSR : SR ≤ SΛ) (hE1 : E1 ≤ SC)
    (hV0 : V0 ≤ V) (hCA : CA ≤ V) (hD : D0 ≤ D1) (hZ : Z ≤ (P + 510) * Y)
    (hSE : SE ≤ (Q + 2 * P + 370) * SR + 4000 * E1 + GF + D0 + (P + 570 * l + 76) * BU + Z)
    (hGl : Gl ≤ 1000 * (l * Y)) (hM3 : M3 = (P + 3400) * l * (SΛ + SC)) :
    V0 + CA + (M3 + SE) + Gl ≤
      2 * (c * l * (SΛ + SC) + c * l * (Y + BU) + G * SΛ + GF + (V + D1)) := by
  have k1 : (P + 3400) * l ≤ c * l := Nat.mul_le_mul_right _ (by omega)
  have k2 : Q + 2 * P + 370 ≤ G + c * l := by nlinarith
  have k3 : 4000 ≤ c * l := by nlinarith
  have k4 : P + 570 * l + 76 ≤ c * l := by nlinarith
  have k5 : (P + 510) + 1000 * l ≤ c * l := by nlinarith
  have q1 := Nat.mul_le_mul_right (SΛ + SC) k1
  have q2 : (Q + 2 * P + 370) * SR ≤ (G + c * l) * SΛ :=
    Nat.mul_le_mul k2 hSR
  have q3 := Nat.mul_le_mul k3 hE1
  have q4 := Nat.mul_le_mul_right BU k4
  have q5 := Nat.mul_le_mul_right Y k5
  subst hM3
  nlinarith

@[expose] public noncomputable def pi36R (ctx : Section74Context n) (L : StaticData74 n)
    (j : Fin ctx.rounds) (u : Draws33 ctx) : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n :=
  fun s b ↦ pi36 ctx L ctx.Δ s (fun _ ↦ selected35 ctx L) (fun _ _ ↦ []) (fun _ _ _ ↦ []) j b u

public theorem sigma_le_piece36CallCount (ctx : Section74Context n) (L : StaticData74 n) (D j : ℕ)
    (p : Fin L.count) : ctx.σ ≤ piece36CallCount ctx L D j p := by
  unfold piece36CallCount
  have : ∑ _t : Fin ctx.σ, 1 ≤
      ∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then 4 + 3 * hBatchCount ctx L D j t p else 2) :=
    Finset.sum_le_sum fun t _ ↦ by split_ifs <;> omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

set_option maxHeartbeats 4000000 in

public theorem round36MachineCost_le_charge {point : Fin n → ℝ × ℝ} (K : RoundConsts74)
    {cgV cgP cgStar : ℕ} {T : ℕ → ℕ} (hT : K.T = T) (hc : 2 * cgP + 4000 ≤ cgStar)
    (hcV : cgV ≤ cgStar) (ctx : Section74Context n) (hσ : 22 ≤ ctx.σ) (L : StaticData74 n)
    (hv : L.Valid point ctx.Δ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L, Piece36Ok K ctx L u j p (D p)) :
    round36MachineCost cgV cgP T ctx L raw u j D ≤
      2 * round36Charge K cgStar ctx L raw u j (pi36R ctx L j u) := by
  subst hT
  set S := selected35 ctx L with hS
  set π := pi36R ctx L j u with hπ
  set l := lg31 n + 1 with hl
  set SΛ := ∑ p ∈ S, piece36LegCost ctx L ctx.Δ raw u j p π with hSΛ
  set SC := ∑ p ∈ S, piece36CallCount ctx L ctx.Δ j p * (n + 1) with hSC
  set SR := ∑ p ∈ S, piece36Runs ctx L ctx.Δ u j p π with hSR
  set Y := (ctx.σ + 1) * (n + 1) * (S.card + 1) with hY
  set BU := bdUpdates35 ctx L j with hBU
  set GF := geoFix35 K ctx L with hGF
  set d := (denseGroups L ctx.Δ).card with hd
  have hrec := round36MachineCost_reconcile cgV cgP K.T ctx L hv raw u j D

  have hconv : ∀ c : ℕ, ∑ p ∈ S, piece36Conv ctx L ctx.Δ c raw u j p π = c * l * (SΛ + SC) := by
    intro c
    rw [hSΛ, hSC, Finset.sum_congr rfl fun p _ ↦ piece36Conv_eq ctx L ctx.Δ c raw u j p π,
      ← Finset.mul_sum, ← Finset.sum_add_distrib]
  have eM : ∑ p ∈ S, (piece36Calls ctx L ctx.Δ u j p π
          (fun f I so ta ↦ conv33Charge (cgP + 3400) ctx L raw j p f I so ta) +
        piece36Extra cgP K.T ctx L u j p (D p).tr (D p).bdCost (D p).next) =
      (cgP + 3400) * l * (SΛ + SC) +
        ∑ p ∈ S, piece36Extra cgP K.T ctx L u j p (D p).tr (D p).bdCost (D p).next := by
    rw [Finset.sum_add_distrib, ← hconv]
    rfl

  have hE := Finset.sum_le_sum fun p hp ↦ piece36Extra_le K cgP K.T ctx L u j p (D p) (hD p hp) π
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
    smul_eq_mul] at hE
  have hgeo : ctx.σ * ∑ p ∈ S, geo33 K L p = GF := by
    rw [hGF]; unfold geoFix35 geo33; rfl
  have hbd : ∑ p ∈ S, ∑ s ∈ L.piece p ∩ L.bd,
      (boundaryInsertions ctx.graph (ctx.radius j) s univ).card = BU := by
    rw [hBU]; unfold bdUpdates35; rfl
  have hden := dense36_le K.T (cg := cgStar) (by omega) ctx L hv j S
  have hRΛ : SR ≤ SΛ := Finset.sum_le_sum fun p _ ↦ piece36Runs_le_legCost ctx L raw u j p π
  have hE1 : S.card * (ctx.σ * (n + 1)) ≤ SC := by
    calc S.card * (ctx.σ * (n + 1)) = ∑ _p ∈ S, ctx.σ * (n + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ SC := Finset.sum_le_sum fun p _ ↦
          Nat.mul_le_mul_right _ (sigma_le_piece36CallCount ctx L ctx.Δ j p)
  have hZ : S.card * ((cgP + 510) * ((ctx.σ + 1) * (n + 1))) ≤ (cgP + 510) * Y := by
    rw [hY]
    have : S.card ≤ S.card + 1 := Nat.le_succ _
    have := Nat.mul_le_mul_left ((cgP + 510) * ((ctx.σ + 1) * (n + 1))) this
    nlinarith

  have hGl := dr_cost_glue35 (kI := 13) (kH := 72 * n + 200) (l := lg31 n) (σ := ctx.σ)
    le_rfl le_rfl (round36_glue_le ctx L j) hv.count_le

  have hV0 := views33Charge_mono K.T hcV ctx raw j
  have hCA := sparseCache36_le_views K.T (cg := cgStar) (by omega) ctx hσ raw j

  have hch : round36Charge K cgStar ctx L raw u j π =
      cgStar * l * (SΛ + SC) + cgStar * l * (Y + BU) + (K.Qg + K.Ag + K.cU) * SΛ + GF +
        (views33Charge K.T cgStar ctx raw j +
          ctx.σ * d * denseOrdUnit36 K.T cgStar n ctx.Δ) := by
    unfold round36Charge views36Charge
    rw [hconv]
  have key := wrap36_arith (c := cgStar) (P := cgP) (l := l) (SΛ := SΛ) (SC := SC) (SR := SR)
    (E1 := S.card * (ctx.σ * (n + 1))) (Y := Y) (BU := BU) (GF := GF)
    (V := views33Charge K.T cgStar ctx raw j) (V0 := views33Charge K.T cgV ctx raw j)
    (CA := sparseCache36Cost K.T ctx)
    (D0 := ctx.σ * ∑ p ∈ S, denseOwned36 L ctx.Δ p * (144 * (L.piece p).card + 198) +
        (∑ p ∈ S, ∑ t : Fin ctx.σ, (cand36 ctx L j ((t : ℕ) + 1) p).card) *
          ordCost33 K.T n ctx.Δ)
    (D1 := ctx.σ * d * denseOrdUnit36 K.T cgStar n ctx.Δ) (Q := K.Qg + K.Ag)
    (G := K.Qg + K.Ag + K.cU)
    (Gl := ∑ p ∈ S, rdGlue31 L j p + (101 * L.count + 72 * n + 216))
    (SE := ∑ p ∈ S, piece36Extra cgP K.T ctx L u j p (D p).tr (D p).bdCost (D p).next)
    (M3 := (cgP + 3400) * l * (SΛ + SC))
    (Z := S.card * ((cgP + 510) * ((ctx.σ + 1) * (n + 1))))
    hc (by omega) (by omega) hRΛ hE1 hV0 hCA hden hZ ?_ ?_ rfl
  · have hrec2 : round36MachineCost cgV cgP K.T ctx L raw u j D ≤
        views33Charge K.T cgV ctx raw j + sparseCache36Cost K.T ctx +
          ((cgP + 3400) * l * (SΛ + SC) +
            ∑ p ∈ S, piece36Extra cgP K.T ctx L u j p (D p).tr (D p).bdCost (D p).next) +
          ∑ p ∈ S, rdGlue31 L j p + (101 * L.count + 72 * n + 216) := by
      refine hrec.trans (le_of_eq ?_)
      rw [← eM]
      rfl
    rw [hch]
    omega
  · rw [← hgeo, ← hbd]
    nlinarith [hE]
  · rw [hY]
    nlinarith [hGl]

end Wrap

section Concrete

variable {n : ℕ}

@[expose] public def cgStar36 (cgP : ℕ) : ℕ := 2 * cgP + 4000

public theorem cgStar36_ge (cgP : ℕ) : 2 * cgP + 4000 ≤ cgStar36 cgP := le_rfl

public theorem cgV33_le_cgStar36 (cgP : ℕ) : cgV33 ≤ cgStar36 cgP := by
  unfold cgStar36 cgV33
  omega

public theorem cgStar36_concrete : cgStar36 (c31Const 450 300) = 189000 := rfl

public theorem round36MachineCost_le_charge_concrete {point : Fin n → ℝ × ℝ} (cgP : ℕ)
    (C C1 ε : ℝ) (ctx : Section74Context n) (hσ : ctx.σ = 36) (L : StaticData74 n)
    (hv : L.Valid point ctx.Δ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (D : Fin L.count → Piece36Run ctx)
    (hD : ∀ p ∈ selected35 ctx L,
      Piece36Ok (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) ctx L u j p (D p)) :
    round36MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L raw u j D ≤
      2 * round36Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) ctx L
        raw u j (pi36R ctx L j u) :=
  round36MachineCost_le_charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000)
    (T := bfsSteps74 bs74CB) rfl (cgStar36_ge cgP) (cgV33_le_cgStar36 cgP) ctx (by omega) L hv
    raw u j D hD

end Concrete

section Loop

variable {n : ℕ}

@[expose] public noncomputable def loop36Charge (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) : ℕ :=
  ∑ j : Fin ctx.rounds,
    (if (j : ℕ) < ctx.activeRounds then round36Charge K cg ctx L t u j (pi36R ctx L j u) else 0)

@[expose] public noncomputable def loop36Cost (K : RoundConsts74) (cS cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx) : ℕ :=
  cg * (ctx.activeRounds + 1) + 2 * loop36Charge K cS ctx L t u

end Loop

public theorem rounds36_charged {cgP cg : ℕ} (hcg : c31Const 450 300 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) →
    ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m) →
    ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
      (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
      (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
      32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
      RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
      MemSpec rounds36 m fun k m' ↦
        Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
        FrameOn (loop31Writes n) m m' ∧
        k ≤ loop36Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg ctx L
          raw u := by
  intro hbfs hR n ctx L raw u j0 ans0 m h32 hj0 hans hΔ2 rs
  have hσ : ctx.σ = 36 := rs.static.sigma_eq
  have hv := rs.static.valid
  refine MemSpec.mono (rounds36_spec hcg h16 rep Cpos C1pos lin hbfs hR ctx L raw u j0 ans0 m h32
    hj0 hans hΔ2 rs) ?_
  rintro k m' ⟨hA, hS, hF, Ds, hDs, hk⟩
  refine ⟨hA, hS, hF, hk.trans ?_⟩
  have hsum : ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        round36MachineCost cgV33 cgP (bfsSteps74 bs74CB) ctx L raw u j (Ds j) else 0) ≤
      ∑ j : Fin ctx.rounds, 2 * (if (j : ℕ) < ctx.activeRounds then
        round36Charge (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) ctx L raw
          u j (pi36R ctx L j u) else 0) :=
    Finset.sum_le_sum fun j _ ↦ by
      split_ifs with h
      · exact round36MachineCost_le_charge_concrete cgP C C1 ε ctx hσ L hv raw u j (Ds j)
          (hDs j h)
      · exact le_rfl
  rw [← Finset.mul_sum] at hsum
  unfold loop36Cost loop36Charge
  omega

section Expect

variable {n : ℕ}

public theorem ledgerBound36_nonneg (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) {r : ℝ} (hr : 0 < r) : 0 ≤ ledgerBound36 K cg ctx L r := by
  have hA : 0 ≤ roundDetAffine36 K cg ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2)
      ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) := by
    unfold roundDetAffine36
    positivity
  have hH := one_le_largeFactor35 n
  have hD : 0 ≤ roundDetBound36 K cg ctx := by
    unfold roundDetBound36
    exact add_nonneg (mul_nonneg (by linarith) hA) (by positivity)
  have hT := roundTabBound33_nonneg K cg ctx.σ hn hr
  have hR := runsBound36_nonneg ctx.σ n ctx.Δ
  unfold ledgerBound36
  have h1 : 0 ≤ 5 * (ctx.Δ : ℝ) * (roundDetBound36 K cg ctx + roundTabBound33 K cg ctx.σ n r) :=
    mul_nonneg (by positivity) (add_nonneg hD hT)
  have h2 : 0 ≤ ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) := by
    positivity
  have h3 : 0 ≤ 5 * (round33Coef K cg n : ℝ) * runsBound36 ctx.σ n ctx.Δ :=
    mul_nonneg (by positivity) hR
  linarith

public theorem loop36Cost_expect_le (K : RoundConsts74) (cS cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hval : L.Valid ctx.point ctx.Δ)
    (hρ : ctx.Δ ^ 2 ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
        (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ (loop36Cost K cS cg ctx L t u : ℝ))) ≤
      ENNReal.ofReal (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) +
        2 * ledgerBound36 K cS ctx L ((ctx.Δ : ℝ) ^ 2)) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have h := ld36_ledger_le_rho K cS ctx L hn hΔ hB hval hρ (fun _ _ _ ↦ []) (fun _ _ _ _ ↦ [])
    (fun t u j ↦ round36Charge K cS ctx L t u j (pi36R ctx L j u)) (fun _ _ _ _ ↦ le_rfl)
  have X0 := ledgerBound36_nonneg K cS ctx L hn (r := (ctx.Δ : ℝ) ^ 2) (by positivity)
  have hY : tableExp n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n))
      (fun _ ↦ ((0 : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal 0 := by
    rw [tableExp_const]; simp
  have key := pd31_tableExp_affine_le n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n))
    (cg * (ctx.activeRounds + 1)) 2 0 (fun t u ↦ loop36Charge K cS ctx L t u) (fun _ ↦ 0) X0
    le_rfl h hY
  simp only [add_zero, Nat.cast_ofNat, mul_zero] at key
  exact key

end Expect

public theorem main36_ledger {cgP cg : ℕ} (hcg : c31Const 450 300 ≤ cgP) (h16 : 16 ≤ cg)
    {C C1 ε : ℝ} (rep : Q3ContractC C ε) (Cpos : 0 ≤ C) (C1pos : 0 < C1)
    (lin : CacheLinear C1 ε) :
    (BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) →
      ReadyAnsFrame74 (fun _ ctx m ↦ BfsReady74 ctx.point m) →
      ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
        (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
        (j0 : Fin ctx.rounds) (ans0 : ℕ) (m : Mem (wordWidth 96 n)),
        32 ≤ n → (j0 : ℕ) = 0 → ans0 < 2 ^ wordWidth 96 n → ctx.Δ ^ 2 ≤ n →
        RoundState36 (fun _ ctx m ↦ BfsReady74 ctx.point m) ctx L raw u j0 ans0 m →
        MemSpec rounds36 m fun k m' ↦
          Holds m' dir74Ans (answerAfter35 ctx L ans0 ctx.activeRounds) ∧ Static74 m' ctx L ∧
          FrameOn (loop31Writes n) m m' ∧
          k ≤ loop36Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg ctx
            L raw u) ∧
    (∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n), 0 < n → 1 ≤ ctx.Δ →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → L.Valid ctx.point ctx.Δ → ctx.Δ ^ 2 ≤ n →
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
          (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
          ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦
            (loop36Cost (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) cg ctx L
              t u : ℝ))) ≤
        ENNReal.ofReal (((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) +
          2 * ledgerBound36 (queryConsts74 (bfsSteps74 bs74CB) C C1 ε n 1000) (cgStar36 cgP) ctx L
            ((ctx.Δ : ℝ) ^ 2))) :=
  ⟨rounds36_charged hcg h16 rep Cpos C1pos lin, fun ctx L hn hΔ hB hval hρ ↦
    loop36Cost_expect_le _ _ cg ctx L hn hΔ hB hval hρ⟩

end BeyondImp036Wrap

#print axioms BeyondImp036Wrap.sparseCache36_le_views
#print axioms BeyondImp036Wrap.type36Runs_pos
#print axioms BeyondImp036Wrap.type36Runs_zero
#print axioms BeyondImp036Wrap.piece36Runs_split
#print axioms BeyondImp036Wrap.piece36Runs_le_legCost
#print axioms BeyondImp036Wrap.w36_o3
#print axioms BeyondImp036Wrap.w36_q
#print axioms BeyondImp036Wrap.w36_cum
#print axioms BeyondImp036Wrap.w36_export
#print axioms BeyondImp036Wrap.w36_o13
#print axioms BeyondImp036Wrap.w36_next
#print axioms BeyondImp036Wrap.round36TypeExtra_le
#print axioms BeyondImp036Wrap.piece36Extra_le
#print axioms BeyondImp036Wrap.sum_denseOwned36_le
#print axioms BeyondImp036Wrap.sum_cand36_le
#print axioms BeyondImp036Wrap.dense36_le
#print axioms BeyondImp036Wrap.wrap36_arith
#print axioms BeyondImp036Wrap.sigma_le_piece36CallCount
#print axioms BeyondImp036Wrap.round36MachineCost_le_charge
#print axioms BeyondImp036Wrap.cgStar36_ge
#print axioms BeyondImp036Wrap.cgV33_le_cgStar36
#print axioms BeyondImp036Wrap.cgStar36_concrete
#print axioms BeyondImp036Wrap.round36MachineCost_le_charge_concrete
#print axioms BeyondImp036Wrap.rounds36_charged
#print axioms BeyondImp036Wrap.ledgerBound36_nonneg
#print axioms BeyondImp036Wrap.loop36Cost_expect_le
#print axioms BeyondImp036Wrap.main36_ledger
