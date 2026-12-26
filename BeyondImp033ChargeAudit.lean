module

public import BeyondImp033SpecAudit
public import Imp12RoundBudgetAudit
public import Round74TypeAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Charge

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Prev BeyondImp033Layout BeyondImp033Q5 BeyondImp033Conv

section Schedule

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
  (j : Fin ctx.rounds) (p : Fin L.count)

public theorem type33Calls_mono (t : Fin ctx.σ)
    {c c' : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ}
    (h : ∀ f I so ta, c f I so ta ≤ c' f I so ta) :
    type33Calls ctx L u j p t c ≤ type33Calls ctx L u j p t c' := by
  unfold type33Calls
  split_ifs
  · exact add_le_add (h _ _ _ _) (add_le_add (add_le_add (add_le_add (add_le_add (h _ _ _ _)
      (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _))
  · exact add_le_add (h _ _ _ _) (h _ _ _ _)

public theorem piece33Calls_mono
    {c c' : RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ}
    (h : ∀ f I so ta, c f I so ta ≤ c' f I so ta) :
    piece33Calls ctx L u j p c ≤ piece33Calls ctx L u j p c' := by
  unfold piece33Calls
  exact add_le_add (Finset.sum_le_sum fun t _ ↦ type33Calls_mono ctx L u j p t h) (h _ _ _ _)

public theorem type33Calls_const (t : Fin ctx.σ) (a : ℕ) :
    type33Calls ctx L u j p t (fun _ _ _ _ ↦ a) = type33CallCount t * a := by
  unfold type33Calls type33CallCount
  split_ifs <;> ring

public theorem piece33Calls_const (a : ℕ) :
    piece33Calls ctx L u j p (fun _ _ _ _ ↦ a) = piece33CallCount ctx.σ * a := by
  unfold piece33Calls piece33CallCount
  simp only [type33Calls_const, ← Finset.sum_mul]
  ring

public theorem sum_type33CallCount (k : ℕ) :
    ∑ t : Fin (k + 1), type33CallCount t = 6 * k + 2 := by
  induction k with
  | zero => simp [type33CallCount]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc]
    rw [ih]
    simp only [Fin.val_last, type33CallCount]
    split_ifs <;> omega

public theorem piece33CallCount_eq {σ : ℕ} (h : 0 < σ) : piece33CallCount σ = 6 * σ - 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, σ = k + 1 := ⟨σ - 1, by omega⟩
  unfold piece33CallCount
  rw [sum_type33CallCount]
  omega

@[expose] public noncomputable def type33Runs (t : Fin ctx.σ) : ℕ :=
  type33Calls ctx L u j p t (fun f I so ta ↦
    ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v)

public theorem piece33Runs_eq :
    piece33Runs ctx L u j p = ∑ t : Fin ctx.σ, type33Runs ctx L u j p t +
      (∑ v ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (prevOrder33 ctx u j) v +
        ∑ v ∈ L.piece p ∩ L.bd,
          ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) v) := rfl

public theorem runs_le_legPieceCost33 (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (f : RoundRowFamily) (I : Finset (Fin n)) (so ta : Fin n ≃ Fin n) :
    ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v ≤
      legPieceCost33 ctx L raw j p f I so ta := by
  unfold legPieceCost33
  omega

public theorem type33Runs_le (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (t : Fin ctx.σ) :
    type33Runs ctx L u j p t ≤
      type33Calls ctx L u j p t (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) :=
  type33Calls_mono ctx L u j p t fun f I so ta ↦ runs_le_legPieceCost33 ctx L j p raw f I so ta

public theorem piece33Runs_le_legCost (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    piece33Runs ctx L u j p ≤ piece33LegCost ctx L raw u j p :=
  piece33Calls_mono ctx L u j p fun f I so ta ↦ runs_le_legPieceCost33 ctx L j p raw f I so ta

public theorem piece33LegCost_eq (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    piece33LegCost ctx L raw u j p =
      piece33CallCount ctx.σ * (pieceGround74 ctx L p).card +
        piece33Calls ctx L u j p (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
        piece33Runs ctx L u j p +
        piece33Calls ctx L u j p (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j p f v) := by
  have ht : ∀ t : Fin ctx.σ,
      type33Calls ctx L u j p t (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) =
        type33CallCount t * (pieceGround74 ctx L p).card +
          type33Calls ctx L u j p t (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
          type33Runs ctx L u j p t +
          type33Calls ctx L u j p t
            (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j p f v) := by
    intro t
    unfold type33Runs type33Calls legPieceCost33 type33CallCount
    split_ifs <;> ring
  unfold piece33LegCost piece33Runs piece33Calls piece33CallCount
  simp only [ht, Finset.sum_add_distrib, ← Finset.sum_mul]
  unfold legPieceCost33 type33Runs
  ring

end Schedule

section Lengths

variable {n : ℕ}

public theorem len_zero_of_empty {ord : Fin n ≃ Fin n} {R : Finset (Fin n)} {X : Set (Fin n)}
    {row : List (ℕ × ℕ)} (h : RunsOk31 ord R X row) (hX : X = ∅) : row.length = 0 := by
  rw [(runsOk33_empty_iff h).mpr hX]
  rfl

variable {K : RoundConsts74} {ctx : Section74Context n} {L : StaticData74 n} {u : Draws33 ctx}
  {j : Fin ctx.rounds} {p : Fin L.count} {t : Fin ctx.σ} {r : Type33Run n}

public theorem rf1 (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length ≤ type33Runs ctx L u j p t := by
  have e : ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p, (r.o3 v).length =
      ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) p,
        ch31Runs ctx L j p .previousFull (ordS33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (hr.o3 v hv)
  rw [e]
  unfold type33Runs type33Calls
  exact Nat.le_add_right_of_le (Nat.le_add_left _ _)

public theorem routeSet_sub (c : RouteClass33) :
    routeSet33 ctx L j ((t : ℕ) + 1) p c ⊆ L.piece p \ L.bd := by
  intro v hv
  have := (mem_routeSet33 ctx L j ((t : ℕ) + 1) p).mp hv
  exact Finset.mem_sdiff.mpr ⟨this.1, this.2.1⟩

public theorem rf2 (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length ≤ type33Runs ctx L u j p t := by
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
    simp only [type33Runs, type33Calls, ite_eq_left h0]
    omega
  · have e : ∑ v ∈ L.piece p \ L.bd, (r.q.out v).length =
        ∑ v ∈ L.piece p \ L.bd,
          ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v :=
      Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (rows v hv)
    rw [e]
    simp only [type33Runs, type33Calls, ite_eq_right h0]
    omega

public theorem rf3 (hr : r.Ok K ctx L u j p t) (h0 : 0 < (t : ℕ)) :
    ∑ v ∈ L.piece p \ L.bd, ((r.oHA v).length + (r.oHB v).length) ≤
      type33Runs ctx L u j p t := by
  classical
  have hzero : ∀ v ∈ L.piece p \ L.bd, v ∉ routeSet33 ctx L j ((t : ℕ) + 1) p .h →
      (r.oHA v).length + (r.oHB v).length = 0 := by
    intro v hv hn
    obtain ⟨a, b, -⟩ := (hr.route_off h0 v (Finset.mem_sdiff.mp hv).1).2.2 hn
    rw [a, b]
    rfl
  have e1 := (Finset.sum_subset (routeSet_sub (ctx := ctx) (L := L) (j := j) (t := t) (p := p) .h)
    hzero).symm
  have eA : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (r.oHA v).length =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
        ch31Runs ctx L j p (.cumulative ((t : ℕ) + 1 - 1)) (ordH33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (hr.oHA h0 v hv)
  have eB : ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h, (r.oHB v).length =
      ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) p .h,
        ch31Runs ctx L j p (.typed ((t : ℕ) + 1)) (ordH33 ctx u j t) v :=
    Finset.sum_congr rfl fun v hv => ch31_length_eq ctx L j p _ _ v (hr.oHB h0 v hv)
  rw [e1, Finset.sum_add_distrib, eA, eB]
  simp only [type33Runs, type33Calls, ite_eq_left h0]
  omega

public theorem rf4 (hr : r.Ok K ctx L u j p t) :
    ∑ v ∈ L.piece p \ L.bd, (r.cum v).length ≤ type33Runs ctx L u j p t := by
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
    simp only [type33Runs, type33Calls, ite_eq_left h0]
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
    simp only [type33Runs, type33Calls, ite_eq_right h0]
    omega

public theorem rf5 (o13 : Fin n → List (ℕ × ℕ))
    (h13 : ∀ s ∈ L.piece p ∩ L.bd, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s)) :
    ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length ≤ piece33Runs ctx L u j p := by
  have e : ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length = ∑ s ∈ L.piece p ∩ L.bd,
      ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) s :=
    Finset.sum_congr rfl fun s hs => ch31_length_eq ctx L j p _ _ s (h13 s hs)
  rw [e, piece33Runs_eq]
  omega

public theorem rf6 (tr : Fin ctx.σ → Type33Run n) (hok : ∀ t, (tr t).Ok K ctx L u j p t)
    (next : Fin n → List (ℕ × ℕ))
    (hint : ∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v)
    (hnx : ∀ v ∈ L.piece p, RunsOk31 (ordC33 ctx u j (lastType ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v)) :
    ∑ v ∈ L.piece p, (next v).length ≤ piece33Runs ctx L u j p +
      ∑ s ∈ L.piece p ∩ L.bd,
        (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
  classical
  have hsplit : ∑ v ∈ L.piece p, (next v).length =
      ∑ v ∈ L.piece p \ L.bd, (next v).length + ∑ v ∈ L.piece p ∩ L.bd, (next v).length := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hI : ∑ v ∈ L.piece p \ L.bd, (next v).length ≤
      type33Runs ctx L u j p (lastType ctx) := by
    rw [Finset.sum_congr rfl fun v hv => by rw [hint v hv]]
    exact rf4 (hok (lastType ctx))
  have hB : ∑ s ∈ L.piece p ∩ L.bd, (next s).length ≤
      ∑ s ∈ L.piece p ∩ L.bd, ch31Runs ctx L j p .previousFull (ordC33 ctx u j (lastType ctx)) s +
        ∑ s ∈ L.piece p ∩ L.bd,
          (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    rw [ch31_length_eq ctx L j p _ _ s (hnx s (Finset.inter_subset_left hs))]
    exact ch31Runs_boundary ctx L j p _ s
  have hlast : type33Runs ctx L u j p (lastType ctx) ≤
      ∑ t : Fin ctx.σ, type33Runs ctx L u j p t :=
    Finset.single_le_sum (f := fun t => type33Runs ctx L u j p t) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  rw [hsplit, piece33Runs_eq]
  omega

end Lengths

section Match

variable {n : ℕ}

public theorem ch33_sum_pieces_le (L : StaticData74 n) (Ps : Finset (Fin L.count))
    (I : Fin L.count → Finset (Fin n)) (hI : ∀ P ∈ Ps, I P ⊆ L.piece P) (S : Finset (Fin n))
    (hS : ∀ P ∈ Ps, I P ⊆ S) (g : Fin n → ℕ) :
    ∑ P ∈ Ps, ∑ v ∈ I P, g v ≤ ∑ v ∈ S, g v := by
  classical
  have hdisj : (Ps : Set (Fin L.count)).PairwiseDisjoint I := by
    intro a ha b hb hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((L.mem_piece.mp (hI a (Finset.mem_coe.mp ha) hxa)).symm.trans
      (L.mem_piece.mp (hI b (Finset.mem_coe.mp hb) hxb)))
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr hS)

public theorem ch33_runs_pieces_le (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    (Ps : Finset (Fin L.count)) (I : Fin L.count → Finset (Fin n))
    (hI : ∀ P ∈ Ps, I P ⊆ L.piece P) (S : Finset (Fin n)) (hS : ∀ P ∈ Ps, I P ⊆ S)
    (f : RoundRowFamily) (ord : Fin n ≃ Fin n) :
    ∑ P ∈ Ps, ∑ v ∈ I P, ch31Runs ctx L j P f ord v ≤ ∑ v ∈ S, globalRuns33 ctx j f ord v :=
  (Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun v _ =>
    ch31Runs_le_globalRuns33 ctx L j P f ord v).trans
    (ch33_sum_pieces_le L Ps I hI S hS _)

public theorem ch33_sum_typed_le (ctx : Section74Context n) (L : StaticData74 n)
    (P : Fin L.count) (g : Fin n → ℕ) :
    ∑ t : Fin ctx.σ, ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) P, g v ≤ ∑ v ∈ L.piece P, g v := by
  classical
  have hdisj : ((univ : Finset (Fin ctx.σ)) : Set (Fin ctx.σ)).PairwiseDisjoint
      (fun t => typedMembers33 ctx L ((t : ℕ) + 1) P) := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [typedMembers33, Finset.mem_filter] at hxa hxb
    exact hab (Fin.ext (by omega))
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_le_sum_of_subset ?_
  intro v hv
  obtain ⟨t, -, hv⟩ := Finset.mem_biUnion.mp hv
  exact (Finset.mem_filter.mp hv).1

public theorem ch33_sum_prev_le (ctx : Section74Context n) (c : Fin ctx.σ → ℕ) :
    ∑ t : Fin ctx.σ, (if 0 < (t : ℕ) then c (prevType31 t) else 0) + c (lastType ctx) ≤
      ∑ t : Fin ctx.σ, c t := by
  classical
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn (prevType31 (σ := ctx.σ))
      ↑(univ.filter fun t : Fin ctx.σ => 0 < (t : ℕ)) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    have := congrArg Fin.val hab
    simp only [prevType31] at this
    exact Fin.ext (by omega)
  have e := Finset.sum_image (f := c) hinj
  rw [← e]
  have hnot : lastType ctx ∉ (univ.filter fun t : Fin ctx.σ => 0 < (t : ℕ)).image prevType31 := by
    intro h
    obtain ⟨t, ht, e'⟩ := Finset.mem_image.mp h
    have ht' := (Finset.mem_filter.mp ht).2
    have := congrArg Fin.val e'
    simp only [prevType31, lastType] at this
    have := t.isLt
    omega
  rw [add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

public theorem p2_target_le (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ P ∈ largePieces74 ctx L, ∑ v ∈ L.piece P ∩ L.bd,
        ch31Runs ctx L j P .previousFull (ordC33 ctx u j (lastType ctx)) v ≤
      runsCumulative33 ctx j u (lastType ctx) + bdUpdates31 ctx L j := by
  classical
  set ord := ordC33 ctx u j (lastType ctx) with hord
  have hπ : ((List.finRange n).map ord.symm).Nodup :=
    (List.nodup_finRange n).map ord.symm.injective
  have hdisj : ((largePieces74 ctx L : Finset (Fin L.count)) : Set (Fin L.count)).PairwiseDisjoint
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
  have key := sum_piece_localRuns_insert_le (largePieces74 ctx L)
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
  unfold totalRuns runsCumulative33 bdUpdates31 globalRuns33
  rw [hσ]
  exact le_refl _

@[expose] public noncomputable def src33A (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (t : Fin ctx.σ) : ℕ :=
  ∑ P ∈ largePieces74 ctx L, ∑ v ∈ typedMembers33 ctx L ((t : ℕ) + 1) P,
    ch31Runs ctx L j P .previousFull (prevOrder33 ctx u j) v

public theorem src33A_sum_le (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ t : Fin ctx.σ, src33A ctx L u j t ≤ runsInitial33 ctx j u := by
  unfold src33A
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun P _ => ch33_sum_typed_le ctx L P _).trans ?_
  exact ch33_runs_pieces_le ctx L j (largePieces74 ctx L) (fun P => L.piece P)
    (fun _ _ => Finset.Subset.refl _) univ (fun _ _ => Finset.subset_univ _) .previousFull
    (prevOrder33 ctx u j)

public theorem type_runs_le (ctx : Section74Context n) (L : StaticData74 n) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (t : Fin ctx.σ) :
    ∑ P ∈ largePieces74 ctx L, type33Calls ctx L u j P t (fun f I so ta ↦
        ∑ v ∈ I, ch31Runs ctx L j P f so v + ∑ v ∈ I, ch31Runs ctx L j P f ta v) ≤
      src33A ctx L u j t + 3 * runsSearch33 ctx j u t + 3 * runsCumulative33 ctx j u t +
        3 * runsAux33 ctx j u t +
        2 * (if 0 < (t : ℕ) then runsCumulative33 ctx j u (prevType31 t) else 0) := by
  classical
  set Ps := largePieces74 ctx L with hPs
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
    have B := add_le_add (add_le_add (le_refl (src33A ctx L u j t)) h1)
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
    have B := add_le_add (add_le_add (le_refl (src33A ctx L u j t)) h1)
      (add_le_add (hS _ subI) hD)
    refine le_trans B ?_
    omega

public theorem piece33Runs_sum_le (ctx : Section74Context n) (L : StaticData74 n)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    ∑ P ∈ largePieces74 ctx L, piece33Runs ctx L u j P ≤
      5 * runs33 ctx j u + bdUpdates31 ctx L j := by
  classical
  have hP2s : ∑ P ∈ largePieces74 ctx L, ∑ v ∈ L.piece P ∩ L.bd,
      ch31Runs ctx L j P .previousFull (prevOrder33 ctx u j) v ≤ runsInitial33 ctx j u :=
    ch33_runs_pieces_le ctx L j (largePieces74 ctx L) (fun P => L.piece P ∩ L.bd)
      (fun _ _ => Finset.inter_subset_left) univ (fun _ _ => Finset.subset_univ _) .previousFull
      (prevOrder33 ctx u j)
  have hP2t := p2_target_le ctx L u j
  have hA := src33A_sum_le ctx L u j
  have hprev := ch33_sum_prev_le ctx (fun t => runsCumulative33 ctx j u t)
  have hT := Finset.sum_le_sum (s := (univ : Finset (Fin ctx.σ)))
    fun t _ => type_runs_le ctx L u j t
  simp only [piece33Runs, piece33Calls, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine le_trans (add_le_add hT (add_le_add hP2s hP2t)) ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold runs33
  simp only [Finset.sum_add_distrib]
  omega

end Match

section Adequacy

variable {n : ℕ}

@[expose] public noncomputable def geo33 (K : RoundConsts74) (L : StaticData74 n) (p : Fin L.count) : ℕ :=
  (25 * K.Qg + 7000 + K.cU) * (L.piece p).card + L.pieceGrpCount p * K.Kg + K.c5

public theorem type33Cost_le (K : RoundConsts74) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (t : Fin ctx.σ) (r : Type33Run n)
    (hok : r.Ok K ctx L u j p t) :
    type33Cost cgP ctx L raw u j p t r ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + cgP) *
          type33Calls ctx L u j p t (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) +
        cgP * (lg31 n + 1) * (type33CallCount t * (n + 1)) + geo33 K L p := by
  have hq := hok.q5.cost_le
  have ht := hok.q5.targets_le
  have h1 := rf1 hok
  have h2 := rf2 hok
  have h4 := rf4 hok
  have hTL := type33Runs_le ctx L u j p raw t
  have hcard : (L.piece p \ L.bd).card ≤ (L.piece p).card := card_le_card sdiff_subset
  have hU : (if 0 < (t : ℕ) then ∑ v ∈ L.piece p \ L.bd, r.unionCost v else 0) ≤
      K.cU * type33Runs ctx L u j p t + K.cU * (L.piece p).card := by
    split_ifs with h0
    · have h3 := rf3 hok h0
      calc ∑ v ∈ L.piece p \ L.bd, r.unionCost v
          ≤ ∑ v ∈ L.piece p \ L.bd, K.cU * ((r.oHA v).length + (r.oHB v).length + 1) :=
            sum_le_sum (hok.union_le h0)
        _ = K.cU * (∑ v ∈ L.piece p \ L.bd, ((r.oHA v).length + (r.oHB v).length) +
              (L.piece p \ L.bd).card) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.card_eq_sum_ones]
        _ ≤ K.cU * (type33Runs ctx L u j p t + (L.piece p).card) :=
            Nat.mul_le_mul_left _ (add_le_add h3 hcard)
        _ = _ := Nat.mul_add _ _ _
    · exact Nat.zero_le _
  have m1 := Nat.mul_le_mul_left K.Qg h2
  have m1' := Nat.mul_le_mul_left K.Qg ht
  have m2 := Nat.mul_le_mul_left K.Ag h1
  have m4 := Nat.mul_le_mul_left cgP h4
  have mT := Nat.mul_le_mul_left (K.Qg + K.Ag + K.cU + cgP) hTL
  have e := type33Calls_conv33Charge cgP ctx L raw u j p t
  unfold type33Cost geo33
  rw [e]
  linarith

public theorem piece33Cost_le (K : RoundConsts74) (cgP : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (p : Fin L.count) (tr : Fin ctx.σ → Type33Run n)
    (o13 : Fin n → List (ℕ × ℕ)) (bdCost : Fin n → ℕ) (next : Fin n → List (ℕ × ℕ)) (kP : ℕ)
    (hok : ∀ t, (tr t).Ok K ctx L u j p t)
    (h13 : ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 s))
    (hbd : ∀ s ∈ L.piece p ∩ L.bd, bdCost s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (o13 s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hint : ∀ v ∈ L.piece p \ L.bd, next v = (tr (lastType ctx)).cum v)
    (hnx : ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next v))
    (hkP : kP ≤ ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr t) +
        conv33Charge cgP ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next v).length)) :
    kP ≤ (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 2 * cgP + 220) *
          piece33LegCost ctx L raw u j p +
        cgP * (lg31 n + 1) * (piece33CallCount ctx.σ * (n + 1)) +
        (cgP + 570 * (lg31 n + 1) + 76) *
          ∑ s ∈ L.piece p ∩ L.bd, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
        (cgP + 510) * ((ctx.σ + 1) * (n + 1)) + ctx.σ * geo33 K L p := by
  set a := cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + cgP with ha
  set TL : Fin ctx.σ → ℕ := fun t ↦
    type33Calls ctx L u j p t (fun f I so ta ↦ legPieceCost33 ctx L raw j p f I so ta) with hTL
  set P2L := legPieceCost33 ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
    (ordC33 ctx u j (lastType ctx)) with hP2L
  set Λ := piece33LegCost ctx L raw u j p with hΛdef
  set G := geo33 K L p with hG
  set IW := ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card with hIW
  set BD := ∑ s ∈ L.piece p ∩ L.bd,
    (boundaryInsertions ctx.graph (ctx.radius j) s univ).card with hBD
  set CNT := ∑ t : Fin ctx.σ, type33CallCount t with hCNT
  have hΛ : Λ = ∑ t, TL t + P2L := rfl
  have hCC : piece33CallCount ctx.σ = CNT + 1 := rfl
  have hT : ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr t) ≤
      a * ∑ t, TL t + cgP * (lg31 n + 1) * (CNT * (n + 1)) + ctx.σ * G := by
    calc ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr t)
        ≤ ∑ t : Fin ctx.σ, (a * TL t + cgP * (lg31 n + 1) * (type33CallCount t * (n + 1)) + G) :=
          sum_le_sum fun t _ ↦ type33Cost_le K cgP ctx L raw u j p t (tr t) (hok t)
      _ = a * ∑ t, TL t + cgP * (lg31 n + 1) * (CNT * (n + 1)) + ctx.σ * G := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hP2 : conv33Charge cgP ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
      (ordC33 ctx u j (lastType ctx)) = cgP * (lg31 n + 1) * (P2L + n + 1) := rfl
  have hB : ∑ s ∈ L.piece p ∩ L.bd, bdCost s ≤
      76 * BD + 220 * ∑ s ∈ L.piece p ∩ L.bd, (o13 s).length + 570 * (IW * (lg31 n + 1)) +
        510 * (L.piece p ∩ L.bd).card := by
    calc ∑ s ∈ L.piece p ∩ L.bd, bdCost s
        ≤ ∑ s ∈ L.piece p ∩ L.bd, (76 * (boundaryInsertions ctx.graph (ctx.radius j) s
            Finset.univ).card + 220 * (o13 s).length +
            570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
              (Nat.clog 2 (n + 2) + 1)) + 510) := sum_le_sum hbd
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const,
            smul_eq_mul]
          ring
  have hIB : IW ≤ BD := sum_le_sum fun s _ ↦
    boundaryInsertions_card_le_univ ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)
  have hR : piece33Runs ctx L u j p ≤ Λ := piece33Runs_le_legCost ctx L u j p raw
  have h5 := rf5 o13 h13
  have h6 := rf6 tr hok next hint hnx
  have hbdn : (L.piece p ∩ L.bd).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  have hX : n ≤ (ctx.σ + 1) * (n + 1) :=
    calc n ≤ 1 * (n + 1) := by omega
      _ ≤ (ctx.σ + 1) * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have M1 : a * ∑ t, TL t + cgP * (lg31 n + 1) * P2L + 220 * Λ + cgP * Λ ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 2 * cgP + 220) * Λ := by
    rw [hΛ, ha]
    linarith [Nat.zero_le ((K.Qg + K.Ag + K.cU) * P2L), Nat.zero_le (cgP * P2L)]
  have M2 := Nat.mul_le_mul_left 220 (h5.trans hR)
  have M3 : cgP * ∑ v ∈ L.piece p, (next v).length ≤ cgP * Λ + cgP * BD := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (h6.trans (add_le_add hR hIB))
  have M4 : 570 * (IW * (lg31 n + 1)) ≤ 570 * (lg31 n + 1) * BD := by
    rw [mul_comm IW, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hIB
  have M5 := Nat.mul_le_mul_left 510 (hbdn.trans hX)
  have M6 : cgP * (lg31 n + 1) * (CNT * (n + 1)) + cgP * (lg31 n + 1) * (n + 1) =
      cgP * (lg31 n + 1) * (piece33CallCount ctx.σ * (n + 1)) := by
    rw [hCC]; ring
  rw [hP2] at hkP
  linarith

public theorem views33Charge_mono (T : ℕ → ℕ) {cg cg' : ℕ} (h : cg ≤ cg')
    (ctx : Section74Context n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (j : Fin ctx.rounds) : views33Charge T cg ctx raw j ≤ views33Charge T cg' ctx raw j := by
  unfold views33Charge repCharge31
  gcongr

public theorem adequate33_arith {cg cgP cgD Q ℓ N CC n X SkP SΛ BU GF kV V kD : ℕ}
    (hcgL : 3 * cgP + 220 ≤ cg) (hcgB : cgP + 646 ≤ cg) (hcgD : cgP + cgD + 510 ≤ cg)
    (hP : SkP ≤ (cgP * (ℓ + 1) + Q + 2 * cgP + 220) * SΛ + N * (cgP * (ℓ + 1) * (CC * (n + 1))) +
      (cgP + 570 * (ℓ + 1) + 76) * BU + N * ((cgP + 510) * X) + GF)
    (hV : kV ≤ V) (hkD : kD ≤ cgD * ((ℓ + 1) * (X * (N + 1)))) :
    kV + SkP + kD ≤
      cg * (ℓ + 1) * (X * (N + 1) + BU + N * (CC * (n + 1))) + GF + (cg * (ℓ + 1) + Q) * SΛ +
        V := by
  have F1 : cgP * (ℓ + 1) + 2 * cgP + 220 ≤ cg * (ℓ + 1) := by
    have := Nat.mul_le_mul_right (ℓ + 1) hcgL
    nlinarith
  have F2 : cgP + 570 * (ℓ + 1) + 76 ≤ cg * (ℓ + 1) := by
    have := Nat.mul_le_mul_right (ℓ + 1) hcgB
    nlinarith
  have F3 : cgP * (CC * (n + 1)) ≤ cg * (CC * (n + 1)) := Nat.mul_le_mul_right _ (by omega)
  have F4 : N * ((cgP + 510) * X) + kD ≤ cg * (ℓ + 1) * (X * (N + 1)) := by
    have h0 : N * X ≤ (ℓ + 1) * (X * (N + 1)) :=
      calc N * X ≤ 1 * (X * (N + 1)) := by
            rw [one_mul, mul_comm X]; exact Nat.mul_le_mul_right _ (Nat.le_succ N)
        _ ≤ (ℓ + 1) * (X * (N + 1)) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have h1 : N * ((cgP + 510) * X) ≤ (cgP + 510) * ((ℓ + 1) * (X * (N + 1))) :=
      calc N * ((cgP + 510) * X) = (cgP + 510) * (N * X) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h0
    have hc : cgP + 510 + cgD ≤ cg := (Nat.add_right_comm cgP 510 cgD).trans_le hcgD
    have h2 : (cgP + 510) * ((ℓ + 1) * (X * (N + 1))) + cgD * ((ℓ + 1) * (X * (N + 1))) ≤
        cg * (ℓ + 1) * (X * (N + 1)) :=
      calc (cgP + 510) * ((ℓ + 1) * (X * (N + 1))) + cgD * ((ℓ + 1) * (X * (N + 1)))
          = (cgP + 510 + cgD) * ((ℓ + 1) * (X * (N + 1))) := (Nat.add_mul _ _ _).symm
        _ ≤ cg * ((ℓ + 1) * (X * (N + 1))) := Nat.mul_le_mul_right _ hc
        _ = cg * (ℓ + 1) * (X * (N + 1)) := by ring
    linarith
  have E1 := Nat.mul_le_mul_right SΛ F1
  have E2 := Nat.mul_le_mul_right BU F2
  have E3 := Nat.mul_le_mul_left (N * (ℓ + 1)) F3
  nlinarith

public theorem round33Charge_adequate (K : RoundConsts74) {cg cgP cgV cgD : ℕ}
    (hcgL : 3 * cgP + 220 ≤ cg) (hcgB : cgP + 646 ≤ cg) (hcgD : cgP + cgD + 510 ≤ cg)
    (hcgV : cgV ≤ cg) (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type33Run n)
    (o13 : Fin L.count → Fin n → List (ℕ × ℕ)) (bdCost : Fin L.count → Fin n → ℕ)
    (next : Fin L.count → Fin n → List (ℕ × ℕ)) (kP : Fin L.count → ℕ) (kV kD : ℕ)
    (hok : ∀ p ∈ largePieces74 ctx L, ∀ t, (tr p t).Ok K ctx L u j p t)
    (h13 : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 p s))
    (hbd : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd, bdCost p s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (o13 p s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hint : ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p \ L.bd,
      next p v = (tr p (lastType ctx)).cum v)
    (hnx : ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next p v))
    (hkP : ∀ p ∈ largePieces74 ctx L,
      kP p ≤ ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr p t) +
        conv33Charge cgP ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost p s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next p v).length))
    (hkV : kV ≤ views33Charge K.T cgV ctx raw j)
    (hkD : kD ≤ cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)))) :
    kV + ∑ p ∈ largePieces74 ctx L, kP p + kD ≤ round33Charge K cg ctx L raw u j := by
  have hP : ∑ p ∈ largePieces74 ctx L, kP p ≤
      (cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 2 * cgP + 220) *
          ∑ p ∈ largePieces74 ctx L, piece33LegCost ctx L raw u j p +
        (largePieces74 ctx L).card *
          (cgP * (lg31 n + 1) * (piece33CallCount ctx.σ * (n + 1))) +
        (cgP + 570 * (lg31 n + 1) + 76) * bdUpdates31 ctx L j +
        (largePieces74 ctx L).card * ((cgP + 510) * ((ctx.σ + 1) * (n + 1))) +
        geoFix31 K ctx L := by
    calc ∑ p ∈ largePieces74 ctx L, kP p
        ≤ ∑ p ∈ largePieces74 ctx L,
            ((cgP * (lg31 n + 1) + (K.Qg + K.Ag + K.cU) + 2 * cgP + 220) *
                piece33LegCost ctx L raw u j p +
              cgP * (lg31 n + 1) * (piece33CallCount ctx.σ * (n + 1)) +
              (cgP + 570 * (lg31 n + 1) + 76) * ∑ s ∈ L.piece p ∩ L.bd,
                (boundaryInsertions ctx.graph (ctx.radius j) s univ).card +
              (cgP + 510) * ((ctx.σ + 1) * (n + 1)) + ctx.σ * geo33 K L p) :=
          sum_le_sum fun p hp ↦ piece33Cost_le K cgP ctx L raw u j p (tr p) (o13 p) (bdCost p)
            (next p) (kP p) (hok p hp) (h13 p hp) (hbd p hp) (hint p hp) (hnx p hp) (hkP p hp)
      _ = _ := by
          unfold bdUpdates31 geoFix31 geo33
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
          ring
  have hV := hkV.trans (views33Charge_mono K.T hcgV ctx raw j)
  rw [round33Charge_eq]
  unfold round33Det round33Coef
  exact adequate33_arith hcgL hcgB hcgD hP hV hkD

public theorem adequate33_consts {cg cgP cgD : ℕ} (h : 3 * cgP + cgD + 646 ≤ cg) :
    3 * cgP + 220 ≤ cg ∧ cgP + 646 ≤ cg ∧ cgP + cgD + 510 ≤ cg := by
  omega

public theorem round33Charge_adequate' (K : RoundConsts74) {cg cgP cgV cgD : ℕ}
    (hcg : 3 * cgP + cgD + 646 ≤ cg) (hcgV : cgV ≤ cg) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) (tr : Fin L.count → Fin ctx.σ → Type33Run n)
    (o13 : Fin L.count → Fin n → List (ℕ × ℕ)) (bdCost : Fin L.count → Fin n → ℕ)
    (next : Fin L.count → Fin n → List (ℕ × ℕ)) (kP : Fin L.count → ℕ) (kV kD : ℕ)
    (hok : ∀ p ∈ largePieces74 ctx L, ∀ t, (tr p t).Ok K ctx L u j p t)
    (h13 : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p .previousFull s) (o13 p s))
    (hbd : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p ∩ L.bd, bdCost p s ≤
      76 * (boundaryInsertions ctx.graph (ctx.radius j) s Finset.univ).card +
      220 * (o13 p s).length +
      570 * ((boundaryInsertions ctx.graph (ctx.radius j) s (pieceGround74 ctx L p)).card *
        (Nat.clog 2 (n + 2) + 1)) + 510)
    (hint : ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p \ L.bd,
      next p v = (tr p (lastType ctx)).cum v)
    (hnx : ∀ p ∈ largePieces74 ctx L, ∀ v ∈ L.piece p,
      RunsOk31 (ordC33 ctx u j (lastType ctx))
        (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative ctx.σ) v) (next p v))
    (hkP : ∀ p ∈ largePieces74 ctx L,
      kP p ≤ ∑ t : Fin ctx.σ, type33Cost cgP ctx L raw u j p t (tr p t) +
        conv33Charge cgP ctx L raw j p .previousFull (L.piece p ∩ L.bd) (prevOrder33 ctx u j)
          (ordC33 ctx u j (lastType ctx)) +
        ∑ s ∈ L.piece p ∩ L.bd, bdCost p s +
        cgP * ((ctx.σ + 1) * (n + 1) + ∑ v ∈ L.piece p, (next p v).length))
    (hkV : kV ≤ views33Charge K.T cgV ctx raw j)
    (hkD : kD ≤ cgD * ((lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((largePieces74 ctx L).card + 1)))) :
    kV + ∑ p ∈ largePieces74 ctx L, kP p + kD ≤ round33Charge K cg ctx L raw u j :=
  have h := adequate33_consts hcg
  round33Charge_adequate K h.1 h.2.1 h.2.2 hcgV ctx L raw u j tr o13 bdCost next kP kV kD hok h13
    hbd hint hnx hkP hkV hkD

end Adequacy

section Consequence

variable {n : ℕ}

public theorem round33Charge_le_runs33 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round33Charge K cg ctx L raw u j ≤
      round33Coef K cg n * (5 * runs33 ctx j u + bdUpdates31 ctx L j +
          piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card +
          ∑ P ∈ largePieces74 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
          ∑ P ∈ largePieces74 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v)) +
        round33Det K cg ctx L j + views33Charge K.T cg ctx raw j := by
  have hsum : ∑ P ∈ largePieces74 ctx L, piece33LegCost ctx L raw u j P =
      piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card +
        ∑ P ∈ largePieces74 ctx L,
          piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
        ∑ P ∈ largePieces74 ctx L, piece33Runs ctx L u j P +
        ∑ P ∈ largePieces74 ctx L,
          piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) := by
    simp only [piece33LegCost_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hr := piece33Runs_sum_le ctx L u j
  have hle : ∑ P ∈ largePieces74 ctx L, piece33LegCost ctx L raw u j P ≤
      5 * runs33 ctx j u + bdUpdates31 ctx L j +
          piece33CallCount ctx.σ * ∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card +
          ∑ P ∈ largePieces74 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) +
          ∑ P ∈ largePieces74 ctx L,
            piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) := by
    rw [hsum]
    omega
  have hm := Nat.mul_le_mul_left (round33Coef K cg n) hle
  rw [round33Charge_eq]
  omega

end Consequence

section LedgerForms

variable {n : ℕ}

@[expose] public def callRows33 {σ : ℕ} (s : Fin (2 * σ + 1)) (I : Finset (Fin n)) :
    Finset (Fin ((2 * σ + 1) * n)) :=
  I.map ⟨fun v ↦ finProdFinEquiv (s, v), fun a b h ↦ by
    have := finProdFinEquiv.injective h
    simpa using this⟩

public theorem callRows33_card {σ : ℕ} (s : Fin (2 * σ + 1)) (I : Finset (Fin n)) :
    (callRows33 s I).card = I.card :=
  Finset.card_map _

public theorem callRows33_sub {σ : ℕ} {s : Fin (2 * σ + 1)} {f : RoundRowFamily}
    (hs : slotFamily σ s = f) (I : Finset (Fin n)) : callRows33 s I ⊆ famRows σ n f := by
  intro i hi
  obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp hi
  exact ch31_mem_famRows σ s f hs v

public theorem callRows33_disjoint {σ : ℕ} (s : Fin (2 * σ + 1)) (L : StaticData74 n)
    (Ps : Finset (Fin L.count)) (I : Fin L.count → Finset (Fin n))
    (hI : ∀ P ∈ Ps, I P ⊆ L.piece P) :
    (Ps : Set (Fin L.count)).PairwiseDisjoint (fun P ↦ callRows33 s (I P)) := by
  intro a ha b hb hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxa hxb
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hxa
  obtain ⟨w, hw, hvw⟩ := Finset.mem_map.mp hxb
  have hwv : w = v := by
    have := finProdFinEquiv.injective hvw
    simpa using this
  subst hwv
  exact hab ((L.mem_piece.mp (hI a (Finset.mem_coe.mp ha) hv)).symm.trans
    (L.mem_piece.mp (hI b (Finset.mem_coe.mp hb) hw)))

public theorem card_mul_repQ31_eq (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (s : Fin (2 * ctx.σ + 1)) (I : Finset (Fin n)) :
    I.card * repQ31 ctx raw j f =
      (callRows33 s I).card * (univ.image (roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ f
        (ordChoices (⟨0, hn⟩ : Fin n)) j raw)).card := by
  rw [callRows33_card]
  simp only [repQ31, rep31, hn, ↓reduceDIte]

public theorem sum_excCount33_eq (ctx : Section74Context n) (L : StaticData74 n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (p : Fin L.count) {f : RoundRowFamily} {s : Fin (2 * ctx.σ + 1)}
    (hs : slotFamily ctx.σ s = f) (I : Finset (Fin n)) :
    ∑ v ∈ I, excCount33 ctx L raw j p f v =
      pieceExc (callRows33 s I) (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
        (roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ f (ordChoices (⟨0, hn⟩ : Fin n)) j raw)
        (pieceGround74 ctx L p) := by
  unfold pieceExc callRows33
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  show _ = ((pieceGround74 ctx L p).filter fun x ↦
    unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (s, v)) x ≠
      unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (s, v))
        (roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ f (ordChoices (⟨0, hn⟩ : Fin n)) j raw
          x)).card
  simp only [excCount33, rep31, hn, ↓reduceDIte, c31_unitRow ctx j hs]

end LedgerForms

end BeyondImp033Charge

#print axioms BeyondImp033Charge.type33Calls_mono
#print axioms BeyondImp033Charge.piece33Calls_const
#print axioms BeyondImp033Charge.piece33CallCount_eq
#print axioms BeyondImp033Charge.piece33LegCost_eq
#print axioms BeyondImp033Charge.rf1
#print axioms BeyondImp033Charge.rf2
#print axioms BeyondImp033Charge.rf3
#print axioms BeyondImp033Charge.rf4
#print axioms BeyondImp033Charge.rf5
#print axioms BeyondImp033Charge.rf6
#print axioms BeyondImp033Charge.p2_target_le
#print axioms BeyondImp033Charge.type_runs_le
#print axioms BeyondImp033Charge.piece33Runs_sum_le
#print axioms BeyondImp033Charge.type33Cost_le
#print axioms BeyondImp033Charge.piece33Cost_le
#print axioms BeyondImp033Charge.views33Charge_mono
#print axioms BeyondImp033Charge.adequate33_arith
#print axioms BeyondImp033Charge.round33Charge_adequate
#print axioms BeyondImp033Charge.round33Charge_adequate'
#print axioms BeyondImp033Charge.round33Charge_le_runs33
#print axioms BeyondImp033Charge.callRows33_sub
#print axioms BeyondImp033Charge.callRows33_disjoint
#print axioms BeyondImp033Charge.card_mul_repQ31_eq
#print axioms BeyondImp033Charge.sum_excCount33_eq
