module

public import BeyondImp033Q5Audit
public import BeyondImp033S4Audit
public import Imp13ChargeAudit
public import Imp12RepTableAudit

namespace BeyondImp033Route

open scoped BigOperators
open Finset BaselineAudit ImproveAudit BeyondImp033D BeyondImp033S4

section empty

variable {n : ℕ}

public theorem runsOk33_empty_iff {ord : Fin n ≃ Fin n} {R : Finset (Fin n)} {X : Set (Fin n)}
    {row : List (ℕ × ℕ)} (h : RunsOk31 ord R X row) : row = [] ↔ X = ∅ := by
  obtain ⟨⟨pos, -⟩, stop, loc⟩ := h
  constructor
  · rintro rfl
    rw [loc]
    ext x
    simp [runSet]
  · intro hX
    by_contra hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil row hne
    have h1 := pos r hr
    have h2 := stop r hr
    have hlt : r.1 < R.card := by omega
    have hx : restrictAt ord R ⟨r.1, hlt⟩ ∈ X := by
      rw [loc]
      refine ⟨restrictAt_mem ord R _, ?_⟩
      change localRank ord R (restrictAt ord R ⟨r.1, hlt⟩) ∈ runSet row
      rw [localRank_restrictAt]
      exact ⟨r, hr, le_refl _, h1⟩
    rw [hX] at hx
    exact hx

public theorem runsOk33_ne_nil_iff {ord : Fin n ≃ Fin n} {R : Finset (Fin n)} {X : Set (Fin n)}
    {row : List (ℕ × ℕ)} (h : RunsOk31 ord R X row) : row ≠ [] ↔ X.Nonempty := by
  rw [Ne, runsOk33_empty_iff h, ← Set.not_nonempty_iff_eq_empty, not_not]

end empty

section live

variable {V : Type*}

public theorem live_of_signedTypedBall_nonempty {G : SimpleGraph V} {M : Set V} {r : ℤ} {s : V}
    (h : (signedTypedBall G M r s).Nonempty) : Live G M s := by
  obtain ⟨x, hx⟩ := h
  rw [mem_signedTypedBall_iff] at hx
  obtain ⟨-, w, hw, adj, -⟩ := hx
  exact ⟨w, hw, adj⟩

public theorem signedTypedBall_nonempty_iff_live (G : SimpleGraph V) (M : Set V) {r : ℤ}
    (hr : 0 < r) (s : V) : (signedTypedBall G M r s).Nonempty ↔ Live G M s := by
  refine ⟨live_of_signedTypedBall_nonempty, ?_⟩
  rintro ⟨w, hw, adj⟩
  refine ⟨w, ?_⟩
  rw [mem_signedTypedBall_iff]
  exact ⟨hr, w, hw, adj, by simp⟩

end live

section route

variable {n : ℕ}

public inductive RouteClass33 where
  | zero
  | x
  | y
  | h
  deriving DecidableEq

@[expose] public def routeOfRows33 (a b : List (ℕ × ℕ)) : RouteClass33 :=
  if a = [] then (if b = [] then .zero else .y) else (if b = [] then .x else .h)

open Classical in

@[expose] public noncomputable def route33 (ctx : Section74Context n) (L : StaticData74 n)
    (j t : ℕ) (p : Fin L.count) (v : Fin n) : RouteClass33 :=
  if v ∈ L.bd then .zero else
    if (clipRow74 ctx L j p (.cumulative (t - 1)) v).Nonempty then
      (if (clipRow74 ctx L j p (.typed t) v).Nonempty then .h else .x)
    else
      (if (clipRow74 ctx L j p (.typed t) v).Nonempty then .y else .zero)

open Classical in

@[expose] public noncomputable def routeSet33 (ctx : Section74Context n) (L : StaticData74 n)
    (j t : ℕ) (p : Fin L.count) (c : RouteClass33) : Finset (Fin n) :=
  (L.piece p \ L.bd).filter fun v ↦ route33 ctx L j t p v = c

variable (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ) (p : Fin L.count)

public theorem mem_routeSet33 {c : RouteClass33} {v : Fin n} :
    v ∈ routeSet33 ctx L j t p c ↔ v ∈ L.piece p ∧ v ∉ L.bd ∧ route33 ctx L j t p v = c := by
  classical
  unfold routeSet33
  simp [and_assoc]

public theorem route33_eq_iff {v : Fin n} (hv : v ∉ L.bd) :
    (route33 ctx L j t p v = .zero ↔ clipRow74 ctx L j p (.cumulative (t - 1)) v = ∅ ∧
        clipRow74 ctx L j p (.typed t) v = ∅) ∧
    (route33 ctx L j t p v = .x ↔ (clipRow74 ctx L j p (.cumulative (t - 1)) v).Nonempty ∧
        clipRow74 ctx L j p (.typed t) v = ∅) ∧
    (route33 ctx L j t p v = .y ↔ clipRow74 ctx L j p (.cumulative (t - 1)) v = ∅ ∧
        (clipRow74 ctx L j p (.typed t) v).Nonempty) ∧
    (route33 ctx L j t p v = .h ↔ (clipRow74 ctx L j p (.cumulative (t - 1)) v).Nonempty ∧
        (clipRow74 ctx L j p (.typed t) v).Nonempty) := by
  classical
  unfold route33
  rw [ite_eq_right hv]
  by_cases ha : (clipRow74 ctx L j p (.cumulative (t - 1)) v).Nonempty <;>
    by_cases hb : (clipRow74 ctx L j p (.typed t) v).Nonempty <;>
    simp_all [Set.nonempty_iff_ne_empty]

public theorem route33_not_bd {v : Fin n} {c : RouteClass33} (hc : c ≠ .zero)
    (h : route33 ctx L j t p v = c) : v ∉ L.bd := by
  classical
  intro hv
  unfold route33 at h
  rw [ite_eq_left hv] at h
  exact hc h.symm

public theorem route33_partition :
    L.piece p \ L.bd = routeSet33 ctx L j t p .zero ∪ routeSet33 ctx L j t p .x ∪
        routeSet33 ctx L j t p .y ∪ routeSet33 ctx L j t p .h ∧
      ∀ c c' : RouteClass33, c ≠ c' →
        Disjoint (routeSet33 ctx L j t p c) (routeSet33 ctx L j t p c') := by
  classical
  refine ⟨?_, fun c c' hcc ↦ ?_⟩
  · ext v
    simp only [mem_union, mem_routeSet33, mem_sdiff]
    constructor
    · rintro ⟨hp, hb⟩
      cases h : route33 ctx L j t p v <;> simp [hp, hb]
    · rintro (((⟨hp, hb, -⟩ | ⟨hp, hb, -⟩) | ⟨hp, hb, -⟩) | ⟨hp, hb, -⟩) <;> exact ⟨hp, hb⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    rw [mem_routeSet33] at hv hv'
    exact hcc (hv.2.2.symm.trans hv'.2.2)

public theorem route33_of_rows {ordA ordB : Fin n ≃ Fin n} {v : Fin n} {rowA rowB : List (ℕ × ℕ)}
    (hA : RunsOk31 ordA (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative (t - 1)) v) rowA)
    (hB : RunsOk31 ordB (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed t) v) rowB)
    (hv : v ∉ L.bd) : route33 ctx L j t p v = routeOfRows33 rowA rowB := by
  classical
  have ea := runsOk33_empty_iff hA
  have eb := runsOk33_empty_iff hB
  unfold route33 routeOfRows33
  rw [ite_eq_right hv]
  by_cases ha : rowA = [] <;> by_cases hb : rowB = [] <;>
    simp_all [Set.nonempty_iff_ne_empty]

public theorem route33_both_live {v : Fin n} (h : route33 ctx L j t p v = .h) :
    Live ctx.graph {w | ctx.kind w < t - 1} v ∧ Live ctx.graph {w | ctx.kind w + 1 = t} v := by
  have hv := route33_not_bd ctx L j t p (by decide) h
  obtain ⟨ha, hb⟩ := ((route33_eq_iff ctx L j t p hv).2.2.2).mp h
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  exact ⟨live_of_signedTypedBall_nonempty ⟨x, hx.1⟩, live_of_signedTypedBall_nonempty ⟨y, hy.1⟩⟩

public theorem live_of_rows {ordA ordB : Fin n ≃ Fin n} {v : Fin n} {rowA rowB : List (ℕ × ℕ)}
    (hA : RunsOk31 ordA (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative (t - 1)) v) rowA)
    (hB : RunsOk31 ordB (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed t) v) rowB)
    (ha : rowA ≠ []) (hb : rowB ≠ []) :
    Live ctx.graph {w | ctx.kind w < t - 1} v ∧ Live ctx.graph {w | ctx.kind w + 1 = t} v := by
  obtain ⟨x, hx⟩ := (runsOk33_ne_nil_iff hA).mp ha
  obtain ⟨y, hy⟩ := (runsOk33_ne_nil_iff hB).mp hb
  exact ⟨live_of_signedTypedBall_nonempty ⟨x, hx.1⟩, live_of_signedTypedBall_nonempty ⟨y, hy.1⟩⟩

open Classical in

public theorem auxRoundWord_route33_h (r : ℤ) {k : ℕ} (c : Fin k → Fin n) (x : Fin n) (i : Fin k)
    (h : route33 ctx L j t p (c i) = .h) :
    auxRoundWord ctx.graph ctx.kind r t c x i =
      (decide (x ∈ roundBallRow ctx.graph ctx.kind r (.cumulative (t - 1)) (c i)),
        decide (x ∈ roundBallRow ctx.graph ctx.kind r (.typed t) (c i))) := by
  rw [auxRoundWord_eq, ite_eq_left (route33_both_live ctx L j t p h)]

open Classical in

public theorem auxWord_route33_h (r : ℤ) {k : ℕ} (c : Fin k → Fin n) (x : Fin n) (i : Fin k)
    (h : route33 ctx L j t p (c i) = .h) :
    auxWord ctx.graph {w | ctx.kind w < t - 1} {w | ctx.kind w + 1 = t} r c x i =
      (decide (x ∈ signedTypedBall ctx.graph {w | ctx.kind w < t - 1} r (c i)),
        decide (x ∈ signedTypedBall ctx.graph {w | ctx.kind w + 1 = t} r (c i))) := by
  unfold auxWord
  rw [ite_eq_left (route33_both_live ctx L j t p h)]

public theorem clipRow74_typed_zero (v : Fin n) : clipRow74 ctx L j p (.typed 0) v = ∅ := by
  ext x
  simp only [clipRow74, roundBallRow, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx, -⟩
  rw [mem_signedTypedBall_iff] at hx
  obtain ⟨-, w, hw, -⟩ := hx
  exact Nat.succ_ne_zero _ hw

public theorem route33_union_clip_eq (v : Fin n) :
    clipRow74 ctx L j p (.cumulative t) v =
      clipRow74 ctx L j p (.cumulative (t - 1)) v ∪ clipRow74 ctx L j p (.typed t) v := by
  cases t with
  | zero =>
    rw [clipRow74_typed_zero, Set.union_empty]
  | succ k =>
    rw [Nat.add_sub_cancel]
    exact clipRow74_cum_succ ctx L j p k v

public theorem route33_X_clip_eq {v : Fin n} (h : route33 ctx L j t p v = .x) :
    clipRow74 ctx L j p (.cumulative (t - 1)) v = clipRow74 ctx L j p (.cumulative t) v := by
  have hv := route33_not_bd ctx L j t p (by decide) h
  have hb := (((route33_eq_iff ctx L j t p hv).2.1).mp h).2
  rw [route33_union_clip_eq ctx L j t p v, hb, Set.union_empty]

public theorem route33_Y_clip_eq {v : Fin n} (h : route33 ctx L j t p v = .y) :
    clipRow74 ctx L j p (.typed t) v = clipRow74 ctx L j p (.cumulative t) v := by
  have hv := route33_not_bd ctx L j t p (by decide) h
  have ha := (((route33_eq_iff ctx L j t p hv).2.2.1).mp h).1
  rw [route33_union_clip_eq ctx L j t p v, ha, Set.empty_union]

@[expose] public noncomputable def globalRuns33 (f : RoundRowFamily) (ord : Fin n ≃ Fin n)
    (v : Fin n) : ℕ :=
  rowRuns (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) f v x)
    ((List.finRange n).map ord.symm)

public theorem ch31Runs_le_globalRuns33 (f : RoundRowFamily) (ord : Fin n ≃ Fin n) (v : Fin n) :
    ch31Runs ctx L j p f ord v ≤ globalRuns33 ctx j f ord v := by
  unfold ch31Runs globalRuns33
  rw [restrictOrder_eq_filter]
  exact rowRuns_filter_le _ _ _

public theorem ch31Runs_congr_clip {f g : RoundRowFamily} (ord : Fin n ≃ Fin n) {v : Fin n}
    (e : clipRow74 ctx L j p f v = clipRow74 ctx L j p g v) :
    ch31Runs ctx L j p f ord v = ch31Runs ctx L j p g ord v := by
  unfold ch31Runs rowRuns
  refine runsFrom_congr false _ fun x hx ↦ ?_
  rw [restrictOrder_eq_filter, List.mem_filter] at hx
  have hR : x ∈ pieceGround74 ctx L p := by simpa using hx.2
  have key : x ∈ roundBallRow ctx.graph ctx.kind (ctx.radius j) f v ↔
      x ∈ roundBallRow ctx.graph ctx.kind (ctx.radius j) g v := by
    have := Set.ext_iff.mp e x
    simp only [clipRow74, Set.mem_inter_iff, Finset.mem_coe] at this
    simpa [hR] using this
  classical
  simp only [roundBallBit, decide_eq_decide]
  exact key

public theorem route33_target_runs_le (ord : Fin n ≃ Fin n) (v : Fin n) :
    (route33 ctx L j t p v = .x →
      ch31Runs ctx L j p (.cumulative (t - 1)) ord v ≤
        globalRuns33 ctx j (.cumulative t) ord v) ∧
    (route33 ctx L j t p v = .y →
      ch31Runs ctx L j p (.typed t) ord v ≤ globalRuns33 ctx j (.cumulative t) ord v) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [ch31Runs_congr_clip ctx L j p ord (route33_X_clip_eq ctx L j t p h)]
    exact ch31Runs_le_globalRuns33 ctx L j p _ ord v
  · rw [ch31Runs_congr_clip ctx L j p ord (route33_Y_clip_eq ctx L j t p h)]
    exact ch31Runs_le_globalRuns33 ctx L j p _ ord v

public theorem route33_X_row_length_le {ord : Fin n ≃ Fin n} {v : Fin n} {row : List (ℕ × ℕ)}
    (hrow : RunsOk31 ord (pieceGround74 ctx L p) (clipRow74 ctx L j p (.cumulative (t - 1)) v) row)
    (h : route33 ctx L j t p v = .x) : row.length ≤ globalRuns33 ctx j (.cumulative t) ord v := by
  rw [ch31_length_eq ctx L j p _ ord v hrow]
  exact (route33_target_runs_le ctx L j t p ord v).1 h

public theorem route33_Y_row_length_le {ord : Fin n ≃ Fin n} {v : Fin n} {row : List (ℕ × ℕ)}
    (hrow : RunsOk31 ord (pieceGround74 ctx L p) (clipRow74 ctx L j p (.typed t) v) row)
    (h : route33 ctx L j t p v = .y) : row.length ≤ globalRuns33 ctx j (.cumulative t) ord v := by
  rw [ch31_length_eq ctx L j p _ ord v hrow]
  exact (route33_target_runs_le ctx L j t p ord v).2 h

end route

section sums

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (j t : ℕ)

public theorem routeSet33_pairwiseDisjoint (Ps : Finset (Fin L.count)) (c : RouteClass33) :
    (Ps : Set (Fin L.count)).PairwiseDisjoint fun p ↦ routeSet33 ctx L j t p c := by
  intro p _ q _ hpq
  rw [Function.onFun, Finset.disjoint_left]
  intro v hv hv'
  rw [mem_routeSet33, StaticData74.mem_piece] at hv hv'
  exact hpq (hv.1.symm.trans hv'.1)

public theorem sum_routeSet33_le (Ps : Finset (Fin L.count)) (c : RouteClass33)
    (g : Fin n → ℕ) :
    ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p c, g v ≤ ∑ v, g v := by
  classical
  rw [← Finset.sum_biUnion (routeSet33_pairwiseDisjoint ctx L j t Ps c)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

public theorem route33_X_sum_le (Ps : Finset (Fin L.count)) (ord : Fin n ≃ Fin n) :
    ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p .x, ch31Runs ctx L j p (.cumulative (t - 1)) ord v ≤
      ∑ v, globalRuns33 ctx j (.cumulative t) ord v := by
  calc _ ≤ ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p .x, globalRuns33 ctx j (.cumulative t) ord v :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun v hv ↦
          (route33_target_runs_le ctx L j t p ord v).1 ((mem_routeSet33 ctx L j t p).mp hv).2.2
    _ ≤ _ := sum_routeSet33_le ctx L j t Ps .x _

public theorem route33_Y_sum_le (Ps : Finset (Fin L.count)) (ord : Fin n ≃ Fin n) :
    ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p .y, ch31Runs ctx L j p (.typed t) ord v ≤
      ∑ v, globalRuns33 ctx j (.cumulative t) ord v := by
  calc _ ≤ ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p .y, globalRuns33 ctx j (.cumulative t) ord v :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun v hv ↦
          (route33_target_runs_le ctx L j t p ord v).2 ((mem_routeSet33 ctx L j t p).mp hv).2.2
    _ ≤ _ := sum_routeSet33_le ctx L j t Ps .y _

open Classical in

@[expose] public noncomputable def liveCenters33 : Finset (Fin n) :=
  Finset.univ.filter fun s ↦
    (roundBallRow ctx.graph ctx.kind (ctx.radius j) (.cumulative (t - 1)) s).Nonempty ∧
      (roundBallRow ctx.graph ctx.kind (ctx.radius j) (.typed t) s).Nonempty

public theorem mem_liveCenters33_iff (s : Fin n) :
    s ∈ liveCenters33 ctx j t ↔
      Live ctx.graph {w | ctx.kind w < t - 1} s ∧ Live ctx.graph {w | ctx.kind w + 1 = t} s := by
  classical
  have hr := radius74_pos ctx j
  unfold liveCenters33
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, roundBallRow]
  rw [signedTypedBall_nonempty_iff_live _ _ hr, signedTypedBall_nonempty_iff_live _ _ hr]

public theorem route33_H_subset (Ps : Finset (Fin L.count)) :
    Ps.biUnion (fun p ↦ routeSet33 ctx L j t p .h) ⊆ liveCenters33 ctx j t := by
  intro v hv
  obtain ⟨p, -, hv⟩ := Finset.mem_biUnion.mp hv
  rw [mem_routeSet33] at hv
  rw [mem_liveCenters33_iff]
  exact route33_both_live ctx L j t p hv.2.2

public theorem route33_H_sum_le (Ps : Finset (Fin L.count)) (f : RoundRowFamily)
    (ord : Fin n ≃ Fin n) :
    ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p .h, ch31Runs ctx L j p f ord v ≤
      ∑ s ∈ liveCenters33 ctx j t, globalRuns33 ctx j f ord s := by
  classical
  calc _ ≤ ∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j t p .h, globalRuns33 ctx j f ord v :=
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun v _ ↦
          ch31Runs_le_globalRuns33 ctx L j p f ord v
    _ = ∑ v ∈ Ps.biUnion (fun p ↦ routeSet33 ctx L j t p .h), globalRuns33 ctx j f ord v :=
        (Finset.sum_biUnion (routeSet33_pairwiseDisjoint ctx L j t Ps .h)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (route33_H_subset ctx L j t Ps)

end sums

end BeyondImp033Route

#print axioms BeyondImp033Route.runsOk33_empty_iff
#print axioms BeyondImp033Route.signedTypedBall_nonempty_iff_live
#print axioms BeyondImp033Route.route33_partition
#print axioms BeyondImp033Route.route33_of_rows
#print axioms BeyondImp033Route.route33_both_live
#print axioms BeyondImp033Route.live_of_rows
#print axioms BeyondImp033Route.auxRoundWord_route33_h
#print axioms BeyondImp033Route.auxWord_route33_h
#print axioms BeyondImp033Route.route33_union_clip_eq
#print axioms BeyondImp033Route.route33_X_clip_eq
#print axioms BeyondImp033Route.route33_Y_clip_eq
#print axioms BeyondImp033Route.route33_target_runs_le
#print axioms BeyondImp033Route.route33_X_row_length_le
#print axioms BeyondImp033Route.route33_Y_row_length_le
#print axioms BeyondImp033Route.route33_X_sum_le
#print axioms BeyondImp033Route.route33_Y_sum_le
#print axioms BeyondImp033Route.mem_liveCenters33_iff
#print axioms BeyondImp033Route.route33_H_subset
#print axioms BeyondImp033Route.route33_H_sum_le
