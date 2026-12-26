module

public import BeyondImp033RouteAudit
public import BeyondImp033ExpectAudit

set_option linter.unusedSectionVars false

namespace BeyondImp033Bridge

open scoped BigOperators
open Finset BaselineAudit ImproveAudit BeyondImp033Order BeyondImp033Expect BeyondImp033Route

section B1

variable {X : Type*} [Fintype X] [DecidableEq X]

public theorem bitChanges_nonneg (p : X → Bool) (l : List X) : 0 ≤ bitChanges p l := by
  unfold bitChanges
  exact adjSum_nonneg (fun x y => by split_ifs <;> norm_num) l

public theorem bitChanges_cons_cons (p : X → Bool) (a b : X) (l : List X) :
    bitChanges p (a :: b :: l) = (if p a = p b then 0 else 1) + bitChanges p (b :: l) := rfl

public theorem runsFrom_le_bitChanges (p : X → Bool) :
    ∀ (a : X) (l : List X), (runsFrom p (p a) l : ℝ) ≤ bitChanges p (a :: l)
  | a, [] => by simp [runsFrom, bitChanges]
  | a, b :: l => by
    have ih := runsFrom_le_bitChanges p b l
    rw [bitChanges_cons_cons]
    simp only [runsFrom, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    have hstep : (if p b = true ∧ p a = false then (1 : ℝ) else 0) ≤
        (if p a = p b then 0 else 1) := by
      cases p a <;> cases p b <;> simp
    linarith

public theorem rowRuns_le_bitChanges (p : X → Bool) (l : List X) :
    (rowRuns p l : ℝ) ≤ bitChanges p l + 1 := by
  cases l with
  | nil => simp [rowRuns, runsFrom, bitChanges]
  | cons a l =>
    have h := runsFrom_le_bitChanges p a l
    simp only [rowRuns, runsFrom, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    split_ifs <;> linarith

end B1

section Components

variable {R X : Type*} [Fintype R] [Fintype X] [DecidableEq X]

@[expose] public def bitRunsFst (P : R → X → Bool × Bool) (l : List X) : ℝ :=
  ∑ s, (bitChanges (fun x => (P s x).1) l + 1)

@[expose] public def bitRunsSnd (P : R → X → Bool × Bool) (l : List X) : ℝ :=
  ∑ s, (bitChanges (fun x => (P s x).2) l + 1)

@[expose] public def bitRunsOr (P : R → X → Bool × Bool) (l : List X) : ℝ :=
  ∑ s, (bitChanges (fun x => (P s x).1 || (P s x).2) l + 1)

public theorem bitRuns3_eq_components (P : R → X → Bool × Bool) (l : List X) :
    bitRuns3 P l = bitRunsFst P l + bitRunsSnd P l + bitRunsOr P l := by
  unfold bitRuns3 bitRunsFst bitRunsSnd bitRunsOr
  rw [← sum_add_distrib, ← sum_add_distrib]

public theorem bitRunsFst_nonneg (P : R → X → Bool × Bool) (l : List X) :
    0 ≤ bitRunsFst P l :=
  sum_nonneg fun s _ => by have := bitChanges_nonneg (fun x => (P s x).1) l; linarith

public theorem bitRunsSnd_nonneg (P : R → X → Bool × Bool) (l : List X) :
    0 ≤ bitRunsSnd P l :=
  sum_nonneg fun s _ => by have := bitChanges_nonneg (fun x => (P s x).2) l; linarith

public theorem bitRunsOr_nonneg (P : R → X → Bool × Bool) (l : List X) :
    0 ≤ bitRunsOr P l :=
  sum_nonneg fun s _ => by
    have := bitChanges_nonneg (fun x => (P s x).1 || (P s x).2) l; linarith

public theorem sum_rowRuns_le_bitRuns (S : Finset R) (g h : R → X → Bool) (l : List X)
    (hgh : ∀ s ∈ S, ∀ x, g s x = h s x) :
    ((∑ s ∈ S, rowRuns (g s) l : ℕ) : ℝ) ≤ ∑ s, (bitChanges (h s) l + 1) := by
  push_cast
  calc ∑ s ∈ S, (rowRuns (g s) l : ℝ) ≤ ∑ s ∈ S, (bitChanges (h s) l + 1) :=
        sum_le_sum fun s hs => by
          have : g s = h s := funext (hgh s hs)
          rw [this]
          exact rowRuns_le_bitChanges _ _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun s _ _ => by
          have := bitChanges_nonneg (h s) l; linarith

end Components

section Pairs

variable {n : ℕ} (ctx : Section74Context n) (j : ℕ) {K : ℕ} (u : Fin K → Fin n)

public theorem globalRuns33_order33 (f : RoundRowFamily) (v : View33 ctx.σ) (s : Fin n) :
    globalRuns33 ctx j f (order33 ctx j v u) s =
      rowRuns (fun x => roundBallBit ctx.graph ctx.kind (ctx.radius j) f s x)
        (orderList33 ctx j v u) := by
  unfold globalRuns33
  rw [order33_listing]

public theorem sum_globalRuns33_le (S : Finset (Fin n)) (f : RoundRowFamily) (v : View33 ctx.σ)
    (h : Fin n → Fin n → Bool)
    (hgh : ∀ s ∈ S, ∀ x, roundBallBit ctx.graph ctx.kind (ctx.radius j) f s x = h s x) :
    ((∑ s ∈ S, globalRuns33 ctx j f (order33 ctx j v u) s : ℕ) : ℝ) ≤
      ∑ s, (bitChanges (h s) (orderList33 ctx j v u) + 1) := by
  simp only [globalRuns33_order33]
  exact sum_rowRuns_le_bitRuns S _ h _ hgh

public theorem bridge_initial_fst :
    ((∑ s, globalRuns33 ctx j .previousFull (order33 ctx j .initial u) s : ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j .initial) (orderList33 ctx j .initial u) :=
  sum_globalRuns33_le ctx j u univ _ _ _ fun _ _ _ => rfl

@[expose] public noncomputable def typeCenters33 (t : Fin ctx.σ) : Finset (Fin n) :=
  univ.filter fun s => ctx.kind s + 1 = t.val + 1

public theorem bridge_search_fst (t : Fin ctx.σ) :
    ((∑ s ∈ typeCenters33 ctx t, globalRuns33 ctx j .previousFull (order33 ctx j (.search t) u) s :
        ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) := by
  refine sum_globalRuns33_le ctx j u _ _ _ _ fun s hs x => ?_
  have hk : ctx.kind s + 1 = t.val + 1 := (mem_filter.mp hs).2
  simp [pair33, hk]

public theorem bridge_search_snd (t : Fin ctx.σ) :
    ((∑ s, globalRuns33 ctx j (.typed (t.val + 1)) (order33 ctx j (.search t) u) s : ℕ) : ℝ) ≤
      bitRunsSnd (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) :=
  sum_globalRuns33_le ctx j u univ _ _ _ fun _ _ _ => rfl

public theorem bridge_cumulative_fst (t : Fin ctx.σ) :
    ((∑ s, globalRuns33 ctx j (.cumulative (t.val + 1)) (order33 ctx j (.cumulative t) u) s :
        ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) :=
  sum_globalRuns33_le ctx j u univ _ _ _ fun _ _ _ => rfl

open Classical in

public theorem pair33_auxiliary_of_live (t : Fin ctx.σ) {s : Fin n}
    (hs : s ∈ liveCenters33 ctx j (t.val + 1)) (x : Fin n) :
    pair33 ctx j (.auxiliary t) s x =
      (roundBallBit ctx.graph ctx.kind (ctx.radius j) (.cumulative (t.val + 1 - 1)) s x,
        roundBallBit ctx.graph ctx.kind (ctx.radius j) (.typed (t.val + 1)) s x) := by
  have hlive := (mem_liveCenters33_iff ctx j (t.val + 1) s).mp hs
  simp only [pair33, pairSymbol, BeyondImp033S4.auxWord, hlive, and_self, ↓reduceIte]
  simp only [roundBallBit, roundBallRow]
  exact Prod.ext (decide_eq_decide.mpr Iff.rfl) (decide_eq_decide.mpr Iff.rfl)

public theorem bridge_aux_fst (t : Fin ctx.σ) :
    ((∑ s ∈ liveCenters33 ctx j (t.val + 1),
        globalRuns33 ctx j (.cumulative (t.val + 1 - 1)) (order33 ctx j (.auxiliary t) u) s :
        ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) :=
  sum_globalRuns33_le ctx j u _ _ _ _ fun s hs x => by
    rw [pair33_auxiliary_of_live ctx j t hs x]

public theorem bridge_aux_snd (t : Fin ctx.σ) :
    ((∑ s ∈ liveCenters33 ctx j (t.val + 1),
        globalRuns33 ctx j (.typed (t.val + 1)) (order33 ctx j (.auxiliary t) u) s : ℕ) : ℝ) ≤
      bitRunsSnd (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) :=
  sum_globalRuns33_le ctx j u _ _ _ _ fun s hs x => by
    rw [pair33_auxiliary_of_live ctx j t hs x]

public theorem bridge_aux_or (t : Fin ctx.σ) :
    ((∑ s ∈ liveCenters33 ctx j (t.val + 1),
        globalRuns33 ctx j (.cumulative (t.val + 1)) (order33 ctx j (.auxiliary t) u) s :
        ℕ) : ℝ) ≤
      bitRunsOr (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) :=
  sum_globalRuns33_le ctx j u _ _ _ _ fun s hs x => by
    classical
    rw [pair33_auxiliary_of_live ctx j t hs x, Nat.add_sub_cancel]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, roundBallBit, decide_eq_true_eq,
      roundBallRow_cumulative_succ, Set.mem_union]

public theorem route_X_bridge (L : StaticData74 n) (Ps : Finset (Fin L.count)) (t : Fin ctx.σ) :
    ((∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .x,
        ch31Runs ctx L j p (.cumulative (t.val + 1 - 1)) (order33 ctx j (.cumulative t) u) v :
        ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) :=
  (Nat.cast_le.mpr (route33_X_sum_le ctx L j (t.val + 1) Ps _)).trans
    (bridge_cumulative_fst ctx j u t)

public theorem route_Y_bridge (L : StaticData74 n) (Ps : Finset (Fin L.count)) (t : Fin ctx.σ) :
    ((∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .y,
        ch31Runs ctx L j p (.typed (t.val + 1)) (order33 ctx j (.cumulative t) u) v :
        ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) :=
  (Nat.cast_le.mpr (route33_Y_sum_le ctx L j (t.val + 1) Ps _)).trans
    (bridge_cumulative_fst ctx j u t)

public theorem route_H_bridge (L : StaticData74 n) (Ps : Finset (Fin L.count)) (t : Fin ctx.σ) :
    ((∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h,
        ch31Runs ctx L j p (.cumulative (t.val + 1 - 1)) (order33 ctx j (.auxiliary t) u) v :
        ℕ) : ℝ) ≤
      bitRunsFst (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) ∧
    ((∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h,
        ch31Runs ctx L j p (.typed (t.val + 1)) (order33 ctx j (.auxiliary t) u) v :
        ℕ) : ℝ) ≤
      bitRunsSnd (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) ∧
    ((∑ p ∈ Ps, ∑ v ∈ routeSet33 ctx L j (t.val + 1) p .h,
        ch31Runs ctx L j p (.cumulative (t.val + 1)) (order33 ctx j (.auxiliary t) u) v :
        ℕ) : ℝ) ≤
      bitRunsOr (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) :=
  ⟨(Nat.cast_le.mpr (route33_H_sum_le ctx L j (t.val + 1) Ps _ _)).trans
      (bridge_aux_fst ctx j u t),
    (Nat.cast_le.mpr (route33_H_sum_le ctx L j (t.val + 1) Ps _ _)).trans
      (bridge_aux_snd ctx j u t),
    (Nat.cast_le.mpr (route33_H_sum_le ctx L j (t.val + 1) Ps _ _)).trans
      (bridge_aux_or ctx j u t)⟩

end Pairs

section Round

variable {n : ℕ} (ctx : Section74Context n) (j : ℕ) {K : ℕ} (u : Fin K → Fin n)

@[expose] public noncomputable def runsInitial33 : ℕ :=
  ∑ s, globalRuns33 ctx j .previousFull (order33 ctx j .initial u) s

@[expose] public noncomputable def runsSearch33 (t : Fin ctx.σ) : ℕ :=
  (∑ s ∈ typeCenters33 ctx t, globalRuns33 ctx j .previousFull (order33 ctx j (.search t) u) s) +
    ∑ s, globalRuns33 ctx j (.typed (t.val + 1)) (order33 ctx j (.search t) u) s

@[expose] public noncomputable def runsCumulative33 (t : Fin ctx.σ) : ℕ :=
  ∑ s, globalRuns33 ctx j (.cumulative (t.val + 1)) (order33 ctx j (.cumulative t) u) s

@[expose] public noncomputable def runsAux33 (t : Fin ctx.σ) : ℕ :=
  (∑ s ∈ liveCenters33 ctx j (t.val + 1),
      globalRuns33 ctx j (.cumulative (t.val + 1 - 1)) (order33 ctx j (.auxiliary t) u) s) +
    (∑ s ∈ liveCenters33 ctx j (t.val + 1),
      globalRuns33 ctx j (.typed (t.val + 1)) (order33 ctx j (.auxiliary t) u) s) +
    ∑ s ∈ liveCenters33 ctx j (t.val + 1),
      globalRuns33 ctx j (.cumulative (t.val + 1)) (order33 ctx j (.auxiliary t) u) s

@[expose] public noncomputable def runs33 : ℕ :=
  runsInitial33 ctx j u +
    ∑ t : Fin ctx.σ, (runsSearch33 ctx j u t + runsCumulative33 ctx j u t + runsAux33 ctx j u t)

public theorem runsInitial33_le :
    (runsInitial33 ctx j u : ℝ) ≤
      bitRuns3 (pair33 ctx j .initial) (orderList33 ctx j .initial u) := by
  rw [bitRuns3_eq_components]
  have := bridge_initial_fst ctx j u
  have := bitRunsSnd_nonneg (pair33 ctx j .initial) (orderList33 ctx j .initial u)
  have := bitRunsOr_nonneg (pair33 ctx j .initial) (orderList33 ctx j .initial u)
  unfold runsInitial33
  linarith

public theorem runsSearch33_le (t : Fin ctx.σ) :
    (runsSearch33 ctx j u t : ℝ) ≤
      bitRuns3 (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) := by
  rw [bitRuns3_eq_components]
  have h1 := bridge_search_fst ctx j u t
  have h2 := bridge_search_snd ctx j u t
  have := bitRunsOr_nonneg (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u)
  unfold runsSearch33
  push_cast at h1 h2 ⊢
  linarith

public theorem runsCumulative33_le (t : Fin ctx.σ) :
    (runsCumulative33 ctx j u t : ℝ) ≤
      bitRuns3 (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) := by
  rw [bitRuns3_eq_components]
  have := bridge_cumulative_fst ctx j u t
  have := bitRunsSnd_nonneg (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u)
  have := bitRunsOr_nonneg (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u)
  unfold runsCumulative33
  linarith

public theorem runsAux33_le (t : Fin ctx.σ) :
    (runsAux33 ctx j u t : ℝ) ≤
      bitRuns3 (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) := by
  rw [bitRuns3_eq_components]
  have h1 := bridge_aux_fst ctx j u t
  have h2 := bridge_aux_snd ctx j u t
  have h3 := bridge_aux_or ctx j u t
  unfold runsAux33
  push_cast at h1 h2 h3 ⊢
  linarith

public theorem runs33_le_roundRuns33 : (runs33 ctx j u : ℝ) ≤ roundRuns33 ctx j u := by
  unfold runs33 roundRuns33
  push_cast
  have hI := runsInitial33_le ctx j u
  have hT : ∑ t : Fin ctx.σ, ((runsSearch33 ctx j u t : ℝ) + runsCumulative33 ctx j u t +
      runsAux33 ctx j u t) ≤
      ∑ t : Fin ctx.σ,
        (bitRuns3 (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
          bitRuns3 (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
          bitRuns3 (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) :=
    sum_le_sum fun t _ => by
      have := runsSearch33_le ctx j u t
      have := runsCumulative33_le ctx j u t
      have := runsAux33_le ctx j u t
      linarith
  linarith

public theorem runs33_expect {n : ℕ} (ctx : Section74Context n) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, (runs33 ctx j u : ℝ)) ≤
      2 * 10 ^ 18 * (ctx.σ + 1) * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * ((D : ℝ) + 1) ^ 14 + (n : ℝ) ^ 2 * (L + 1)) := by
  refine le_trans ?_ (runs35 ctx hn hD hm hK hL hL')
  have hD0 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hD0
  unfold ImproveAudit.uavg
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact sum_le_sum fun u _ => sum_le_sum fun j _ => runs33_le_roundRuns33 ctx j u

end Round

end BeyondImp033Bridge

#print axioms BeyondImp033Bridge.rowRuns_le_bitChanges
#print axioms BeyondImp033Bridge.sum_rowRuns_le_bitRuns
#print axioms BeyondImp033Bridge.bridge_initial_fst
#print axioms BeyondImp033Bridge.bridge_search_fst
#print axioms BeyondImp033Bridge.bridge_search_snd
#print axioms BeyondImp033Bridge.bridge_cumulative_fst
#print axioms BeyondImp033Bridge.bridge_aux_fst
#print axioms BeyondImp033Bridge.bridge_aux_snd
#print axioms BeyondImp033Bridge.bridge_aux_or
#print axioms BeyondImp033Bridge.route_X_bridge
#print axioms BeyondImp033Bridge.route_Y_bridge
#print axioms BeyondImp033Bridge.route_H_bridge
#print axioms BeyondImp033Bridge.runs33_le_roundRuns33
#print axioms BeyondImp033Bridge.runs33_expect
