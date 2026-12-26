module

public import BeyondImp036PartitionAudit
public import BeyondImp033ChargeAudit
public import Imp13AsymptoticAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Runs

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Order BeyondImp033Charge BeyondImp033Layout BeyondImp036Partition
  BeyondImp036SparseVar BeyondImp036Dense BeyondImp036DenseVar BeyondImp036Sample BeyondImp036Anchor

section Defs

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def ordinaryRuns36 (j : ℕ) {K : ℕ} (u : Fin K → Fin n) : ℕ :=
  runsInitial33 ctx j u +
    ∑ t : Fin ctx.σ, (runsSearch33 ctx j u t + runsCumulative33 ctx j u t)

@[expose] public noncomputable def runs36 (j : ℕ) (Ps : Finset (Fin L.count))
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) {K : ℕ} (u : Fin K → Fin n) : ℕ :=
  ordinaryRuns36 ctx j u + ∑ t : Fin ctx.σ, hRunsRound ctx L D j t Ps (π t)

public theorem runs36_eq (j : ℕ) (Ps : Finset (Fin L.count))
    (π : Fin ctx.σ → Option (Fin L.G) → Fin n ≃ Fin n) {K : ℕ} (u : Fin K → Fin n) :
    runs36 ctx L D j Ps π u =
      runsInitial33 ctx j u +
        ∑ t : Fin ctx.σ, (runsSearch33 ctx j u t + runsCumulative33 ctx j u t +
          hRunsRound ctx L D j t Ps (π t)) := by
  unfold runs36 ordinaryRuns36
  simp only [sum_add_distrib]
  ring

end Defs

section Cover

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def runCharge36 (j : ℕ) (p : Fin L.count) :
    RoundRowFamily → Finset (Fin n) → (Fin n ≃ Fin n) → (Fin n ≃ Fin n) → ℕ :=
  fun f I so ta ↦ ∑ v ∈ I, ch31Runs ctx L j p f so v + ∑ v ∈ I, ch31Runs ctx L j p f ta v

public theorem hRoute36Calls_runs_eq (j : ℕ) (p : Fin L.count) {β : Type*} [DecidableEq β]
    (τ : ℕ) (H : Finset (Fin n)) (bat : Fin n → β) (π : β → Fin n ≃ Fin n)
    (oPrev oS oC : Fin n ≃ Fin n) :
    hRoute36Calls (runCharge36 ctx L j p) τ H bat π oPrev oS oC =
      3 * ∑ v ∈ H, ch31Runs ctx L j p (.cumulative (τ - 1)) oPrev v +
        ∑ v ∈ H, ch31Runs ctx L j p (.typed τ) oS v +
        ∑ v ∈ H, ch31Runs ctx L j p (.cumulative τ) oC v +
        batchRuns ctx L p j τ H bat π := by
  unfold hRoute36Calls batchRuns runCharge36
  have e : ∑ b ∈ H.image bat,
      ((∑ v ∈ H.filter (bat · = b), ch31Runs ctx L j p (.cumulative (τ - 1)) oPrev v +
          ∑ v ∈ H.filter (bat · = b), ch31Runs ctx L j p (.cumulative (τ - 1)) (π b) v) +
        (∑ v ∈ H.filter (bat · = b), ch31Runs ctx L j p (.typed τ) oS v +
          ∑ v ∈ H.filter (bat · = b), ch31Runs ctx L j p (.typed τ) (π b) v) +
        (∑ v ∈ H.filter (bat · = b), ch31Runs ctx L j p (.cumulative τ) (π b) v +
          ∑ v ∈ H.filter (bat · = b), ch31Runs ctx L j p (.cumulative τ) oC v)) =
      ∑ v ∈ H, ((ch31Runs ctx L j p (.cumulative (τ - 1)) oPrev v +
          ch31Runs ctx L j p (.cumulative (τ - 1)) (π (bat v)) v) +
        (ch31Runs ctx L j p (.typed τ) oS v + ch31Runs ctx L j p (.typed τ) (π (bat v)) v) +
        (ch31Runs ctx L j p (.cumulative τ) (π (bat v)) v +
          ch31Runs ctx L j p (.cumulative τ) oC v)) := by
    rw [← sum_batches_eq H bat (fun b v ↦
      (ch31Runs ctx L j p (.cumulative (τ - 1)) oPrev v +
          ch31Runs ctx L j p (.cumulative (τ - 1)) (π b) v) +
        (ch31Runs ctx L j p (.typed τ) oS v + ch31Runs ctx L j p (.typed τ) (π b) v) +
        (ch31Runs ctx L j p (.cumulative τ) (π b) v + ch31Runs ctx L j p (.cumulative τ) oC v))]
    simp only [sum_add_distrib]
  rw [e]
  simp only [sum_add_distrib]
  ring

public theorem sum_hRoute36_runs_le (u : Draws33 ctx) (j : ℕ) (t : Fin ctx.σ) (ht : 0 < (t : ℕ))
    (Ps : Finset (Fin L.count)) (π : Option (Fin L.G) → Fin n ≃ Fin n) :
    ∑ p ∈ Ps, hRoute36Calls (runCharge36 ctx L j p) ((t : ℕ) + 1)
        (routeSet33 ctx L j ((t : ℕ) + 1) p .h) (batchOf L D) π
        (ordC33 ctx u j (prevType31 t)) (ordS33 ctx u j t) (ordC33 ctx u j t) ≤
      3 * runsCumulative33 ctx j u (prevType31 t) + runsSearch33 ctx j u t +
        runsCumulative33 ctx j u t + hRunsRound ctx L D j t Ps π := by
  simp only [hRoute36Calls_runs_eq]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum]
  have subR : ∀ P ∈ Ps, routeSet33 ctx L j ((t : ℕ) + 1) P .h ⊆ L.piece P :=
    fun P _ v hv => ((mem_routeSet33 ctx L j ((t : ℕ) + 1) P).mp hv).1
  have e : ((prevType31 t : Fin ctx.σ) : ℕ) + 1 = (t : ℕ) + 1 - 1 := by
    simp only [prevType31]; omega
  have hCp : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
      ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1 - 1)) (ordC33 ctx u j (prevType31 t)) v ≤
        runsCumulative33 ctx j u (prevType31 t) :=
    le_trans (ch33_runs_pieces_le ctx L j Ps _ subR univ (fun _ _ => subset_univ _) _ _)
      (by unfold runsCumulative33 ordC33; rw [e])
  have hS : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
      ch31Runs ctx L j P (.typed ((t : ℕ) + 1)) (ordS33 ctx u j t) v ≤ runsSearch33 ctx j u t :=
    le_trans (ch33_runs_pieces_le ctx L j Ps _ subR univ (fun _ _ => subset_univ _) _ _)
      (by unfold runsSearch33 ordS33; exact Nat.le_add_left _ _)
  have hC : ∑ P ∈ Ps, ∑ v ∈ routeSet33 ctx L j ((t : ℕ) + 1) P .h,
      ch31Runs ctx L j P (.cumulative ((t : ℕ) + 1)) (ordC33 ctx u j t) v ≤
        runsCumulative33 ctx j u t :=
    le_trans (ch33_runs_pieces_le ctx L j Ps _ subR univ (fun _ _ => subset_univ _) _ _)
      (by unfold runsCumulative33 ordC33; exact le_refl _)
  have hH : ∑ p ∈ Ps, batchRuns ctx L p j ((t : ℕ) + 1) (routeSet33 ctx L j ((t : ℕ) + 1) p .h)
      (batchOf L D) π = hRunsRound ctx L D j t Ps π := rfl
  omega

end Cover

section Ordinary

variable {n : ℕ} (ctx : Section74Context n)

public theorem ordinaryRuns36_le_var (j : ℕ) {K : ℕ} (u : Fin K → Fin n) :
    (ordinaryRuns36 ctx j u : ℝ) ≤
      3 * variation (symbol33 ctx j .initial) (orderList33 ctx j .initial u) +
        ∑ t : Fin ctx.σ,
          (3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u)) +
        (3 + 6 * ctx.σ) * n := by
  unfold ordinaryRuns36
  push_cast
  have hI := (runsInitial33_le ctx j u).trans (bitRuns3_pair33_le ctx j .initial u)
  have hT : ∑ t : Fin ctx.σ, ((runsSearch33 ctx j u t : ℝ) + runsCumulative33 ctx j u t) ≤
      ∑ t : Fin ctx.σ,
        ((3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
          3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u)) +
          6 * (n : ℝ)) :=
    sum_le_sum fun t _ => by
      have a := (runsSearch33_le ctx j u t).trans (bitRuns3_pair33_le ctx j (.search t) u)
      have b := (runsCumulative33_le ctx j u t).trans
        (bitRuns3_pair33_le ctx j (.cumulative t) u)
      linarith
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hT ⊢
  linarith

public theorem ordinaryRuns36_expect {K m D L : ℕ} (hn : 0 < n) (hD : 1 ≤ D)
    (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K) (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * uavg (fun u : Fin K → Fin n => ∑ j : Fin m, (ordinaryRuns36 ctx j u : ℝ)) ≤
      (2 * ctx.σ + 1) * (600000 * Real.log ((n : ℝ) + 2) *
          ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 * (L + 1)) +
        3 * (((D : ℝ) + 1) * (5 * D + 1) * n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set E : ℝ := (D : ℝ) + 1 with hE
  set B : ℝ := 200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1))
    with hB
  let V : View33 ctx.σ → (Fin K → Fin n) → ℝ := fun v u =>
    ∑ j : Fin m, variation (symbol33 ctx j v) (orderList33 ctx j v u)
  have hI : E * uavg (V .initial) ≤ B := initial33 ctx hn hD hm hK hL hL'
  have hS : ∀ t, E * uavg (V (.search t)) ≤ B := fun t => search33 ctx t hn hD hm hK hL hL'
  have hC : ∀ t, E * uavg (V (.cumulative t)) ≤ B :=
    fun t => cumulative33 ctx t hn hD hm hK hL hL'
  have hpt : ∀ u : Fin K → Fin n, ∑ j : Fin m, (ordinaryRuns36 ctx j u : ℝ) ≤
      3 * V .initial u + ∑ t : Fin ctx.σ, (3 * V (.search t) u + 3 * V (.cumulative t) u) +
        m * ((3 + 6 * ctx.σ) * n) := by
    intro u
    refine (sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) =>
      ordinaryRuns36_le_var ctx j u).trans (le_of_eq ?_)
    simp only [V, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset (Fin ctx.σ))),
      sum_comm (s := (univ : Finset (Fin m))) (t := (univ : Finset (Fin ctx.σ)))]
  have havg := uavg_mono hpt
  have hR : uavg (fun u : Fin K → Fin n => 3 * V .initial u +
      ∑ t : Fin ctx.σ, (3 * V (.search t) u + 3 * V (.cumulative t) u) +
        m * ((3 + 6 * ctx.σ) * n)) =
      3 * uavg (V .initial) + ∑ t : Fin ctx.σ,
        (3 * uavg (V (.search t)) + 3 * uavg (V (.cumulative t))) +
          m * ((3 + 6 * ctx.σ) * n) := by
    rw [uavg_add, uavg_add, uavg_const, uavg_mul_left (f := V .initial),
      uavg_sum (s := (univ : Finset (Fin ctx.σ)))]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [uavg_add, uavg_mul_left, uavg_mul_left]
  rw [hR] at havg
  have hE0 : (0 : ℝ) ≤ E := by positivity
  have hEavg := mul_le_mul_of_nonneg_left havg hE0
  have hsumt : E * ∑ t : Fin ctx.σ,
      (3 * uavg (V (.search t)) + 3 * uavg (V (.cumulative t))) ≤ ctx.σ * (6 * B) := by
    rw [mul_sum]
    calc _ ≤ ∑ _t : Fin ctx.σ, 6 * B := by
          refine sum_le_sum fun t _ => ?_
          have := hS t; have := hC t
          linarith
      _ = _ := by simp
  have hm' : (m : ℝ) ≤ 5 * D + 1 := by exact_mod_cast hm
  have hconst : E * (m * ((3 + 6 * ctx.σ) * n)) ≤ (3 + 6 * ctx.σ) * (E * (5 * D + 1) * n) := by
    have h6 : (0 : ℝ) ≤ (3 + 6 * ctx.σ) * n := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm' h6) hE0
    nlinarith
  have e : E * (3 * uavg (V .initial) + ∑ t : Fin ctx.σ,
      (3 * uavg (V (.search t)) + 3 * uavg (V (.cumulative t))) +
        m * ((3 + 6 * ctx.σ) * n)) =
      3 * (E * uavg (V .initial)) + E * ∑ t : Fin ctx.σ,
        (3 * uavg (V (.search t)) + 3 * uavg (V (.cumulative t))) +
          E * (m * ((3 + 6 * ctx.σ) * n)) := by ring
  rw [e] at hEavg
  have hgoal : (2 * (ctx.σ : ℝ) + 1) * (600000 * Real.log ((n : ℝ) + 2) *
      ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) + 3 * (E * (5 * D + 1) * n)) =
      3 * B + ctx.σ * (6 * B) + (3 + 6 * ctx.σ) * (E * (5 * D + 1) * n) := by
    simp only [hB]; ring
  rw [hgoal]
  linarith

@[expose] public noncomputable def ordinaryBound36 (σ n D : ℕ) : ℝ :=
  (2 * σ + 1) * (600000 * Real.log ((n : ℝ) + 2) *
      ((n : ℝ) * ((D : ℝ) + 1) ^ 7 + (n : ℝ) ^ 2 * ((Nat.log 2 (D ^ 2) : ℝ) + 1) / ((D : ℝ) + 1)) +
    3 * (n : ℝ) * (5 * D + 1))

public theorem uavg_ordinaryRuns36_le {D m : ℕ} (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) :
    uavg (fun u : Fin (D ^ 2) → Fin n => ∑ j : Fin m, (ordinaryRuns36 ctx j u : ℝ)) ≤
      ordinaryBound36 ctx.σ n D := by
  have hK0 : D ^ 2 ≠ 0 := by positivity
  have key := ordinaryRuns36_expect ctx (K := D ^ 2) (m := m) (D := D)
    (L := Nat.log 2 (D ^ 2)) hn hD hm rfl (Nat.pow_log_le_self 2 hK0)
    (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hD' : (0 : ℝ) < (D : ℝ) + 1 := by positivity
  rw [← mul_le_mul_iff_of_pos_left hD']
  refine key.trans (le_of_eq ?_)
  unfold ordinaryBound36
  field_simp

end Ordinary

section Combined

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def hRunsBound36 (σ n D : ℕ) : ℝ :=
  σ * ((288 * (anchorConst 81 : ℝ) + 115272) * n * (D : ℝ) ^ 9 +
    528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D)

@[expose] public noncomputable def runsBound36 (σ n D : ℕ) : ℝ :=
  ordinaryBound36 σ n D + hRunsBound36 σ n D

public theorem uavg_hRuns36_le (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    {m : ℕ} (hm : m ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j : Fin m, ∑ t : Fin ctx.σ, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) ≤
      hRunsBound36 ctx.σ n D := by
  have h := hRuns_uavg_le_types ctx L D hn hD hval (range m) (by rw [card_range]; exact hm) Ps π
    hsp hde
  have e : (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j : Fin m, ∑ t : Fin ctx.σ, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) =
      fun u => ∑ t : Fin ctx.σ, ∑ j ∈ range m,
        (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ) := by
    funext u
    rw [sum_comm]
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range
      (fun j => (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) m
  rw [e]
  set A := uavg (fun u : Fin (D ^ 2) → Fin n => ∑ t : Fin ctx.σ, ∑ j ∈ range m,
    (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ))
  set P : ℝ := ((n : ℝ) + 2) ^ 8 with hP
  set N : ℝ := (n : ℝ) with hN
  set d : ℝ := (D : ℝ) with hd
  set σ : ℝ := (ctx.σ : ℝ) with hσ
  set ℓ : ℝ := Real.log ((n : ℝ) + 2)
  set C : ℝ := (anchorConst 81 : ℝ)
  have hP0 : 0 < P := by positivity
  have hN1 : 1 ≤ N := by simp only [hN]; exact_mod_cast hn
  have hd1 : 1 ≤ d := by simp only [hd]; exact_mod_cast hD
  have hσ0 : 0 ≤ σ := Nat.cast_nonneg _
  have hN3 : N ^ 3 ≤ P := by
    have := cube_le_add_two_pow_eight (x := N) (by linarith)
    simp only [hP]; nlinarith
  have hd9 : d ≤ d ^ 9 := by
    calc d = d * 1 := by ring
      _ ≤ d * d ^ 8 := mul_le_mul_of_nonneg_left (one_le_pow₀ hd1) (by linarith)
      _ = d ^ 9 := by ring

  have hres : 36 * d * N ^ 3 ≤ P * (36 * N * d ^ 9) := by
    have a : d * N ^ 3 ≤ d ^ 9 * P :=
      mul_le_mul hd9 hN3 (by positivity) (by positivity)
    have b : d ^ 9 * P ≤ N * d ^ 9 * P := by
      have : 0 ≤ d ^ 9 * P := by positivity
      nlinarith
    nlinarith
  have hgoal : P * A ≤ P * hRunsBound36 ctx.σ n D := by
    refine h.trans ?_
    unfold hRunsBound36
    have e2 : P * (σ * ((288 * C + 115272) * N * d ^ 9 + 528 * N ^ 2 * ℓ / d)) =
        σ * (P * ((288 * C + 115236) * N * d ^ 9 + 528 * N ^ 2 * ℓ / d) +
          P * (36 * N * d ^ 9)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left (by linarith) hσ0
  exact le_of_mul_le_mul_left hgoal hP0

public theorem uavg_runs36_le (hn : 0 < n) (hD : 1 ≤ D) (hval : L.Valid ctx.point ctx.Δ)
    {m : ℕ} (hm : m ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j : Fin m, (runs36 ctx L D j (Ps j) (fun t b => π t j b u) u : ℝ)) ≤
      runsBound36 ctx.σ n D := by
  have e : (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j : Fin m, (runs36 ctx L D j (Ps j) (fun t b => π t j b u) u : ℝ)) =
      fun u => ∑ j : Fin m, (ordinaryRuns36 ctx j u : ℝ) +
        ∑ j : Fin m, ∑ t : Fin ctx.σ, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ) := by
    funext u
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold runs36
    push_cast
    rfl
  rw [e, uavg_add]
  unfold runsBound36
  exact add_le_add (uavg_ordinaryRuns36_le ctx hn hD hm)
    (uavg_hRuns36_le ctx L D hn (by omega) hval hm Ps π hsp hde)

public theorem uavg_activeRuns36_le (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) (hval : L.Valid ctx.point ctx.Δ)
    (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range ctx.activeRounds, ∀ u : Draws33 ctx,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L ctx.Δ)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L ctx.Δ)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ range ctx.activeRounds, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L ctx.Δ j (t.val + 1) (Ps j) g).Nonempty) (u : Draws33 ctx),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L ctx.Δ j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) ctx.Δ)).Pairwise (· ≤ ·)) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (Ps j) (fun t b => π t j b u) u else 0) : ℕ) : ℝ)) ≤
      runsBound36 ctx.σ n ctx.Δ := by
  have hmono : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (Ps j) (fun t b => π t j b u) u else 0) : ℕ) : ℝ)) ≤
      uavg (fun u : Fin (ctx.Δ ^ 2) → Fin n ↦ ∑ j : Fin ctx.activeRounds,
        (runs36 ctx L ctx.Δ j (Ps j) (fun t b => π t j b u) u : ℝ)) := by
    refine uavg_mono fun u ↦ ?_
    have h := as31_sum_ite_le_range ctx.rounds ctx.activeRounds
      (fun i ↦ runs36 ctx L ctx.Δ i (Ps i) (fun t b => π t i b u) u)
    beta_reduce at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact_mod_cast h
  exact hmono.trans (uavg_runs36_le ctx L ctx.Δ hn hΔ hval
    (by have := ctx.rounds_spec.2.2.2.1; omega) Ps π hsp hde)

end Combined

end BeyondImp036Runs

#print axioms BeyondImp036Runs.runs36_eq
#print axioms BeyondImp036Runs.hRoute36Calls_runs_eq
#print axioms BeyondImp036Runs.sum_hRoute36_runs_le
#print axioms BeyondImp036Runs.ordinaryRuns36_le_var
#print axioms BeyondImp036Runs.ordinaryRuns36_expect
#print axioms BeyondImp036Runs.uavg_ordinaryRuns36_le
#print axioms BeyondImp036Runs.uavg_hRuns36_le
#print axioms BeyondImp036Runs.uavg_runs36_le
#print axioms BeyondImp036Runs.uavg_activeRuns36_le
