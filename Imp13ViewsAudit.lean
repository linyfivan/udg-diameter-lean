module

public import Imp13OrderAudit
public import Imp13RepAudit
public import Imp11ViewStepAudit
public import Imp10CostAudit
public import Bfs74SeedsAudit
public import Imp13DriverAudit

namespace ImproveAudit

open Finset BaselineAudit UDG.Ram

section CostMath

variable {n : ℕ}

public theorem vw31_dualTraceBound_omViewRow (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (v : RoundPathView) (Y : Finset (Fin n)) :
    DualTraceBound Y (omViewRow point kind r σ v) 25 8 := by
  intro R
  rw [omViewRow_eq]
  set e := omViewPerm σ n v
  have hb := viewRow_dualTraceBound point kind r σ v Y (R.image e)
  rw [Finset.card_image_of_injective _ e.injective] at hb
  refine le_trans (le_of_eq ?_) hb
  unfold dualTraces
  have key : ∀ x, (R.image e).filter (fun i ↦ viewRow point kind r σ v i x = true) =
      (R.filter (fun i ↦ viewRow point kind r σ v (e i) x = true)).image e := by
    intro x
    rw [Finset.filter_image]
  simp_rw [key]
  have hc : (Y.image fun x ↦ (R.filter (fun i ↦ viewRow point kind r σ v (e i) x = true)).image e) =
      (Y.image fun x ↦ R.filter (fun i ↦ viewRow point kind r σ v (e i) x = true)).image
        (Finset.image e) := by
    rw [Finset.image_image]; rfl
  rw [hc]
  exact (Finset.card_image_of_injective _ (Finset.image_injective e.injective)).symm

@[expose] public def vw31Z (ctx : Section74Context n) (jr : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView) : ℕ :=
  ((viewRows (roundTag ctx.σ n) v).filter fun i ↦ raw (roundTableIndex jr i) = true).card

public theorem vw31_gordZ (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (o : GOrd ctx.rounds ctx.σ) :
    gordZ31 ctx raw o = vw31Z ctx (o.round (rounds31_pos ctx)) raw o.view := rfl

public theorem vw31_go31Z_le (ctx : Section74Context n) (jr : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView) :
    go31Z ctx jr raw v ≤ vw31Z ctx jr raw v := by
  have h := view74Blocks_sampleRowList ctx jr raw v (omViewSlots_nodup ctx.σ v)
    (omViewSlots_mem_iff ctx.σ v)
  unfold go31Z vw31Z
  rw [h.rows_eq, List.length_map, ← List.toFinset_card_of_nodup h.nodup]
  apply Finset.card_le_card
  intro i hi
  rw [List.mem_toFinset, h.mem_iff] at hi
  simp only [viewSample, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact Finset.mem_filter.mpr ⟨hi.1, hi.2⟩

public theorem vw31_topBits_le (ctx : Section74Context n) (jr : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView) :
    (univ.filter fun k ↦ go31TopBits ctx jr raw v k = true).card ≤ vw31Z ctx jr raw v := by
  unfold vw31Z
  refine Finset.card_le_card_of_injOn (omViewIdx ctx.σ n v) (fun k hk ↦ ?_)
    ((omViewIdx_injective ctx.σ n v).injOn)
  have hb := (Finset.mem_filter.mp hk).2
  exact Finset.mem_filter.mpr ⟨omViewIdx_mem ctx.σ n v k, hb⟩

public theorem vw31_shrinkS_le_three {K : ℕ} (hK : K ≤ 3276800) : shrinkS 25 8 K ≤ 3 := by
  unfold shrinkS
  suffices h : shrinkU 25 8 K ≤ 4 by omega
  by_contra hc
  have hne : shrinkU 25 8 K ≠ 0 := by omega
  have hP : 2 * 25 * shrinkU 25 8 K ^ 8 ≤ K :=
    Nat.findGreatest_of_ne_zero (P := fun u => 2 * 25 * u ^ 8 ≤ K) rfl hne
  have h5 : 5 ^ 8 ≤ shrinkU 25 8 K ^ 8 := Nat.pow_le_pow_left (by omega) 8
  have : (5 : ℕ) ^ 8 = 390625 := by norm_num
  omega

public theorem vw31_lg_le (n : ℕ) : lg31 n ≤ n + 1 := by
  unfold lg31
  apply Nat.clog_le_of_le_pow
  have := Nat.lt_two_pow_self (n := n + 1)
  omega

public theorem vw31_le_pow_lg (n : ℕ) : n ≤ 2 ^ lg31 n := by
  have := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
  unfold lg31
  omega

end CostMath

section Levels

variable {n : ℕ}

public theorem vw31_levels (ctx : Section74Context n) (hn : 0 < n) (jr : Fin ctx.rounds)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (v : RoundPathView)
    (hv : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (U : Fin (lay31D n) → Fin (lay31S n) → Fin (6 * n)) :
    let x0 : Fin n := ⟨0, hn⟩
    let ω := go31Tape hv U
    let Y0 := repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ
    let Ld := go31Depth ctx v jr x0 ω Y0
    Ld ≤ lg31 n ∧
      (∑ t ∈ range (Ld + 1), (go31Lvl ctx v jr x0 ω Y0 t).card) ≤ 2 * n ∧
      (∑ t ∈ range (Ld + 1), shrinkS 25 8 (go31Lvl ctx v jr x0 ω Y0 t).card) ≤
        12 * (vw31Z ctx jr raw v + 1) + 3 := by
  intro x0 ω Y0 Ld
  have hT := vw31_dualTraceBound_omViewRow ctx.point ctx.kind (ctx.radius jr) ctx.σ v
    (Finset.univ : Finset (Fin n))
  have hY0n : Y0.card ≤ n :=
    (card_repsK_le _ _ _).trans (Finset.card_image_le.trans (by simp))
  have hS : shrinkS 25 8 Y0.card ≤ lay31S n := shrinkS_mono hY0n
  have hall : ∀ i < Ld, omActive (omChoices x0) (go31Memb ctx v jr) 25 8 ω i
      (omLevel (omChoices x0) (go31Memb ctx v jr) 25 8 ω Y0 i) = true := by
    intro i hi
    have := Nat.find_min (go31_exists_depth ctx v jr x0 ω Y0) hi
    simpa using this
  have hL : omActive (omChoices x0) (go31Memb ctx v jr) 25 8 ω Ld
      (omLevel (omChoices x0) (go31Memb ctx v jr) 25 8 ω Y0 Ld) = false :=
    Nat.find_spec (go31_exists_depth ctx v jr x0 ω Y0)
  have hsub : Y0 ⊆ (Finset.univ : Finset (Fin n)) := Finset.subset_univ _

  have hD : Y0.card ≤ shrinkB 25 8 * 2 ^ lg31 n := by
    have := vw31_le_pow_lg n
    rw [shrinkB_25_8]
    omega
  refine ⟨om_depth_le (omChoices x0) (go31Memb ctx v jr) 25 8 (by norm_num) (by norm_num) hT ω Y0
    hsub hS (lg31 n) hD Ld hall, ?_, ?_⟩
  · exact (om_sum_levels_le (omChoices x0) (go31Memb ctx v jr) 25 8 (by norm_num) (by norm_num)
      hT ω Y0 hsub hS Ld hall).trans (by omega)
  ·
    have hsh := om_sum_shrink_le (omChoices x0) (go31Memb ctx v jr) 25 8 (by norm_num)
      (by norm_num) hT ω Y0 hsub hS Ld hall hL

    have hlab : ∀ x ∈ (Finset.univ : Finset (Fin n)), ∀ y ∈ (Finset.univ : Finset (Fin n)),
        go31TopLab ctx jr raw v x = go31TopLab ctx jr raw v y ↔
          topKey (go31Memb ctx v jr) (go31TopBits ctx jr raw v) x =
            topKey (go31Memb ctx v jr) (go31TopBits ctx jr raw v) y := fun x _ y _ ↦
      go31_topLabels_iff ctx jr raw v (view74Blocks_sampleRowList ctx jr raw v
        (omViewSlots_nodup ctx.σ v) (omViewSlots_mem_iff ctx.σ v)) x y
    have hY0eq : Y0 = repsK (omChoices x0) (topKey (go31Memb ctx v jr) (go31TopBits ctx jr raw v))
        Finset.univ :=
      (om_top_classes (omChoices x0) (go31Memb ctx v jr) (go31TopBits ctx jr raw v)
        Finset.univ (go31TopLab ctx jr raw v) hlab).1
    have hQ : Y0.card ≤ 25 * ((univ.filter fun k ↦ go31TopBits ctx jr raw v k = true).card + 1) ^ 8 := by
      rw [hY0eq]
      exact card_repsK_topKey_le (omChoices x0) (go31Memb ctx v jr) 25 8 hT _
    have hZ0 := vw31_topBits_le ctx jr raw v
    set Z0 := (univ.filter fun k ↦ go31TopBits ctx jr raw v k = true).card with hZ0def
    have hG := drawFactor_le_of_classes (c := 25) (d := 8) (by norm_num) (by norm_num) hQ
    obtain ⟨-, hc⟩ := drawCoeff_eight_bounds
    have hpos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / (8 : ℝ))) := by
      have : (2 : ℝ) ^ (-(1 / (8 : ℝ))) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      linarith
    have hcast : ((8 : ℕ) : ℝ) = 8 := by norm_num
    rw [hcast] at hG
    have hZr : (0 : ℝ) ≤ (Z0 : ℝ) + 1 := by positivity
    have hmain : ((∑ i ∈ range Ld, shrinkS 25 8 (go31Lvl ctx v jr x0 ω Y0 i).card : ℕ) : ℝ) ≤
        12 * ((Z0 : ℝ) + 1) := by
      refine hsh.trans (hG.trans ?_)
      rw [mul_div_right_comm]
      have : (2 : ℝ) ^ (-(1 / (8 : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / (8 : ℝ)))) ≤ 12 := by linarith
      nlinarith
    have hnat : (∑ i ∈ range Ld, shrinkS 25 8 (go31Lvl ctx v jr x0 ω Y0 i).card) ≤
        12 * (Z0 + 1) := by exact_mod_cast hmain

    have hKL : (go31Lvl ctx v jr x0 ω Y0 Ld).card ≤ 3276800 := by
      by_contra hc'
      have hB : shrinkB 25 8 < (go31Lvl ctx v jr x0 ω Y0 Ld).card := by
        rw [shrinkB_25_8]; omega
      have hLsub := omLevel_subset (omChoices x0) (go31Memb ctx v jr) 25 8 ω Y0 Ld
      have h2 := recOrder_reps_two_mul_le (omChoices x0) (go31Memb ctx v jr) 25 8 (by norm_num)
        (by norm_num) hT (ω Ld) _ (Finset.subset_univ _)
        ((shrinkS_mono ((Finset.card_le_card hLsub).trans hY0n)))
        hB
      have hB' : shrinkB 25 8 <
          (omLevel (omChoices x0) (go31Memb ctx v jr) 25 8 ω Y0 Ld).card := hB
      simp only [omActive, decide_eq_false_iff_not, not_and, not_lt] at hL
      have h3 := hL hB'
      unfold omReps at h3
      omega
    rw [Finset.sum_range_succ]
    have := vw31_shrinkS_le_three hKL
    omega

end Levels

section OrderCost

variable {n : ℕ}

public theorem vw31_arith {T0 n ℓ L Z Zg F Ss SK Up : ℕ} (hZ : Zg ≤ Z)
    (hS : Ss ≤ 12 * (Z + 1) + 3) (hK : SK ≤ 2 * n) (hUp : Up ≤ 84 * SK + 36 * (3 * n) + 87 * (L + 1))
    (hL : L ≤ ℓ) (hℓ : ℓ ≤ n + 1) (hF : F ≤ 73) :
    Zg * (T0 + 153 * (n + 1)) + (35 * n + 50) * Zg + 200 * (n + 1) * (F + 1) +
      229 * (n + 1) * (2 * ℓ + 1) + 70 * F + 29 * n + 180 +
      ((20 * n + 23) * (2 * ℓ) + 521 * n + 393) +
      ((T0 + 153 * (n + 1) + 35 * n + 346) * Ss + (40 * ℓ + 521) * SK +
        (L + 1) * (41 * n + 46 * ℓ + 1097)) +
      Up + 89 * n + 90 ≤
    32000 * (ℓ + 1) * ((Z + 1) * (T0 + n + 1)) := by
  set A := T0 + n + 1 with hA
  have hA1 : 1 ≤ A := by omega
  have hQ : A ≤ (Z + 1) * A := Nat.le_mul_of_pos_left _ (by omega)
  have hZQ : Zg * A ≤ (Z + 1) * A := Nat.mul_le_mul_right _ (by omega)
  have hQP : (Z + 1) * A ≤ (ℓ + 1) * ((Z + 1) * A) := Nat.le_mul_of_pos_left _ (by omega)
  have hLP : (ℓ + 1) * A ≤ (ℓ + 1) * ((Z + 1) * A) := Nat.mul_le_mul_left _ hQ
  have e : 32000 * (ℓ + 1) * ((Z + 1) * A) = 32000 * ((ℓ + 1) * ((Z + 1) * A)) := by ring
  rw [e]
  have t1 : Zg * (T0 + 153 * (n + 1)) + (35 * n + 50) * Zg ≤ 203 * (Zg * A) := by
    have : Zg * (T0 + 153 * (n + 1)) + (35 * n + 50) * Zg = Zg * (T0 + 188 * n + 203) := by ring
    rw [this, show 203 * (Zg * A) = Zg * (203 * A) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have t3 : 200 * (n + 1) * (F + 1) ≤ 14800 * A := by
    have : (n + 1) * (F + 1) ≤ A * 74 := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have t4 : 229 * (n + 1) * (2 * ℓ + 1) ≤ 458 * ((ℓ + 1) * A) := by
    have : (n + 1) * (2 * ℓ + 1) ≤ A * (2 * (ℓ + 1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have t6 : (20 * n + 23) * (2 * ℓ) ≤ 46 * ((ℓ + 1) * A) := by
    have : (20 * n + 23) * (2 * ℓ) ≤ (23 * A) * (2 * (ℓ + 1)) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have t8 : (T0 + 153 * (n + 1) + 35 * n + 346) * Ss ≤ 7485 * ((Z + 1) * A) := by
    have : (T0 + 153 * (n + 1) + 35 * n + 346) * Ss ≤ (499 * A) * (15 * (Z + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have t9 : (40 * ℓ + 521) * SK ≤ 1122 * ((ℓ + 1) * A) := by
    have : (40 * ℓ + 521) * SK ≤ (561 * (ℓ + 1)) * (2 * A) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have t10 : (L + 1) * (41 * n + 46 * ℓ + 1097) ≤ 1143 * ((ℓ + 1) * A) := by
    have : (L + 1) * (41 * n + 46 * ℓ + 1097) ≤ (ℓ + 1) * (1143 * A) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have t11 : 87 * (L + 1) ≤ 87 * ((ℓ + 1) * A) := by
    have : L + 1 ≤ (ℓ + 1) * A := le_trans (by omega) (Nat.le_mul_of_pos_right _ hA1)
    omega
  generalize (ℓ + 1) * ((Z + 1) * A) = P at *
  generalize (ℓ + 1) * A = LA at *
  generalize (Z + 1) * A = Q at *
  generalize Zg * A = ZA at *
  generalize Zg * (T0 + 153 * (n + 1)) + (35 * n + 50) * Zg = X1 at *
  generalize 200 * (n + 1) * (F + 1) = X3 at *
  generalize 229 * (n + 1) * (2 * ℓ + 1) = X4 at *
  generalize (20 * n + 23) * (2 * ℓ) = X6 at *
  generalize (T0 + 153 * (n + 1) + 35 * n + 346) * Ss = X8 at *
  generalize (40 * ℓ + 521) * SK = X9 at *
  generalize (L + 1) * (41 * n + 46 * ℓ + 1097) = X10 at *
  omega

public theorem vw31_levelSum_eq (T : ℕ → ℕ) (n L : ℕ) (K : ℕ → ℕ) :
    ∑ t ∈ range (L + 1), (go31LevelCost T n (K t) + 4) =
      (T n + 153 * (n + 1) + 35 * n + 346) * ∑ t ∈ range (L + 1), shrinkS 25 8 (K t) +
        (40 * Nat.clog 2 (n + 2) + 521) * ∑ t ∈ range (L + 1), K t +
        (L + 1) * (41 * n + 46 * Nat.clog 2 (n + 2) + 1097) := by
  rw [Finset.mul_sum, Finset.mul_sum,
    show (L + 1) * (41 * n + 46 * Nat.clog 2 (n + 2) + 1097) =
      ∑ t ∈ range (L + 1), (41 * n + 46 * Nat.clog 2 (n + 2) + 1097) by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul],
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  unfold go31LevelCost go31TailCost rowSteps
  ring

public theorem vw31_orderCost_le (T : ℕ → ℕ) (ctx : Section74Context n) (hn : 0 < n)
    (jr : Fin ctx.rounds) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (v : RoundPathView) (hv : 0 < (viewRows (roundTag ctx.σ n) v).card)
    (U : Fin (lay31D n) → Fin (lay31S n) → Fin (6 * n))
    (hF : (omViewSlots ctx.σ v).length ≤ 73) :
    go31OrderCost T ctx jr raw v ⟨0, hn⟩ (go31Tape hv U) ≤
      ordCharge31 T 32000 n (vw31Z ctx jr raw v) := by
  obtain ⟨hL, hK, hS⟩ := vw31_levels ctx hn jr raw v hv U
  set x0 : Fin n := ⟨0, hn⟩ with hx0
  set ω := go31Tape hv U with hω
  set Y0 := repsK (omChoices x0) (go31TopLab ctx jr raw v) Finset.univ with hY0
  set Ld := go31Depth ctx v jr x0 ω Y0 with hLd
  set SK := ∑ t ∈ range (Ld + 1), (go31Lvl ctx v jr x0 ω Y0 t).card with hSK
  have hup : go31UpPhi (go31Ym ctx v jr x0 ω Y0) (Ld + 1) ≤
      84 * SK + 36 * (3 * n) + 87 * (Ld + 1) := by
    unfold go31UpPhi
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, smul_eq_mul]
    have e1 : ∑ k ∈ range (Ld + 1), (go31Ym ctx v jr x0 ω Y0 (k + 1)).card = SK := rfl
    have e2 : ∑ k ∈ range (Ld + 1), (go31Ym ctx v jr x0 ω Y0 k).card ≤ 3 * n := by
      rw [Finset.sum_range_succ']
      have h1 : ∑ k ∈ range Ld, (go31Ym ctx v jr x0 ω Y0 (k + 1)).card ≤ SK :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      have h0 : (go31Ym ctx v jr x0 ω Y0 0).card = n := by simp [go31Ym]
      omega
    rw [e1]
    omega
  have hZ := vw31_go31Z_le ctx jr raw v
  have hℓ := vw31_lg_le n
  unfold go31OrderCost go31TopCost ordCharge31
  rw [vw31_levelSum_eq]
  unfold go31TailCost rowSteps
  exact vw31_arith hZ hS hK hup hL hℓ hF

end OrderCost

section Wrapper

variable {n : ℕ}

public theorem vw31_uCells {ctx : Section74Context n} {u : Draws31 ctx} {m : Mem (wordWidth 96 n)}
    (draws : DrawsAt31 ctx u m) (o : GOrd ctx.rounds ctx.σ) (i : Fin (lay31D n))
    (t : Fin (lay31S n)) :
    Holds m (lay31Draws n + (o.slot : ℕ) * (lay31D n * lay31S n) + i * lay31S n + t)
      (u (gordRow31 ctx o i) t) := by
  have h := draws.2 (gordRow31 ctx o i) t
  have e : lay31Draws n + (finProdFinEquiv (gordRow31 ctx o i, t) : ℕ) =
      lay31Draws n + (o.slot : ℕ) * (lay31D n * lay31S n) + i * lay31S n + t := by
    simp only [finProdFinEquiv_apply_val, gordRow31]
    ring
  rw [e] at h
  exact h

public theorem vw31_drHi {ctx : Section74Context n} {u : Draws31 ctx} {m : Mem (wordWidth 96 n)}
    (draws : DrawsAt31 ctx u m) (o : GOrd ctx.rounds ctx.σ) :
    lay31Draws n + (o.slot : ℕ) * (lay31D n * lay31S n) + lay31D n * lay31S n ≤ segBase n 28 := by
  have h1 := draws.1
  have hs := (o.slot).isLt
  have : ((o.slot : ℕ) + 1) * (lay31D n * lay31S n) ≤ K31 ctx * (lay31D n * lay31S n) :=
    Nat.mul_le_mul_right _ hs
  have e : K31 ctx * D31 n * S31 n = K31 ctx * (lay31D n * lay31S n) := by
    unfold D31 S31; ring
  rw [e] at h1
  nlinarith

public theorem vw31_radius (ctx : Section74Context n) (o : GOrd ctx.rounds ctx.σ) :
    o.radius ctx = ctx.radius (o.round (rounds31_pos ctx)) := by
  cases o <;> rfl

public theorem vw31_gord_eq (ctx : Section74Context n) (hn : 0 < n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (o : GOrd ctx.rounds ctx.σ) :
    gord31 ctx raw u o =
      omViewOrder ctx.point ctx.kind (ctx.radius (o.round (rounds31_pos ctx))) ctx.σ o.view
        (ordChoices (⟨0, hn⟩ : Fin n)) (fun _ ↦ ⟨0, GOrd.viewRows_pos hn ctx.sigmaPos o⟩)
        (o.round (rounds31_pos ctx)) raw
        (fun i s ↦ omModFin (GOrd.viewRows_pos hn ctx.sigmaPos o) (u (gordRow31 ctx o i) s)) := by
  unfold gord31
  rw [dite_eq_left hn]
  unfold machOrder31
  rw [vw31_radius]

@[expose] public def vw31OrdW (n c : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ (256 ≤ a ∧ a < seg n) ∨ (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
    (segBase n 28 ≤ a ∧ a < segBase n 29) ∨ (lay31OrdSlot n c ≤ a ∧ a < lay31OrdSlot n c + 2 * n)

set_option maxHeartbeats 4000000 in

public theorem vw31Order_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (o : GOrd ctx.rounds ctx.σ) (c : ℕ) (hc : c ≤ 72) {FT Dv P0 V : ℕ}
    (st : Static74 m ctx L) (ready : Ready n ctx m) (bits : View74TableBits ctx raw m)
    (dir : Dir31Extra m n) (draws : DrawsAt31 ctx u m)
    (fam : View74FamilyTable ctx (o.round (rounds31_pos ctx)) (omViewSlots ctx.σ o.view) FT m)
    (ftLo : regionBase n .rows + 256 ≤ FT)
    (ftD : FT + 4 * (omViewSlots ctx.σ o.view).length ≤ Dv)
    (dP : Dv + 2 * (omViewSlots ctx.σ o.view).length ≤ P0)
    (rowsEnd : P0 + n * n * ((omViewSlots ctx.σ o.view).length + 1) ≤ regionBase n .rows + seg n)
    (vIn : regionBase n .views ≤ V) (vEnd : V + 4 * n ≤ regionBase n .views + seg n)
    (hk : ctx.E - 4 * ctx.Δ + (o.round (rounds31_pos ctx) : ℕ) < 2 ^ wordWidth 96 n)
    (fCell : Holds m 160 (omViewSlots ctx.σ o.view).length) (ftCell : Holds m 161 FT)
    (jCell : Holds m 162 (o.round (rounds31_pos ctx) : ℕ)) (dCell : Holds m 163 Dv)
    (pCell : Holds m 164 P0) (vCell : Holds m 165 V) (rCell : Holds m 170 (segBase n 28))
    (drCell : Holds m 171 (lay31Draws n + (o.slot : ℕ) * (lay31D n * lay31S n)))
    (mCell : Holds m 172 (viewRows (roundTag ctx.σ n) o.view).card)
    (oCell : Holds m 174 (lay31OrdSlot n c)) :
    MemSpec (go31OrderProgram bfs) m fun k m' ↦
      OrderWords31 m' (lay31OrdSlot n c) (gordOrder31 ctx raw u o) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧ FrameOn (vw31OrdW n c) m m' ∧
      k ≤ ordCharge31 T 32000 n (gordZ31 ctx raw o) := by
  have hv := GOrd.viewRows_pos hn ctx.sigmaPos o
  have hσ := st.sigma_eq
  have hF : (omViewSlots ctx.σ o.view).length ≤ 73 := by
    have : (omViewSlots ctx.σ o.view).length ≤ 2 * ctx.σ + 1 := by
      unfold omViewSlots
      exact (List.length_filter_le _ _).trans (by simp)
    omega
  obtain ⟨-, -, -, -, -, d216, d217, -, -, -⟩ := dir
  have big := segments_fit n
  have top := (lay31_end_le n .draws).2
  have hs28 : segBase n 28 = 28 * seg n := rfl
  have hs29 : segBase n 29 = 29 * seg n := rfl
  have hs27 : segBase n 27 = 27 * seg n := rfl
  have hVi : regionBase n .views = 8 * seg n := by simp [regionBase, segBase, Region74.index]
  have hdr := vw31_drHi draws o
  have hs30 : segBase n 30 = 30 * seg n := rfl
  have hs37 : segBase n 37 = 37 * seg n := rfl
  have hBW : regionBase n .bfsWork = 4 * seg n := by simp [regionBase, segBase, Region74.index]
  have hLa : regionBase n .labels = 5 * seg n := by simp [regionBase, segBase, Region74.index]
  have hSo : regionBase n .sort = 7 * seg n := by simp [regionBase, segBase, Region74.index]
  obtain ⟨r1, r2⟩ := lay31_ordSlot_range (n := n) (N := n) hc le_rfl
  have oLo : segBase n 29 ≤ lay31OrdSlot n c := by unfold lay31OrdSlot lay31Ord; omega
  have dLo : lay31Draws n = segBase n 27 := rfl
  refine MemSpec.mono (go31Order_spec hbfs hn (o.round (rounds31_pos ctx)) raw o.view hv
    (fun i s ↦ u (gordRow31 ctx o i) s) st ready bits fam ftLo ftD dP rowsEnd vIn vEnd
    (by omega) (by omega) (by omega) (by omega) hk fCell ftCell jCell dCell pCell vCell rCell drCell
    mCell oCell d216 d217 (vw31_uCells draws o)) ?_
  rintro k m' ⟨outs, ready', st', fr, cost⟩
  have hg := vw31_gord_eq ctx hn raw u o
  obtain ⟨hnd, hlen⟩ := gord31_perm ctx raw u o
  refine ⟨?_, ready', st', fr.mono fun a h ↦ ?_, ?_⟩
  · rw [← hg] at outs
    exact go31_orderWords hnd hlen outs
  · unfold go31OrderW at h
    unfold vw31OrdW
    omega
  · exact cost.trans (vw31_orderCost_le T ctx hn _ raw o.view hv _ hF)

end Wrapper

section Programs

@[expose] public def vwFam (σ s : ℕ) : RoundRowFamily :=
  if s = 0 then .previousFull else if s ≤ σ then .typed s else .cumulative (s - σ)

@[expose] public def vwFlag (s : ℕ) : ℕ := if (familyParams 36 (vwFam 36 s)).1 then 1 else 0

@[expose] public def vwBaseOf (s : ℕ) : Stmt :=
  if s = 0 then copyWordCell 131 130 else bumpCell 130 129 193 s

@[expose] public def vwEntryTail (P stride e s : ℕ) : Stmt :=
  .seq (storeWordDeref 130 P (stride * e))
  (.seq (storeConstCell (vwFlag s) 150) (.seq (storeWordDeref 150 P (stride * e + 1))
  (.seq (storeConstCell (familyParams 36 (vwFam 36 s)).2.1 150)
  (.seq (storeWordDeref 150 P (stride * e + 2))
  (.seq (storeConstCell (familyParams 36 (vwFam 36 s)).2.2 150)
    (storeWordDeref 150 P (stride * e + 3)))))))

@[expose] public def vwEntry (P stride e s : ℕ) : Stmt := .seq (vwBaseOf s) (vwEntryTail P stride e s)

@[expose] public def vwRepExtra (e s : ℕ) : Stmt :=
  .seq (bumpCell 150 141 142 (famIdx31 36 (vwFam 36 s)))
  (.seq (storeWordDeref 150 168 (6 * e + 4))
  (.seq (bumpCell 150 140 144 (famIdx31 36 (vwFam 36 s))) (storeWordDeref 150 168 (6 * e + 5))))

@[expose] public def vwEntries (P stride : ℕ) : List ℕ → ℕ → Stmt
  | [], _ => skipStmt
  | s :: l, e => .seq (vwEntry P stride e s) (vwEntries P stride l (e + 1))

@[expose] public def vwRepEntries : List ℕ → ℕ → Stmt
  | [], _ => skipStmt
  | s :: l, e => .seq (vwEntry 168 6 e s) (.seq (vwRepExtra e s) (vwRepEntries l (e + 1)))

@[expose] public def vwBases : Stmt :=
  .seq (order74OpCells .mul 128 193 176)
  (.seq (bumpCell 129 226 128 73) (iteCell 176 (copyWordCell 129 131) (subCells 131 129 193)))

@[expose] public def vwGlueTail (len c : ℕ) : Stmt :=
  .seq (storeConstCell len 160)
  (.seq (copyWordCell 176 162)
  (.seq (addConstCell 163 161 12)
  (.seq (addConstCell 164 161 18)
  (.seq (copyWordCell 232 165)
  (.seq (copyWordCell 212 170)
  (.seq (order74OpCells .mul 132 216 217)
  (.seq (order74OpCells .mul 133 176 132)
  (.seq (bumpCell 171 213 133 72)
  (.seq (bumpCell 171 171 132 c)
  (.seq (storeConstCell 0 134)
  (.seq (bumpCell 172 134 193 len) (bumpCell 174 215 193 (2 * c)))))))))))))

@[expose] public def vwGlue (l : List ℕ) (c : ℕ) : Stmt :=
  .seq vwBases
  (.seq (addConstCell 161 230 256)
  (.seq (vwEntries 161 4 l 0) (vwGlueTail l.length c)))

@[expose] public def vwOrd (bfs : Stmt) (v : RoundPathView) (c : ℕ) : Stmt :=
  .seq (vwGlue ((omViewSlots 36 v).map Fin.val) c) (go31OrderProgram bfs)

@[expose] public def vwOrders (bfs : Stmt) : ℕ → Stmt
  | 0 => skipStmt
  | t + 1 => .seq (vwOrders bfs t)
      (.seq (vwOrd bfs (.search (t + 1)) (1 + t)) (vwOrd bfs (.auxiliary (t + 1)) (37 + t)))

@[expose] public def vwInit (bfs : Stmt) : Stmt :=
  iteCell 176 (vwOrd bfs .previousFull 0) skipStmt

@[expose] public def vwRepSetup : Stmt :=
  .seq (copyWordCell 214 140)
  (.seq (order74OpCells .add 141 214 195)
  (.seq (order74OpCells .add 146 193 193)
  (.seq (addConstCell 142 146 1)
  (.seq (order74OpCells .mul 144 193 193)
  (.seq (bumpCell 168 141 142 73)
  (.seq vwBases
  (.seq (vwRepEntries (List.range 72) 0)
  (.seq (storeConstCell 72 167) (order74OpCells .add 152 202 176)))))))))

@[expose] public def round31Views (bfs : Stmt) : Stmt :=
  .seq (vwInit bfs) (.seq (vwOrders bfs 36) (.seq vwRepSetup (rp31Loop bfs)))

end Programs

section Entries

variable {n : ℕ}

@[expose] public def VwEntry (n j FT stride e s : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  Holds m (FT + stride * e) (regionBase n .table + familyBitOffset 36 n j s) ∧
  m (BitVec.ofNat _ (FT + stride * e + 1)) =
    some (.word (bitWord _ (familyParams 36 (vwFam 36 s)).1)) ∧
  Holds m (FT + stride * e + 2) (familyParams 36 (vwFam 36 s)).2.1 ∧
  Holds m (FT + stride * e + 3) (familyParams 36 (vwFam 36 s)).2.2

@[expose] public def VwRepEntry (n j FT e s : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  VwEntry n j FT 6 e s m ∧
  Holds m (FT + 6 * e + 4) (repIdBase31 n (famIdx31 36 (vwFam 36 s))) ∧
  Holds m (FT + 6 * e + 5) (repTabBase31 n (famIdx31 36 (vwFam 36 s)))

public theorem vw_params_le {s : ℕ} (hs : s ≤ 72) :
    (familyParams 36 (vwFam 36 s)).2.1 ≤ 72 ∧ (familyParams 36 (vwFam 36 s)).2.2 ≤ 72 ∧
      vwFlag s < 2 ∧ famIdx31 36 (vwFam 36 s) ≤ 73 := by
  unfold vwFlag
  by_cases h0 : s = 0
  · simp [vwFam, h0, familyParams, famIdx31]
  · by_cases h1 : s ≤ 36
    · simp [vwFam, h0, h1, familyParams, famIdx31]; omega
    · simp [vwFam, h0, h1, familyParams, famIdx31]; omega

public theorem vw_flag_word (w s : ℕ) :
    BitVec.ofNat w (vwFlag s) = bitWord w (familyParams 36 (vwFam 36 s)).1 := by
  unfold vwFlag bitWord
  split_ifs <;> rfl

public theorem VwEntry.frame {j FT stride e s : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : VwEntry n j FT stride e s m) (fr : FrameOn W m m')
    (off : ∀ i, FT + stride * e ≤ i → i < FT + stride * e + 4 → ¬ W i)
    (top : FT + stride * e + 4 ≤ 2 ^ wordWidth 96 n) : VwEntry n j FT stride e s m' := by
  obtain ⟨a, b, c, d⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact a
  · rw [fr.read (by omega) (off _ (by omega) (by omega))]; exact b
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact c
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact d

public theorem VwRepEntry.frame {j FT e s : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : VwRepEntry n j FT e s m) (fr : FrameOn W m m')
    (off : ∀ i, FT + 6 * e ≤ i → i < FT + 6 * e + 6 → ¬ W i)
    (top : FT + 6 * e + 6 ≤ 2 ^ wordWidth 96 n) : VwRepEntry n j FT e s m' := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨a.frame fr (fun i l u ↦ off i l (by omega)) (by omega), ?_, ?_⟩
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact b
  · rw [Holds, fr.read (by omega) (off _ (by omega) (by omega))]; exact c

set_option maxHeartbeats 1000000 in
public theorem vwBaseOf_spec {m : Mem (wordWidth 96 n)} {s j : ℕ}
    (c129 : Holds m 129 (regionBase n .table + 73 * (n * j)))
    (c131 : Holds m 131 (regionBase n .table + familyBitOffset 36 n j 0)) (c193 : Holds m 193 n) :
    MemSpec (vwBaseOf s) m fun k m' ↦
      Holds m' 130 (regionBase n .table + familyBitOffset 36 n j s) ∧
      FrameOn (fun i ↦ i = 130) m m' ∧ k ≤ s + 7 := by
  have big := word_big n
  unfold vwBaseOf
  by_cases hs0 : s = 0
  · subst hs0
    rw [ite_eq_left rfl]
    mlast copyWordCell_spec c131
    exact ⟨by simp only [Holds, cellUpdate_same], by vr_frame, by omega⟩
  · rw [ite_eq_right hs0]
    mlast bumpCell_spec (mult := s) c129 c193
    refine ⟨?_, by vr_frame, by omega⟩
    simp only [Holds, cellUpdate_same]
    refine holds_word_congr ?_
    unfold familyBitOffset
    rw [ite_eq_right (by omega)]
    ring

set_option maxHeartbeats 2000000 in
public theorem vwEntryTail_spec {m : Mem (wordWidth 96 n)} {P stride e s FT B : ℕ} (hs : s ≤ 72)
    (hst : 4 ≤ stride) (hP : P < 256) (hP150 : P ≠ 150) (lowFT : 256 ≤ FT)
    (top : FT + stride * e + stride < 2 ^ wordWidth 96 n) (c130 : Holds m 130 B)
    (cP : Holds m P FT) :
    MemSpec (vwEntryTail P stride e s) m fun k m' ↦
      Holds m' (FT + stride * e) B ∧
      m' (BitVec.ofNat _ (FT + stride * e + 1)) =
        some (.word (bitWord _ (familyParams 36 (vwFam 36 s)).1)) ∧
      Holds m' (FT + stride * e + 2) (familyParams 36 (vwFam 36 s)).2.1 ∧
      Holds m' (FT + stride * e + 3) (familyParams 36 (vwFam 36 s)).2.2 ∧
      Holds m' P FT ∧
      FrameOn (fun i ↦ i = 150 ∨ (FT + stride * e ≤ i ∧ i < FT + stride * e + stride)) m m' ∧
      k ≤ 40 := by
  have big := word_big n
  obtain ⟨p1, p2, pf, -⟩ := vw_params_le hs
  unfold vwEntryTail
  mstep storeWordDeref_spec (off := stride * e) c130 cP
  mstep storeConstCell_spec (k := vwFlag s) (dst := 150) (by omega) (by omega)
  mstep storeWordDeref_spec (off := stride * e + 1) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := (familyParams 36 (vwFam 36 s)).2.1) (dst := 150) (by omega)
    (by omega)
  mstep storeWordDeref_spec (off := stride * e + 2) (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := (familyParams 36 (vwFam 36 s)).2.2) (dst := 150) (by omega)
    (by omega)
  mlast storeWordDeref_spec (off := stride * e + 3) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], ?_, by cell_read [Holds, Nat.add_assoc],
    by cell_read [Holds, Nat.add_assoc], by cell_read [Holds], by vr_frame, by omega⟩
  rw [← vw_flag_word]
  cell_read [Nat.add_assoc]

public theorem vwEntry_spec {m : Mem (wordWidth 96 n)} {P stride e s FT j : ℕ} (hs : s ≤ 72)
    (hst : 4 ≤ stride) (hP : P < 256) (hP130 : P ≠ 130) (hP150 : P ≠ 150) (lowFT : 256 ≤ FT)
    (top : FT + stride * e + stride < 2 ^ wordWidth 96 n)
    (c129 : Holds m 129 (regionBase n .table + 73 * (n * j)))
    (c131 : Holds m 131 (regionBase n .table + familyBitOffset 36 n j 0)) (c193 : Holds m 193 n)
    (cP : Holds m P FT) :
    MemSpec (vwEntry P stride e s) m fun k m' ↦
      VwEntry n j FT stride e s m' ∧
      FrameOn (fun i ↦ i = 130 ∨ i = 150 ∨ (FT + stride * e ≤ i ∧ i < FT + stride * e + stride))
        m m' ∧ k ≤ 120 := by
  have big := word_big n
  unfold vwEntry
  refine MemSpec.bind (vwBaseOf_spec (s := s) c129 c131 c193) ?_
  rintro k₁ m₁ ⟨b130, f₁, cost₁⟩
  have cP₁ : Holds m₁ P FT := by rw [Holds, f₁.read (by omega) (by omega)]; exact cP
  refine MemSpec.mono (vwEntryTail_spec hs hst hP hP150 lowFT top b130 cP₁) ?_
  rintro k₂ m₂ ⟨w0, w1, w2, w3, -, f₂, cost₂⟩
  refine ⟨⟨w0, w1, w2, w3⟩, (f₁.mono fun i h ↦ by omega).trans (f₂.mono fun i h ↦ by omega),
    by omega⟩

end Entries

section Tables

variable {n : ℕ}

set_option maxHeartbeats 1000000 in
public theorem vwRepExtra_spec {m : Mem (wordWidth 96 n)} {e s FT : ℕ} (hs : s ≤ 72)
    (lowFT : 256 ≤ FT) (top : FT + 6 * e + 6 < 2 ^ wordWidth 96 n)
    (c140 : Holds m 140 (lay31RepTab n)) (c141 : Holds m 141 (lay31RepIdArr n))
    (c142 : Holds m 142 (2 * n + 1)) (c144 : Holds m 144 (n * n)) (c168 : Holds m 168 FT) :
    MemSpec (vwRepExtra e s) m fun k m' ↦
      Holds m' (FT + 6 * e + 4) (repIdBase31 n (famIdx31 36 (vwFam 36 s))) ∧
      Holds m' (FT + 6 * e + 5) (repTabBase31 n (famIdx31 36 (vwFam 36 s))) ∧
      FrameOn (fun i ↦ i = 150 ∨ (FT + 6 * e + 4 ≤ i ∧ i < FT + 6 * e + 6)) m m' ∧ k ≤ 200 := by
  have big := word_big n
  obtain ⟨-, -, -, pf⟩ := vw_params_le hs
  unfold vwRepExtra
  mstep bumpCell_spec (dst := 150) (mult := famIdx31 36 (vwFam 36 s)) c141 c142
  mstep storeWordDeref_spec (off := 6 * e + 4) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 150) (mult := famIdx31 36 (vwFam 36 s)) (by cell_read)
    (by cell_read)
  mlast storeWordDeref_spec (off := 6 * e + 5) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds, Nat.add_assoc, repIdBase31], by cell_read [Holds, Nat.add_assoc,
    repTabBase31, lay31RepTable], by vr_frame, by omega⟩

public theorem vwEntries_spec {P stride FT j : ℕ} (hst : 4 ≤ stride) (hP : P < 256)
    (hP130 : P ≠ 130) (hP150 : P ≠ 150) (lowFT : 256 ≤ FT) :
    ∀ (l : List ℕ) (e : ℕ) (m : Mem (wordWidth 96 n)), (∀ s ∈ l, s ≤ 72) →
      FT + stride * (e + l.length) < 2 ^ wordWidth 96 n →
      Holds m 129 (regionBase n .table + 73 * (n * j)) →
      Holds m 131 (regionBase n .table + familyBitOffset 36 n j 0) → Holds m 193 n →
      Holds m P FT →
      MemSpec (vwEntries P stride l e) m fun k m' ↦
        (∀ i (h : i < l.length), VwEntry n j FT stride (e + i) l[i] m') ∧
        FrameOn (fun a ↦ a = 130 ∨ a = 150 ∨ (FT + stride * e ≤ a ∧ a < FT + stride * (e + l.length)))
          m m' ∧ k ≤ 120 * l.length + 1 := by
  have big := word_big n
  intro l
  induction l with
  | nil =>
    intro e m _ _ _ _ _ _
    unfold vwEntries
    mlast skipStmt_spec m
    exact ⟨fun i h ↦ absurd h (by simp), FrameOn.refl _ _, by simp⟩
  | cons s l ih =>
    intro e m hl top c129 c131 c193 cP
    simp only [List.length_cons] at top ⊢
    have hst1 : FT + stride * e + stride ≤ FT + stride * (e + (l.length + 1)) := by
      have : stride * (e + 1) ≤ stride * (e + (l.length + 1)) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    unfold vwEntries
    refine MemSpec.bind (vwEntry_spec (j := j) (hl s List.mem_cons_self) hst hP hP130 hP150 lowFT
      (by omega) c129 c131 c193 cP) ?_
    rintro k₁ m₁ ⟨E0, f₁, cost₁⟩
    have keep : ∀ a v, Holds m a v → a < 256 → a ≠ 130 → a ≠ 150 → Holds m₁ a v :=
      fun a v h ha h1 h2 ↦ by rw [Holds, f₁.read (by omega) (by omega)]; exact h
    have e1 : FT + stride * (e + 1 + l.length) = FT + stride * (e + (l.length + 1)) := by ring_nf
    refine MemSpec.mono (ih (e + 1) m₁ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      (by rw [e1]; exact top) (keep _ _ c129 (by omega) (by omega) (by omega))
      (keep _ _ c131 (by omega) (by omega) (by omega))
      (keep _ _ c193 (by omega) (by omega) (by omega)) (keep _ _ cP hP hP130 hP150)) ?_
    rintro k₂ m₂ ⟨Es, f₂, cost₂⟩
    have hmul : stride * (e + 1) = stride * e + stride := by ring
    have h2 : stride * (e + 1 + l.length) = stride * e + stride + stride * l.length := by ring
    have h3 : stride * (e + (l.length + 1)) = stride * e + stride * l.length + stride := by ring
    refine ⟨fun i hi ↦ ?_, (f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_), ?_⟩
    · cases i with
      | zero =>
        exact E0.frame f₂ (fun a l1 l2 h ↦ by rcases h with h | h | h <;> omega) (by omega)
      | succ i =>
        have := Es i (by simpa using hi)
        simp only [List.getElem_cons_succ]
        rw [show e + (i + 1) = e + 1 + i by omega]
        exact this
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · omega

public theorem vwRepEntries_spec {FT j : ℕ} (lowFT : 256 ≤ FT) :
    ∀ (l : List ℕ) (e : ℕ) (m : Mem (wordWidth 96 n)), (∀ s ∈ l, s ≤ 72) →
      FT + 6 * (e + l.length) < 2 ^ wordWidth 96 n →
      Holds m 129 (regionBase n .table + 73 * (n * j)) →
      Holds m 131 (regionBase n .table + familyBitOffset 36 n j 0) → Holds m 193 n →
      Holds m 140 (lay31RepTab n) → Holds m 141 (lay31RepIdArr n) →
      Holds m 142 (2 * n + 1) → Holds m 144 (n * n) → Holds m 168 FT →
      MemSpec (vwRepEntries l e) m fun k m' ↦
        (∀ i (h : i < l.length), VwRepEntry n j FT (e + i) l[i] m') ∧
        FrameOn (fun a ↦ a = 130 ∨ a = 150 ∨ (FT + 6 * e ≤ a ∧ a < FT + 6 * (e + l.length)))
          m m' ∧ k ≤ 320 * l.length + 1 := by
  have big := word_big n
  intro l
  induction l with
  | nil =>
    intro e m _ _ _ _ _ _ _ _ _ _
    unfold vwRepEntries
    mlast skipStmt_spec m
    exact ⟨fun i h ↦ absurd h (by simp), FrameOn.refl _ _, by simp⟩
  | cons s l ih =>
    intro e m hl top c129 c131 c193 c140 c141 c142 c144 c168
    simp only [List.length_cons] at top ⊢
    have hs := hl s List.mem_cons_self
    have hst1 : FT + 6 * e + 6 ≤ FT + 6 * (e + (l.length + 1)) := by omega
    unfold vwRepEntries
    refine MemSpec.bind (vwEntry_spec (j := j) hs (show 4 ≤ 6 by norm_num) (show 168 < 256 by norm_num)
      (by norm_num) (by norm_num) lowFT (by omega) c129 c131 c193 c168) ?_
    rintro k₁ m₁ ⟨E0, f₁, cost₁⟩
    have keep₁ : ∀ a v, Holds m a v → a < 256 → a ≠ 130 → a ≠ 150 → Holds m₁ a v :=
      fun a v h ha h1 h2 ↦ by rw [Holds, f₁.read (by omega) (by omega)]; exact h
    refine MemSpec.bind (vwRepExtra_spec (e := e) hs lowFT (by omega)
      (keep₁ _ _ c140 (by omega) (by omega) (by omega)) (keep₁ _ _ c141 (by omega) (by omega)
        (by omega)) (keep₁ _ _ c142 (by omega) (by omega) (by omega))
      (keep₁ _ _ c144 (by omega) (by omega) (by omega))
      (keep₁ _ _ c168 (by omega) (by omega) (by omega))) ?_
    rintro k₂ m₂ ⟨x4, x5, f₂, cost₂⟩
    have keep₂ : ∀ a v, Holds m a v → a < 256 → a ≠ 130 → a ≠ 150 → Holds m₂ a v :=
      fun a v h ha h1 h2 ↦ by
        rw [Holds, f₂.read (by omega) (by omega), f₁.read (by omega) (by omega)]; exact h
    have E0' : VwEntry n j FT 6 e s m₂ :=
      E0.frame f₂ (fun a l1 l2 h ↦ by rcases h with h | h <;> omega) (by omega)
    have e1 : FT + 6 * (e + 1 + l.length) = FT + 6 * (e + (l.length + 1)) := by ring_nf
    refine MemSpec.mono (ih (e + 1) m₂ (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx))
      (by rw [e1]; exact top) (keep₂ _ _ c129 (by omega) (by omega) (by omega))
      (keep₂ _ _ c131 (by omega) (by omega) (by omega))
      (keep₂ _ _ c193 (by omega) (by omega) (by omega))
      (keep₂ _ _ c140 (by omega) (by omega) (by omega))
      (keep₂ _ _ c141 (by omega) (by omega) (by omega))
      (keep₂ _ _ c142 (by omega) (by omega) (by omega))
      (keep₂ _ _ c144 (by omega) (by omega) (by omega))
      (keep₂ _ _ c168 (by omega) (by omega) (by omega))) ?_
    rintro k₃ m₃ ⟨Es, f₃, cost₃⟩
    refine ⟨fun i hi ↦ ?_, ((f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_)).trans
      (f₃.mono fun a h ↦ ?_), ?_⟩
    · cases i with
      | zero =>
        refine VwRepEntry.frame ⟨E0', ?_, ?_⟩ f₃ (fun a l1 l2 h ↦ by rcases h with h | h | h <;> omega)
          (by omega)
        · simpa using x4
        · simpa using x5
      | succ i =>
        have := Es i (by simpa using hi)
        simp only [List.getElem_cons_succ]
        rw [show e + (i + 1) = e + 1 + i by omega]
        exact this
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h.1, by omega⟩)
    · rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · omega

end Tables

section Glue

variable {n : ℕ}

public theorem vw_slotFamily (σ : ℕ) (s : Fin (2 * σ + 1)) : slotFamily σ s = vwFam σ s := rfl

public theorem vw31_famTable {ctx : Section74Context n} (hσ : ctx.σ = 36) (j : Fin ctx.rounds)
    (v : RoundPathView) {FT : ℕ} {m : Mem (wordWidth 96 n)}
    (h : ∀ i (hi : i < ((omViewSlots 36 v).map Fin.val).length),
      VwEntry n j FT 4 (0 + i) ((omViewSlots 36 v).map Fin.val)[i] m) :
    View74FamilyTable ctx j (omViewSlots ctx.σ v) FT m := by
  have hl : (omViewSlots ctx.σ v).map Fin.val = (omViewSlots 36 v).map Fin.val := by rw [hσ]
  intro f hf
  have hf' : f < ((omViewSlots 36 v).map Fin.val).length := by
    rw [← hl, List.length_map]; exact hf
  have hh := h f hf'
  have e1 : ((omViewSlots 36 v).map Fin.val)[f] = ((omViewSlots ctx.σ v)[f] : ℕ) := by
    rw [List.getElem_of_eq hl.symm]; simp
  rw [e1, Nat.zero_add] at hh
  rw [vw_slotFamily]
  generalize ((omViewSlots ctx.σ v)[f] : ℕ) = x at hh ⊢
  rw [hσ]
  exact hh

public theorem vw31_repTable {ctx : Section74Context n} (hσ : ctx.σ = 36) (j : Fin ctx.rounds)
    {FT : ℕ} {m : Mem (wordWidth 96 n)}
    (h : ∀ i (hi : i < (List.range 72).length), VwRepEntry n j FT (0 + i) (List.range 72)[i] m) :
    Rp31FamTable ctx j (rp31Slots ctx.σ) FT m := by
  intro i hi
  have hi' : i < (List.range 72).length := by rw [rp31Slots_length] at hi; simp; omega
  have hh := h i hi'
  simp only [List.getElem_range, Nat.zero_add] at hh
  rw [vw_slotFamily, rp31Slots_getElem]
  obtain ⟨⟨a, b, c, d⟩, e, f⟩ := hh
  rw [hσ]
  exact ⟨a, b, c, d, e, f⟩

set_option maxHeartbeats 2000000 in

public theorem vwBases_spec {m : Mem (wordWidth 96 n)} {j TB : ℕ} (hjw : j < 2 ^ wordWidth 96 n)
    (c193 : Holds m 193 n) (c226 : Holds m 226 TB) (jc : Holds m 176 j) :
    MemSpec vwBases m fun k m' ↦
      Holds m' 129 (TB + 73 * (n * j)) ∧ Holds m' 131 (TB + familyBitOffset 36 n j 0) ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 132) m m' ∧ k ≤ 120 := by
  have big := word_big n
  unfold vwBases
  mstep order74MulCells_spec (dst := 128) c193 jc
  mstep bumpCell_spec (dst := 129) (mult := 73) (by cell_read) (by cell_read)
  by_cases hj0 : j = 0
  · subst hj0
    have jc0 : (cellUpdate (cellUpdate m 128 (.word (BitVec.ofNat (wordWidth 96 n) (n * 0)))) 129
        (.word (BitVec.ofNat (wordWidth 96 n) (TB + 73 * (n * 0))))) (BitVec.ofNat _ 176) =
        some (.word 0) := by
      simp (disch := omega) only [cellUpdate_other]; rw [jc]; rfl
    refine MemSpec.iteCell_zero jc0 ?_
    mlast copyWordCell_spec (dst := 131) (by cell_read)
    refine ⟨by cell_read [Holds], ?_, by vr_frame, by omega⟩
    simp only [Holds, cellUpdate_same]
    exact holds_word_congr (by simp [familyBitOffset])
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ j) (by cell_read)
      (ofNat_word_ne_zero (by omega) hjw) ?_
    have hle : n ≤ TB + 73 * (n * j) := by
      have : n ≤ n * j := Nat.le_mul_of_pos_right _ (by omega)
      omega
    mlast subCells_spec (dst := 131) (by cell_read) (by cell_read) (by omega) (by omega) (by omega)
      (by omega) hle
    refine ⟨by cell_read [Holds], ?_, by vr_frame, by omega⟩
    simp only [Holds, cellUpdate_same]
    refine holds_word_congr ?_
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    unfold familyBitOffset
    rw [ite_eq_left ⟨rfl, by omega⟩]
    have e1 : 73 * (n * (j' + 1)) = 73 * (n * j') + 72 * n + n := by ring
    have e2 : n * (2 * 36) + (2 * 36 + 1) * n * (j' + 1 - 1) = 72 * n + 73 * (n * j') := by
      rw [Nat.add_sub_cancel]; ring
    rw [e1, e2]
    omega

set_option maxHeartbeats 4000000 in
public theorem vwGlueTail_spec {m : Mem (wordWidth 96 n)} {len c j FT V : ℕ}
    (hc : c ≤ 72) (hlen : len ≤ 3)
    (c161 : Holds m 161 FT) (c176 : Holds m 176 j) (c193 : Holds m 193 n)
    (c212 : Holds m 212 (segBase n 28)) (c213 : Holds m 213 (lay31Draws n))
    (c215 : Holds m 215 (lay31Ord n)) (c216 : Holds m 216 (lay31D n))
    (c217 : Holds m 217 (lay31S n)) (c232 : Holds m 232 V) :
    MemSpec (vwGlueTail len c) m fun k m' ↦
      Holds m' 160 len ∧ Holds m' 161 FT ∧ Holds m' 162 j ∧ Holds m' 163 (FT + 12) ∧
      Holds m' 164 (FT + 18) ∧ Holds m' 165 V ∧ Holds m' 170 (segBase n 28) ∧
      Holds m' 171 (lay31Draws n + (72 * j + c) * (lay31D n * lay31S n)) ∧
      Holds m' 172 (len * n) ∧ Holds m' 174 (lay31OrdSlot n c) ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 176 ∧ a ≠ 161) m m' ∧ k ≤ 400 := by
  have big := word_big n
  unfold vwGlueTail
  mstep storeConstCell_spec (k := len) (dst := 160) (by omega) (by omega)
  mstep copyWordCell_spec (dst := 162) (v := BitVec.ofNat _ j) (by cell_read)
  mstep addConstCell_spec (dst := 163) (k := 12) (a := FT) (by cell_read)
  mstep addConstCell_spec (dst := 164) (k := 18) (a := FT) (by cell_read)
  mstep copyWordCell_spec (dst := 165) (v := BitVec.ofNat _ V) (by cell_read)
  mstep copyWordCell_spec (dst := 170) (v := BitVec.ofNat _ (segBase n 28)) (by cell_read)
  mstep order74MulCells_spec (dst := 132) (a := lay31D n) (b := lay31S n) (by cell_read)
    (by cell_read)
  mstep order74MulCells_spec (dst := 133) (a := j) (b := lay31D n * lay31S n) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (dst := 171) (mult := 72) (a := lay31Draws n)
    (b := j * (lay31D n * lay31S n)) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 171) (mult := c)
    (a := lay31Draws n + 72 * (j * (lay31D n * lay31S n))) (b := lay31D n * lay31S n)
    (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 134) (by omega) (by omega)
  mstep bumpCell_spec (dst := 172) (mult := len) (a := 0) (b := n) (by cell_read) (by cell_read)
  mlast bumpCell_spec (dst := 174) (mult := 2 * c) (a := lay31Ord n) (b := n) (by cell_read)
    (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, ?_, ?_, by vr_frame,
    by omega⟩
  · simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    exact holds_word_congr (by ring)
  · simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same]
    exact holds_word_congr (by ring)
  · simp (disch := omega) only [Holds, cellUpdate_same]
    exact holds_word_congr (by unfold lay31OrdSlot; ring)

set_option maxHeartbeats 4000000 in

public theorem vwGlue_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dir : Dir31Extra m n) {j : ℕ}
    (hjw : j < 2 ^ wordWidth 96 n) (jc : Holds m 176 j) {l : List ℕ} {c : ℕ}
    (hl : ∀ s ∈ l, s ≤ 72) (hlen : l.length ≤ 3) (hc : c ≤ 72) :
    MemSpec (vwGlue l c) m fun k m' ↦
      (∀ i (h : i < l.length), VwEntry n j (regionBase n .rows + 256) 4 (0 + i) l[i] m') ∧
      Holds m' 160 l.length ∧ Holds m' 161 (regionBase n .rows + 256) ∧ Holds m' 162 j ∧
      Holds m' 163 (regionBase n .rows + 256 + 12) ∧ Holds m' 164 (regionBase n .rows + 256 + 18) ∧
      Holds m' 165 (regionBase n .views) ∧ Holds m' 170 (segBase n 28) ∧
      Holds m' 171 (lay31Draws n + (72 * j + c) * (lay31D n * lay31S n)) ∧
      Holds m' 172 (l.length * n) ∧ Holds m' 174 (lay31OrdSlot n c) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 176) ∨
        (regionBase n .rows + 256 ≤ a ∧ a < regionBase n .rows + 256 + 4 * l.length)) m m' ∧
      k ≤ 2000 := by
  have big := word_big n
  have fit := segments_fit n
  have hRw : regionBase n .rows = 6 * seg n := by simp [regionBase, segBase, Region74.index]
  have low := low_le_seg n
  obtain ⟨-, d212, d213, -, d215, d216, d217, -, -, -⟩ := dir
  have dd := st.dirs.dir
  have d193 : Holds m 193 n := dd.1
  have d226 : Holds m 226 (regionBase n .table) := dd.2.2.2.2 .table
  have d230 : Holds m 230 (regionBase n .rows) := dd.2.2.2.2 .rows
  have d232 : Holds m 232 (regionBase n .views) := dd.2.2.2.2 .views
  unfold vwGlue
  refine MemSpec.bind (vwBases_spec hjw d193 d226 jc) ?_
  rintro k₁ m₁ ⟨b129, b131, f₁, cost₁⟩
  have k₁h : ∀ a v, Holds m a v → a < 256 → (a < 128 ∨ 132 ≤ a) → Holds m₁ a v :=
    fun a v h ha h' ↦ by rw [Holds, f₁.read (by omega) (by omega)]; exact h
  mstep addConstCell_spec (dst := 161) (k := 256) (k₁h _ _ d230 (by norm_num) (by norm_num))
  have e193 := k₁h _ _ d193 (by norm_num) (by norm_num)
  refine MemSpec.bind (vwEntries_spec (n := n) (P := 161) (stride := 4)
    (FT := regionBase n .rows + 256) (j := j) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) l 0 _ hl (by omega) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds])) ?_
  rintro k₂ m₂ ⟨Es, f₂, cost₂⟩
  have k₂h : ∀ a v, Holds m a v → a < 256 → (a < 128 ∨ 132 ≤ a) → a ≠ 130 → a ≠ 150 →
      a ≠ 161 → Holds m₂ a v := fun a v h ha h' h1 h2 h3 ↦ by
    rw [Holds, f₂.read (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact k₁h a v h ha h'
  have c161 : Holds m₂ 161 (regionBase n .rows + 256) := by
    rw [Holds, f₂.read (by omega) (by omega)]
    simp only [cellUpdate_same]
  refine MemSpec.mono (vwGlueTail_spec (len := l.length) (c := c) hc hlen c161
    (k₂h _ _ jc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d193 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d212 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d213 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d215 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d216 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d217 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (k₂h _ _ d232 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))) ?_
  rintro k₃ m₃ ⟨t160, t161, t162, t163, t164, t165, t170, t171, t172, t174, f₃, cost₃⟩
  refine ⟨fun i hi ↦ (Es i hi).frame f₃ (fun a l1 l2 h ↦ by omega) (by omega), t160, t161, t162,
    t163, t164, t165, t170, t171, t172, t174, ?_, by omega⟩
  refine ((f₁.mono fun a h ↦ Or.inl (by omega)).trans
    (FrameOn.update (FrameOn.refl _ _) (by omega) (Or.inl (by omega)))).trans
    ((f₂.mono fun a h ↦ ?_).trans (f₃.mono fun a h ↦ Or.inl (by omega)))
  rcases h with h | h | h
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h.1, by simpa using h.2⟩

end Glue

section OrdCall

variable {n : ℕ}

public theorem vw31_E_lt {w : ℕ} {m : Mem w} {ctx : Section74Context n} {L : StaticData74 n}
    (h : Static74 m ctx L) (npos : 0 < n) : ctx.E < n := by
  rw [h.E_eq]
  have conn : ctx.graph.Connected := h.valid.connected
  have bot : (⊥ : ℕ) < n := by rw [Nat.bot_eq_zero]; exact npos
  unfold StaticData74.E
  refine (Finset.sup_lt_iff bot).mpr fun v _ ↦ ?_
  unfold StaticData74.ecc
  exact (Finset.sup_lt_iff bot).mpr fun t _ ↦ piece74_dist_lt conn v t

public theorem vw31_hk {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} (st : Static74 m ctx L)
    (bits : View74TableBits ctx raw m) (npos : 0 < n) (j : Fin ctx.rounds) :
    ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n ∧ (j : ℕ) < 2 ^ wordWidth 96 n := by
  have hE := vw31_E_lt st npos
  have tfit := bits.1
  have hj := j.isLt
  have : ctx.rounds ≤ ctx.rounds * ((2 * ctx.σ + 1) * n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hS : regionBase n .staticData = 3 * seg n := by simp [regionBase, segBase, Region74.index]
  have fit := segments_fit n
  have low := low_le_seg n
  omega

public theorem vw31_state_frame
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop}
    (h : RoundState31 Ready ctx L raw u j ans m) (st' : Static74 m' ctx L)
    (ready' : Ready n ctx m') (F : FrameOn W m m')
    (hW : ∀ a, W a → a < 176 ∨ (256 ≤ a ∧ a < seg n) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
      (segBase n 28 ≤ a ∧ a < segBase n 32 ∧
        ((j : ℕ) = 0 ∨ lay31OrdSlot n 0 + 2 * n ≤ a ∨ a < lay31OrdSlot n 0))) :
    RoundState31 Ready ctx L raw u j ans m' := by
  have hbig := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have e1 : dir74Ans = 208 := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  have vv : regionBase n .views = 8 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have s33 : segBase n 33 = 33 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have o0 : lay31OrdSlot n 0 = segBase n 29 := by unfold lay31OrdSlot lay31Ord; ring
  have q := quadratic_le_seg n
  have n2 : 2 * n ≤ seg n := by nlinarith
  refine ⟨st', ready', ⟨h.bits.1, fun x ↦ ?_⟩,
    Dir31Extra.of_same h.dir (F.same fun a l u hw ↦ by have := hW a hw; omega) le_rfl le_rfl
      (by omega),
    dr_draws_frame h.draws F (fun a l u hw ↦ by have := hW a hw; omega),
    dr_clean_frame h.posClean F (fun a l u hw ↦ by have := hW a hw; omega),
    rd_hold F h.answer (by omega) (fun hw ↦ by have := hW _ hw; omega), fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hb := h.bits.1
    have := x.isLt
    exact (F.read (i := regionBase n .table + (x : ℕ)) (by omega)
      (fun hw ↦ by have := hW _ hw; omega)).trans (h.bits.2 x)
  · obtain ⟨p1, p2⟩ := h.prev hj
    have hl : lay31Prev n = lay31OrdSlot n 0 := rfl
    rw [hl] at p1 p2
    refine ⟨fun r ↦ ?_, fun x ↦ ?_⟩
    · have := r.isLt
      exact rd_hold F (p1 r) (by omega) (fun hw ↦ by have := hW _ hw; omega)
    · have := x.isLt
      exact rd_hold F (p2 x) (by omega) (fun hw ↦ by have := hW _ hw; omega)
  · have cN := h.static.valid.count_le
    rcases rd_banks n (j : ℕ) with ⟨b1, -, -⟩ | ⟨b1, -, -⟩
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u hw ↦ by have := hW a hw; omega)
        (by omega) cN
    · exact rd_bankRows_frame (h.persist hj) F (fun a l u hw ↦ by have := hW a hw; omega)
        (by omega) cN

public theorem vw31_ordCharge_glue (T : ℕ → ℕ) (n Z k : ℕ) (hk : k ≤ 2000) :
    ordCharge31 T 32000 n Z + k ≤ ordCharge31 T 34000 n Z := by
  unfold ordCharge31
  have : 1 ≤ (lg31 n + 1) * ((Z + 1) * (T n + n + 1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : 32000 * (lg31 n + 1) * ((Z + 1) * (T n + n + 1)) =
      32000 * ((lg31 n + 1) * ((Z + 1) * (T n + n + 1))) := by ring
  have e2 : 34000 * (lg31 n + 1) * ((Z + 1) * (T n + n + 1)) =
      34000 * ((lg31 n + 1) * ((Z + 1) * (T n + n + 1))) := by ring
  rw [e1, e2]
  omega

set_option maxHeartbeats 4000000 in

public theorem vwOrd_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (rs : RoundState31 Ready ctx L raw u j ans m) (jc : Holds m 176 j)
    (o : GOrd ctx.rounds ctx.σ) (c : ℕ) (hc : c ≤ 72) (hround : o.round (rounds31_pos ctx) = j)
    (hslot : (o.slot : ℕ) = 72 * j + c) (hlen : (omViewSlots 36 o.view).length ≤ 3)
    (hprev : (j : ℕ) = 0 ∨ 1 ≤ c) :
    MemSpec (vwOrd bfs o.view c) m fun k m' ↦
      RoundState31 Ready ctx L raw u j ans m' ∧ Holds m' 176 j ∧
      OrderWords31 m' (lay31OrdSlot n c) (gordOrder31 ctx raw u o) ∧
      FrameOn (vw31OrdW n c) m m' ∧ k ≤ ordCharge31 T 34000 n (gordZ31 ctx raw o) := by
  have hσ := rs.static.sigma_eq
  have big := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  have q := quadratic_le_seg n
  have hRw : regionBase n .rows = 6 * seg n := rfl
  have hLa : regionBase n .labels = 5 * seg n := rfl
  have hVi : regionBase n .views = 8 * seg n := rfl
  have tv : regionBase n .table = 2 * seg n := rfl
  have stv : regionBase n .staticData = 3 * seg n := rfl
  have bwv : regionBase n .bfsWork = 4 * seg n := rfl
  obtain ⟨hk, hjw⟩ := vw31_hk rs.static rs.bits hn j
  have hl : (omViewSlots ctx.σ o.view).map Fin.val = (omViewSlots 36 o.view).map Fin.val := by
    have key : ∀ v, (omViewSlots ctx.σ v).map Fin.val = (omViewSlots 36 v).map Fin.val := by
      intro v; rw [hσ]
    exact key o.view
  have hz : ((omViewSlots 36 o.view).map Fin.val).length ≤ 3 := by simpa using hlen
  have n4 : 4 * n ≤ seg n := by nlinarith
  have hlenEq : (omViewSlots ctx.σ o.view).length = (omViewSlots 36 o.view).length := by
    have := congrArg List.length hl
    simpa using this
  have hF : (omViewSlots ctx.σ o.view).length ≤ 3 := by omega
  unfold vwOrd
  refine MemSpec.bind (vwGlue_spec rs.static rs.dir hjw jc
    (l := (omViewSlots 36 o.view).map Fin.val) (c := c)
    (fun s hs ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
      have := x.isLt
      omega) (by simpa using hlen) hc) ?_
  rintro k₁ m₁ ⟨Es, g160, g161, g162, g163, g164, g165, g170, g171, g172, g174, f₁, cost₁⟩
  have W₁ : ∀ a, ((128 ≤ a ∧ a < 176) ∨ (regionBase n .rows + 256 ≤ a ∧
      a < regionBase n .rows + 256 + 4 * ((omViewSlots 36 o.view).map Fin.val).length)) →
      a < 192 ∨ regionBase n .labels ≤ a := fun a h ↦ by omega
  have st₁ := go31_static_of_frame rs.static (f₁.mono W₁)
  have ready₁ := go31_ready_of_frame hbfs rs.ready (f₁.mono W₁)
  have rs₁ : RoundState31 Ready ctx L raw u j ans m₁ :=
    vw31_state_frame rs st₁ ready₁ f₁ (fun a h ↦ by simp only [List.length_map] at h; omega)
  have fam : View74FamilyTable ctx (o.round (rounds31_pos ctx)) (omViewSlots ctx.σ o.view)
      (regionBase n .rows + 256) m₁ := by
    rw [hround]
    exact vw31_famTable hσ j o.view Es
  have jc₁ : Holds m₁ 176 j := rd_hold f₁ jc (by omega) (by omega)
  have fCell : Holds m₁ 160 (omViewSlots ctx.σ o.view).length := by
    rw [hlenEq]; simpa using g160
  have jCell : Holds m₁ 162 (o.round (rounds31_pos ctx) : ℕ) := by rw [hround]; exact g162
  have drCell : Holds m₁ 171 (lay31Draws n + (o.slot : ℕ) * (lay31D n * lay31S n)) := by
    rw [hslot]; exact g171
  have mCell : Holds m₁ 172 (viewRows (roundTag ctx.σ n) o.view).card := by
    rw [omViewRows_card, hlenEq]; simpa using g172
  have hkr : ctx.E - 4 * ctx.Δ + (o.round (rounds31_pos ctx) : ℕ) < 2 ^ wordWidth 96 n := by
    rw [hround]; exact hk
  have hFn : n * n * ((omViewSlots ctx.σ o.view).length + 1) ≤ n * n * 4 :=
    Nat.mul_le_mul_left _ (by omega)
  refine MemSpec.mono (vw31Order_spec hbfs hn raw u o c hc st₁ ready₁ rs₁.bits rs₁.dir rs₁.draws
    fam (by omega) (by omega) (by omega) (by nlinarith) le_rfl (by omega) hkr fCell g161 jCell
    g163 g164 g165 g170 drCell mCell g174) ?_
  rintro k₂ m₂ ⟨ow, ready₂, st₂, f₂, cost₂⟩
  have fr : FrameOn (vw31OrdW n c) m m₂ :=
    (f₁.mono fun a h ↦ by unfold vw31OrdW; omega).trans f₂
  obtain ⟨r1, r2⟩ := lay31_ordSlot_range (n := n) (N := n) hc le_rfl
  have o0 : lay31OrdSlot n 0 = segBase n 29 := by unfold lay31OrdSlot lay31Ord; ring
  have oc : lay31OrdSlot n c = lay31OrdSlot n 0 + c * (2 * n) := by unfold lay31OrdSlot; ring
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have c2n : 1 ≤ c → 2 * n ≤ c * (2 * n) := fun h1 ↦ Nat.le_mul_of_pos_left _ h1
  refine ⟨vw31_state_frame rs st₂ ready₂ fr (fun a h ↦ ?_), rd_hold fr jc (by omega)
    (by unfold vw31OrdW; omega), ow, fr, ?_⟩
  · unfold vw31OrdW at h
    rcases hprev with hp | hp
    · omega
    · have := c2n hp
      omega
  · have := vw31_ordCharge_glue T n (gordZ31 ctx raw o) k₁ (by omega)
    omega

end OrdCall

section OrdLoop

variable {n : ℕ}

public theorem vw31_slots_le (σ : ℕ) (v : RoundPathView) : (omViewSlots σ v).length ≤ 3 := by
  have hnd : ((omViewSlots σ v).map (slotFamily σ)).Nodup :=
    (omViewSlots_nodup σ v).map (slotFamily_injective σ)
  have hsub : ((omViewSlots σ v).map (slotFamily σ)).toFinset ⊆ v.families := by
    intro f hf
    rw [List.mem_toFinset, List.mem_map] at hf
    obtain ⟨s, hs, rfl⟩ := hf
    exact (omViewSlots_mem_iff σ v s).mp hs
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map] at h1
  refine h1.trans ?_
  cases v with
  | previousFull => simp [RoundPathView.families]
  | typed t => simp [RoundPathView.families]
  | cumulative t => simp [RoundPathView.families]
  | search t =>
    simp only [RoundPathView.families]
    exact (Finset.card_insert_le _ _).trans (by simp)
  | auxiliary t =>
    simp only [RoundPathView.families]
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_insert_le (RoundRowFamily.typed t) {RoundRowFamily.cumulative t}
    simp only [Finset.card_singleton] at this
    omega
  | boundaryBridge t =>
    simp only [RoundPathView.families]
    exact (Finset.card_insert_le _ _).trans (by simp)

@[expose] public def vw31LoopW (n : ℕ) (a : ℕ) : Prop :=
  a < 176 ∨ (256 ≤ a ∧ a < seg n) ∨ (regionBase n .bfsWork ≤ a ∧ a < regionBase n .views + seg n) ∨
    (segBase n 28 ≤ a ∧ a < segBase n 29) ∨ (lay31OrdSlot n 1 ≤ a ∧ a < lay31OrdSlot n 73)

public theorem vw31_ordSlot_disj {k c : ℕ} (hkc : k ≠ c) :
    lay31OrdSlot n k + 2 * n ≤ lay31OrdSlot n c ∨ lay31OrdSlot n c + 2 * n ≤ lay31OrdSlot n k := by
  unfold lay31OrdSlot
  rcases Nat.lt_or_gt_of_ne hkc with h | h
  · left
    have := Nat.mul_le_mul_right (2 * n) (show k + 1 ≤ c by omega)
    rw [Nat.succ_mul] at this
    omega
  · right
    have := Nat.mul_le_mul_right (2 * n) (show c + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this
    omega

public theorem vw31_orderWords_keep {m m' : Mem (wordWidth 96 n)} {k c : ℕ} (hk : k ≤ 72)
    (_hc : c ≤ 72) (hkc : k ≠ c) {ord : Fin n ≃ Fin n}
    (h : OrderWords31 m (lay31OrdSlot n k) ord) (F : FrameOn (vw31OrdW n c) m m') :
    OrderWords31 m' (lay31OrdSlot n k) ord := by
  obtain ⟨r1, r2⟩ := lay31_ordSlot_range (n := n) (N := n) hk le_rfl
  have d := vw31_ordSlot_disj (n := n) hkc
  have top := (lay31_end_le n .draws).2
  have oLo : segBase n 29 ≤ lay31OrdSlot n k := by unfold lay31OrdSlot lay31Ord; omega
  have hBW : regionBase n .bfsWork = 4 * seg n := rfl
  have hVi : regionBase n .views = 8 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s37 : segBase n 37 = 37 * seg n := rfl
  have low := low_le_seg n
  refine ⟨fun r ↦ ?_, fun x ↦ ?_⟩
  · have := r.isLt
    exact rd_hold F (h.1 r) (by omega) (by unfold vw31OrdW; omega)
  · have := x.isLt
    exact rd_hold F (h.2 x) (by omega) (by unfold vw31OrdW; omega)

public theorem vw31OrdW_loop {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 72) (a : ℕ) (h : vw31OrdW n c a) :
    vw31LoopW n a := by
  have m1 : lay31OrdSlot n 1 ≤ lay31OrdSlot n c := by
    unfold lay31OrdSlot; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _
  have m2 : lay31OrdSlot n c + 2 * n ≤ lay31OrdSlot n 73 := by
    unfold lay31OrdSlot
    have := Nat.mul_le_mul_right (2 * n) (show c + 1 ≤ 73 by omega)
    rw [Nat.succ_mul] at this
    omega
  unfold vw31OrdW at h
  unfold vw31LoopW
  omega

@[expose] public def vw31PairCharge (T : ℕ → ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) (t : ℕ) : ℕ :=
  if h : t < ctx.σ then
    ordCharge31 T 34000 n (gordZ31 ctx raw (.search j ⟨t, h⟩)) +
      ordCharge31 T 34000 n (gordZ31 ctx raw (.aux j ⟨t, h⟩))
  else 0

set_option maxHeartbeats 4000000 in

public theorem vwOrders_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} (hn : 0 < n) (hσ : ctx.σ = 36) :
    ∀ (t : ℕ) (ht : t ≤ 36) (m : Mem (wordWidth 96 n)), RoundState31 Ready ctx L raw u j ans m →
      Holds m 176 j →
      MemSpec (vwOrders bfs t) m fun k m' ↦
        RoundState31 Ready ctx L raw u j ans m' ∧ Holds m' 176 j ∧
        (∀ t' (ht' : t' < t),
          OrderWords31 m' (lay31OrdSlot n (1 + t'))
            (gordOrder31 ctx raw u (.search j ⟨t', by omega⟩)) ∧
          OrderWords31 m' (lay31OrdSlot n (37 + t'))
            (gordOrder31 ctx raw u (.aux j ⟨t', by omega⟩))) ∧
        FrameOn (vw31LoopW n) m m' ∧
        k ≤ (∑ t' ∈ range t, vw31PairCharge T ctx raw j t') + 1 := by
  intro t
  induction t with
  | zero =>
    intro _ m rs jc
    unfold vwOrders
    mlast skipStmt_spec m
    exact ⟨rs, jc, fun t' h ↦ absurd h (by omega), FrameOn.refl _ _, by simp⟩
  | succ t ih =>
    intro ht m rs jc
    have htσ : t < ctx.σ := by omega
    unfold vwOrders
    refine MemSpec.bind (ih (by omega) m rs jc) ?_
    rintro k₀ m₀ ⟨rs₀, jc₀, ws₀, f₀, cost₀⟩
    refine MemSpec.bind (vwOrd_spec hbfs hn rs₀ jc₀ (.search j ⟨t, htσ⟩) (1 + t) (by omega) rfl
      (by simp only [GOrd.slot]; rw [hσ]; ring) (vw31_slots_le 36 _) (Or.inr (by omega))) ?_
    rintro k₁ m₁ ⟨rs₁, jc₁, wS, f₁, cost₁⟩
    refine MemSpec.mono (vwOrd_spec hbfs hn rs₁ jc₁ (.aux j ⟨t, htσ⟩) (37 + t) (by omega) rfl
      (by simp only [GOrd.slot]; rw [hσ]; ring) (vw31_slots_le 36 _) (Or.inr (by omega))) ?_
    rintro k₂ m₂ ⟨rs₂, jc₂, wA, f₂, cost₂⟩
    refine ⟨rs₂, jc₂, fun t' ht' ↦ ?_, (f₀.trans (f₁.mono (vw31OrdW_loop (by omega) (by omega)))).trans
      (f₂.mono (vw31OrdW_loop (by omega) (by omega))), ?_⟩
    · by_cases hlt : t' < t
      · obtain ⟨a1, a2⟩ := ws₀ t' hlt
        refine ⟨vw31_orderWords_keep (by omega) (by omega) (by omega)
            (vw31_orderWords_keep (by omega) (by omega) (by omega) a1 f₁) f₂,
          vw31_orderWords_keep (by omega) (by omega) (by omega)
            (vw31_orderWords_keep (by omega) (by omega) (by omega) a2 f₁) f₂⟩
      · have e : t' = t := by omega
        subst e
        exact ⟨vw31_orderWords_keep (by omega) (by omega) (by omega) wS f₂, wA⟩
    · rw [Finset.sum_range_succ]
      have e : vw31PairCharge T ctx raw j t =
          ordCharge31 T 34000 n (gordZ31 ctx raw (.search j ⟨t, htσ⟩)) +
            ordCharge31 T 34000 n (gordZ31 ctx raw (.aux j ⟨t, htσ⟩)) := by
        unfold vw31PairCharge; rw [dite_eq_left htσ]
      rw [e]
      omega

set_option maxHeartbeats 4000000 in

public theorem vwInit_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {ctx : Section74Context n} {L : StaticData74 n}
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool} {u : Draws31 ctx}
    {j : Fin ctx.rounds} {ans : ℕ} {m : Mem (wordWidth 96 n)} (hn : 0 < n)
    (rs : RoundState31 Ready ctx L raw u j ans m) (jc : Holds m 176 j) :
    MemSpec (vwInit bfs) m fun k m' ↦
      RoundState31 Ready ctx L raw u j ans m' ∧ Holds m' 176 j ∧
      ((j : ℕ) = 0 → OrderWords31 m' (lay31OrdSlot n 0) (gordOrder31 ctx raw u .init)) ∧
      FrameOn (vw31OrdW n 0) m m' ∧
      k ≤ (if (j : ℕ) = 0 then ordCharge31 T 34000 n (gordZ31 ctx raw .init) else 0) + 4 := by
  have big := word_big n
  obtain ⟨-, hjw⟩ := vw31_hk rs.static rs.bits hn j
  unfold vwInit
  by_cases hj0 : (j : ℕ) = 0
  · have jc0 : m (BitVec.ofNat _ 176) = some (.word 0) := by rw [jc, hj0]; rfl
    refine MemSpec.iteCell_zero jc0 ?_
    have hr : GOrd.round (rounds31_pos ctx) (GOrd.init : GOrd ctx.rounds ctx.σ) = j :=
      Fin.ext (by simp [GOrd.round, hj0])
    refine MemSpec.mono (vwOrd_spec hbfs hn rs jc .init 0 (by norm_num) hr
      (by simp [GOrd.slot, hj0]) (vw31_slots_le 36 _) (Or.inl hj0)) ?_
    rintro k m' ⟨rs', jc', w, f, cost⟩
    refine ⟨rs', jc', fun _ ↦ w, f, ?_⟩
    rw [ite_eq_left hj0]
    omega
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat _ j) jc
      (ofNat_word_ne_zero (by omega) hjw) ?_
    mlast skipStmt_spec m
    exact ⟨rs, jc, fun h ↦ absurd h hj0, FrameOn.refl _ _, by omega⟩

end OrdLoop

section Rep

variable {n : ℕ}

set_option maxHeartbeats 4000000 in

public theorem vwRepSetup_spec {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (dir : Dir31Extra m n)
    {j : Fin ctx.rounds} (hjw : (j : ℕ) < 2 ^ wordWidth 96 n) (jc : Holds m 176 j) :
    MemSpec vwRepSetup m fun k m' ↦
      Rp31FamTable ctx j (rp31Slots ctx.σ) (repIdBase31 n 73) m' ∧
      Holds m' 167 (2 * ctx.σ) ∧ Holds m' 168 (repIdBase31 n 73) ∧
      Holds m' 152 (ctx.E - 4 * ctx.Δ + j) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 176) ∨
        (repIdBase31 n 73 ≤ a ∧ a < repIdBase31 n 73 + 6 * 72)) m m' ∧ k ≤ 25000 := by
  have hσ := st.sigma_eq
  have big := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  obtain ⟨ftLo, ftFit⟩ := rp31_famTable_tail n
  have hVi : regionBase n .views = 8 * seg n := rfl
  obtain ⟨-, -, -, d214, -, -, -, -, -, -⟩ := dir
  have dd := st.dirs.dir
  have d193 : Holds m 193 n := dd.1
  have d195 : Holds m 195 (seg n) := dd.2.2.1
  have d226 : Holds m 226 (regionBase n .table) := dd.2.2.2.2 .table
  have d202 : Holds m 202 (ctx.E - 4 * ctx.Δ) := st.dirs.r0
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have eId : lay31RepIdArr n = lay31RepTab n + seg n := by
    show segBase n 31 = segBase n 30 + seg n
    omega
  have eFT : repIdBase31 n 73 = lay31RepTab n + seg n + 73 * (n + n + 1) := by
    unfold repIdBase31; rw [eId]; ring
  unfold vwRepSetup
  mstep copyWordCell_spec (dst := 140) (v := BitVec.ofNat _ (lay31RepTab n)) d214
  mstep order74AddCells_spec (dst := 141) (a := lay31RepTab n) (b := seg n) (by cell_read)
    (by cell_read)
  mstep order74AddCells_spec (dst := 146) (a := n) (b := n) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 142) (k := 1) (a := n + n) (by cell_read)
  mstep order74MulCells_spec (dst := 144) (a := n) (b := n) (by cell_read) (by cell_read)
  mstep bumpCell_spec (dst := 168) (mult := 73) (a := lay31RepTab n + seg n) (b := n + n + 1)
    (by cell_read) (by cell_read)
  refine MemSpec.bind (vwBases_spec hjw (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds])) ?_
  rintro k₁ m₁ ⟨b129, b131, f₁, cost₁⟩
  have rd₁ : ∀ a, a < 256 → (a < 128 ∨ 132 ≤ a) → m₁ (BitVec.ofNat _ a) =
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m 140
        (.word (BitVec.ofNat _ (lay31RepTab n)))) 141
        (.word (BitVec.ofNat _ (lay31RepTab n + seg n)))) 146
        (.word (BitVec.ofNat _ (n + n)))) 142 (.word (BitVec.ofNat _ (n + n + 1)))) 144
        (.word (BitVec.ofNat _ (n * n)))) 168
        (.word (BitVec.ofNat _ (lay31RepTab n + seg n + 73 * (n + n + 1))))) (BitVec.ofNat _ a) :=
    fun a ha h ↦ f₁.read (by omega) (by omega)
  have c140 : Holds m₁ 140 (lay31RepTab n) := by rw [Holds, rd₁ 140 (by norm_num) (by norm_num)]; cell_read
  have c141 : Holds m₁ 141 (lay31RepIdArr n) := by
    rw [Holds, rd₁ 141 (by norm_num) (by norm_num), eId]; cell_read
  have c142 : Holds m₁ 142 (2 * n + 1) := by
    rw [Holds, rd₁ 142 (by norm_num) (by norm_num)]
    simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
    exact holds_word_congr (by omega)
  have c144 : Holds m₁ 144 (n * n) := by rw [Holds, rd₁ 144 (by norm_num) (by norm_num)]; cell_read
  have c168 : Holds m₁ 168 (repIdBase31 n 73) := by
    rw [Holds, rd₁ 168 (by norm_num) (by norm_num), eFT]; cell_read
  have c193 : Holds m₁ 193 n := by rw [Holds, rd₁ 193 (by norm_num) (by norm_num)]; cell_read
  have c176 : Holds m₁ 176 j := by rw [Holds, rd₁ 176 (by norm_num) (by norm_num)]; cell_read
  have c202 : Holds m₁ 202 (ctx.E - 4 * ctx.Δ) := by
    rw [Holds, rd₁ 202 (by norm_num) (by norm_num)]; cell_read
  refine MemSpec.bind (vwRepEntries_spec (n := n) (FT := repIdBase31 n 73) (j := j) (by omega)
    (List.range 72) 0 m₁ (fun s hs ↦ by rw [List.mem_range] at hs; omega)
    (by simp; omega) b129 b131 c193 c140 c141 c142 c144 c168) ?_
  rintro k₂ m₂ ⟨Es, f₂, cost₂⟩
  have rd₂ : ∀ a v, Holds m₁ a v → a < 256 → a ≠ 130 → a ≠ 150 → Holds m₂ a v :=
    fun a v h ha h1 h2 ↦ rd_hold f₂ h (by omega) (by simp only [List.length_range]; omega)
  mstep storeConstCell_spec (k := 72) (dst := 167) (by omega) (by omega)
  mlast order74AddCells_spec (dst := 152) (a := ctx.E - 4 * ctx.Δ) (b := j)
    (by cell_read [rd₂ _ _ c202 (by norm_num) (by norm_num) (by norm_num)])
    (by cell_read [rd₂ _ _ c176 (by norm_num) (by norm_num) (by norm_num)])
  refine ⟨?_, ?_, ?_, by cell_read [Holds], ?_, by simp only [List.length_range] at cost₂; omega⟩
  · have tab := vw31_repTable hσ j (FT := repIdBase31 n 73) (m := m₂) Es
    intro i hi
    have hi' : i < 72 := by rw [rp31Slots_length, hσ] at hi; exact hi
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := tab i hi
    have hb : repIdBase31 n 73 + 6 * i + 6 ≤ repIdBase31 n 73 + 6 * 72 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · cell_read [Holds, a0]
    · simp (disch := omega) only [cellUpdate_other]; exact a1
    · cell_read [Holds, a2]
    · cell_read [Holds, a3]
    · cell_read [Holds, a4]
    · cell_read [Holds, a5]
  · rw [hσ]; cell_read [Holds]
  · cell_read [Holds, rd₂ _ _ c168 (by norm_num) (by norm_num) (by norm_num)]
  · have e1 : FrameOn (fun a ↦ (128 ≤ a ∧ a < 176) ∨
        (repIdBase31 n 73 ≤ a ∧ a < repIdBase31 n 73 + 6 * 72)) m m₁ := by
      refine FrameOn.trans ?_ (f₁.mono fun a h ↦ Or.inl (by omega))
      vr_frame
    refine (e1.trans (f₂.mono fun a h ↦ ?_)).trans (by vr_frame)
    simp only [List.length_range] at h
    omega

end Rep

section Main

variable {n : ℕ}

@[expose] public def vwOrdEquiv (σ : ℕ) : Option (Fin σ ⊕ Fin σ) ≃ RoundOrder σ where
  toFun
    | none => .prev
    | some (.inl t) => .search t
    | some (.inr t) => .aux t
  invFun
    | .prev => none
    | .search t => some (.inl t)
    | .aux t => some (.inr t)
  left_inv x := by rcases x with _ | (t | t) <;> rfl
  right_inv o := by cases o <;> rfl

public theorem vw31_sum_roundOrder (σ : ℕ) (f : RoundOrder σ → ℕ) :
    ∑ o, f o = f .prev + ∑ t : Fin σ, (f (.search t) + f (.aux t)) := by
  rw [← (vwOrdEquiv σ).sum_comp f, Fintype.sum_option, Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  rfl

public theorem vw31_ordersSum (T : ℕ → ℕ) (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (hσ : ctx.σ = 36) :
    (if (j : ℕ) = 0 then ordCharge31 T 34000 n (gordZ31 ctx raw .init) else 0) +
        ∑ t ∈ range 36, vw31PairCharge T ctx raw j t =
      ∑ o : RoundOrder ctx.σ, (if o = .prev ∧ 0 < (j : ℕ) then 0
        else ordCharge31 T 34000 n (gordZ31 ctx raw (roundSlot31 ctx j o))) := by
  rw [vw31_sum_roundOrder]
  have h1 : (if (j : ℕ) = 0 then ordCharge31 T 34000 n (gordZ31 ctx raw .init) else 0) =
      (if (RoundOrder.prev : RoundOrder ctx.σ) = .prev ∧ 0 < (j : ℕ) then 0
        else ordCharge31 T 34000 n (gordZ31 ctx raw (roundSlot31 ctx j .prev))) := by
    by_cases hj0 : (j : ℕ) = 0
    · simp [hj0, roundSlot31]
    · simp [hj0, Nat.pos_of_ne_zero hj0]
  have h2 : ∑ t ∈ range 36, vw31PairCharge T ctx raw j t =
      ∑ t : Fin ctx.σ, ((if (RoundOrder.search t : RoundOrder ctx.σ) = .prev ∧ 0 < (j : ℕ) then 0
        else ordCharge31 T 34000 n (gordZ31 ctx raw (roundSlot31 ctx j (.search t)))) +
        (if (RoundOrder.aux t : RoundOrder ctx.σ) = .prev ∧ 0 < (j : ℕ) then 0
        else ordCharge31 T 34000 n (gordZ31 ctx raw (roundSlot31 ctx j (.aux t))))) := by
    rw [show (36 : ℕ) = ctx.σ from hσ.symm, Finset.sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    unfold vw31PairCharge
    rw [dite_eq_left t.isLt]
    simp [roundSlot31]
  rw [h1, h2]

set_option maxHeartbeats 8000000 in

public theorem round31Views_spec :
    Round31ViewsSpec (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB)
      (round31Views bfs74) 34000 := by
  intro hbfs n ctx L raw u j ans m hn jc rs
  have hσ := rs.static.sigma_eq
  have big := word_big n
  have fit := segments_fit n
  have low := low_le_seg n
  obtain ⟨hk, hjw⟩ := vw31_hk rs.static rs.bits hn j
  obtain ⟨ftLo, ftFit⟩ := rp31_famTable_tail n
  obtain ⟨top1, top2⟩ := repIdTop31 n
  have q := quadratic_le_seg n
  have hBW : regionBase n .bfsWork = 4 * seg n := rfl
  have hLa : regionBase n .labels = 5 * seg n := rfl
  have hVi : regionBase n .views = 8 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have s29 : segBase n 29 = 29 * seg n := rfl
  have s30 : segBase n 30 = 30 * seg n := rfl
  have s31 : segBase n 31 = 31 * seg n := rfl
  have s32 : segBase n 32 = 32 * seg n := rfl
  have e176 : ctl74Round = 176 := rfl
  rw [e176] at jc
  have n2 : 2 * n ≤ seg n := by nlinarith
  have hFT32 : repIdBase31 n 73 + 6 * 72 ≤ segBase n 32 := by
    have : 146 * n + 512 ≤ seg n := by nlinarith
    unfold repIdBase31 lay31RepIdArr lay31RepId
    omega
  obtain ⟨o1, o2⟩ := lay31_ordSlot_range (n := n) (N := n) (show 72 ≤ 72 by norm_num) le_rfl
  have o73 : lay31OrdSlot n 73 = lay31OrdSlot n 72 + 2 * n := by unfold lay31OrdSlot; ring
  have o0 : lay31OrdSlot n 0 = segBase n 29 := by unfold lay31OrdSlot lay31Ord; ring
  have o1' : lay31OrdSlot n 1 = lay31OrdSlot n 0 + 2 * n := by unfold lay31OrdSlot; ring
  unfold round31Views
  refine MemSpec.bind (vwInit_spec hbfs hn rs jc) ?_
  rintro k₁ m₁ ⟨rs₁, jc₁, wI, f₁, cost₁⟩
  refine MemSpec.bind (vwOrders_spec hbfs hn hσ 36 le_rfl m₁ rs₁ jc₁) ?_
  rintro k₂ m₂ ⟨rs₂, jc₂, ws, f₂, cost₂⟩
  refine MemSpec.bind (vwRepSetup_spec rs₂.static rs₂.dir hjw jc₂) ?_
  rintro k₃ m₃ ⟨tab, c167, c168, c152, f₃, cost₃⟩
  have W₃ : ∀ a, ((128 ≤ a ∧ a < 176) ∨
      (repIdBase31 n 73 ≤ a ∧ a < repIdBase31 n 73 + 6 * 72)) →
      a < 192 ∨ regionBase n .labels ≤ a := fun a h ↦ by omega
  have st₃ := go31_static_of_frame rs₂.static (f₃.mono W₃)
  have ready₃ := go31_ready_of_frame hbfs rs₂.ready (f₃.mono W₃)
  have rs₃ := vw31_state_frame rs₂ st₃ ready₃ f₃ (fun a h ↦ by omega)
  refine MemSpec.mono (rp31Loop_spec bfs74_core hn raw j (rp31Slots ctx.σ) (repIdBase31 n 73)
    (rp31Slots_famIdx_lt (by omega)) (rp31Slots_nodup ctx.σ) ftLo
    (by rw [rp31Slots_length]; omega)
    (fun a h1 h2 ↦ Or.inr h1) hk rs₃.static rs₃.ready rs₃.bits tab
    (by rw [rp31Slots_length]; exact c167) c168 c152) ?_
  rintro k₄ m₄ ⟨reps, st₄, ready₄, -, -, f₄, cost₄⟩
  have rs₄ := vw31_state_frame rs₃ st₄ ready₄ f₄ (fun a h ↦ by
    have := rp31LoopW_views n a h
    unfold rp31LoopW at h
    unfold cstackBase at h
    omega)

  have keep34 : ∀ {k : ℕ} {ord : Fin n ≃ Fin n}, k ≤ 72 → OrderWords31 m₂ (lay31OrdSlot n k) ord →
      OrderWords31 m₄ (lay31OrdSlot n k) ord := fun hk72 h ↦
    dr_orderWords_frame hk72 (dr_orderWords_frame hk72 h f₃ (fun a l u h ↦ by omega)) f₄
      (fun a l u h ↦ by unfold rp31LoopW cstackBase at h; omega)
  refine ⟨rs₄, ?_, rp31Loop_repReady (fun leg hs ↦ rp31Slots_cover ctx leg hs) reps, ?_, ?_⟩
  · intro o
    cases o with
    | prev =>
      by_cases hj0 : (j : ℕ) = 0
      · have w := wI hj0
        have w₂ : OrderWords31 m₂ (lay31OrdSlot n 0) (gordOrder31 ctx raw u .init) := by
          obtain ⟨p1, p2⟩ := w
          refine ⟨fun r ↦ ?_, fun x ↦ ?_⟩
          · have := r.isLt
            exact rd_hold f₂ (p1 r) (by omega) (by unfold vw31LoopW; omega)
          · have := x.isLt
            exact rd_hold f₂ (p2 x) (by omega) (by unfold vw31LoopW; omega)
        have e : roundSlot31 ctx j .prev = .init := by simp [roundSlot31, hj0]
        rw [e]
        show OrderWords31 m₄ (lay31OrdSlot n 0) _
        exact keep34 (by norm_num) w₂
      · exact rs₄.prev (Nat.pos_of_ne_zero hj0)
    | search t =>
      have := (ws t (by omega)).1
      show OrderWords31 m₄ (lay31OrdSlot n (1 + t)) _
      exact keep34 (by omega) this
    | aux t =>
      have := (ws t (by omega)).2
      have e : ordSlot31 ctx.σ (.aux t) = 37 + t := by simp only [ordSlot31]; omega
      rw [e]
      exact keep34 (by omega) this
  · refine ((f₁.mono fun a h ↦ ?_).trans (f₂.mono fun a h ↦ ?_)).trans
      ((f₃.mono fun a h ↦ ?_).trans (f₄.mono (rp31LoopW_views n)))
    · unfold vw31OrdW at h; unfold views31Writes cstackBase; omega
    · unfold vw31LoopW at h; unfold views31Writes cstackBase; omega
    · unfold views31Writes; omega
  · have hrep : (∑ p ∈ range (rp31Slots ctx.σ).length,
        (rp31LoopCost (bfsSteps74 bs74CB) ctx raw j (rp31Slots ctx.σ) p + 4)) ≤
        ∑ f ∈ roundFams31 ctx, repCharge31 (bfsSteps74 bs74CB) 34000 n (famZ31 ctx raw j f)
          (repQ31 ctx raw j f) := by
      rw [← rp31_sum_roundFams ctx (fun f ↦ repCharge31 (bfsSteps74 bs74CB) 34000 n
        (famZ31 ctx raw j f) (repQ31 ctx raw j f))]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [dite_eq_left (mem_range.mp hp)]
      exact rp31LoopCost_le _ (by norm_num) ctx raw j _ p (mem_range.mp hp)
    have hsum := vw31_ordersSum (bfsSteps74 bs74CB) ctx raw j hσ
    unfold views31Charge
    rw [← hsum]
    omega

end Main

end ImproveAudit

#print axioms ImproveAudit.vw31_dualTraceBound_omViewRow
#print axioms ImproveAudit.vw31_gordZ
#print axioms ImproveAudit.vw31_go31Z_le
#print axioms ImproveAudit.vw31_topBits_le
#print axioms ImproveAudit.vw31_shrinkS_le_three
#print axioms ImproveAudit.vw31_lg_le
#print axioms ImproveAudit.vw31_le_pow_lg
#print axioms ImproveAudit.vw31_levels
#print axioms ImproveAudit.vw31_arith
#print axioms ImproveAudit.vw31_levelSum_eq
#print axioms ImproveAudit.vw31_orderCost_le
#print axioms ImproveAudit.vw31_uCells
#print axioms ImproveAudit.vw31_drHi
#print axioms ImproveAudit.vw31_radius
#print axioms ImproveAudit.vw31_gord_eq
#print axioms ImproveAudit.vw31Order_spec
#print axioms ImproveAudit.vw_params_le
#print axioms ImproveAudit.vw_flag_word
#print axioms ImproveAudit.VwEntry.frame
#print axioms ImproveAudit.VwRepEntry.frame
#print axioms ImproveAudit.vwBaseOf_spec
#print axioms ImproveAudit.vwEntryTail_spec
#print axioms ImproveAudit.vwEntry_spec
#print axioms ImproveAudit.vwRepExtra_spec
#print axioms ImproveAudit.vwEntries_spec
#print axioms ImproveAudit.vwRepEntries_spec
#print axioms ImproveAudit.vw_slotFamily
#print axioms ImproveAudit.vw31_famTable
#print axioms ImproveAudit.vw31_repTable
#print axioms ImproveAudit.vwBases_spec
#print axioms ImproveAudit.vwGlueTail_spec
#print axioms ImproveAudit.vwGlue_spec
#print axioms ImproveAudit.vw31_E_lt
#print axioms ImproveAudit.vw31_hk
#print axioms ImproveAudit.vw31_state_frame
#print axioms ImproveAudit.vw31_ordCharge_glue
#print axioms ImproveAudit.vwOrd_spec
#print axioms ImproveAudit.vw31_slots_le
#print axioms ImproveAudit.vw31_ordSlot_disj
#print axioms ImproveAudit.vw31_orderWords_keep
#print axioms ImproveAudit.vw31OrdW_loop
#print axioms ImproveAudit.vwOrders_spec
#print axioms ImproveAudit.vwInit_spec
#print axioms ImproveAudit.vwRepSetup_spec
#print axioms ImproveAudit.vw31_sum_roundOrder
#print axioms ImproveAudit.vw31_ordersSum
#print axioms ImproveAudit.round31Views_spec
