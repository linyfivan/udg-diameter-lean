module

public import Expect74TableAudit
public import Bfs74SpecAudit
public import Param74ThresholdAudit
public import Setup74DirAudit
public import Global74CapacityAudit

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec

@[expose] public def ea74Conv (cU : ℕ) : ℕ := (397 + cU) * 3796992 + 63 * cU + 277232

@[expose] public noncomputable def ea74Geom (C C1 : ℝ) : ℝ :=
  (25 * C1 + 60000) * 3796992 + 26 * (C + 201) + (25 * C1 + 100000)

@[expose] public noncomputable def ea74Leg (C C1 : ℝ) (cU cg : ℕ) : ℝ :=
  (ea74Conv cU : ℝ) + ea74Geom C C1 + 3796992 * (cg : ℝ)

@[expose] public def ea74Row (cB cU : ℕ) : ℕ := 147 * (cB + 153) + ea74Conv cU

@[expose] public def ea74LB : ℕ := 364 * (75 * 11 ^ 8 + 26)

@[expose] public noncomputable def ea74RC (C C1 : ℝ) (cB cU cg : ℕ) : ℝ :=
  37 * ea74Leg C C1 cU cg + 73 * (ea74Row cB cU : ℝ) + 5 * ((ea74Conv cU : ℝ) + 37 * cg)

@[expose] public noncomputable def ea74Rounds (C C1 : ℝ) (cB cU cg : ℕ) : ℝ :=
  5 * (ea74Leg C C1 cU cg * ea74LB + ea74RC C C1 cB cU cg) + 48 * (ea74Conv cU : ℝ)

@[expose] public noncomputable def ea74Total (C C1 : ℝ) (cB cU cg c0 : ℕ) : ℝ :=
  ea74Rounds C C1 cB cU cg + (20000 + 480000 + 6250000 + 179) + 14456 + 6 * cg + c0

public theorem ea74Geom_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) : 0 ≤ ea74Geom C C1 := by
  unfold ea74Geom; positivity

public theorem ea74Leg_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg : ℕ) :
    0 ≤ ea74Leg C C1 cU cg := by
  have := ea74Geom_nonneg hC hC1
  unfold ea74Leg; positivity

public theorem ea74RC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg : ℕ) :
    0 ≤ ea74RC C C1 cB cU cg := by
  have := ea74Leg_nonneg hC hC1 cU cg
  unfold ea74RC; positivity

public theorem ea74Total_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg c0 : ℕ) :
    0 ≤ ea74Total C C1 cB cU cg c0 := by
  have h1 := ea74Leg_nonneg hC hC1 cU cg
  have h2 := ea74RC_nonneg hC hC1 cB cU cg
  unfold ea74Total ea74Rounds; positivity

public theorem ea74_clog_sq_le (n : ℕ) :
    Nat.clog 2 (6 * n ^ 2 + 1) ≤ 2 * Nat.clog 2 (n + 2) + 3 := by
  apply Nat.clog_le_of_le_pow
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  have h2 : (n + 2) ^ 2 ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 2 := Nat.pow_le_pow_left h 2
  calc 6 * n ^ 2 + 1 ≤ 8 * (n + 2) ^ 2 := by nlinarith
    _ ≤ 8 * (2 ^ Nat.clog 2 (n + 2)) ^ 2 := Nat.mul_le_mul_left 8 h2
    _ = 2 ^ (2 * Nat.clog 2 (n + 2) + 3) := by ring

public theorem ea74_clf_le (n : ℕ) :
    convLegFactor (wordWidth 96 n) ≤ 3796992 * (Nat.clog 2 (n + 2) + 1) ^ 2 := by
  rw [wordWidth96_eq]
  have h := convLegFactor_le (96 * Nat.clog 2 (n + 2))
  have h2 : (96 * Nat.clog 2 (n + 2) + 1) ^ 2 ≤ (96 * (Nat.clog 2 (n + 2) + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc _ ≤ 412 * (96 * Nat.clog 2 (n + 2) + 1) ^ 2 := h
    _ ≤ 412 * (96 * (Nat.clog 2 (n + 2) + 1)) ^ 2 := Nat.mul_le_mul_left 412 h2
    _ = 3796992 * (Nat.clog 2 (n + 2) + 1) ^ 2 := by ring

public theorem ea74_convConst_le (K : RoundConsts74) (n : ℕ)
    (hc5 : K.c5 ≤ 8 * Nat.clog 2 (n + 2) + 127) :
    convConst74 K 36 n ≤ (277232 + 62 * K.cU) * (Nat.clog 2 (n + 2) + 1) := by
  unfold convConst74
  have e : (277232 + 62 * K.cU) * (Nat.clog 2 (n + 2) + 1) =
      277232 * Nat.clog 2 (n + 2) + 277232 + 62 * K.cU + 62 * (K.cU * Nat.clog 2 (n + 2)) := by
    ring
  rw [e]
  have := Nat.zero_le (K.cU * Nat.clog 2 (n + 2))
  omega

public theorem ea74_c5_le (T : ℕ → ℕ) (C C1 ε' : ℝ) (n cU : ℕ) :
    (queryConsts74 T C C1 ε' n cU).c5 ≤ 8 * Nat.clog 2 (n + 2) + 127 := by
  have h := ea74_clog_sq_le n
  show 4 * Nat.clog 2 (6 * n ^ 2 + 1) + 115 ≤ _
  omega

public theorem ea74_conv_le (K : RoundConsts74) (n : ℕ)
    (hc5 : K.c5 ≤ 8 * Nat.clog 2 (n + 2) + 127) :
    (roundFactors74 K 36 n).conv ≤ ea74Conv K.cU * (Nat.clog 2 (n + 2) + 1) ^ 2 := by
  have hC : (roundFactors74 K 36 n).conv =
      (397 + K.cU) * convLegFactor (wordWidth 96 n) + K.cU + convConst74 K 36 n := rfl
  rw [hC]
  set l := Nat.clog 2 (n + 2) + 1 with hl
  have l1 : 1 ≤ l := by omega
  have hsq : l ≤ l ^ 2 := by nlinarith
  have h1 := Nat.mul_le_mul_left (397 + K.cU) (ea74_clf_le n)
  have h2 := ea74_convConst_le K n hc5
  rw [← hl] at h1 h2
  have h3 : K.cU ≤ K.cU * l ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have h4 := Nat.mul_le_mul_left (277232 + 62 * K.cU) hsq
  have e : ea74Conv K.cU * l ^ 2 =
      (397 + K.cU) * (3796992 * l ^ 2) + K.cU * l ^ 2 + (277232 + 62 * K.cU) * l ^ 2 := by
    unfold ea74Conv; ring
  rw [e]
  omega

section factors
variable {n : ℕ} {Q : ℝ}

public theorem ea74_conv_real (K : RoundConsts74) (hc5 : K.c5 ≤ 8 * Nat.clog 2 (n + 2) + 127)
    (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) :
    ((roundFactors74 K 36 n).conv : ℝ) ≤ (ea74Conv K.cU : ℝ) * Q ^ 2 := by
  have h := ea74_conv_le K n hc5
  have hr : ((roundFactors74 K 36 n).conv : ℝ) ≤
      (ea74Conv K.cU : ℝ) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 2 := by exact_mod_cast h
  have l0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) + 1 := by positivity
  calc _ ≤ _ := hr
    _ ≤ (ea74Conv K.cU : ℝ) * Q ^ 2 := by gcongr

public theorem ea74_clf_real (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) :
    (convLegFactor (wordWidth 96 n) : ℝ) ≤ 3796992 * Q ^ 2 := by
  have hr : (convLegFactor (wordWidth 96 n) : ℝ) ≤
      3796992 * ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 2 := by exact_mod_cast ea74_clf_le n
  have l0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) + 1 := by positivity
  calc _ ≤ _ := hr
    _ ≤ 3796992 * Q ^ 2 := by gcongr

public theorem ea74_geom_real (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU : ℕ)
    (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) (hεQ : (n : ℝ) ^ ε' ≤ Q) :
    ((roundFactors74 (queryConsts74 T C C1 ε' n cU) 36 n).geom : ℝ) ≤ ea74Geom C C1 * Q ^ 3 := by
  have e : ((roundFactors74 (queryConsts74 T C C1 ε' n cU) 36 n).geom : ℝ) =
      (⌈25 * q5RecSlope C1 ε' n⌉₊ : ℝ) * (convLegFactor (wordWidth 96 n) : ℝ) +
        (⌈C * (n : ℝ) ^ ε' + 200⌉₊ : ℝ) +
        (25 * (⌈C * (n : ℝ) ^ ε' + 200⌉₊ : ℝ) + (⌈25 * q5RecConst C1 ε' n + 2953⌉₊ : ℝ)) := by
    show (((⌈25 * q5RecSlope C1 ε' n⌉₊ * convLegFactor (wordWidth 96 n) +
      ⌈C * (n : ℝ) ^ ε' + 200⌉₊ + (25 * ⌈C * (n : ℝ) ^ ε' + 200⌉₊ +
        ⌈25 * q5RecConst C1 ε' n + 2953⌉₊)) : ℕ) : ℝ) = _
    push_cast; ring
  rw [e]
  have rp : 0 ≤ (n : ℝ) ^ ε' := Real.rpow_nonneg (Nat.cast_nonneg n) ε'
  have l0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  have c1 : C1 * (n : ℝ) ^ ε' ≤ C1 * Q := mul_le_mul_of_nonneg_left hεQ hC1
  have c0 : C * (n : ℝ) ^ ε' ≤ C * Q := mul_le_mul_of_nonneg_left hεQ hC
  have c1p : 0 ≤ C1 * (n : ℝ) ^ ε' := mul_nonneg hC1 rp
  have c0p : 0 ≤ C * (n : ℝ) ^ ε' := mul_nonneg hC rp

  have hA : (⌈25 * q5RecSlope C1 ε' n⌉₊ : ℝ) ≤ (25 * C1 + 60000) * Q := by
    have hs : q5RecSlope C1 ε' n =
        C1 * (n : ℝ) ^ ε' + 458 * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 529 := rfl
    have nn : 0 ≤ 25 * q5RecSlope C1 ε' n := by rw [hs]; positivity
    have h := Nat.ceil_lt_add_one nn
    linarith
  have hQg : (⌈C * (n : ℝ) ^ ε' + 200⌉₊ : ℝ) ≤ (C + 201) * Q := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ C * (n : ℝ) ^ ε' + 200 by positivity)
    nlinarith
  have hKg : (⌈25 * q5RecConst C1 ε' n + 2953⌉₊ : ℝ) ≤ (25 * C1 + 100000) * Q := by
    have hs : q5RecConst C1 ε' n =
        C1 * (n : ℝ) ^ ε' + 687 * (3 * (Nat.clog 2 (n + 2) : ℝ) + 1) + 1095 := rfl
    have nn : 0 ≤ 25 * q5RecConst C1 ε' n + 2953 := by rw [hs]; positivity
    have h := Nat.ceil_lt_add_one nn
    linarith
  have hclf := ea74_clf_real (n := n) hℓQ
  have hprod : (⌈25 * q5RecSlope C1 ε' n⌉₊ : ℝ) * (convLegFactor (wordWidth 96 n) : ℝ) ≤
      (25 * C1 + 60000) * Q * (3796992 * Q ^ 2) :=
    mul_le_mul hA hclf (Nat.cast_nonneg _) (by positivity)
  have q13 : Q ≤ Q ^ 3 := by nlinarith
  have cq : C * Q ≤ C * Q ^ 3 := mul_le_mul_of_nonneg_left q13 hC
  have c1q : C1 * Q ≤ C1 * Q ^ 3 := mul_le_mul_of_nonneg_left q13 hC1
  unfold ea74Geom
  nlinarith

public theorem ea74_leg_real (T : ℕ → ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg : ℕ)
    (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) (hεQ : (n : ℝ) ^ ε' ≤ Q) :
    (roundLegCoeff74 (queryConsts74 T C C1 ε' n cU) cg ctx : ℝ) ≤
      ea74Leg C C1 cU cg * Q ^ 3 := by
  unfold roundLegCoeff74
  rw [hσ]
  push_cast
  have h1 := ea74_conv_real (queryConsts74 T C C1 ε' n cU) (ea74_c5_le T C C1 ε' n cU) hℓQ
  have h2 := ea74_geom_real T hC hC1 cU hQ1 hℓQ hεQ
  have h3 := ea74_clf_real (n := n) hℓQ
  have q23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
  have hcU : (queryConsts74 T C C1 ε' n cU).cU = cU := rfl
  rw [hcU] at h1
  have a1 : (ea74Conv cU : ℝ) * Q ^ 2 ≤ (ea74Conv cU : ℝ) * Q ^ 3 :=
    mul_le_mul_of_nonneg_left q23 (Nat.cast_nonneg _)
  have a2 : (cg : ℝ) * (convLegFactor (wordWidth 96 n) : ℝ) ≤ (cg : ℝ) * (3796992 * Q ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have a3 : (cg : ℝ) * (3796992 * Q ^ 2) ≤ (cg : ℝ) * (3796992 * Q ^ 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  unfold ea74Leg
  nlinarith

public theorem ea74_row_real (cB : ℕ) {C C1 ε' : ℝ} (cU : ℕ) (ctx : Section74Context n)
    (hσ : ctx.σ = 36) (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) :
    (roundRowCoeff74 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) ctx : ℝ) ≤
      (ea74Row cB cU : ℝ) * (((n : ℝ) + 1) * Q ^ 2) := by
  set K := queryConsts74 (bfsSteps74 cB) C C1 ε' n cU with hK
  have h1 := ea74_conv_real K (ea74_c5_le _ C C1 ε' n cU) hℓQ
  have hcU : K.cU = cU := rfl
  rw [hcU] at h1
  have er : (roundRowCoeff74 K ctx : ℝ) =
      147 * ((cB : ℝ) * ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) + 153 * ((n : ℝ) + 1)) +
        ((roundFactors74 K 36 n).conv : ℝ) * ((n : ℝ) + 1) := by
    have hr : (roundFactors74 K 36 n).row =
        147 * (cB * (n + 1) * (Nat.clog 2 (n + 2) + 1) + 153 * (n + 1)) := rfl
    unfold roundRowCoeff74
    rw [hσ, hr]
    push_cast
    ring
  rw [er]
  clear er
  have cv0 : (0 : ℝ) ≤ ((roundFactors74 K 36 n).conv : ℝ) := Nat.cast_nonneg _
  generalize ((roundFactors74 K 36 n).conv : ℝ) = cv at h1 cv0 ⊢
  have x0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have qq : Q ≤ Q ^ 2 := by nlinarith
  have b1 : (cB : ℝ) * ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) ≤
      (cB : ℝ) * (((n : ℝ) + 1) * Q ^ 2) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (hℓQ.trans qq) x0
  have b2 : 153 * ((n : ℝ) + 1) ≤ 153 * (((n : ℝ) + 1) * Q ^ 2) := by
    have : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hQ1
    have : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Q ^ 2 := mul_le_mul_of_nonneg_left this x0
    linarith
  have b3 : cv * ((n : ℝ) + 1) ≤ (ea74Conv cU : ℝ) * Q ^ 2 * ((n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right h1 x0
  unfold ea74Row
  push_cast
  linarith

end factors

section geometry
variable {n Δ : ℕ} {Y Q : ℝ}

public theorem ea74_legBound_le (hnY : (n : ℝ) ≤ Y ^ 18) (hD1 : 1 ≤ (Δ : ℝ))
    (hDY : (Δ : ℝ) ≤ Y) (hYD : Y ≤ 2 * (Δ : ℝ)) (hQ1 : 1 ≤ Q) (hlog : Real.log n ≤ Q) :
    legBound74 n Δ ≤ (ea74LB : ℝ) * (Q * Y ^ 34) := by
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hY0 : 0 ≤ Y := by linarith
  have hD0 : 0 ≤ (Δ : ℝ) := by linarith
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hl0 := Real.log_natCast_nonneg n
  have e1 : (3 * (Δ : ℝ) ^ 2 + 8) ^ 8 ≤ 11 ^ 8 * Y ^ 16 := by
    have b : 3 * (Δ : ℝ) ^ 2 + 8 ≤ 11 * (Δ : ℝ) ^ 2 := by nlinarith
    calc (3 * (Δ : ℝ) ^ 2 + 8) ^ 8 ≤ (11 * (Δ : ℝ) ^ 2) ^ 8 :=
          pow_le_pow_left₀ (by positivity) b 8
      _ = 11 ^ 8 * (Δ : ℝ) ^ 16 := by ring
      _ ≤ 11 ^ 8 * Y ^ 16 := by gcongr
  have Y2 : Y ^ 2 ≤ 4 * (Δ : ℝ) ^ 2 := by nlinarith
  have e2 : (n : ℝ) / (Δ : ℝ) ^ 2 ≤ 4 * Y ^ 16 := by
    rw [div_le_iff₀ (by positivity)]
    calc (n : ℝ) ≤ Y ^ 18 := hnY
      _ = Y ^ 16 * Y ^ 2 := by ring
      _ ≤ Y ^ 16 * (4 * (Δ : ℝ) ^ 2) := by gcongr
      _ = 4 * Y ^ 16 * (Δ : ℝ) ^ 2 := by ring
  have e3 : (n : ℝ) / (Δ : ℝ) ^ 2 * (2 * Real.log n + 1) ≤ 4 * Y ^ 16 * (3 * Q) :=
    mul_le_mul e2 (by linarith) (by linarith) (by positivity)
  have e4 : (n : ℝ) * ((n : ℝ) / (Δ : ℝ) ^ 2 * (2 * Real.log n + 1) + 1) ≤
      Y ^ 18 * (4 * Y ^ 16 * (3 * Q) + 1) :=
    mul_le_mul hnY (by linarith) (by positivity) (by positivity)
  have e5 : 75 * (n : ℝ) * (3 * (Δ : ℝ) ^ 2 + 8) ^ 8 ≤ 75 * Y ^ 18 * (11 ^ 8 * Y ^ 16) :=
    mul_le_mul (by linarith) e1 (by positivity) (by positivity)
  have y1834 : Y ^ 18 ≤ Y ^ 34 := pow_le_pow_right₀ hY1 (by norm_num)
  have y34 : Y ^ 34 ≤ Q * Y ^ 34 := le_mul_of_one_le_left (by positivity) hQ1
  have f1 : Y ^ 18 * (4 * Y ^ 16 * (3 * Q) + 1) ≤ 13 * (Q * Y ^ 34) := by
    have : Y ^ 18 * (4 * Y ^ 16 * (3 * Q) + 1) = 12 * (Q * Y ^ 34) + Y ^ 18 := by ring
    rw [this]; linarith
  have f2 : 75 * Y ^ 18 * (11 ^ 8 * Y ^ 16) = 75 * 11 ^ 8 * Y ^ 34 := by ring
  unfold legBound74 ea74LB
  push_cast
  nlinarith

public theorem ea74_Bn_le {B : ℕ} (hY1 : 1 ≤ Y) (hnY : (n : ℝ) ≤ Y ^ 18)
    (hYD : Y ≤ 2 * (Δ : ℝ)) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q)
    (hB : B * Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((B * n : ℕ) : ℝ) ≤ 48 * (Q * Y ^ 35) := by
  have hBr : (B : ℝ) * Δ ≤ 24 * n * (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hB
  have hℓ : (Nat.clog 2 (n + 2) : ℝ) ≤ Q := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have l0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  push_cast
  refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < Y)
  calc (B : ℝ) * n * Y ≤ (B : ℝ) * n * (2 * (Δ : ℝ)) := by gcongr
    _ = 2 * n * ((B : ℝ) * Δ) := by ring
    _ ≤ 2 * n * (24 * n * (Nat.clog 2 (n + 2) : ℝ)) := by gcongr
    _ ≤ 2 * Y ^ 18 * (24 * Y ^ 18 * Q) := by gcongr
    _ = 48 * (Q * Y ^ 35) * Y := by ring

public theorem ea74_large_le {large : ℕ} (hnY : (n : ℝ) ≤ Y ^ 18) (hD1 : 1 ≤ (Δ : ℝ))
    (hYD : Y ≤ 2 * (Δ : ℝ)) (hY0 : 0 ≤ Y) (h : large * Δ ^ 2 ≤ n) :
    (large : ℝ) ≤ 4 * Y ^ 16 := by
  have h' : (large : ℝ) * (Δ : ℝ) ^ 2 ≤ n := by exact_mod_cast h
  have Y2 : Y ^ 2 ≤ 4 * (Δ : ℝ) ^ 2 := by nlinarith
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < (Δ : ℝ) ^ 2)
  calc (large : ℝ) * (Δ : ℝ) ^ 2 ≤ n := h'
    _ ≤ Y ^ 18 := hnY
    _ = Y ^ 16 * Y ^ 2 := by ring
    _ ≤ Y ^ 16 * (4 * (Δ : ℝ) ^ 2) := by gcongr
    _ = 4 * Y ^ 16 * (Δ : ℝ) ^ 2 := by ring

end geometry

public theorem ea74_rounds_alg {Y Q act legC legB rc conv Bn aLeg aRC aConv : ℝ} {aLB : ℝ}
    (hY : 1 ≤ Y) (hQ : 1 ≤ Q) (ha0 : 0 ≤ act) (ha : act ≤ 5 * Y)
    (hl : legC ≤ aLeg * Q ^ 3) (hb0 : 0 ≤ legB) (hb : legB ≤ aLB * (Q * Y ^ 34))
    (hr : rc ≤ aRC * (Q ^ 3 * Y ^ 34)) (hc : conv ≤ aConv * Q ^ 2)
    (hB0 : 0 ≤ Bn) (hB : Bn ≤ 48 * (Q * Y ^ 35)) (pLeg : 0 ≤ aLeg) (pLB : 0 ≤ aLB)
    (pRC : 0 ≤ aRC) (pConv : 0 ≤ aConv) :
    act * (legC * legB + rc) + conv * Bn ≤ (5 * (aLeg * aLB + aRC) + 48 * aConv) * (Q ^ 4 * Y ^ 35) := by
  have hY0 : 0 ≤ Y := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have q34 : Q ^ 3 ≤ Q ^ 4 := pow_le_pow_right₀ hQ (by norm_num)
  have m1 : legC * legB ≤ aLeg * Q ^ 3 * (aLB * (Q * Y ^ 34)) :=
    mul_le_mul hl hb hb0 (by positivity)
  have m2 : rc ≤ aRC * (Q ^ 4 * Y ^ 34) :=
    hr.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q34 (by positivity)) pRC)
  have inner : legC * legB + rc ≤ (aLeg * aLB + aRC) * (Q ^ 4 * Y ^ 34) := by
    have : aLeg * Q ^ 3 * (aLB * (Q * Y ^ 34)) = aLeg * aLB * (Q ^ 4 * Y ^ 34) := by ring
    nlinarith
  have inner0 : 0 ≤ (aLeg * aLB + aRC) * (Q ^ 4 * Y ^ 34) := by positivity
  have t1 : act * (legC * legB + rc) ≤ 5 * Y * ((aLeg * aLB + aRC) * (Q ^ 4 * Y ^ 34)) := by
    rcases le_or_gt 0 (legC * legB + rc) with h | h
    · exact mul_le_mul ha inner h (by positivity)
    · nlinarith
  have t2 : conv * Bn ≤ aConv * Q ^ 2 * (48 * (Q * Y ^ 35)) :=
    mul_le_mul hc hB hB0 (by positivity)
  have t2' : aConv * Q ^ 2 * (48 * (Q * Y ^ 35)) ≤ 48 * aConv * (Q ^ 4 * Y ^ 35) := by
    have : aConv * Q ^ 2 * (48 * (Q * Y ^ 35)) = 48 * aConv * (Q ^ 3 * Y ^ 35) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q34 (by positivity))
      (by positivity)
  have e : 5 * Y * ((aLeg * aLB + aRC) * (Q ^ 4 * Y ^ 34)) =
      5 * (aLeg * aLB + aRC) * (Q ^ 4 * Y ^ 35) := by ring
  nlinarith

section rounds
variable {n : ℕ} {Y Q : ℝ}

public theorem ea74_roundConst_le (cB : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (cU cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n) (hσ : ctx.σ = 36)
    (hY18 : Y ^ 18 = (n : ℝ) + 1) (hD1 : 1 ≤ (ctx.Δ : ℝ)) (hDY : (ctx.Δ : ℝ) ≤ Y)
    (hYD : Y ≤ 2 * (ctx.Δ : ℝ))
    (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) (hεQ : (n : ℝ) ^ ε' ≤ Q) :
    (roundConst74 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L : ℝ) ≤
      ea74RC C C1 cB cU cg * (Q ^ 3 * Y ^ 34) := by
  set K := queryConsts74 (bfsSteps74 cB) C C1 ε' n cU with hK
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hY0 : 0 ≤ Y := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hnY : (n : ℝ) ≤ Y ^ 18 := by rw [hY18]; linarith
  have hleg := ea74_leg_real (bfsSteps74 cB) hC hC1 cU cg ctx hσ hQ1 hℓQ hεQ
  have hrow := ea74_row_real cB (C := C) (C1 := C1) (ε' := ε') cU ctx hσ hQ1 hℓQ
  have hconv := ea74_conv_real K (ea74_c5_le _ C C1 ε' n cU) hℓQ
  have hcU : K.cU = cU := rfl
  rw [hcU] at hconv
  have hlarge := ea74_large_le hnY hD1 hYD hY0 (largePieces74_card_mul_sq_le ctx L)
  have pLeg := ea74Leg_nonneg hC hC1 cU cg

  have p1 : (roundLegCoeff74 K cg ctx : ℝ) * (37 * ((n : ℝ) + 1)) ≤
      37 * ea74Leg C C1 cU cg * (Q ^ 3 * Y ^ 34) := by
    have y : (n : ℝ) + 1 ≤ Y ^ 34 := by
      rw [← hY18]; exact pow_le_pow_right₀ hY1 (by norm_num)
    calc _ ≤ ea74Leg C C1 cU cg * Q ^ 3 * (37 * Y ^ 34) :=
          mul_le_mul hleg (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have p2 : (roundRowCoeff74 K ctx : ℝ) * (73 * (ctx.Δ : ℝ) ^ 2) ≤
      73 * (ea74Row cB cU : ℝ) * (Q ^ 3 * Y ^ 34) := by
    have d2 : (ctx.Δ : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by linarith) hDY 2
    have q23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
    have y2034 : Y ^ 20 ≤ Y ^ 34 := pow_le_pow_right₀ hY1 (by norm_num)
    calc _ ≤ (ea74Row cB cU : ℝ) * (((n : ℝ) + 1) * Q ^ 2) * (73 * Y ^ 2) :=
          mul_le_mul hrow (by linarith) (by positivity) (by positivity)
      _ = 73 * (ea74Row cB cU : ℝ) * (Q ^ 2 * Y ^ 20) := by rw [← hY18]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul q23 y2034 (by positivity) (by positivity)) (by positivity)
  have p3 : (roundFixed74 K cg ctx L : ℝ) ≤
      5 * ((ea74Conv cU : ℝ) + 37 * cg) * (Q ^ 3 * Y ^ 34) := by
    have e : (roundFixed74 K cg ctx L : ℝ) =
        (((roundFactors74 K 36 n).conv : ℝ) + 37 * (cg : ℝ)) * ((n : ℝ) + 1) *
          (((largePieces74 ctx L).card : ℝ) + 1) := by
      unfold roundFixed74
      rw [hσ]
      push_cast
      ring
    rw [e]
    clear e
    have cv0 : (0 : ℝ) ≤ ((roundFactors74 K 36 n).conv : ℝ) := Nat.cast_nonneg _
    have lg0 : (0 : ℝ) ≤ ((largePieces74 ctx L).card : ℝ) := Nat.cast_nonneg _
    generalize ((roundFactors74 K 36 n).conv : ℝ) = cv at hconv cv0 ⊢
    generalize ((largePieces74 ctx L).card : ℝ) = lg at hlarge lg0 ⊢
    have l1 : lg + 1 ≤ 5 * Y ^ 16 := by
      have : (1 : ℝ) ≤ Y ^ 16 := one_le_pow₀ hY1
      linarith
    have c1 : cv + 37 * (cg : ℝ) ≤ ((ea74Conv cU : ℝ) + 37 * cg) * Q ^ 3 := by
      have q23 : Q ^ 2 ≤ Q ^ 3 := pow_le_pow_right₀ hQ1 (by norm_num)
      have q13 : (1 : ℝ) ≤ Q ^ 3 := one_le_pow₀ hQ1
      have a : (ea74Conv cU : ℝ) * Q ^ 2 ≤ (ea74Conv cU : ℝ) * Q ^ 3 :=
        mul_le_mul_of_nonneg_left q23 (Nat.cast_nonneg _)
      have b : 37 * (cg : ℝ) ≤ 37 * (cg : ℝ) * Q ^ 3 :=
        le_mul_of_one_le_right (by positivity) q13
      linarith
    calc (cv + 37 * (cg : ℝ)) * ((n : ℝ) + 1) * (lg + 1) ≤
          ((ea74Conv cU : ℝ) + 37 * cg) * Q ^ 3 * Y ^ 18 * (5 * Y ^ 16) := by
          rw [← hY18]
          exact mul_le_mul (mul_le_mul_of_nonneg_right c1 (by positivity)) l1 (by positivity)
            (by positivity)
      _ = _ := by ring
  have e : (roundConst74 K cg ctx L : ℝ) =
      (roundLegCoeff74 K cg ctx : ℝ) * (37 * ((n : ℝ) + 1)) +
        (roundRowCoeff74 K ctx : ℝ) * (73 * (ctx.Δ : ℝ) ^ 2) + (roundFixed74 K cg ctx L : ℝ) := by
    unfold roundConst74
    rw [hσ]
    push_cast
    ring
  rw [e]
  unfold ea74RC
  linarith

public theorem ea74_roundsBound_le (cB : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (cU cg : ℕ) (ctx : Section74Context n) (L : StaticData74 n) (hσ : ctx.σ = 36)
    (hY18 : Y ^ 18 = (n : ℝ) + 1) (hD1 : 1 ≤ (ctx.Δ : ℝ)) (hDY : (ctx.Δ : ℝ) ≤ Y)
    (hYD : Y ≤ 2 * (ctx.Δ : ℝ)) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) (hεQ : (n : ℝ) ^ ε' ≤ Q)
    (hlog : Real.log n ≤ Q) :
    roundsBound74 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L ≤
      ea74Rounds C C1 cB cU cg * (Q ^ 4 * Y ^ 35) := by
  set K := queryConsts74 (bfsSteps74 cB) C C1 ε' n cU with hK
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hnY : (n : ℝ) ≤ Y ^ 18 := by rw [hY18]; linarith
  have hconv := ea74_conv_real K (ea74_c5_le _ C C1 ε' n cU) hℓQ
  have hcU : K.cU = cU := rfl
  rw [hcU] at hconv
  have hact : (ctx.activeRounds : ℝ) ≤ 5 * Y := by
    have h := ctx.activeRounds_succ_le_rounds
    unfold Section74Context.rounds at h
    have h' : (ctx.activeRounds : ℝ) ≤ 5 * (ctx.Δ : ℝ) := by exact_mod_cast (by omega : ctx.activeRounds ≤ 5 * ctx.Δ)
    linarith
  have hBn := ea74_Bn_le (B := L.B) hY1 hnY hYD hℓQ hB
  have hlb := ea74_legBound_le hnY hD1 hDY hYD hQ1 hlog
  have hleg := ea74_leg_real (bfsSteps74 cB) hC hC1 cU cg ctx hσ hQ1 hℓQ hεQ
  have hrc := ea74_roundConst_le cB hC hC1 cU cg ctx L hσ hY18 hD1 hDY hYD hQ1 hℓQ hεQ
  unfold roundsBound74
  rw [hσ]
  have e : (((roundFactors74 K 36 n).conv * (L.B * n) : ℕ) : ℝ) =
      ((roundFactors74 K 36 n).conv : ℝ) * ((L.B * n : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  unfold ea74Rounds
  exact ea74_rounds_alg hY1 hQ1 (Nat.cast_nonneg _) hact hleg
    (legBound74_nonneg _ _) hlb hrc hconv (Nat.cast_nonneg _) hBn
    (ea74Leg_nonneg hC hC1 cU cg) (Nat.cast_nonneg _) (ea74RC_nonneg hC hC1 cB cU cg)
    (Nat.cast_nonneg _)

end rounds

public theorem ea74_core {n : ℕ} {Y Q : ℝ} (cB : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (cU cg c0 : ℕ) (ctx : Section74Context n) (L : StaticData74 n) (extra : ℕ)
    (hσ : ctx.σ = 36)
    (hY18 : Y ^ 18 = (n : ℝ) + 1) (hD1 : 1 ≤ (ctx.Δ : ℝ)) (hDY : (ctx.Δ : ℝ) ≤ Y)
    (hYD : Y ≤ 2 * (ctx.Δ : ℝ)) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    (hext : extra ≤ c0 * (n + 1) * ctx.Δ ^ 16)
    (hQ1 : 1 ≤ Q) (hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q) (hεQ : (n : ℝ) ^ ε' ≤ Q)
    (hlog : Real.log n ≤ Q) :
    ((10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) + 625 * ctx.Δ ^ 14 * n) +
          64 * n + 115 : ℕ) : ℝ) +
        (extra : ℝ) + ((33 * table74Len ctx + 1 : ℕ) : ℝ) +
        roundsBound74 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L +
        ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) ≤
      ea74Total C C1 cB cU cg c0 * (Q ^ 4 * Y ^ 35) := by
  have hY1 : 1 ≤ Y := hD1.trans hDY
  have hY0 : 0 ≤ Y := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  have hnY : (n : ℝ) ≤ Y ^ 18 := by rw [hY18]; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hD0 : (0 : ℝ) ≤ ctx.Δ := by linarith
  set M := Q ^ 4 * Y ^ 35 with hM
  have mono : ∀ j k : ℕ, j ≤ 4 → k ≤ 35 → Q ^ j * Y ^ k ≤ M := fun j k hj hk ↦
    mul_le_mul (pow_le_pow_right₀ hQ1 hj) (pow_le_pow_right₀ hY1 hk) (by positivity)
      (by positivity)
  have M0 : 0 ≤ M := by positivity
  have yM : ∀ k : ℕ, k ≤ 35 → Y ^ k ≤ M := fun k hk ↦ by
    have := mono 0 k (by omega) hk; simpa using this

  have hR := ea74_roundsBound_le cB hC hC1 cU cg ctx L hσ hY18 hD1 hDY hYD hB hQ1 hℓQ hεQ hlog

  have hBn := ea74_Bn_le (B := L.B) hY1 hnY hYD hℓQ hB
  have s1 : (ctx.Δ : ℝ) ^ 4 * n ≤ M := by
    calc (ctx.Δ : ℝ) ^ 4 * n ≤ Y ^ 4 * Y ^ 18 := by gcongr
      _ = Y ^ 22 := by ring
      _ ≤ M := yM 22 (by norm_num)
  have s2 : (ctx.Δ : ℝ) ^ 14 * n ≤ M := by
    calc (ctx.Δ : ℝ) ^ 14 * n ≤ Y ^ 14 * Y ^ 18 := by gcongr
      _ = Y ^ 32 := by ring
      _ ≤ M := yM 32 (by norm_num)
  have s3 : ((L.B * n : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) ≤ 48 * M := by
    have hℓ : (Nat.clog 2 (n + 2) : ℝ) ≤ Q := by linarith
    calc _ ≤ 48 * (Q * Y ^ 35) * Q :=
          mul_le_mul hBn hℓ (Nat.cast_nonneg _) (by positivity)
      _ = 48 * (Q ^ 2 * Y ^ 35) := by ring
      _ ≤ 48 * M := by gcongr; exact mono 2 35 (by norm_num) (by norm_num)
  have s4 : (n : ℝ) ≤ M := hnY.trans (yM 18 (by norm_num))
  have s5 : (1 : ℝ) ≤ M := by
    have := mono 0 0 (by norm_num) (by norm_num); simpa using this
  have hsmall : ((10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
      625 * ctx.Δ ^ 14 * n) + 64 * n + 115 : ℕ) : ℝ) ≤ (20000 + 480000 + 6250000 + 179) * M := by
    have e : ((10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
        625 * ctx.Δ ^ 14 * n) + 64 * n + 115 : ℕ) : ℝ) =
        20000 * ((ctx.Δ : ℝ) ^ 4 * n) +
          10000 * (((L.B * n : ℕ) : ℝ) * (Nat.clog 2 (n + 2) : ℝ)) +
          6250000 * ((ctx.Δ : ℝ) ^ 14 * n) + 64 * (n : ℝ) + 115 := by push_cast; ring
    rw [e]; nlinarith

  have hextr : (extra : ℝ) ≤ (c0 : ℝ) * M := by
    have h : (extra : ℝ) ≤ (c0 : ℝ) * ((n : ℝ) + 1) * (ctx.Δ : ℝ) ^ 16 := by exact_mod_cast hext
    calc _ ≤ _ := h
      _ ≤ (c0 : ℝ) * Y ^ 18 * Y ^ 16 := by rw [hY18]; gcongr
      _ = (c0 : ℝ) * Y ^ 34 := by ring
      _ ≤ (c0 : ℝ) * M := by gcongr; exact yM 34 (by norm_num)

  have htab : ((33 * table74Len ctx + 1 : ℕ) : ℝ) ≤ 14456 * M := by
    have e : table74Len ctx = (5 * ctx.Δ + 1) * (73 * n) := by
      simp [table74Len, Section74Context.rounds, hσ]
    rw [e]
    push_cast
    have d : 5 * (ctx.Δ : ℝ) + 1 ≤ 6 * Y := by linarith
    have t : (5 * (ctx.Δ : ℝ) + 1) * (73 * n) ≤ 6 * Y * (73 * Y ^ 18) :=
      mul_le_mul d (by linarith) (by positivity) (by positivity)
    have y19 : Y * Y ^ 18 ≤ M := by
      have := yM 19 (by norm_num); calc Y * Y ^ 18 = Y ^ 19 := by ring
        _ ≤ M := this
    nlinarith

  have hglue : ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) ≤ 6 * (cg : ℝ) * M := by
    have h := ctx.activeRounds_succ_le_rounds
    unfold Section74Context.rounds at h
    have h' : ((ctx.activeRounds + 1 : ℕ) : ℝ) ≤ 5 * (ctx.Δ : ℝ) + 1 := by exact_mod_cast h
    have hy : 5 * (ctx.Δ : ℝ) + 1 ≤ 6 * M := by
      have := yM 1 (by norm_num); simp at this; linarith
    push_cast at h' ⊢
    calc (cg : ℝ) * ((ctx.activeRounds : ℝ) + 1) ≤ (cg : ℝ) * (6 * M) := by
          gcongr; linarith
      _ = 6 * (cg : ℝ) * M := by ring
  unfold ea74Total
  nlinarith

public theorem ea74_Q_le {ε ε' cL : ℝ} (hε : 0 < ε) (he0 : 0 ≤ ε') (he1 : ε' ≤ ε / 4)
    (hcL : ∀ n : ℕ, (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ (1 + ε / 4)) (n : ℕ) :
    (Nat.clog 2 (n + 2) : ℝ) + 1 + (n : ℝ) ^ ε' + Real.log n ≤
      (cL + 1 + 4 / ε) * ((n : ℝ) + 1) ^ (ε / 4) := by
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have η0 : 0 < ε / 4 := by positivity
  set P := ((n : ℝ) + 1) ^ (ε / 4) with hP

  have h1 : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ cL * P := by
    have h := hcL n
    unfold bfsSteps74 at h
    push_cast at h
    rw [Real.rpow_add x0, Real.rpow_one] at h
    refine le_of_mul_le_mul_left ?_ x0
    calc ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) =
          1 * ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1) := by ring
      _ ≤ cL * (((n : ℝ) + 1) * P) := h
      _ = ((n : ℝ) + 1) * (cL * P) := by ring

  have h2 : (n : ℝ) ^ ε' ≤ P :=
    (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) he0).trans
      (Real.rpow_le_rpow_of_exponent_le x1 he1)

  have h3 : Real.log n ≤ 4 / ε * P := by
    have l := Real.log_le_rpow_div x0.le η0
    have m : Real.log n ≤ Real.log ((n : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · exact Real.log_le_log (by exact_mod_cast h) (by linarith)
    calc Real.log n ≤ P / (ε / 4) := m.trans l
      _ = 4 / ε * P := by field_simp
  linarith

public theorem ea74_exponent (n : ℕ) (ε : ℝ) :
    (((n : ℝ) + 1) ^ ((1 : ℝ) / 18)) ^ 35 * (((n : ℝ) + 1) ^ (ε / 4)) ^ 4 =
      ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul x0.le, ← Real.rpow_mul x0.le,
    ← Real.rpow_add x0]
  congr 1
  push_cast
  ring

public theorem ea74_Y_facts {n : ℕ} (main : smallFlag74 n (delta74 n) = 0) :
    (((n : ℝ) + 1) ^ ((1 : ℝ) / 18)) ^ 18 = (n : ℝ) + 1 ∧
      1 ≤ (delta74 n : ℝ) ∧ (delta74 n : ℝ) ≤ ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) ∧
      ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) ≤ 2 * (delta74 n : ℝ) := by
  have x0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  set Y := ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg x0 _
  have h18 : Y ^ 18 = (n : ℝ) + 1 := by
    rw [hY, ← Real.rpow_natCast, ← Real.rpow_mul x0]
    norm_num
  have d25 := MainPath74.delta_ge main
  have hD1 : (1 : ℝ) ≤ (delta74 n : ℝ) := by exact_mod_cast (by omega : 1 ≤ delta74 n)
  refine ⟨h18, hD1, ?_, ?_⟩
  · have p : (delta74 n : ℝ) ^ 18 ≤ Y ^ 18 := by
      rw [h18]
      have := delta74_pow_le n
      have : ((delta74 n ^ 18 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hY0 p
  · have p : Y ^ 18 ≤ (2 * (delta74 n : ℝ)) ^ 18 := by
      rw [h18]
      have h := lt_delta74_succ_pow n
      have h' : n + 1 ≤ (2 * delta74 n) ^ 18 :=
        (Nat.succ_le_of_lt h).trans (Nat.pow_le_pow_left (by omega) 18)
      exact_mod_cast h'
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) p

public theorem expect74_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cU cg c0 : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (pre : ℕ → ℕ)
    (hpre : ∃ Cp : ℝ, ∀ n : ℕ, (pre n : ℝ) ≤ Cp * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε)) :
    ∃ Cst : ℝ, ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, smallFlag74 n (delta74 n) = 0 →
      ∀ (ctx : Section74Context n) (L : StaticData74 n) (extra : ℕ),
      ctx.σ = 36 → ctx.Δ = delta74 n → L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      extra ≤ c0 * (n + 1) * ctx.Δ ^ 16 →
      (pre n : ℝ) +
          ((10000 * (2 * ctx.Δ ^ 4 * n + L.B * n * Nat.clog 2 (n + 2) +
              625 * ctx.Δ ^ 14 * n) + 64 * n + 115 : ℕ) : ℝ) +
          (extra : ℝ) + ((33 * table74Len ctx + 1 : ℕ) : ℝ) +
          roundsBound74 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L +
          ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) ≤
        Cst * ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
  obtain ⟨Cp, hCp⟩ := hpre
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 (by positivity : 0 < ε / 4)
  have A0 := ea74Total_nonneg hC hC1 cB cU cg c0
  refine ⟨Cp + ea74Total C C1 cB cU cg c0 * (cL + 1 + 4 / ε) ^ 4, ?_⟩
  intro ε' he0 he1 n main ctx L extra hσ hΔ hB hext
  obtain ⟨h18, hD1, hDY, hYD⟩ := ea74_Y_facts main
  rw [← hΔ] at hD1 hDY hYD
  set Y := ((n : ℝ) + 1) ^ ((1 : ℝ) / 18) with hY
  set Q := (Nat.clog 2 (n + 2) : ℝ) + 1 + (n : ℝ) ^ ε' + Real.log n with hQ
  have rp : 0 ≤ (n : ℝ) ^ ε' := Real.rpow_nonneg (Nat.cast_nonneg n) ε'
  have lg := Real.log_natCast_nonneg n
  have l0 : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  have hQ1 : 1 ≤ Q := by rw [hQ]; linarith
  have hℓQ : (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ Q := by rw [hQ]; linarith
  have hεQ : (n : ℝ) ^ ε' ≤ Q := by rw [hQ]; linarith
  have hlog : Real.log n ≤ Q := by rw [hQ]; linarith
  have core := ea74_core cB hC hC1 cU cg c0 ctx L extra hσ h18 hD1 hDY hYD hB hext hQ1 hℓQ
    hεQ hlog
  have hQle := ea74_Q_le hε he0 he1 hcL n
  rw [← hQ] at hQle
  set P := ((n : ℝ) + 1) ^ (ε / 4) with hP
  have hY0 : 0 ≤ Y := by linarith
  have hQ4 : Q ^ 4 ≤ (cL + 1 + 4 / ε) ^ 4 * P ^ 4 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hQle 4
  have hexp := ea74_exponent n ε
  rw [← hY, ← hP] at hexp
  have hprod := hCp n
  have key : ea74Total C C1 cB cU cg c0 * (Q ^ 4 * Y ^ 35) ≤
      ea74Total C C1 cB cU cg c0 * (cL + 1 + 4 / ε) ^ 4 *
        ((n : ℝ) + 1) ^ ((35 : ℝ) / 18 + ε) := by
    rw [← hexp]
    calc ea74Total C C1 cB cU cg c0 * (Q ^ 4 * Y ^ 35) ≤
          ea74Total C C1 cB cU cg c0 * ((cL + 1 + 4 / ε) ^ 4 * P ^ 4 * Y ^ 35) := by
          gcongr
      _ = _ := by ring
  nlinarith

end BaselineAudit

#print axioms BaselineAudit.ea74Geom_nonneg
#print axioms BaselineAudit.ea74Leg_nonneg
#print axioms BaselineAudit.ea74RC_nonneg
#print axioms BaselineAudit.ea74Total_nonneg
#print axioms BaselineAudit.ea74_clog_sq_le
#print axioms BaselineAudit.ea74_clf_le
#print axioms BaselineAudit.ea74_convConst_le
#print axioms BaselineAudit.ea74_c5_le
#print axioms BaselineAudit.ea74_conv_le
#print axioms BaselineAudit.ea74_conv_real
#print axioms BaselineAudit.ea74_clf_real
#print axioms BaselineAudit.ea74_geom_real
#print axioms BaselineAudit.ea74_leg_real
#print axioms BaselineAudit.ea74_row_real
#print axioms BaselineAudit.ea74_legBound_le
#print axioms BaselineAudit.ea74_Bn_le
#print axioms BaselineAudit.ea74_large_le
#print axioms BaselineAudit.ea74_rounds_alg
#print axioms BaselineAudit.ea74_roundConst_le
#print axioms BaselineAudit.ea74_roundsBound_le
#print axioms BaselineAudit.ea74_core
#print axioms BaselineAudit.ea74_Q_le
#print axioms BaselineAudit.ea74_exponent
#print axioms BaselineAudit.ea74_Y_facts
#print axioms BaselineAudit.expect74_asymptotic
