module

public import BeyondImp036LedgerAudit
public import BeyondImp036ParamAudit
public import BeyondImp035AsympAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Asymp

open Finset BaselineAudit ImproveAudit BeyondImp033Spec BeyondImp033Ledger BeyondImp035Param
  BeyondImp035Prefix BeyondImp035Ledger BeyondImp035Asymp BeyondImp035SmallCost BeyondImp036Param
  BeyondImp036Ledger BeyondImp036Runs BeyondImp036Call BeyondImp036Anchor

section Exponents

public theorem as36_baseCount : piece36BaseCount 36 = 248 := by
  rw [piece36BaseCount_eq (by norm_num)]

public theorem as36_param_facts {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ (n : ℝ) ^ ((1 : ℝ) / 10) ∧ (n : ℝ) ^ ((1 : ℝ) / 10) ≤ p36Delta n ∧
      (p36Delta n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) ∧
      (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 10 ∧
      (n : ℝ) ^ ((19 : ℝ) / 10) = ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 19 :=
  ⟨p36_one_le_Y hn, p36Delta_ge_Y n, p36Delta_le_two_Y hn, (p36_Y_pow n).symm,
    (p36_Y_pow19 n).symm⟩

public theorem as36_monos {Y D N : ℝ} (hY : 1 ≤ Y) (hD1 : Y ≤ D) (hD2 : D ≤ 2 * Y)
    (hN : N = Y ^ 10) :
    D * (N / D ^ 2) * N ≤ Y ^ 19 ∧ D * (N / D ^ 2) ≤ N ∧ D * (N ^ 2 / D ^ 2) ≤ Y ^ 19 ∧
      D * N ≤ 2 * Y ^ 19 ∧ D ^ 3 * N ≤ 8 * Y ^ 19 ∧ D * N * Y ^ 8 ≤ 2 * Y ^ 19 ∧
      D ≤ 2 * Y ^ 19 ∧ N ≤ Y ^ 19 ∧ 1 ≤ Y ^ 19 ∧ D ^ 5 * N ≤ 32 * Y ^ 19 ∧
      N * D ^ 9 ≤ 512 * Y ^ 19 := by
  have Y0 : 0 < Y := by linarith
  have D0 : 0 < D := by linarith
  have D1 : 1 ≤ D := by linarith
  have N0 : 0 ≤ N := by rw [hN]; positivity
  have mono : ∀ k : ℕ, k ≤ 19 → Y ^ k ≤ Y ^ 19 := fun k hk ↦ pow_le_pow_right₀ hY hk
  have hY1 : Y ≤ Y ^ 19 := by simpa using mono 1 (by norm_num)
  have hDE : D ^ 2 * (N / D ^ 2) = N := by field_simp
  have hDF : D ^ 2 * (N ^ 2 / D ^ 2) = N ^ 2 := by field_simp
  have hN2 : N ^ 2 ≤ Y ^ 19 * D := by
    rw [hN]
    calc (Y ^ 10) ^ 2 = Y ^ 19 * Y := by ring
      _ ≤ Y ^ 19 * D := mul_le_mul_of_nonneg_left hD1 (by positivity)
  have hDN : D * N ≤ 2 * Y ^ 19 := by
    calc D * N ≤ (2 * Y) * N := mul_le_mul_of_nonneg_right hD2 N0
      _ = 2 * Y ^ 11 := by rw [hN]; ring
      _ ≤ 2 * Y ^ 19 := by linarith [mono 11 (by norm_num)]
  refine ⟨?_, ?_, ?_, hDN, ?_, ?_, by linarith, by rw [hN]; exact mono 10 (by norm_num),
    one_le_pow₀ hY, ?_, ?_⟩
  · refine le_of_mul_le_mul_right ?_ D0
    calc D * (N / D ^ 2) * N * D = (D ^ 2 * (N / D ^ 2)) * N := by ring
      _ = N ^ 2 := by rw [hDE]; ring
      _ ≤ Y ^ 19 * D := hN2
  · refine le_of_mul_le_mul_right ?_ D0
    calc D * (N / D ^ 2) * D = D ^ 2 * (N / D ^ 2) := by ring
      _ = N := hDE
      _ ≤ N * D := le_mul_of_one_le_right N0 D1
  · refine le_of_mul_le_mul_right ?_ D0
    calc D * (N ^ 2 / D ^ 2) * D = D ^ 2 * (N ^ 2 / D ^ 2) := by ring
      _ = N ^ 2 := hDF
      _ ≤ Y ^ 19 * D := hN2
  · calc D ^ 3 * N ≤ (2 * Y) ^ 3 * N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0.le hD2 3) N0
      _ = 8 * Y ^ 13 := by rw [hN]; ring
      _ ≤ 8 * Y ^ 19 := by linarith [mono 13 (by norm_num)]
  · calc D * N * Y ^ 8 ≤ (2 * Y) * N * Y ^ 8 := by
          have : D * N ≤ (2 * Y) * N := mul_le_mul_of_nonneg_right hD2 N0
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * Y ^ 19 := by rw [hN]; ring
  · calc D ^ 5 * N ≤ (2 * Y) ^ 5 * N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0.le hD2 5) N0
      _ = 32 * Y ^ 15 := by rw [hN]; ring
      _ ≤ 32 * Y ^ 19 := by linarith [mono 15 (by norm_num)]
  · calc N * D ^ 9 ≤ N * (2 * Y) ^ 9 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D0.le hD2 9) N0
      _ = 512 * Y ^ 19 := by rw [hN]; ring

public theorem as36_Λ3_le_Λ4 {n : ℕ} (hn : 1 ≤ n) (ε' : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) ≤
      c * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have l : (Real.log n + 1) ^ 3 ≤ (Real.log n + 1) ^ 4 := pow_le_pow_right₀ Λ1 (by norm_num)
  have P0 : 0 ≤ (n : ℝ) ^ ε' := by positivity
  have W0 : 0 ≤ (n : ℝ) ^ ((19 : ℝ) / 10) := by positivity
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l P0) W0) hc

end Exponents

section Ledger

variable {n : ℕ}

@[expose] public noncomputable def as36DetC (C C1 : ℝ) (cB cU cg : ℕ) : ℝ :=
  21540 * cg + 360 * as35GeoC C C1 cU + 1240 * as31CoefC C C1 cU cg +
    4360 * (4 * (6 * cB + 1) + 1390) + 1090 * (180 + cg) + 1100 * (12 * cg * (6 * cB + 1)) +
    390 * cg

public theorem as36DetC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg : ℕ) :
    0 ≤ as36DetC C C1 cB cU cg := by
  unfold as36DetC as35GeoC as31CoefC; positivity

public theorem as36_det_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hΔ : ctx.Δ = p36Delta n) :
    5 * (ctx.Δ : ℝ) * roundDetAffine36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx
        ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) ≤
      as36DetC C C1 cB cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hl := as31_lg_le hn
  have hT := as31_T_le cB hn
  have hU := as31_viewsUnit_le cB cg hn
  have hgeo := as35_geo_le (bfsSteps74 cB) hC hC1 cU hn hε'
  have hco := as35_coef_le (bfsSteps74 cB) hC hC1 cU cg hn hε'
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as36_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨m_DEN, m_DE, m_DF, m_DN, m_D3N, -, m_D, m_N, Y19, -, -⟩ := as36_monos hY1 hYD hDY hN
  obtain ⟨q0, q1, q2, q3, -⟩ := as35_PΛ hP Λ1
  have hTK : ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).T n : ℝ) =
      (bfsSteps74 cB n : ℝ) := rfl
  have hUK : (viewsUnit31 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).T cg n : ℝ) =
      (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) := rfl
  have H0 : 0 ≤ as35GeoC C C1 cU := by unfold as35GeoC; positivity
  have Kc0 : 0 ≤ as31CoefC C C1 cU cg := by unfold as31CoefC; positivity
  unfold roundDetAffine36
  rw [hσ, as36_baseCount, hTK, hUK, hW]
  try simp only [lg31]
  push_cast
  set Qg := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).Qg : ℝ)
  set Kg := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).Kg : ℝ)
  set c5 := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).c5 : ℝ)
  set cUK := ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).cU : ℝ)
  set Co := (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ)
  set U := (viewsUnit31 (bfsSteps74 cB) cg n : ℝ)
  set T := (bfsSteps74 cB n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set D := (ctx.Δ : ℝ)
  set E := (n : ℝ) / D ^ 2 with hEdef
  set F := (n : ℝ) ^ 2 / D ^ 2 with hFdef
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as31CoefC C C1 cU cg
  set H := as35GeoC C C1 cU
  have D0 : 0 < D := by linarith
  have D1 : 1 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have N1 : 1 ≤ N := x1
  have E0 : 0 ≤ E := div_nonneg N0 (sq_nonneg D)
  have F0 : 0 ≤ F := div_nonneg (sq_nonneg N) (sq_nonneg D)
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have cB0 : (0 : ℝ) ≤ cB := Nat.cast_nonneg _
  have Qg0 : 0 ≤ Qg := Nat.cast_nonneg _
  have Kg0 : 0 ≤ Kg := Nat.cast_nonneg _
  have c50 : 0 ≤ c5 := Nat.cast_nonneg _
  have cU0 : 0 ≤ cUK := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have U0 : 0 ≤ U := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y ^ 19 := by linarith
  have KcPΛ0 : 0 ≤ Kc * (P * Λ) := Co0.trans hco
  have HPΛ0 : 0 ≤ H * (P * Λ) := by
    have : 0 ≤ 25 * Qg + 7000 + cUK + Kg + c5 := by positivity
    linarith
  have a1 : 5 * cgR * (ℓ + 1) * (37 * (D * E * N + D * N + D * E + D) + 248 * (D * E * N + D * E))
      ≤ 5 * cgR * (6 * Λ) * (718 * Y ^ 19) := by
    have hB : 37 * (D * E * N + D * N + D * E + D) + 248 * (D * E * N + D * E) ≤ 718 * Y ^ 19 := by
      linarith only [m_DEN, m_DN, m_DE, m_D, m_N]
    have hB0 : 0 ≤ 37 * (D * E * N + D * N + D * E + D) + 248 * (D * E * N + D * E) := by
      positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hB hB0 (by positivity)
  have a2 : 180 * (D * N * (25 * Qg + 7000 + cUK + Kg) + D * E * c5) ≤
      180 * ((2 * Y ^ 19) * (H * (P * Λ))) := by
    have hDE2 : D * E ≤ D * N := m_DE.trans (le_mul_of_one_le_left N0 D1)
    have s1 : D * E * c5 ≤ D * N * c5 := mul_le_mul_of_nonneg_right hDE2 c50
    have s2 : D * N * (25 * Qg + 7000 + cUK + Kg + c5) ≤ (2 * Y ^ 19) * (H * (P * Λ)) :=
      mul_le_mul m_DN hgeo (by positivity) (by positivity)
    linarith only [s1, s2]
  have a3 : 1240 * Co * (D * F) ≤ 1240 * (Kc * (P * Λ)) * Y ^ 19 := by
    have := mul_le_mul hco m_DF (by positivity) KcPΛ0
    linarith only [this]
  have a4 : 545 * (D ^ 3 * (2 * T + 671 * N + 719)) ≤
      545 * ((4 * (6 * cB + 1) + 1390) * Λ * (8 * Y ^ 19)) := by
    have hNΛ : N ≤ N * Λ := le_mul_of_one_le_right N0 Λ1
    have hin : 2 * T + 671 * N + 719 ≤ (4 * (6 * cB + 1) + 1390) * (N * Λ) := by
      have : T ≤ 2 * (6 * cB + 1) * N * Λ := by linarith only [hT, N0]
      linarith only [this, hNΛ, D1, m_N, N1]
    have := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ D ^ 3)
    have h2 : D ^ 3 * ((4 * (6 * cB + 1) + 1390) * (N * Λ)) ≤
        (4 * (6 * cB + 1) + 1390) * Λ * (8 * Y ^ 19) := by
      have e : D ^ 3 * ((4 * (6 * cB + 1) + 1390) * (N * Λ)) =
          (4 * (6 * cB + 1) + 1390) * Λ * (D ^ 3 * N) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left m_D3N (by positivity)
    linarith only [this, h2]
  have a5 : 545 * (D * (90 * N + 90 + cgR)) ≤ 545 * ((180 + cgR) * (2 * Y ^ 19)) := by
    have hin : 90 * N + 90 + cgR ≤ (180 + cgR) * N := by
      have := mul_le_mul_of_nonneg_left N1 cg0
      linarith only [this, N1]
    have h1 := mul_le_mul_of_nonneg_left hin D0.le
    have e : D * ((180 + cgR) * N) = (180 + cgR) * (D * N) := by ring
    have h2 := mul_le_mul_of_nonneg_left m_DN (by positivity : (0 : ℝ) ≤ 180 + cgR)
    linarith only [h1, h2, e]
  have a6 : 550 * (D * U) ≤ 550 * (12 * cgR * (6 * cB + 1) * Λ ^ 2 * (2 * Y ^ 19)) := by
    have h1 := mul_le_mul_of_nonneg_left hU D0.le
    have e : D * (12 * cgR * (6 * cB + 1) * N * Λ ^ 2) =
        12 * cgR * (6 * cB + 1) * Λ ^ 2 * (D * N) := by ring
    have h2 := mul_le_mul_of_nonneg_left m_DN
      (by positivity : (0 : ℝ) ≤ 12 * cgR * (6 * cB + 1) * Λ ^ 2)
    linarith only [h1, h2, e]
  have a7 : 5 * cgR * (D * N + 38 * D) ≤ 5 * cgR * (78 * Y ^ 19) := by
    have : D * N + 38 * D ≤ 78 * Y ^ 19 := by linarith only [m_DN, m_D]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have k1 := as35_lift (by positivity : (0 : ℝ) ≤ 21540 * cgR) Y0 q1
  have k2 := as35_lift (by positivity : (0 : ℝ) ≤ 360 * H) Y0 q3
  have k3 := as35_lift (by positivity : (0 : ℝ) ≤ 1240 * Kc) Y0 q3
  have k4 := as35_lift (by positivity : (0 : ℝ) ≤ 4360 * (4 * (6 * cB + 1) + 1390)) Y0 q1
  have k5 := as35_lift (by positivity : (0 : ℝ) ≤ 1090 * (180 + cgR)) Y0 q0
  have k6 := as35_lift (by positivity : (0 : ℝ) ≤ 1100 * (12 * cgR * (6 * cB + 1))) Y0 q2
  have k7 := as35_lift (by positivity : (0 : ℝ) ≤ 390 * cgR) Y0 q0
  have hfin : as36DetC C C1 cB cU cg * (P * Λ ^ 3 * Y ^ 19) =
      21540 * cgR * (P * Λ ^ 3 * Y ^ 19) + 360 * H * (P * Λ ^ 3 * Y ^ 19) +
        1240 * Kc * (P * Λ ^ 3 * Y ^ 19) +
        4360 * (4 * (6 * cB + 1) + 1390) * (P * Λ ^ 3 * Y ^ 19) +
        1090 * (180 + cgR) * (P * Λ ^ 3 * Y ^ 19) +
        1100 * (12 * cgR * (6 * cB + 1)) * (P * Λ ^ 3 * Y ^ 19) +
        390 * cgR * (P * Λ ^ 3 * Y ^ 19) := by
    unfold as36DetC; ring
  rw [hfin]
  calc _ = 5 * cgR * (ℓ + 1) * (37 * (D * E * N + D * N + D * E + D) +
          248 * (D * E * N + D * E)) +
        180 * (D * N * (25 * Qg + 7000 + cUK + Kg) + D * E * c5) + 1240 * Co * (D * F) +
        545 * (D ^ 3 * (2 * T + 671 * N + 719)) + 545 * (D * (90 * N + 90 + cgR)) +
        550 * (D * U) + 5 * cgR * (D * N + 38 * D) := by
        ring
    _ ≤ _ := by
        linarith only [a1, a2, a3, a4, a5, a6, a7, k1, k2, k3, k4, k5, k6, k7]

@[expose] public noncomputable def as36DenseC (C C1 : ℝ) (cB cU cg : ℕ) : ℝ :=
  51840 * cg + 4320 * as31CoefC C C1 cU cg + 5760 * (4 * (6 * cB + 1) + 1390) + 259200 + 8640 * cg

public theorem as36DenseC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg : ℕ) :
    0 ≤ as36DenseC C C1 cB cU cg := by
  unfold as36DenseC as31CoefC; positivity

public theorem as36_dense_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) {Δ : ℕ} (hΔ : Δ = p36Delta n) :
    5 * (Δ : ℝ) * ((Δ : ℝ) ^ 2 *
        (denseUnit36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg 36 n Δ : ℝ)) ≤
      as36DenseC C C1 cB cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hl := as31_lg_le hn
  have hT := as31_T_le cB hn
  have hco := as35_coef_le (bfsSteps74 cB) hC hC1 cU cg hn hε'
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as36_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨-, -, -, -, m_D3N, -, -, -, Y19, m_D5N, -⟩ := as36_monos hY1 hYD hDY hN
  obtain ⟨q0, q1, -, q3, -⟩ := as35_PΛ hP Λ1
  have hTK : ((queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).T n : ℝ) =
      (bfsSteps74 cB n : ℝ) := rfl
  have Kc0 : 0 ≤ as31CoefC C C1 cU cg := by unfold as31CoefC; positivity
  unfold denseUnit36 denseOrdUnit36
  rw [BeyondImp033Ledger.ordCost33_eq]
  push_cast
  rw [hTK, hW]
  try simp only [lg31]
  set Co := (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ)
  set T := (bfsSteps74 cB n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set D := (Δ : ℝ)
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as31CoefC C C1 cU cg
  have D0 : 0 < D := by linarith
  have D1 : 1 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have N1 : 1 ≤ N := x1
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have cB0 : (0 : ℝ) ≤ cB := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have T0 : 0 ≤ T := Nat.cast_nonneg _
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y ^ 19 := by linarith
  have KcPΛ0 : 0 ≤ Kc * (P * Λ) := Co0.trans hco
  have D3 : D ^ 3 ≤ D ^ 3 * N := le_mul_of_one_le_right (by positivity) N1
  have D5 : D ^ 5 ≤ D ^ 5 * N := le_mul_of_one_le_right (by positivity) N1
  have D3N1 : D ^ 3 * (N + 1) ≤ 16 * Y ^ 19 := by nlinarith only [D3, m_D3N]
  have e1 : 540 * cgR * (ℓ + 1) * (D ^ 3 * (N + 1)) ≤ 540 * cgR * (6 * Λ) * (16 * Y ^ 19) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) D3N1 (by positivity)
      (by positivity)
  have e2 : 540 * Co * (D ^ 3 * N) ≤ 540 * (Kc * (P * Λ)) * (8 * Y ^ 19) := by
    have := mul_le_mul hco m_D3N (by positivity) KcPΛ0
    linarith only [this]
  have e3 : 180 * (D ^ 5 * (2 * T + 671 * N + 719)) ≤
      180 * ((4 * (6 * cB + 1) + 1390) * Λ * (32 * Y ^ 19)) := by
    have hNΛ : N ≤ N * Λ := le_mul_of_one_le_right N0 Λ1
    have hin : 2 * T + 671 * N + 719 ≤ (4 * (6 * cB + 1) + 1390) * (N * Λ) := by
      have : T ≤ 2 * (6 * cB + 1) * N * Λ := by linarith only [hT, N0]
      linarith only [this, hNΛ, N1]
    have := mul_le_mul_of_nonneg_left hin (by positivity : (0 : ℝ) ≤ D ^ 5)
    have h2 : D ^ 5 * ((4 * (6 * cB + 1) + 1390) * (N * Λ)) ≤
        (4 * (6 * cB + 1) + 1390) * Λ * (32 * Y ^ 19) := by
      have e : D ^ 5 * ((4 * (6 * cB + 1) + 1390) * (N * Λ)) =
          (4 * (6 * cB + 1) + 1390) * Λ * (D ^ 5 * N) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left m_D5N (by positivity)
    linarith only [this, h2]
  have e4 : 180 * (D ^ 3 * (90 * N + 90)) ≤ 259200 * Y ^ 19 := by
    have : D ^ 3 * (90 * N + 90) ≤ 180 * (D ^ 3 * N) := by nlinarith only [D3]
    linarith only [this, m_D3N]
  have e5 : 180 * cgR * (D ^ 5 + D ^ 3 * N + D ^ 3) ≤ 180 * cgR * (48 * Y ^ 19) := by
    have : D ^ 5 + D ^ 3 * N + D ^ 3 ≤ 48 * Y ^ 19 := by
      linarith only [D3, D5, m_D3N, m_D5N]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have k1 := as35_lift (by positivity : (0 : ℝ) ≤ 51840 * cgR) Y0 q1
  have k2 := as35_lift (by positivity : (0 : ℝ) ≤ 4320 * Kc) Y0 q3
  have k3 := as35_lift (by positivity : (0 : ℝ) ≤ 5760 * (4 * (6 * cB + 1) + 1390)) Y0 q1
  have k4 := as35_lift (by positivity : (0 : ℝ) ≤ 259200) Y0 q0
  have k5 := as35_lift (by positivity : (0 : ℝ) ≤ 8640 * cgR) Y0 q0
  have hfin : as36DenseC C C1 cB cU cg * (P * Λ ^ 3 * Y ^ 19) =
      51840 * cgR * (P * Λ ^ 3 * Y ^ 19) + 4320 * Kc * (P * Λ ^ 3 * Y ^ 19) +
        5760 * (4 * (6 * cB + 1) + 1390) * (P * Λ ^ 3 * Y ^ 19) +
        259200 * (P * Λ ^ 3 * Y ^ 19) + 8640 * cgR * (P * Λ ^ 3 * Y ^ 19) := by
    unfold as36DenseC; ring
  rw [hfin]
  calc _ = 540 * cgR * (ℓ + 1) * (D ^ 3 * (N + 1)) + 540 * Co * (D ^ 3 * N) +
        180 * (D ^ 5 * (2 * T + 671 * N + 719)) + 180 * (D ^ 3 * (90 * N + 90)) +
        180 * cgR * (D ^ 5 + D ^ 3 * N + D ^ 3) := by ring
    _ ≤ _ := by linarith only [e1, e2, e3, e4, e5, k1, k2, k3, k4, k5]

public theorem as36_tab_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) {D r : ℝ} (hD1 : (n : ℝ) ^ ((1 : ℝ) / 10) ≤ D)
    (hD2 : D ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 10)) (hr1 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ r)
    (hr2 : r ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2) :
    5 * D * roundTabBound33 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg 36 n r ≤
      as35TabC C C1 cB cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn := Real.log_nonneg x1
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith
  have hU := as31_viewsUnit_le cB cg hn
  have hco := as35_coef_le (bfsSteps74 cB) hC hC1 cU cg hn hε'
  obtain ⟨hY1, -, -, hN, hW⟩ := as36_param_facts hn
  obtain ⟨-, -, -, m_DN, -, m_DN8, -, -, Y19, -, -⟩ := as36_monos hY1 hD1 hD2 hN
  obtain ⟨-, -, q2, q3, q4⟩ := as35_PΛ hP Λ1
  have Kc0 : 0 ≤ as31CoefC C C1 cU cg := by unfold as31CoefC; positivity
  have hUK : (viewsUnit31 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU).T cg n : ℝ) =
      (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) := rfl
  unfold roundTabBound33 excBudget
  rw [as35_callCount, hUK, hW]
  push_cast
  set Co := (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ)
  set U := (viewsUnit31 (bfsSteps74 cB) cg n : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1 with hΛ
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set G := (n : ℝ) / r with hGdef
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as31CoefC C C1 cU cg
  have D0 : 0 < D := by linarith
  have N0 : 0 ≤ N := by linarith
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have cB0 : (0 : ℝ) ≤ cB := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have U0 : 0 ≤ U := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y ^ 19 := by linarith
  have Y2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY1
  have Y2pos : 0 < Y ^ 2 := by linarith
  have r0 : 0 < r := lt_of_lt_of_le Y2pos hr1
  have G0 : 0 ≤ G := div_nonneg N0 r0.le
  have KcPΛ0 : 0 ≤ Kc * (P * Λ) := Co0.trans hco
  have hrG : r * G = N := by rw [hGdef]; field_simp
  have m_DNG : D * N * G ≤ 2 * Y ^ 19 := by
    have h1 : D * N * G * Y ^ 2 ≤ D * N * G * r :=
      mul_le_mul_of_nonneg_left hr1 (by positivity)
    have h2 : D * N * G * r = D * N * N := by
      rw [show D * N * G * r = D * N * (r * G) by ring, hrG]
    have h3 : D * N * N ≤ 2 * Y ^ 19 * Y ^ 2 := by
      calc D * N * N ≤ (2 * Y) * N * N := by
            have := mul_le_mul_of_nonneg_right hD2 N0
            exact mul_le_mul_of_nonneg_right this N0
        _ = 2 * Y ^ 19 * Y ^ 2 := by rw [hN]; ring
    exact le_of_mul_le_mul_right (by linarith only [h1, h2, h3]) Y2pos
  have hlog : 2 * Real.log N + 1 ≤ 2 * Λ := by rw [hΛ]; linarith only
  have hlog0 : 0 ≤ 2 * Real.log N + 1 := by linarith only [hlogn]
  have r4 : (r + 4) ^ 4 ≤ 4096 * Y ^ 8 := by
    have h : r + 4 ≤ 8 * Y ^ 2 := by linarith only [hr2, Y2]
    calc (r + 4) ^ 4 ≤ (8 * Y ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith only [r0]) h 4
      _ = 4096 * Y ^ 8 := by ring
  have r8 : r ≤ 4 * Y ^ 8 := by
    have : Y ^ 2 ≤ Y ^ 8 := pow_le_pow_right₀ hY1 (by norm_num)
    linarith only [this, hr2]
  have hΛY : Y ^ 19 ≤ Λ * Y ^ 19 := le_mul_of_one_le_left Y0 Λ1
  have b1 : 5325 * Co * (D * N * (r + 4) ^ 4) ≤ 5325 * (Kc * (P * Λ)) * (8192 * Y ^ 19) := by
    have h : D * N * (r + 4) ^ 4 ≤ 8192 * Y ^ 19 := by
      have := mul_le_mul_of_nonneg_left r4 (by positivity : (0 : ℝ) ≤ D * N)
      have e : D * N * (4096 * Y ^ 8) = 4096 * (D * N * Y ^ 8) := by ring
      linarith only [this, e, m_DN8]
    have := mul_le_mul hco h (by positivity) KcPΛ0
    linarith only [this]
  have b2 : 1065 * Co * (D * N * G * (2 * Real.log N + 1) + D * N) ≤
      1065 * (Kc * (P * Λ)) * (6 * Λ * Y ^ 19) := by
    have h1 : D * N * G * (2 * Real.log N + 1) ≤ 2 * Y ^ 19 * (2 * Λ) :=
      mul_le_mul m_DNG hlog hlog0 (by positivity)
    have h : D * N * G * (2 * Real.log N + 1) + D * N ≤ 6 * Λ * Y ^ 19 := by
      linarith only [h1, m_DN, hΛY]
    have := mul_le_mul hco h (by positivity) KcPΛ0
    linarith only [this]
  have b3 : 550 * (U * (D * (r + 5 * (r + 4) ^ 4))) ≤
      550 * (40968 * (12 * cgR * (6 * cB + 1)) * (Λ ^ 2 * Y ^ 19)) := by
    have h1 : D * (r + 5 * (r + 4) ^ 4) ≤ 20484 * (D * Y ^ 8) := by
      have : r + 5 * (r + 4) ^ 4 ≤ 20484 * Y ^ 8 := by linarith only [r4, r8]
      have := mul_le_mul_of_nonneg_left this D0.le
      linarith only [this]
    have h2 := mul_le_mul hU h1 (by positivity) (by positivity)
    have e : 12 * cgR * (6 * cB + 1) * N * Λ ^ 2 * (20484 * (D * Y ^ 8)) =
        20484 * (12 * cgR * (6 * cB + 1) * Λ ^ 2) * (D * N * Y ^ 8) := by ring
    have h3 := mul_le_mul_of_nonneg_left m_DN8
      (by positivity : (0 : ℝ) ≤ 20484 * (12 * cgR * (6 * cB + 1) * Λ ^ 2))
    linarith only [h2, e, h3]
  have k1 := as35_lift (by positivity : (0 : ℝ) ≤ 43622400 * Kc) Y0 q3
  have k2 := as35_lift (by positivity : (0 : ℝ) ≤ 6390 * Kc) Y0 q4
  have k3 := as35_lift (by positivity : (0 : ℝ) ≤ 22532400 * (12 * cgR * (6 * cB + 1))) Y0 q2
  have hfin : as35TabC C C1 cB cU cg * (P * Λ ^ 3 * Y ^ 19) =
      43622400 * Kc * (P * Λ ^ 3 * Y ^ 19) + 6390 * Kc * (P * Λ ^ 3 * Y ^ 19) +
        22532400 * (12 * cgR * (6 * cB + 1)) * (P * Λ ^ 3 * Y ^ 19) := by
    unfold as35TabC; ring
  rw [hfin]
  calc _ = 5325 * Co * (D * N * (r + 4) ^ 4) +
        1065 * Co * (D * N * G * (2 * Real.log N + 1) + D * N) +
        550 * (U * (D * (r + 5 * (r + 4) ^ 4))) := by ring
    _ ≤ _ := by linarith only [b1, b2, b3, k1, k2, k3]

public theorem as36_bd_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : ctx.Δ = p36Delta n) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((cg * (lg31 n + 1) + round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℕ) :
        ℝ) * ((n : ℝ) * L.bd.card) ≤
      as35BdC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have hP := as31_one_le_P hn hε'
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hl := as31_lg_le hn
  have hℓ := p31_clog_le hn
  have hco := as35_coef_le (bfsSteps74 cB) hC hC1 cU cg hn hε'
  obtain ⟨hY1, hYD, -, hN, hW⟩ := as36_param_facts hn
  obtain ⟨-, -, -, q3, q4⟩ := as35_PΛ hP Λ1
  have Kc0 : 0 ≤ as31CoefC C C1 cU cg := by unfold as31CoefC; positivity
  have hb : (L.bd.card : ℝ) * p36Delta n ≤ 24 * n * (Nat.clog 2 (n + 2) : ℝ) := by
    have : L.bd.card * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) :=
      (Nat.mul_le_mul_right _ (p31_bd_card_le L)).trans (hΔ ▸ hB)
    exact_mod_cast this
  rw [hW]
  try simp only [lg31]
  push_cast
  set Co := (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set P := (n : ℝ) ^ ε'
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set D := (p36Delta n : ℝ)
  set b := (L.bd.card : ℝ)
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  set Kc := as31CoefC C C1 cU cg
  have Y0 : 0 < Y := by linarith
  have N0 : 0 ≤ N := by linarith
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have Λ0 : 0 ≤ Λ := by linarith
  have P0 : 0 ≤ P := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have Co0 : 0 ≤ Co := Nat.cast_nonneg _
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have Y19 : 0 ≤ Y ^ 19 := by positivity
  have hNb : N * b ≤ 120 * Λ * Y ^ 19 := by
    have step : N * b * Y ≤ (24 * Y ^ 19 * ℓ) * Y := by
      have h1 : N * b * Y ≤ N * (b * D) := by
        have := mul_le_mul_of_nonneg_left hYD (mul_nonneg N0 b0)
        linarith only [this]
      have h2 : N * (b * D) ≤ N * (24 * N * ℓ) := mul_le_mul_of_nonneg_left hb N0
      have h3 : N * (24 * N * ℓ) = (24 * Y ^ 19 * ℓ) * Y := by rw [hN]; ring
      linarith only [h1, h2, h3]
    have s := le_of_mul_le_mul_right step Y0
    have : 24 * Y ^ 19 * ℓ ≤ 24 * Y ^ 19 * (5 * Λ) :=
      mul_le_mul_of_nonneg_left hℓ (by positivity)
    linarith only [s, this]
  have hcoef : cgR * (ℓ + 1) + Co ≤ (6 * cgR + Kc) * (P * Λ) := by
    have h1 : cgR * (ℓ + 1) ≤ cgR * (6 * Λ) := mul_le_mul_of_nonneg_left hl cg0
    have h2 : Λ ≤ P * Λ := le_mul_of_one_le_left Λ0 hP
    have h3 : cgR * Λ ≤ cgR * (P * Λ) := mul_le_mul_of_nonneg_left h2 cg0
    linarith only [h1, h3, hco]
  have hmain := mul_le_mul hcoef hNb (mul_nonneg N0 b0)
    (mul_nonneg (by positivity) (mul_nonneg P0 Λ0))
  have k := as35_lift (by positivity : (0 : ℝ) ≤ 120 * (6 * cgR + Kc)) Y19 q4
  have e : (6 * cgR + Kc) * (P * Λ) * (120 * Λ * Y ^ 19) =
      120 * (6 * cgR + Kc) * (P * Λ ^ 2 * Y ^ 19) := by ring
  have hfin : as35BdC C C1 cU cg * (P * Λ ^ 3 * Y ^ 19) =
      120 * (6 * cgR + Kc) * (P * Λ ^ 3 * Y ^ 19) := by unfold as35BdC; ring
  rw [hfin]
  linarith only [hmain, k, e]

@[expose] public noncomputable def as36RunK : ℝ :=
  191931600000 + 18432 * (288 * (anchorConst 81 : ℝ) + 115272) + 40644

public theorem as36_runsBound_le {n : ℕ} (hn : 1 ≤ n) {Δ : ℕ} (hΔ : Δ = p36Delta n) :
    runsBound36 36 n Δ ≤ as36RunK * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hL2 := as35_natLog_le hn (hΔ ▸ p36Delta_le_self n : Δ ≤ n)
  have hlog2 := as35_log_two_le hn
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as36_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨-, -, -, m_DN, -, -, -, m_N, Y19, -, m_ND9⟩ := as36_monos hY1 hYD hDY hN
  have Ca0 : (0 : ℝ) ≤ (anchorConst 81 : ℝ) := Nat.cast_nonneg _
  unfold runsBound36 ordinaryBound36 hRunsBound36 as36RunK
  rw [hW]
  push_cast
  set Λ := Real.log n + 1
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set D := (Δ : ℝ)
  set L2 := (Nat.log 2 (Δ ^ 2) : ℝ)
  set lg := Real.log ((n : ℝ) + 2)
  set N := (n : ℝ)
  set Ca := (anchorConst 81 : ℝ)
  have Y0 : 0 < Y := by linarith
  have D0 : 0 < D := by linarith
  have N0 : 0 ≤ N := by linarith
  have Λ0 : 0 ≤ Λ := by linarith
  have L20 : 0 ≤ L2 := Nat.cast_nonneg _
  have Y19' : 0 ≤ Y ^ 19 := by positivity
  have hΛY : Y ^ 19 ≤ Λ * Y ^ 19 := le_mul_of_one_le_left Y19' Λ1
  have hΛ2Y : Λ * Y ^ 19 ≤ Λ ^ 2 * Y ^ 19 := by
    have : Λ ≤ Λ ^ 2 := by nlinarith only [Λ1]
    exact mul_le_mul_of_nonneg_right this Y19'
  have s1 : N * (D + 1) ^ 7 ≤ 2187 * Y ^ 19 := by
    have h : D + 1 ≤ 3 * Y := by linarith only [hDY, hY1]
    calc N * (D + 1) ^ 7 ≤ N * (3 * Y) ^ 7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [D0]) h 7) N0
      _ = 2187 * Y ^ 17 := by rw [hN]; ring
      _ ≤ 2187 * Y ^ 19 := by linarith [pow_le_pow_right₀ hY1 (by norm_num : 17 ≤ 19)]
  have s2 : N ^ 2 * (L2 + 1) / (D + 1) ≤ 4 * Λ * Y ^ 19 := by
    rw [div_le_iff₀ (by linarith only [D0])]
    have hN2 : N ^ 2 ≤ Y ^ 19 * (D + 1) := by
      rw [hN]
      calc (Y ^ 10) ^ 2 = Y ^ 19 * Y := by ring
        _ ≤ Y ^ 19 * (D + 1) := mul_le_mul_of_nonneg_left (by linarith only [hYD]) Y19'
    have := mul_le_mul hN2 hL2 (by positivity) (by positivity)
    linarith only [this]
  have hS0 : 0 ≤ N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1) := by positivity
  have hA1 : lg * (N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1)) ≤ 4382 * (Λ ^ 2 * Y ^ 19) := by
    have hS : N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1) ≤ 2191 * (Λ * Y ^ 19) := by
      linarith only [s1, s2, hΛY]
    have := mul_le_mul hlog2 hS hS0 (by positivity)
    have e : 2 * Λ * (2191 * (Λ * Y ^ 19)) = 4382 * (Λ ^ 2 * Y ^ 19) := by ring
    linarith only [this, e]
  have hA5 : N ^ 2 * lg / D ≤ 2 * (Λ ^ 2 * Y ^ 19) := by
    rw [div_le_iff₀ D0]
    have hN2 : N ^ 2 ≤ Y ^ 19 * D := by
      rw [hN]
      calc (Y ^ 10) ^ 2 = Y ^ 19 * Y := by ring
        _ ≤ Y ^ 19 * D := mul_le_mul_of_nonneg_left hYD Y19'
    have h1 : N ^ 2 * lg ≤ Y ^ 19 * D * (2 * Λ) :=
      mul_le_mul hN2 hlog2 hlog0 (by positivity)
    have h2 : Y ^ 19 * D * (2 * Λ) ≤ 2 * (Λ ^ 2 * Y ^ 19) * D := by
      have := mul_le_mul_of_nonneg_left hΛ2Y (by positivity : (0 : ℝ) ≤ 2 * D)
      nlinarith only [this]
    linarith only [h1, h2]
  have hNY : N ≤ Λ ^ 2 * Y ^ 19 := by linarith only [m_N, hΛY, hΛ2Y]
  have hDNY : N * D ≤ 2 * (Λ ^ 2 * Y ^ 19) := by
    have : N * D = D * N := by ring
    linarith only [m_DN, hΛY, hΛ2Y, this]
  have hA4 : (288 * Ca + 115272) * (N * D ^ 9) ≤ (288 * Ca + 115272) * (512 * (Λ ^ 2 * Y ^ 19)) :=
    mul_le_mul_of_nonneg_left (by linarith only [m_ND9, hΛY, hΛ2Y]) (by positivity)
  calc _ = 43800000 * (lg * (N * (D + 1) ^ 7 + N ^ 2 * (L2 + 1) / (D + 1))) +
        1095 * (N * D) + 219 * N + 36 * ((288 * Ca + 115272) * (N * D ^ 9)) +
        19008 * (N ^ 2 * lg / D) := by ring
    _ ≤ (191931600000 + 18432 * (288 * Ca + 115272) + 40644) * (Λ ^ 2 * Y ^ 19) := by
        have hpos : 0 ≤ Λ ^ 2 * Y ^ 19 := by positivity
        linarith only [hA1, hA5, hNY, hDNY, hA4, hpos]

@[expose] public noncomputable def as36RunC (C C1 : ℝ) (cU cg : ℕ) : ℝ :=
  5 * as31CoefC C C1 cU cg * as36RunK

public theorem as36RunK_nonneg : 0 ≤ as36RunK := by
  unfold as36RunK; positivity

public theorem as36RunC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cU cg : ℕ) :
    0 ≤ as36RunC C C1 cU cg := by
  have := as36RunK_nonneg
  unfold as36RunC as31CoefC; positivity

public theorem as36_runs_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) {Δ : ℕ} (hΔ : Δ = p36Delta n) :
    5 * (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ) *
        runsBound36 36 n Δ ≤
      as36RunC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have hco := as35_coef_le (bfsSteps74 cB) hC hC1 cU cg hn hε'
  have hR := as36_runsBound_le hn hΔ
  have hR0 := BeyondImp036Ledger.runsBound36_nonneg 36 n Δ
  have hK := as36RunK_nonneg
  have Co0 : (0 : ℝ) ≤ (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ) :=
    Nat.cast_nonneg _
  have hm := mul_le_mul hco hR hR0 (Co0.trans hco)
  have e : as36RunC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10))
      = 5 * (as31CoefC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1)) *
        (as36RunK * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((19 : ℝ) / 10)))) := by
    unfold as36RunC; ring
  rw [e]
  linarith only [hm]

public theorem as36_detH_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) (ctx : Section74Context n) (hσ : ctx.σ = 36)
    (hΔ : ctx.Δ = p36Delta n) :
    5 * (ctx.Δ : ℝ) * roundDetBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx ≤
      (121 * as36DetC C C1 cB cU cg + as36DenseC C C1 cB cU cg) *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  have h1 := as36_det_le cB cU cg hC hC1 hε' hn ctx hσ hΔ
  have h2 := as36_dense_le cB cU cg hC hC1 hε' hn (C := C) (C1 := C1) hΔ
  have l2 := as36_Λ3_le_Λ4 hn ε' (as36DenseC_nonneg hC hC1 cB cU cg)
  have hH := as35_largeFactor_le hn
  have H1 := one_le_largeFactor35 n
  have hK := as36DetC_nonneg hC hC1 cB cU cg
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ0 : 0 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have A0 : 0 ≤ as36DetC C C1 cB cU cg *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by positivity
  unfold roundDetBound36
  rw [hσ]
  set H := largeFactor35 n
  set X := 5 * (ctx.Δ : ℝ) * roundDetAffine36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx
    ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2)
  set A := as36DetC C C1 cB cU cg *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 3 * (n : ℝ) ^ ((19 : ℝ) / 10))
  have s1 : H * X ≤ H * A := mul_le_mul_of_nonneg_left h1 (by linarith)
  have s2 : H * A ≤ (121 * (Real.log n + 1)) * A := mul_le_mul_of_nonneg_right hH A0
  have e2 : (121 * (Real.log n + 1)) * A = 121 * as36DetC C C1 cB cU cg *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
    simp only [A]; ring
  have e1 : 5 * (ctx.Δ : ℝ) * (H * roundDetAffine36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU)
      cg ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) +
      (ctx.Δ : ℝ) ^ 2 * (denseUnit36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg 36 n ctx.Δ :
        ℝ)) = H * X + 5 * (ctx.Δ : ℝ) * ((ctx.Δ : ℝ) ^ 2 *
          (denseUnit36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg 36 n ctx.Δ : ℝ)) := by
    simp only [X]; ring
  rw [e1]
  have e3 : (121 * as36DetC C C1 cB cU cg + as36DenseC C C1 cB cU cg) *
      ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) =
      121 * as36DetC C C1 cB cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) +
      as36DenseC C C1 cB cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by ring
  rw [e3]
  linarith only [s1, s2, e2, h2, l2]

@[expose] public noncomputable def as36LedgerC (C C1 : ℝ) (cB cU cg : ℕ) : ℝ :=
  121 * as36DetC C C1 cB cU cg + as36DenseC C C1 cB cU cg + as35TabC C C1 cB cU cg +
    as35BdC C C1 cU cg + as36RunC C C1 cU cg

public theorem as36LedgerC_nonneg {C C1 : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1) (cB cU cg : ℕ) :
    0 ≤ as36LedgerC C C1 cB cU cg := by
  have := as36DetC_nonneg hC hC1 cB cU cg
  have := as36DenseC_nonneg hC hC1 cB cU cg
  have := as35TabC_nonneg hC hC1 cB cU cg
  have := as35BdC_nonneg hC hC1 cU cg
  have := as36RunC_nonneg hC hC1 cU cg
  unfold as36LedgerC; linarith

public theorem as36_ledger_le (cB cU cg : ℕ) {C C1 ε' : ℝ} (hC : 0 ≤ C) (hC1 : 0 ≤ C1)
    (hε' : 0 ≤ ε') (hn : 1 ≤ n) (ctx : Section74Context n) (L : StaticData74 n)
    (hσ : ctx.σ = 36) (hΔ : ctx.Δ = p36Delta n) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    {r : ℝ} (hr1 : ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ r)
    (hr2 : r ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2) :
    ledgerBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L r ≤
      as36LedgerC C C1 cB cU cg *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  obtain ⟨-, hYD, hDY, -, -⟩ := as36_param_facts hn
  rw [← hΔ] at hYD hDY
  have h1 := as36_detH_le cB cU cg hC hC1 hε' hn ctx hσ hΔ
  have h2 := as36_tab_le cB cU cg hC hC1 hε' hn hYD hDY hr1 hr2
  have h3 := as36_bd_le cB cU cg hC hC1 hε' hn ctx L hΔ hB
  have h4 := as36_runs_le cB cU cg hC hC1 hε' hn hΔ
  have l2 := as36_Λ3_le_Λ4 hn ε' (as35TabC_nonneg hC hC1 cB cU cg)
  have l3 := as36_Λ3_le_Λ4 hn ε' (as35BdC_nonneg hC hC1 cU cg)
  have l4 := as36_Λ3_le_Λ4 hn ε' (as36RunC_nonneg hC hC1 cU cg)
  have e : ledgerBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L r =
      5 * (ctx.Δ : ℝ) * roundDetBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx +
        5 * (ctx.Δ : ℝ) * roundTabBound33 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg
          ctx.σ n r +
        ((cg * (lg31 n + 1) + round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n :
          ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
        5 * (round33Coef (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg n : ℝ) *
          runsBound36 ctx.σ n ctx.Δ := by
    unfold ledgerBound36; ring
  rw [e, hσ]
  unfold as36LedgerC
  have e2 : (121 * as36DetC C C1 cB cU cg + as36DenseC C C1 cB cU cg + as35TabC C C1 cB cU cg +
      as35BdC C C1 cU cg + as36RunC C C1 cU cg) *
        ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) =
      (121 * as36DetC C C1 cB cU cg + as36DenseC C C1 cB cU cg) *
          ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) +
        as35TabC C C1 cB cU cg *
          ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) +
        as35BdC C C1 cU cg * ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) +
        as36RunC C C1 cU cg *
          ((n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by ring
  rw [e2]
  linarith only [h1, h2, h3, h4, l2, l3, l4]

end Ledger

section Absorb

public theorem as36_absorb {ε : ℝ} (hε : 0 < ε) :
    ∃ CΛ : ℝ, 0 < CΛ ∧ ∀ n : ℕ, 1 ≤ n → ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 →
      (n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10) ≤
          CΛ * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) ∧
        (n : ℝ) ^ ((19 : ℝ) / 10) ≤ (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C0, hC0, h0⟩ := p31_log_pow_le (by positivity : 0 < ε / 4) 4
  refine ⟨C0, hC0, fun n hn ε' hε'0 hε'1 ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have x0 : (0 : ℝ) < n := by linarith
  have Λ0 : 0 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hP : (n : ℝ) ^ ε' ≤ (n : ℝ) ^ (ε / 4) := Real.rpow_le_rpow_of_exponent_le x1 hε'1
  have hL := h0 n hn
  have e1 : (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((19 : ℝ) / 10) =
      (n : ℝ) ^ ((19 : ℝ) / 10 + ε / 2) := by
    rw [← Real.rpow_add x0, ← Real.rpow_add x0]; congr 1; ring
  have m1 : (n : ℝ) ^ ((19 : ℝ) / 10 + ε / 2) ≤ (n : ℝ) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have m2 : (n : ℝ) ^ ((19 : ℝ) / 10) ≤ (n : ℝ) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  refine ⟨?_, m2⟩
  have L3 : 0 ≤ (Real.log n + 1) ^ 4 := pow_nonneg Λ0 4
  have W0 : 0 ≤ (n : ℝ) ^ ((19 : ℝ) / 10) := by positivity
  calc (n : ℝ) ^ ε' * (Real.log n + 1) ^ 4 * (n : ℝ) ^ ((19 : ℝ) / 10)
      ≤ (n : ℝ) ^ (ε / 4) * (C0 * (n : ℝ) ^ (ε / 4)) * (n : ℝ) ^ ((19 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hP hL L3 (by positivity)) W0
    _ = C0 * ((n : ℝ) ^ (ε / 4) * (n : ℝ) ^ (ε / 4) * (n : ℝ) ^ ((19 : ℝ) / 10)) := by ring
    _ = C0 * (n : ℝ) ^ ((19 : ℝ) / 10 + ε / 2) := by rw [e1]
    _ ≤ C0 * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := mul_le_mul_of_nonneg_left m1 hC0.le

public theorem as36_ledger_asymptotic {ε : ℝ} (hε : 0 < ε) (cB cU cg : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p36Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → ∀ r : ℝ,
      ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ r → r ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 →
      ledgerBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L r ≤
        Cl * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨CΛ, hCΛ, habs⟩ := as36_absorb hε
  have hK := as36LedgerC_nonneg hC hC1 cB cU cg
  refine ⟨as36LedgerC C C1 cB cU cg * CΛ, by positivity,
    fun ε' h0 h1 n hn ctx L hσ hΔ hB r hr1 hr2 ↦ ?_⟩
  refine (as36_ledger_le cB cU cg hC hC1 h0 hn ctx L hσ hΔ hB hr1 hr2).trans ?_
  have := mul_le_mul_of_nonneg_left (habs n hn ε' h0 h1).1 hK
  linarith

public theorem as36_rate_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ (p36Delta n : ℝ) ^ 2 ∧
      (p36Delta n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ∧
      ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ (p36Rho n : ℝ) ∧
      (p36Rho n : ℝ) ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by
  obtain ⟨hY1, hYD, hDY, -, -⟩ := as36_param_facts hn
  refine ⟨pow_le_pow_left₀ (by linarith) hYD 2, ?_, p36Rho_ge_Ysq hn, p36Rho_le_four_Ysq hn⟩
  calc (p36Delta n : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hDY 2
    _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by ring

public theorem as36_ledger_asymptotic_rho {ε : ℝ} (hε : 0 < ε) (cB cU cg : ℕ) {C C1 : ℝ}
    (hC : 0 ≤ C) (hC1 : 0 ≤ C1) :
    ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p36Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ledgerBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L ((ctx.Δ : ℝ) ^ 2) ≤
        Cl * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨Cl, hCl, h⟩ := as36_ledger_asymptotic hε cB cU cg hC hC1
  refine ⟨Cl, hCl, fun ε' h0 h1 n hn ctx L hσ hΔ hB ↦ ?_⟩
  obtain ⟨r1, r2, -, -⟩ := as36_rate_bounds hn
  rw [← hΔ] at r1 r2
  exact h ε' h0 h1 n hn ctx L hσ hΔ hB _ r1 r2

end Absorb

section Prefix

@[expose] public def produceSteps36 (n : ℕ) : ℕ :=
  produceBound74 n (24 * n * Nat.clog 2 (n + 2) / p36Delta n)

@[expose] public def pr36SmallSteps (n : ℕ) : ℕ := pr35SmallStepsOf (p36Delta n) n

@[expose] public def setupSteps36 (n : ℕ) : ℕ :=
  setup74Steps n + patchSteps31 n + setup31ExtraSteps n + pr36PatchSteps n

@[expose] public def prefixShape36 (n : ℕ) : ℕ :=
  setupSteps36 n + geomSteps74 n + produceSteps36 n + pr36SmallSteps n + 27

@[expose] public def lateEarlyShape36 (n : ℕ) : ℕ :=
  setupSteps36 n + geomSteps74 n + (bfsSteps74 bs74CB n + 87 * n + 74) + 9

public theorem as36_bfs_const_nonneg {C ε : ℝ}
    (hC : ∀ n : ℕ, (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (1 + ε)) : 0 ≤ C := by
  have h0 := hC 0
  simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h0
  exact (Nat.cast_nonneg _).trans h0

public theorem as36_succ_le_bfs (n : ℕ) : n + 1 ≤ bfsSteps74 1 n := by
  unfold bfsSteps74
  nlinarith [Nat.zero_le ((n + 1) * Nat.clog 2 (n + 2))]

public theorem setupSteps36_le (n : ℕ) : setupSteps36 n ≤ 1471 * (n + 1) := by
  have h1 := setup74Steps_le n
  have h2 := p31Delta_le_self n
  have h3 := setup31ExtraSteps_le n
  have h4 := pr36PatchSteps_le n
  unfold setupSteps36 patchSteps31
  omega

public theorem pf36_succ_rpow_le_two_mul_delta {n : ℕ} (hΔ : 0 < p36Delta n) :
    ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) ≤ 2 * (p36Delta n : ℝ) := by
  have hnat : n + 1 ≤ (2 * p36Delta n) ^ 10 := by
    have h1 := le_p36Delta_pow n
    have h2 : 1 ≤ p36Delta n ^ 10 := Nat.one_le_pow _ _ hΔ
    rw [mul_pow]
    have : (2 : ℕ) ^ 10 = 1024 := by norm_num
    omega
  have hreal : (n : ℝ) + 1 ≤ (2 * (p36Delta n : ℝ)) ^ (10 : ℕ) := by exact_mod_cast hnat
  have d0 : (0 : ℝ) ≤ 2 * (p36Delta n : ℝ) := by positivity
  calc ((n : ℝ) + 1) ^ ((1 : ℝ) / 10)
      ≤ ((2 * (p36Delta n : ℝ)) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (by positivity) hreal (by norm_num)
    _ = 2 * (p36Delta n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul d0]
        norm_num

public theorem pf36_bdCount_rpow_le (n : ℕ) :
    ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) ≤
      48 * (bfsSteps74 1 n : ℝ) := by
  have hP : bfsSteps74 1 n = (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
    unfold bfsSteps74
    ring
  rcases Nat.eq_zero_or_pos (p36Delta n) with h0 | hpos
  · rw [h0, Nat.div_zero, Nat.cast_zero, zero_mul]
    positivity
  · have hd := Nat.div_mul_le_self (24 * n * Nat.clog 2 (n + 2)) (p36Delta n)
    have hm : n * Nat.clog 2 (n + 2) ≤ (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hnat : 24 * n * Nat.clog 2 (n + 2) / p36Delta n * p36Delta n ≤
        24 * bfsSteps74 1 n := by
      rw [hP]
      calc _ ≤ 24 * n * Nat.clog 2 (n + 2) := hd
        _ = 24 * (n * Nat.clog 2 (n + 2)) := by ring
        _ ≤ 24 * ((n + 1) * (Nat.clog 2 (n + 2) + 1)) := Nat.mul_le_mul_left _ hm
    have hreal : ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (p36Delta n : ℝ) ≤
        24 * (bfsSteps74 1 n : ℝ) := by exact_mod_cast hnat
    have hy := pf36_succ_rpow_le_two_mul_delta hpos
    have b0 : (0 : ℝ) ≤ ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    calc _ ≤ ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (2 * (p36Delta n : ℝ)) :=
          mul_le_mul_of_nonneg_left hy b0
      _ = 2 * (((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (p36Delta n : ℝ)) := by
          ring
      _ ≤ 2 * (24 * (bfsSteps74 1 n : ℝ)) := by linarith
      _ = 48 * (bfsSteps74 1 n : ℝ) := by ring

public theorem pf36_bdP_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) * (bfsSteps74 1 n : ℝ) ≤
        C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 (half_pos hε)
  have C0 := as36_bfs_const_nonneg hC
  refine ⟨48 * C ^ 2, by positivity, fun n ↦ ?_⟩
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have y0 : (0 : ℝ) < ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos x0 _
  have hP := hC n
  have P0 : (0 : ℝ) ≤ (bfsSteps74 1 n : ℝ) := Nat.cast_nonneg _
  have hBy := pf36_bdCount_rpow_le n
  have hsq : (bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ) ≤
      C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
    have m1 := mul_le_mul hP hP P0 (by positivity)
    calc _ ≤ (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) * (C * ((n : ℝ) + 1) ^ (1 + ε / 2)) := m1
      _ = C ^ 2 * (((n : ℝ) + 1) ^ (1 + ε / 2) * ((n : ℝ) + 1) ^ (1 + ε / 2)) := by ring
      _ = C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε) := by
          rw [← Real.rpow_add x0]
          congr 2
          ring
  have hsplit : ((n : ℝ) + 1) ^ (2 + ε) =
      ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) * ((n : ℝ) + 1) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_add x0]
    congr 1
    ring
  refine le_of_mul_le_mul_right ?_ y0
  calc _ = (((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) *
          ((n : ℝ) + 1) ^ ((1 : ℝ) / 10)) * (bfsSteps74 1 n : ℝ) := by ring
    _ ≤ (48 * (bfsSteps74 1 n : ℝ)) * (bfsSteps74 1 n : ℝ) :=
        mul_le_mul_of_nonneg_right hBy P0
    _ = 48 * ((bfsSteps74 1 n : ℝ) * (bfsSteps74 1 n : ℝ)) := by ring
    _ ≤ 48 * (C ^ 2 * ((n : ℝ) + 1) ^ (2 + ε)) :=
        mul_le_mul_of_nonneg_left hsq (by norm_num)
    _ = _ := by rw [hsplit]; ring

public theorem produceSteps36_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (produceSteps36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, hC⟩ := bfsSteps74_asymptotic 1 hε
  have C0 := as36_bfs_const_nonneg hC
  obtain ⟨Cb, Cb0, hCb⟩ := pf36_bdP_asymptotic hε
  refine ⟨140000 * C + 254604 * Cb, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnat := produceBound74_le n (24 * n * Nat.clog 2 (n + 2) / p36Delta n)
  have hreal : (produceSteps36 n : ℝ) ≤ 140000 * (bfsSteps74 1 n : ℝ) +
      254604 * (((24 * n * Nat.clog 2 (n + 2) / p36Delta n : ℕ) : ℝ) *
        (bfsSteps74 1 n : ℝ)) := by
    unfold produceSteps36
    exact_mod_cast hnat
  have hexp : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hlin : (bfsSteps74 1 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    (hC n).trans (mul_le_mul_of_nonneg_left hexp C0)
  have hb := hCb n
  calc (produceSteps36 n : ℝ) ≤ _ := hreal
    _ ≤ 140000 * (C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) +
        254604 * (Cb * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε)) := by linarith
    _ = (140000 * C + 254604 * Cb) * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by ring

public theorem pr36SmallSteps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (pr36SmallSteps n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨Cb, Cb0, hCb⟩ := pf36_bdP_asymptotic hε
  refine ⟨6280000 * Cb + 223, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW : ((n : ℝ) + 1) ^ (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  rw [Real.rpow_one] at hW
  have hb := hCb n
  unfold pr36SmallSteps pr35SmallStepsOf
  generalize 24 * n * Nat.clog 2 (n + 2) / p36Delta n = B at hb ⊢
  generalize bfsSteps74 1 n = P at hb ⊢
  generalize ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) = W at hW hb ⊢
  push_cast
  linarith

public theorem prefixShape36_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (prefixShape36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨Cp, Cp0, hCp⟩ := produceSteps36_asymptotic hε
  obtain ⟨Cs, Cs0, hCs⟩ := pr36SmallSteps_asymptotic hε
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := as36_bfs_const_nonneg hcL
  refine ⟨Cp + Cs + 12498 * cL, by positivity, fun n ↦ ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : setupSteps36 n + geomSteps74 n + 27 ≤ 12498 * bfsSteps74 1 n := by
    have s := setupSteps36_le n
    have g := geomSteps74_le_bfs n
    have e : (n + 1) * (Nat.clog 2 (n + 2) + 1) = bfsSteps74 1 n := by unfold bfsSteps74; ring
    rw [e] at g
    have p := as36_succ_le_bfs n
    omega
  have hreal : ((setupSteps36 n + geomSteps74 n + 27 : ℕ) : ℝ) ≤
      12498 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast hnat
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  have hprod := hCp n
  have hsmall := hCs n
  have e : (prefixShape36 n : ℝ) = ((setupSteps36 n + geomSteps74 n + 27 : ℕ) : ℝ) +
      (produceSteps36 n : ℝ) + (pr36SmallSteps n : ℝ) := by
    unfold prefixShape36; push_cast; ring
  rw [e]
  linarith

public theorem lateEarlyShape36_le (n : ℕ) : lateEarlyShape36 n ≤ 141471 * bfsSteps74 1 n := by
  have h := lateEarlySteps74_le n
  have s := setupSteps36_le n
  have p := as36_succ_le_bfs n
  have e : lateEarlyShape36 n + setup74Steps n = lateEarlySteps74 n + setupSteps36 n := by
    unfold lateEarlyShape36 lateEarlySteps74
    omega
  omega

public theorem lateEarlyShape36_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (lateEarlyShape36 n : ℝ) ≤ C * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨cL, hcL⟩ := bfsSteps74_asymptotic 1 hε
  have cL0 := as36_bfs_const_nonneg hcL
  refine ⟨141471 * cL, by positivity, fun n ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW1 : ((n : ℝ) + 1) ^ (1 + ε) ≤ ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le x1 (by linarith)
  have hnat : ((lateEarlyShape36 n : ℕ) : ℝ) ≤ 141471 * (bfsSteps74 1 n : ℝ) := by
    exact_mod_cast lateEarlyShape36_le n
  have hPW : (bfsSteps74 1 n : ℝ) ≤ cL * ((n : ℝ) + 1) ^ ((19 : ℝ) / 10 + ε) :=
    (hcL n).trans (mul_le_mul_of_nonneg_left hW1 cL0)
  nlinarith

public theorem as36_succ_to_n {s C x : ℝ} (hs : 0 ≤ s) (C0 : 0 ≤ C) {n : ℕ} (hn : 1 ≤ n)
    (h : x ≤ C * ((n : ℝ) + 1) ^ s) : x ≤ C * (2 : ℝ) ^ s * (n : ℝ) ^ s := by
  have := as31_succ_rpow_le hn hs
  calc x ≤ C * ((n : ℝ) + 1) ^ s := h
    _ ≤ C * ((2 : ℝ) ^ s * (n : ℝ) ^ s) := mul_le_mul_of_nonneg_left this C0
    _ = _ := by ring

public theorem as36_prefix_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (prefixShape36 n : ℝ) ≤ C * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, C0, h⟩ := prefixShape36_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((19 : ℝ) / 10 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

public theorem as36_lateEarly_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (lateEarlyShape36 n : ℝ) ≤ C * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, C0, h⟩ := lateEarlyShape36_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((19 : ℝ) / 10 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

public theorem as36_produce_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (produceSteps36 n : ℝ) ≤ C * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, C0, h⟩ := produceSteps36_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((19 : ℝ) / 10 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

public theorem as36_small_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      (pr36SmallSteps n : ℝ) ≤ C * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨C, C0, h⟩ := pr36SmallSteps_asymptotic hε
  exact ⟨C * (2 : ℝ) ^ ((19 : ℝ) / 10 + ε), by positivity,
    fun n hn ↦ as36_succ_to_n (by positivity) C0 hn (h n)⟩

public theorem as36_smallTotal_le {n B : ℕ} (hn : 1 ≤ n)
    (hB : B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((10000 * (2 * p36Delta n ^ 4 * n + B * n * Nat.clog 2 (n + 2) + 625 * p36Delta n ^ 9 * n) +
        108 * n + 115 : ℕ) : ℝ) ≤
      3206320223 * ((Real.log n + 1) ^ 2 * (n : ℝ) ^ ((19 : ℝ) / 10)) := by
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as36_param_facts hn
  have hℓ := p31_clog_le hn
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Λ1 : 1 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hb : (B : ℝ) * p36Delta n ≤ 24 * n * (Nat.clog 2 (n + 2) : ℝ) := by exact_mod_cast hB
  rw [hW]
  push_cast
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set D := (p36Delta n : ℝ)
  set ℓ := (Nat.clog 2 (n + 2) : ℝ)
  set Λ := Real.log n + 1
  set b := (B : ℝ)
  set N := (n : ℝ)
  have Y0 : 0 < Y := by linarith
  have D0 : 0 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have ℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have Y19 : 1 ≤ Y ^ 19 := one_le_pow₀ hY1
  have mono : ∀ k : ℕ, k ≤ 19 → Y ^ k ≤ Y ^ 19 := fun k hk ↦ pow_le_pow_right₀ hY1 hk
  have t1 : D ^ 4 * N ≤ 16 * Y ^ 19 := by
    calc D ^ 4 * N ≤ (2 * Y) ^ 4 * N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0 hDY 4) N0
      _ = 16 * Y ^ 14 := by rw [hN]; ring
      _ ≤ 16 * Y ^ 19 := by linarith [mono 14 (by norm_num)]
  have t2 : b * N * ℓ ≤ 600 * (Λ ^ 2 * Y ^ 19) := by
    have step : b * N * ℓ * Y ≤ (24 * Y ^ 19 * ℓ ^ 2) * Y := by
      have h1 : b * N * ℓ * Y ≤ N * ℓ * (b * D) := by
        have := mul_le_mul_of_nonneg_left hYD (mul_nonneg (mul_nonneg b0 N0) ℓ0)
        linarith only [this]
      have h2 : N * ℓ * (b * D) ≤ N * ℓ * (24 * N * ℓ) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg N0 ℓ0)
      have h3 : N * ℓ * (24 * N * ℓ) = (24 * Y ^ 19 * ℓ ^ 2) * Y := by rw [hN]; ring
      linarith only [h1, h2, h3]
    have s := le_of_mul_le_mul_right step Y0
    have hℓ2 : ℓ ^ 2 ≤ 25 * Λ ^ 2 := by nlinarith only [hℓ, ℓ0]
    have := mul_le_mul_of_nonneg_left hℓ2 (by positivity : (0 : ℝ) ≤ 24 * Y ^ 19)
    linarith only [s, this]
  have t3 : D ^ 9 * N ≤ 512 * Y ^ 19 := by
    calc D ^ 9 * N ≤ (2 * Y) ^ 9 * N :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ D0 hDY 9) N0
      _ = 512 * Y ^ 19 := by rw [hN]; ring
  have t4 : 108 * N + 115 ≤ 223 * Y ^ 19 := by
    have : N ≤ Y ^ 19 := by rw [hN]; exact mono 10 (by norm_num)
    linarith only [this, x1]
  have hΛY : Y ^ 19 ≤ Λ ^ 2 * Y ^ 19 :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ Λ1)
  linarith only [t1, t2, t3, t4, hΛY]

end Prefix

section Total

public theorem as36_overhead_le {n : ℕ} (hn : 1 ≤ n) (cg : ℕ) (ctx : Section74Context n)
    (hσ : ctx.σ = 36) (hΔ : ctx.Δ = p36Delta n) :
    ((33 * table74Len ctx + 1 : ℕ) : ℝ) + 16 + ((ctx.Δ ^ 2 * (28 * lay31D n + 28) + 3 : ℕ) : ℝ) +
        ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ) ≤
      (29200 + 12 * cg) * (n : ℝ) ^ ((19 : ℝ) / 10) := by
  obtain ⟨hY1, hYD, hDY, hN, hW⟩ := as36_param_facts hn
  rw [← hΔ] at hYD hDY
  obtain ⟨-, -, -, m_DN, -, -, m_D, m_N, Y19, -, -⟩ := as36_monos hY1 hYD hDY hN
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hlay : (lay31D n : ℝ) ≤ n := by exact_mod_cast as35_lay31D_le n
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hW]
  unfold table74Len Section74Context.rounds
  rw [hσ]
  push_cast
  set Y := (n : ℝ) ^ ((1 : ℝ) / 10)
  set D := (ctx.Δ : ℝ)
  set A := (ctx.activeRounds : ℝ)
  set lay := (lay31D n : ℝ)
  set N := (n : ℝ)
  set cgR := (cg : ℝ)
  have D0 : 0 ≤ D := by linarith
  have N0 : 0 ≤ N := by linarith
  have cg0 : 0 ≤ cgR := Nat.cast_nonneg _
  have lay0 : 0 ≤ lay := Nat.cast_nonneg _
  have Y0 : 0 ≤ Y := by linarith
  have hD2 : D ^ 2 ≤ 4 * Y ^ 2 := by
    calc D ^ 2 ≤ (2 * Y) ^ 2 := pow_le_pow_left₀ D0 hDY 2
      _ = 4 * Y ^ 2 := by ring
  have hY12 : Y ^ 12 ≤ Y ^ 19 := pow_le_pow_right₀ hY1 (by norm_num)
  have t1 : 33 * ((5 * D + 1) * ((2 * 36 + 1) * N)) + 1 ≤ 28909 * Y ^ 19 := by
    have hDN1 : N ≤ D * N := le_mul_of_one_le_left N0 (by linarith)
    have e : (5 * D + 1) * ((2 * 36 + 1) * N) = 365 * (D * N) + 73 * N := by ring
    linarith only [e, hDN1, m_DN, Y19]
  have t2 : D ^ 2 * (28 * lay + 28) + 3 ≤ 227 * Y ^ 19 := by
    have h1 : 28 * lay + 28 ≤ 56 * N := by linarith only [hlay, x1]
    have h2 : D ^ 2 * (28 * lay + 28) ≤ (4 * Y ^ 2) * (56 * N) :=
      mul_le_mul hD2 h1 (by positivity) (by positivity)
    have e : (4 * Y ^ 2) * (56 * N) = 224 * Y ^ 12 := by rw [hN]; ring
    linarith only [h2, e, hY12, Y19]
  have t3 : cgR * (A + 1) + (23 * N + 24) ≤ (12 * cgR + 47) * Y ^ 19 := by
    have h1 : cgR * (A + 1) ≤ cgR * (12 * Y ^ 19) :=
      mul_le_mul_of_nonneg_left (by linarith only [hA, m_D, Y19, hYD, hY1]) cg0
    linarith only [h1, m_N, x1, Y19]
  linarith only [t1, t2, t3, Y19]

public theorem as36_total {ε : ℝ} (hε : 0 < ε) (cB cU cg : ℕ) {C C1 : ℝ} (hC : 0 ≤ C)
    (hC1 : 0 ≤ C1) {Ke : ℝ} (hKe : 0 ≤ Ke) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, 1 ≤ n →
      (lateEarlyShape36 n : ℝ) ≤ Cst * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) ∧
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p36Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ∀ k0 : ℕ, k0 ≤ prefixShape36 n → ∀ X E : ℝ,
        X ≤ ledgerBound36 (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L
          ((ctx.Δ : ℝ) ^ 2) →
        E ≤ Ke * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) →
        ((k0 + (33 * table74Len ctx + 1) + 16 + (ctx.Δ ^ 2 * (28 * lay31D n + 28) + 3) +
            (cg * (ctx.activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ) + X + E ≤
          Cst * (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by
  obtain ⟨Cp, Cp0, hp⟩ := as36_prefix_le hε
  obtain ⟨Ce, Ce0, he⟩ := as36_lateEarly_le hε
  obtain ⟨Cl, Cl0, hl⟩ := as36_ledger_asymptotic_rho hε cB cU cg hC hC1
  obtain ⟨CΛ, -, habs⟩ := as36_absorb hε
  refine ⟨Cp + Ce + Cl + Ke + (29200 + 12 * cg) + 1, by positivity,
    fun ε' h0 h1 n hn ↦ ?_⟩
  have Z0 : 0 ≤ (n : ℝ) ^ ((19 : ℝ) / 10 + ε) := by positivity
  have hWZ := (habs n hn ε' h0 h1).2
  set Z := (n : ℝ) ^ ((19 : ℝ) / 10 + ε)
  have cg0 : (0 : ℝ) ≤ cg := Nat.cast_nonneg _
  refine ⟨?_, fun ctx L hσ hΔ hB k0 hk0 X E hX hE ↦ ?_⟩
  · have h1 := he n hn
    have h2 : Ce * Z ≤ (Cp + Ce + Cl + Ke + (29200 + 12 * cg) + 1) * Z :=
      mul_le_mul_of_nonneg_right (by linarith) Z0
    linarith
  · have hpre : (k0 : ℝ) ≤ Cp * Z :=
      (by exact_mod_cast hk0 : (k0 : ℝ) ≤ prefixShape36 n).trans (hp n hn)
    have hov := as36_overhead_le hn cg ctx hσ hΔ
    have hov' : (29200 + 12 * (cg : ℝ)) * (n : ℝ) ^ ((19 : ℝ) / 10) ≤ (29200 + 12 * cg) * Z :=
      mul_le_mul_of_nonneg_left hWZ (by positivity)
    have hX' : X ≤ Cl * Z := hX.trans (hl ε' h0 h1 n hn ctx L hσ hΔ hB)
    have hE' : E ≤ Ke * Z := hE
    have e : ((k0 + (33 * table74Len ctx + 1) + 16 + (ctx.Δ ^ 2 * (28 * lay31D n + 28) + 3) +
        (cg * (ctx.activeRounds + 1) + (23 * n + 24)) : ℕ) : ℝ) =
        (k0 : ℝ) + (((33 * table74Len ctx + 1 : ℕ) : ℝ) + 16 +
          ((ctx.Δ ^ 2 * (28 * lay31D n + 28) + 3 : ℕ) : ℝ) +
          ((cg * (ctx.activeRounds + 1) + (23 * n + 24) : ℕ) : ℝ)) := by
      push_cast; ring
    rw [e]
    have e2 : (Cp + Ce + Cl + Ke + (29200 + 12 * cg) + 1) * Z =
        Cp * Z + Ce * Z + Cl * Z + Ke * Z + (29200 + 12 * cg) * Z + Z := by ring
    rw [e2]
    have : 0 ≤ Ce * Z := mul_nonneg Ce0 Z0
    linarith only [hpre, hov, hov', hX', hE', this, Z0]

public theorem as36_B_mul_le {n : ℕ} {G : SimpleGraph (Fin n)} {C : Carve74 n}
    (h : C.Valid G (p36Delta n) (Nat.clog 2 (n + 2))) {L : StaticData74 n}
    (inj : Function.Injective L.bdAt) (hbd : L.bd = C.bdOut G) :
    L.B * p36Delta n ≤ 24 * n * Nat.clog 2 (n + 2) :=
  Carve74.static_B_mul_le h ((by omega : n < n + 2).trans_le (Nat.le_pow_clog (by norm_num) _))
    (p36Delta_le_self n) inj hbd

end Total

end BeyondImp036Asymp

#print axioms BeyondImp036Asymp.as36_baseCount
#print axioms BeyondImp036Asymp.as36_param_facts
#print axioms BeyondImp036Asymp.as36_monos
#print axioms BeyondImp036Asymp.as36_Λ3_le_Λ4
#print axioms BeyondImp036Asymp.as36DetC_nonneg
#print axioms BeyondImp036Asymp.as36_det_le
#print axioms BeyondImp036Asymp.as36DenseC_nonneg
#print axioms BeyondImp036Asymp.as36_dense_le
#print axioms BeyondImp036Asymp.as36_tab_le
#print axioms BeyondImp036Asymp.as36_bd_le
#print axioms BeyondImp036Asymp.as36_runsBound_le
#print axioms BeyondImp036Asymp.as36RunK_nonneg
#print axioms BeyondImp036Asymp.as36RunC_nonneg
#print axioms BeyondImp036Asymp.as36_runs_le
#print axioms BeyondImp036Asymp.as36_detH_le
#print axioms BeyondImp036Asymp.as36LedgerC_nonneg
#print axioms BeyondImp036Asymp.as36_ledger_le
#print axioms BeyondImp036Asymp.as36_absorb
#print axioms BeyondImp036Asymp.as36_ledger_asymptotic
#print axioms BeyondImp036Asymp.as36_rate_bounds
#print axioms BeyondImp036Asymp.as36_ledger_asymptotic_rho
#print axioms BeyondImp036Asymp.as36_bfs_const_nonneg
#print axioms BeyondImp036Asymp.as36_succ_le_bfs
#print axioms BeyondImp036Asymp.setupSteps36_le
#print axioms BeyondImp036Asymp.pf36_succ_rpow_le_two_mul_delta
#print axioms BeyondImp036Asymp.pf36_bdCount_rpow_le
#print axioms BeyondImp036Asymp.pf36_bdP_asymptotic
#print axioms BeyondImp036Asymp.produceSteps36_asymptotic
#print axioms BeyondImp036Asymp.pr36SmallSteps_asymptotic
#print axioms BeyondImp036Asymp.prefixShape36_asymptotic
#print axioms BeyondImp036Asymp.lateEarlyShape36_le
#print axioms BeyondImp036Asymp.lateEarlyShape36_asymptotic
#print axioms BeyondImp036Asymp.as36_succ_to_n
#print axioms BeyondImp036Asymp.as36_prefix_le
#print axioms BeyondImp036Asymp.as36_lateEarly_le
#print axioms BeyondImp036Asymp.as36_produce_le
#print axioms BeyondImp036Asymp.as36_small_le
#print axioms BeyondImp036Asymp.as36_smallTotal_le
#print axioms BeyondImp036Asymp.as36_overhead_le
#print axioms BeyondImp036Asymp.as36_total
#print axioms BeyondImp036Asymp.as36_B_mul_le
