module

public import Imp12RoundTotalAudit
public import Param74DeltaAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section Params

public theorem p31_exists (n : ℕ) : ∃ d : ℕ, n ≤ d ^ 16 :=
  ⟨n, Nat.le_self_pow (by norm_num) n⟩

@[expose] public def p31Delta (n : ℕ) : ℕ := Nat.find (p31_exists n)

@[expose] public def p31Rho (n : ℕ) : ℕ := min n (p31Delta n ^ 2)

@[expose] public def p31A (n : ℕ) : ℕ := p31Rho n

public theorem p31Delta_le_iff {n d : ℕ} : p31Delta n ≤ d ↔ n ≤ d ^ 16 := by
  unfold p31Delta
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    exact h.trans (Nat.pow_le_pow_left hm 16)
  · intro h
    exact ⟨d, le_rfl, h⟩

public theorem le_p31Delta_pow (n : ℕ) : n ≤ p31Delta n ^ 16 := p31Delta_le_iff.mp le_rfl

public theorem lt_p31Delta_iff {n d : ℕ} : d < p31Delta n ↔ d ^ 16 < n := by
  rw [← not_le, p31Delta_le_iff, not_le]

public theorem p31Delta_eq_iff {n d : ℕ} :
    p31Delta n = d ↔ n ≤ d ^ 16 ∧ ∀ e, e < d → e ^ 16 < n := by
  constructor
  · rintro rfl
    exact ⟨le_p31Delta_pow n, fun e he ↦ lt_p31Delta_iff.mp he⟩
  · rintro ⟨h1, h2⟩
    apply le_antisymm (p31Delta_le_iff.mpr h1)
    by_contra hc
    exact absurd (h2 _ (not_le.mp hc)) (not_lt.mpr (le_p31Delta_pow n))

public theorem p31Delta_zero : p31Delta 0 = 0 :=
  Nat.le_zero.mp (p31Delta_le_iff.mpr (Nat.zero_le _))

public theorem p31Delta_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p31Delta n :=
  lt_p31Delta_iff.mpr (by simp; omega)

public theorem p31Delta_pred_pow_lt {n : ℕ} (hn : 1 ≤ n) : (p31Delta n - 1) ^ 16 < n :=
  lt_p31Delta_iff.mp (by have := p31Delta_pos hn; omega)

public theorem p31Delta_le_self (n : ℕ) : p31Delta n ≤ n :=
  p31Delta_le_iff.mpr (Nat.le_self_pow (by norm_num) n)

public theorem p31Delta_mono : Monotone p31Delta :=
  fun _ _ h ↦ p31Delta_le_iff.mpr (h.trans (le_p31Delta_pow _))

public theorem p31Delta_eq_nthRoot {n : ℕ} (hn : 1 ≤ n) :
    p31Delta n = Nat.nthRoot 16 (n - 1) + 1 := by
  rw [p31Delta_eq_iff]
  refine ⟨?_, fun e he ↦ ?_⟩
  · have := Nat.lt_pow_nthRoot_add_one (by norm_num : 16 ≠ 0) (n - 1)
    omega
  · have h1 : e ≤ Nat.nthRoot 16 (n - 1) := by omega
    have h2 : Nat.nthRoot 16 (n - 1) ^ 16 ≤ n - 1 :=
      Nat.pow_nthRoot_le_iff.mpr (Or.inl (by norm_num))
    have h3 := Nat.pow_le_pow_left h1 16
    omega

public theorem p31Delta_pow_le (n : ℕ) : p31Delta n ^ 16 ≤ 2 ^ 16 * n := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [p31Delta_zero]; norm_num
  · have hpos := p31Delta_pos hn
    rcases Nat.lt_or_ge (p31Delta n) 2 with h1 | h2
    · have : p31Delta n = 1 := by omega
      rw [this]; norm_num; omega
    · calc p31Delta n ^ 16 ≤ (2 * (p31Delta n - 1)) ^ 16 := Nat.pow_le_pow_left (by omega) 16
        _ = 2 ^ 16 * (p31Delta n - 1) ^ 16 := mul_pow _ _ _
        _ ≤ 2 ^ 16 * n := Nat.mul_le_mul_left _ (p31Delta_pred_pow_lt hn).le

public theorem p31Rho_le_self (n : ℕ) : p31Rho n ≤ n := min_le_left _ _

public theorem p31Rho_le_sq (n : ℕ) : p31Rho n ≤ p31Delta n ^ 2 := min_le_right _ _

public theorem p31Rho_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ p31Rho n := by
  unfold p31Rho
  have := p31Delta_pos hn
  have : 1 ≤ p31Delta n ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

public theorem p31_Y_pow (n : ℕ) : (((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 16) = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

public theorem p31_Y_nonneg (n : ℕ) : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 16) := by positivity

public theorem p31_one_le_Y {n : ℕ} (hn : 1 ≤ n) : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 16) :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

public theorem p31_Y_le_iff (n d : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 16) ≤ d ↔ n ≤ d ^ 16 := by
  rw [← pow_le_pow_iff_left₀ (p31_Y_nonneg n) (Nat.cast_nonneg d) (by norm_num : (16 : ℕ) ≠ 0),
    p31_Y_pow]
  exact_mod_cast Iff.rfl

public theorem p31Delta_ge_Y (n : ℕ) : (n : ℝ) ^ ((1 : ℝ) / 16) ≤ p31Delta n :=
  (p31_Y_le_iff n _).mpr (le_p31Delta_pow n)

public theorem p31Delta_eq_ceil (n : ℕ) : p31Delta n = ⌈(n : ℝ) ^ ((1 : ℝ) / 16)⌉₊ :=
  le_antisymm (p31Delta_le_iff.mpr ((p31_Y_le_iff n _).mp (Nat.le_ceil _)))
    (Nat.ceil_le.mpr (p31Delta_ge_Y n))

public theorem p31Delta_lt_Y_add_one (n : ℕ) :
    (p31Delta n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 16) + 1 := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [p31Delta_zero]; norm_num
  · have hpos := p31Delta_pos hn
    have h := p31Delta_pred_pow_lt hn
    have hlt : ((p31Delta n - 1 : ℕ) : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 16) := by
      by_contra hc
      exact absurd ((p31_Y_le_iff n _).mp (not_lt.mp hc)) (not_le.mpr h)
    rw [Nat.cast_sub hpos] at hlt
    push_cast at hlt
    linarith

public theorem p31Delta_le_two_Y {n : ℕ} (hn : 1 ≤ n) :
    (p31Delta n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 16) := by
  have := p31Delta_lt_Y_add_one n
  have := p31_one_le_Y hn
  linarith

public theorem p31Rho_ge_Ysq {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 ≤ p31Rho n := by
  set Y := (n : ℝ) ^ ((1 : ℝ) / 16) with hY
  have hY1 : 1 ≤ Y := p31_one_le_Y hn
  have h16 : Y ^ 16 = n := p31_Y_pow n
  unfold p31Rho
  rw [Nat.cast_min, le_min_iff]
  constructor
  · rw [← h16]
    exact pow_le_pow_right₀ hY1 (by norm_num)
  · push_cast
    exact pow_le_pow_left₀ (by linarith) (p31Delta_ge_Y n) 2

public theorem p31Rho_le_four_Ysq {n : ℕ} (hn : 1 ≤ n) :
    (p31Rho n : ℝ) ≤ 4 * ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := by
  have h1 : (p31Rho n : ℝ) ≤ (p31Delta n : ℝ) ^ 2 := by exact_mod_cast p31Rho_le_sq n
  have h2 := p31Delta_le_two_Y hn
  have h3 := p31Delta_ge_Y n
  have h0 := p31_Y_nonneg n
  calc (p31Rho n : ℝ) ≤ (p31Delta n : ℝ) ^ 2 := h1
    _ ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
    _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 2 := by ring

public theorem p31_Y_pow31 (n : ℕ) :
    ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 31 = (n : ℝ) ^ ((31 : ℝ) / 16) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  norm_num

end Params

section Exponents

variable {Y Δ ρ A : ℝ}

public theorem p31_terms_Y (hY : 1 ≤ Y) (hΔ1 : Y ≤ Δ) (hΔ2 : Δ ≤ 2 * Y)
    (hρ1 : Y ^ 2 ≤ ρ) (hρ2 : ρ ≤ 4 * Y ^ 2) (hA1 : Y ^ 2 ≤ A) (hA2 : A ≤ 4 * Y ^ 2) :
    (Y ^ 16) ^ 2 / Δ ≤ Y ^ 31 ∧
    Δ * Y ^ 16 * ρ ≤ 8 * Y ^ 31 ∧
    Δ * (Y ^ 16) ^ 2 / A ≤ 2 * Y ^ 31 ∧
    Δ * (Y ^ 16) ^ 2 / ρ ≤ 2 * Y ^ 31 ∧
    Δ * Y ^ 16 * ρ ^ 7 ≤ 32768 * Y ^ 31 ∧
    Δ * Y ^ 16 * ρ ^ 4 ≤ 512 * Y ^ 31 ∧
    Y ^ 16 * A ^ 2 / Δ ≤ 16 * Y ^ 31 ∧
    Y ^ 16 * Δ ^ 3 * A ^ 4 ≤ 2048 * Y ^ 31 := by
  have Y0 : 0 < Y := by linarith
  have Δ0 : 0 < Δ := by linarith
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ1
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have mono : ∀ k : ℕ, k ≤ 31 → Y ^ k ≤ Y ^ 31 := fun k hk ↦ pow_le_pow_right₀ hY hk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ Δ0]
    calc (Y ^ 16) ^ 2 = Y ^ 31 * Y := by ring
      _ ≤ Y ^ 31 * Δ := mul_le_mul_of_nonneg_left hΔ1 (by positivity)
  · calc Δ * Y ^ 16 * ρ ≤ (2 * Y) * Y ^ 16 * (4 * Y ^ 2) := by gcongr
      _ = 8 * Y ^ 19 := by ring
      _ ≤ 8 * Y ^ 31 := by linarith [mono 19 (by norm_num)]
  · rw [div_le_iff₀ A0]
    calc Δ * (Y ^ 16) ^ 2 ≤ (2 * Y) * (Y ^ 16) ^ 2 := by gcongr
      _ = 2 * Y ^ 31 * Y ^ 2 := by ring
      _ ≤ 2 * Y ^ 31 * A := mul_le_mul_of_nonneg_left hA1 (by positivity)
  · rw [div_le_iff₀ ρ0]
    calc Δ * (Y ^ 16) ^ 2 ≤ (2 * Y) * (Y ^ 16) ^ 2 := by gcongr
      _ = 2 * Y ^ 31 * Y ^ 2 := by ring
      _ ≤ 2 * Y ^ 31 * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)
  · calc Δ * Y ^ 16 * ρ ^ 7 ≤ (2 * Y) * Y ^ 16 * (4 * Y ^ 2) ^ 7 := by gcongr
      _ = 32768 * Y ^ 31 := by ring
  · calc Δ * Y ^ 16 * ρ ^ 4 ≤ (2 * Y) * Y ^ 16 * (4 * Y ^ 2) ^ 4 := by gcongr
      _ = 512 * Y ^ 25 := by ring
      _ ≤ 512 * Y ^ 31 := by linarith [mono 25 (by norm_num)]
  · rw [div_le_iff₀ Δ0]
    calc Y ^ 16 * A ^ 2 ≤ Y ^ 16 * (4 * Y ^ 2) ^ 2 := by gcongr
      _ = 16 * Y ^ 19 * Y := by ring
      _ ≤ 16 * Y ^ 31 * Δ := by
          have := mono 19 (by norm_num)
          gcongr
  · calc Y ^ 16 * Δ ^ 3 * A ^ 4 ≤ Y ^ 16 * (2 * Y) ^ 3 * (4 * Y ^ 2) ^ 4 := by gcongr
      _ = 2048 * Y ^ 27 := by ring
      _ ≤ 2048 * Y ^ 31 := by linarith [mono 27 (by norm_num)]

public theorem p31_terms_le {n : ℕ} (hn : 1 ≤ n) :
    let Δ := (p31Delta n : ℝ)
    let ρ := (p31Rho n : ℝ)
    let A := (p31A n : ℝ)
    let N := (n : ℝ)
    let Z := (n : ℝ) ^ ((31 : ℝ) / 16)
    N ^ 2 / Δ ≤ Z ∧ Δ * N * ρ ≤ 8 * Z ∧ Δ * N ^ 2 / A ≤ 2 * Z ∧ Δ * N ^ 2 / ρ ≤ 2 * Z ∧
    Δ * N * ρ ^ 7 ≤ 32768 * Z ∧ Δ * N * ρ ^ 4 ≤ 512 * Z ∧ N * A ^ 2 / Δ ≤ 16 * Z ∧
    N * Δ ^ 3 * A ^ 4 ≤ 2048 * Z := by
  intro Δ ρ A N Z
  have hN : N = ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 16 := (p31_Y_pow n).symm
  have hZ : Z = ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 31 := (p31_Y_pow31 n).symm
  rw [hN, hZ]
  exact p31_terms_Y (p31_one_le_Y hn) (p31Delta_ge_Y n) (p31Delta_le_two_Y hn)
    (p31Rho_ge_Ysq hn) (p31Rho_le_four_Ysq hn) (p31Rho_ge_Ysq hn) (p31Rho_le_four_Ysq hn)

public theorem p31_eightTerms_le {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / p31Delta n + p31Delta n * n * p31Rho n + p31Delta n * (n : ℝ) ^ 2 / p31A n +
        p31Delta n * (n : ℝ) ^ 2 / p31Rho n + p31Delta n * n * (p31Rho n : ℝ) ^ 7 +
        p31Delta n * n * (p31Rho n : ℝ) ^ 4 + n * (p31A n : ℝ) ^ 2 / p31Delta n +
        n * (p31Delta n : ℝ) ^ 3 * (p31A n : ℝ) ^ 4 ≤
      35357 * (n : ℝ) ^ ((31 : ℝ) / 16) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := p31_terms_le hn
  linarith

end Exponents

section Polylog

public theorem p31_log_add_one_le {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    Real.log n + 1 ≤ (1 / η + 1) * (n : ℝ) ^ η := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l := Real.log_le_rpow_div (Nat.cast_nonneg n) hη
  have p1 : 1 ≤ (n : ℝ) ^ η := Real.one_le_rpow x1 hη.le
  have e : (n : ℝ) ^ η / η = 1 / η * (n : ℝ) ^ η := by field_simp
  rw [e] at l
  nlinarith

public theorem p31_log_pow_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (Real.log n + 1) ^ k ≤ C * (n : ℝ) ^ ε := by
  set η := ε / (k + 1) with hηdef
  have hη : 0 < η := by positivity
  refine ⟨(1 / η + 1) ^ k, by positivity, fun n hn ↦ ?_⟩
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 : 0 ≤ Real.log n + 1 := by linarith [Real.log_nonneg x1]
  have hk : η * k ≤ ε := by
    rw [hηdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc (Real.log n + 1) ^ k ≤ ((1 / η + 1) * (n : ℝ) ^ η) ^ k :=
        pow_le_pow_left₀ hl0 (p31_log_add_one_le hη hn) k
    _ = (1 / η + 1) ^ k * (n : ℝ) ^ (η * k) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ η), ← Real.rpow_mul (Nat.cast_nonneg _)]
    _ ≤ (1 / η + 1) ^ k * (n : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 hk) (by positivity)

public theorem p31_log_pow_mul_le {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (Real.log n + 1) ^ k * (n : ℝ) ^ ((31 : ℝ) / 16) ≤
        C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C, hC, h⟩ := p31_log_pow_le hε k
  refine ⟨C, hC, fun n hn ↦ ?_⟩
  have x0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_add x0]
  calc (Real.log n + 1) ^ k * (n : ℝ) ^ ((31 : ℝ) / 16) ≤
        C * (n : ℝ) ^ ε * (n : ℝ) ^ ((31 : ℝ) / 16) :=
        mul_le_mul_of_nonneg_right (h n hn) (by positivity)
    _ = C * ((n : ℝ) ^ ((31 : ℝ) / 16) * (n : ℝ) ^ ε) := by ring

public theorem p31_clog_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (n + 2) : ℝ) ≤ 5 * (Real.log n + 1) := by
  set ℓ := Nat.clog 2 (n + 2) with hℓ
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl0 := Real.log_nonneg x1
  rcases Nat.eq_zero_or_pos ℓ with h0 | hpos
  · rw [h0]; push_cast; linarith
  · have hp : 2 ^ (ℓ - 1) < n + 2 := by
      have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < n + 2)
      simpa [Nat.pred_eq_sub_one] using this
    have hp' : (2 : ℝ) ^ (ℓ - 1) < (n : ℝ) + 2 := by exact_mod_cast hp
    have hlog : ((ℓ - 1 : ℕ) : ℝ) * Real.log 2 < Real.log ((n : ℝ) + 2) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hp'
    have h3n : Real.log ((n : ℝ) + 2) ≤ Real.log 3 + Real.log n := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) (by linarith)
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num); norm_num at this ⊢
      linarith
    have hc : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub hpos]; push_cast; ring
    rw [hc] at hlog
    have hℓ1 : (0 : ℝ) ≤ (ℓ : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hpos
      linarith
    have : ((ℓ : ℝ) - 1) * (1 / 2) ≤ ((ℓ : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hl2 hℓ1
    linarith

@[expose] public noncomputable def p31HConst (c d : ℕ) : ℝ :=
  (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) +
    2 * (4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))))

public theorem p31HConst_nonneg {c d : ℕ} (hd : 2 ≤ d) : 0 ≤ p31HConst c d := by
  unfold p31HConst
  have hθ : 0 < 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hq : (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2 : 0 ≤ 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) := by
    apply div_nonneg (by positivity); linarith
  positivity

public theorem p31_logFactor_le {c d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    logFactor c d n ≤ p31HConst c d * (Real.log n + 1) := by
  unfold logFactor p31HConst
  have hθ : 0 < 1 - 1 / (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hq : (2 : ℝ) ^ (-(1 - 1 / (d : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set b := 4 * (2 * c : ℝ) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 - 1 / (d : ℝ)))) with hb
  have hb0 : 0 ≤ b := by
    rw [hb]; apply div_nonneg (by positivity); linarith
  set a := (shrinkB c d : ℝ) ^ (1 / (d : ℝ)) with ha
  have ha0 : 0 ≤ a := by positivity
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  nlinarith [mul_nonneg ha0 hl, mul_nonneg hb0 hl]

end Polylog

section RoundTotal31

variable {n : ℕ}

public theorem p31_round_core {Y Δ ρ L H : ℝ} (hY : 1 ≤ Y) (hΔ1 : Y ≤ Δ) (hΔ2 : Δ ≤ 2 * Y)
    (hρ1 : Y ^ 2 ≤ ρ) (hρ2 : ρ ≤ 4 * Y ^ 2) (hL : 1 ≤ L) (hH : 1 ≤ H) :
    5 * Δ * (Y ^ 16 * (Y ^ 16 / Δ ^ 2) + (Y ^ 16) ^ 2 / ρ * L + Y ^ 16 * ρ ^ 7 * H) ≤
      163855 * Y ^ 31 * L * H := by
  obtain ⟨t1, -, -, t4, t5, -, -, -⟩ := p31_terms_Y hY hΔ1 hΔ2 hρ1 hρ2 hρ1 hρ2
  have Δ0 : 0 < Δ := by linarith
  have e1 : 5 * Δ * (Y ^ 16 * (Y ^ 16 / Δ ^ 2)) = 5 * ((Y ^ 16) ^ 2 / Δ) := by
    field_simp
  have e2 : 5 * Δ * ((Y ^ 16) ^ 2 / ρ * L) = 5 * (Δ * (Y ^ 16) ^ 2 / ρ) * L := by ring
  have e3 : 5 * Δ * (Y ^ 16 * ρ ^ 7 * H) = 5 * (Δ * Y ^ 16 * ρ ^ 7) * H := by ring
  have P0 : 0 ≤ Y ^ 31 := by positivity
  have L0 : 0 ≤ L := by linarith
  have H0 : 0 ≤ H := by linarith
  have s2 : 5 * (Δ * (Y ^ 16) ^ 2 / ρ) * L ≤ 5 * (2 * Y ^ 31) * L :=
    mul_le_mul_of_nonneg_right (by linarith) L0
  have s3 : 5 * (Δ * Y ^ 16 * ρ ^ 7) * H ≤ 5 * (32768 * Y ^ 31) * H :=
    mul_le_mul_of_nonneg_right (by linarith) H0
  have LH : 1 ≤ L * H := one_le_mul_of_one_le_of_one_le hL hH
  have q1 : Y ^ 31 ≤ Y ^ 31 * (L * H) := le_mul_of_one_le_right P0 LH
  have q2 : Y ^ 31 * L ≤ Y ^ 31 * (L * H) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right L0 hH) P0
  have q3 : Y ^ 31 * H ≤ Y ^ 31 * (L * H) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left H0 hL) P0
  rw [mul_add, mul_add, e1, e2, e3]
  have : 163855 * Y ^ 31 * L * H = 163855 * (Y ^ 31 * (L * H)) := by ring
  rw [this]
  nlinarith

public theorem p31_roundTerms_le (hn : 1 ≤ n) :
    5 * (p31Delta n : ℝ) * ((n : ℝ) * (n / (p31Delta n : ℝ) ^ 2) +
        (n : ℝ) ^ 2 / (p31Rho n : ℝ) * (Real.log n + 1) +
        n * (p31Rho n : ℝ) ^ 7 * logFactor 25 8 n) ≤
      163855 * (n : ℝ) ^ ((31 : ℝ) / 16) * (Real.log n + 1) * logFactor 25 8 n := by
  have hN : (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 16)) ^ 16 := (p31_Y_pow n).symm
  have hZ := (p31_Y_pow31 n).symm
  have hL : 1 ≤ Real.log n + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have hH := one_le_logFactor (c := 25) (d := 8) (by norm_num) (by norm_num) hn
  have core := p31_round_core (p31_one_le_Y hn) (p31Delta_ge_Y n) (p31Delta_le_two_Y hn)
    (p31Rho_ge_Ysq hn) (p31Rho_le_four_Ysq hn) hL hH
  rw [← hN] at core
  rw [hZ]
  exact core

public theorem p31_ledger_le (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k))
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - (p31Rho n : ℝ) / n)) (hn : 1 ≤ n)
    (hΔdef : ctx.Δ = p31Delta n) (ch : OrderChoices (Fin n))
    (S D : Fin rounds → RoundOrder ctx.σ → ℕ)
    (z : (j : Fin rounds) → (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (S j) o)
    (hS : ∀ j o, shrinkS 25 8 n ≤ S j o) (hD : ∀ j o, n ≤ shrinkB 25 8 * 2 ^ D j o) :
    ∑ j ∈ univ.filter (fun j : Fin rounds => (j : ℕ) < ctx.activeRounds),
        ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j (S j) (D j) =>
          ((∑ leg : RoundLeg ctx.σ,
            leg.cost ctx L ch j (S j) (D j) (z j) (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (roundConst ctx.σ * (163855 * (n : ℝ) ^ ((31 : ℝ) / 16) *
          (Real.log n + 1) * logFactor 25 8 n) + 2 * n * L.bd.card) := by
  have hρ : (1 : ℝ) ≤ (p31Rho n : ℝ) := by exact_mod_cast p31Rho_pos hn
  have ρLe : (p31Rho n : ℝ) ≤ n := by exact_mod_cast p31Rho_le_self n
  have hΔ : 0 < ctx.Δ := by rw [hΔdef]; exact p31Delta_pos hn
  refine (activeRounds_ledger_le_fiveΔ ctx L independent meas (p31Rho n : ℝ) hρ ρLe miss hn hΔ
    ch S D z hS hD).trans (ENNReal.ofReal_le_ofReal ?_)
  have hC := roundConst_nonneg ctx.σ
  have key := p31_roundTerms_le hn
  rw [hΔdef]
  have e : roundConst ctx.σ * (5 * (p31Delta n : ℝ) * ((n : ℝ) * (n / (p31Delta n : ℝ) ^ 2) +
        (n : ℝ) ^ 2 / (p31Rho n : ℝ) * (Real.log n + 1) +
        n * (p31Rho n : ℝ) ^ 7 * logFactor 25 8 n)) ≤
      roundConst ctx.σ * (163855 * (n : ℝ) ^ ((31 : ℝ) / 16) * (Real.log n + 1) *
        logFactor 25 8 n) := mul_le_mul_of_nonneg_left key hC
  linarith

public theorem p31_bd_card_le (L : StaticData74 n) : L.bd.card ≤ L.B := by
  unfold StaticData74.bd
  exact card_image_le.trans (by rw [card_univ, Fintype.card_fin])

public theorem p31_bdTerm_le (L : StaticData74 n) (hn : 1 ≤ n)
    (hB : L.B * p31Delta n ≤ 24 * n * Nat.clog 2 (n + 2)) :
    2 * (n : ℝ) * L.bd.card ≤ 240 * (n : ℝ) ^ ((31 : ℝ) / 16) * (Real.log n + 1) := by
  set Y := (n : ℝ) ^ ((1 : ℝ) / 16) with hYdef
  have hY1 : 1 ≤ Y := p31_one_le_Y hn
  have hN : (n : ℝ) = Y ^ 16 := (p31_Y_pow n).symm
  have hZ : (n : ℝ) ^ ((31 : ℝ) / 16) = Y ^ 31 := (p31_Y_pow31 n).symm
  have hℓ := p31_clog_le hn
  set ℓ := (Nat.clog 2 (n + 2) : ℝ) with hℓdef
  have hb : (L.bd.card : ℝ) * p31Delta n ≤ 24 * n * ℓ := by
    have : L.bd.card * p31Delta n ≤ 24 * n * Nat.clog 2 (n + 2) :=
      (Nat.mul_le_mul_right _ (p31_bd_card_le L)).trans hB
    rw [hℓdef]; exact_mod_cast this
  have hΔY := p31Delta_ge_Y n
  rw [← hYdef] at hΔY
  set b := (L.bd.card : ℝ) with hbdef
  have b0 : 0 ≤ b := Nat.cast_nonneg _
  have N0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have Y0 : 0 < Y := by linarith

  have step : 2 * (n : ℝ) * b * Y ≤ (48 * Y ^ 31 * ℓ) * Y := by
    have h1 : 2 * (n : ℝ) * b * Y ≤ 2 * (n : ℝ) * (b * p31Delta n) := by
      have := mul_le_mul_of_nonneg_left hΔY (mul_nonneg (mul_nonneg (by norm_num) N0) b0 : (0 : ℝ) ≤ 2 * n * b)
      linarith
    have h2 : 2 * (n : ℝ) * (b * p31Delta n) ≤ 2 * (n : ℝ) * (24 * n * ℓ) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) N0)
    have h3 : 2 * (n : ℝ) * (24 * n * ℓ) = (48 * Y ^ 31 * ℓ) * Y := by
      rw [hN]; ring
    linarith
  have s := le_of_mul_le_mul_right step Y0
  rw [hZ]
  have P0 : 0 ≤ Y ^ 31 := by positivity
  have : 48 * Y ^ 31 * ℓ ≤ 48 * Y ^ 31 * (5 * (Real.log n + 1)) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  linarith

public theorem p31_B_mul_le {G : SimpleGraph (Fin n)} {C : Carve74 n}
    (h : C.Valid G (p31Delta n) (Nat.clog 2 (n + 2))) {L : StaticData74 n}
    (inj : Function.Injective L.bdAt) (hbd : L.bd = C.bdOut G) :
    L.B * p31Delta n ≤ 24 * n * Nat.clog 2 (n + 2) :=
  Carve74.static_B_mul_le h ((by omega : n < n + 2).trans_le (Nat.le_pow_clog (by norm_num) _))
    (p31Delta_le_self n) inj hbd

public theorem p31_ledger_le_bd (ctx : Section74Context n) (L : StaticData74 n)
    {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k))
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - (p31Rho n : ℝ) / n)) (hn : 1 ≤ n)
    (hΔdef : ctx.Δ = p31Delta n) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2))
    (ch : OrderChoices (Fin n)) (S D : Fin rounds → RoundOrder ctx.σ → ℕ)
    (z : (j : Fin rounds) → (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (S j) o)
    (hS : ∀ j o, shrinkS 25 8 n ≤ S j o) (hD : ∀ j o, n ≤ shrinkB 25 8 * 2 ^ D j o) :
    ∑ j ∈ univ.filter (fun j : Fin rounds => (j : ℕ) < ctx.activeRounds),
        ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j (S j) (D j) =>
          ((∑ leg : RoundLeg ctx.σ,
            leg.cost ctx L ch j (S j) (D j) (z j) (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (roundConst ctx.σ * (163855 * (n : ℝ) ^ ((31 : ℝ) / 16) *
          (Real.log n + 1) * logFactor 25 8 n) +
        240 * (n : ℝ) ^ ((31 : ℝ) / 16) * (Real.log n + 1)) := by
  refine (p31_ledger_le ctx L independent meas miss hn hΔdef ch S D z hS hD).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [hΔdef] at hB
  have := p31_bdTerm_le L hn hB
  linarith

public theorem p31_asymptotic_core {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ rc : ℝ, 0 ≤ rc →
      rc * (163855 * (n : ℝ) ^ ((31 : ℝ) / 16) * (Real.log n + 1) * logFactor 25 8 n) +
          240 * (n : ℝ) ^ ((31 : ℝ) / 16) * (Real.log n + 1) ≤
        (rc + 1) * C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε) := by
  obtain ⟨C2, hC2, h2⟩ := p31_log_pow_mul_le hε 2
  set K := p31HConst 25 8 with hK
  have K0 : 0 ≤ K := p31HConst_nonneg (by norm_num)
  refine ⟨(163855 * K + 240) * C2, by positivity, fun n hn rc hrc ↦ ?_⟩
  set Z := (n : ℝ) ^ ((31 : ℝ) / 16) with hZ
  set W := (n : ℝ) ^ ((31 : ℝ) / 16 + ε) with hW
  set Λ := Real.log n + 1 with hΛ
  have Λ1 : 1 ≤ Λ := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]
  have Z0 : 0 ≤ Z := by positivity
  have hH := p31_logFactor_le (c := 25) (d := 8) (by norm_num) hn
  rw [← hK, ← hΛ] at hH
  have hH1 := one_le_logFactor (c := 25) (d := 8) (by norm_num) (by norm_num) hn
  have hsq : Λ ^ 2 * Z ≤ C2 * W := h2 n hn

  have a1 : 163855 * Z * Λ * logFactor 25 8 n ≤ 163855 * K * (C2 * W) := by
    have : Z * Λ * logFactor 25 8 n ≤ Z * Λ * (K * Λ) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    have e : Z * Λ * (K * Λ) = K * (Λ ^ 2 * Z) := by ring
    have : K * (Λ ^ 2 * Z) ≤ K * (C2 * W) := mul_le_mul_of_nonneg_left hsq K0
    nlinarith

  have a2 : 240 * Z * Λ ≤ 240 * (C2 * W) := by
    have : Z * Λ ≤ Λ ^ 2 * Z := by
      calc Z * Λ = Z * Λ * 1 := by ring
        _ ≤ Z * Λ * Λ := mul_le_mul_of_nonneg_left Λ1 (by positivity)
        _ = Λ ^ 2 * Z := by ring
    nlinarith
  have W0 : 0 ≤ C2 * W := by positivity
  have b1 : rc * (163855 * Z * Λ * logFactor 25 8 n) ≤ rc * (163855 * K * (C2 * W)) :=
    mul_le_mul_of_nonneg_left a1 hrc
  have e : (rc + 1) * ((163855 * K + 240) * C2) * W =
      rc * (163855 * K * (C2 * W)) + rc * (240 * (C2 * W)) + 163855 * K * (C2 * W) +
        240 * (C2 * W) := by ring
  rw [e]
  have c1 : 0 ≤ rc * (240 * (C2 * W)) := by positivity
  have c2 : 0 ≤ 163855 * K * (C2 * W) := by positivity
  linarith

public theorem p31_ledger_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ctx : Section74Context n) (L : StaticData74 n)
      {rounds : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool}, iIndepFun raw μ →
      (∀ k, Measurable (raw k)) →
      (∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - (p31Rho n : ℝ) / n)) → 1 ≤ n →
      ctx.Δ = p31Delta n → L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ∀ (ch : OrderChoices (Fin n)) (S D : Fin rounds → RoundOrder ctx.σ → ℕ)
        (z : (j : Fin rounds) → (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j (S j) o),
      (∀ j o, shrinkS 25 8 n ≤ S j o) → (∀ j o, n ≤ shrinkB 25 8 * 2 ^ D j o) →
      ∑ j ∈ univ.filter (fun j : Fin rounds => (j : ℕ) < ctx.activeRounds),
          ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j (S j) (D j) =>
            ((∑ leg : RoundLeg ctx.σ,
              leg.cost ctx L ch j (S j) (D j) (z j) (fun k ↦ raw k ω) x : ℕ) : ℝ))) ∂μ ≤
        ENNReal.ofReal ((roundConst ctx.σ + 1) * C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) := by
  obtain ⟨C, hC, h⟩ := p31_asymptotic_core hε
  refine ⟨C, hC, fun n ctx L rounds Ω _ μ _ raw independent meas miss hn hΔdef hB ch S D z hS
    hD ↦ ?_⟩
  exact (p31_ledger_le_bd ctx L independent meas miss hn hΔdef hB ch S D z hS hD).trans
    (ENNReal.ofReal_le_ofReal (h n hn _ (roundConst_nonneg ctx.σ)))

end RoundTotal31

section Machine

open UDG.Ram

local macro "p31_frame_close" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact Keeps.refl _ _ _ _
  | refine Keeps.update ?_ (by omega) (by omega))))

private theorem p31_eval_lt_pow16 {w x n : ℕ} (fit : x ^ 16 < 2 ^ w) (nFit : n < 2 ^ w) :
    evalWordBinary .lt
      (.word (BitVec.ofNat w (x * x * (x * x) * (x * x * (x * x)) *
        (x * x * (x * x) * (x * x * (x * x))))))
      (.word (BitVec.ofNat w n)) =
      some (.word (BitVec.ofNat w (if x ^ 16 < n then 1 else 0))) := by
  have e : x * x * (x * x) * (x * x * (x * x)) * (x * x * (x * x) * (x * x * (x * x))) =
      x ^ 16 := by ring
  rw [e]
  exact eval_lt_ofNat fit nFit

@[expose] public def p31DeltaTest (C : ℕ) : Stmt :=
  .seq (mulCells (C + 1) C C)
  (.seq (mulCells (C + 2) (C + 1) (C + 1))
  (.seq (mulCells (C + 3) (C + 2) (C + 2))
  (.seq (mulCells (C + 4) (C + 3) (C + 3))
    (wordOpCells .lt (C + 5) (C + 4) dir74N))))

@[expose] public def p31DeltaBody (C : ℕ) : Stmt :=
  .seq (addConstCell C C 1) (p31DeltaTest C)

@[expose] public def p31DeltaProgram (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 C)
  (.seq (p31DeltaTest C)
  (.seq (whileCell (C + 5) (p31DeltaBody C))
  (.seq (copyWordCell C dir74Delta)
  (.seq (mulCells (C + 6) C C)
  (.seq (wordOpCells .lt (C + 7) dir74N (C + 6))
  (.seq (iteCell (C + 7) (copyWordCell (C + 6) dir74Rho) (copyWordCell dir74N dir74Rho))
    (copyWordCell dir74Rho dir74A)))))))

public theorem p31Delta_word_fit (n : ℕ) : p31Delta n ^ 16 < 2 ^ wordWidth 96 n := by
  have h1 := p31Delta_pow_le n
  have h2 := quadratic_le_seg n
  have h3 := segments_fit n
  have h4 : 2 ^ 16 * n < 256 * (512 * (n + 2) ^ 2) := by nlinarith
  calc p31Delta n ^ 16 ≤ 2 ^ 16 * n := h1
    _ < 256 * (512 * (n + 2) ^ 2) := h4
    _ ≤ 256 * seg n := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ wordWidth 96 n := h3

public theorem p31DeltaTest_spec {w C d n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w) (fit : d ^ 16 < 2 ^ w) (nFit : n < 2 ^ w)
    (dCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)))
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (p31DeltaTest C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (if d ^ 16 < n then 1 else 0))) ∧
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      Keeps 0 (C + 1) (C + 8) m m' ∧ k = 35 := by
  unfold p31DeltaTest
  unfold dir74N at nCell ⊢
  mstep mulCells_spec dCell dCell
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mlast wordOpCells_spec (by cell_read) (by cell_read) (p31_eval_lt_pow16 fit nFit)
  refine ⟨by cell_read, by cell_read, ?_, rfl⟩
  p31_frame_close

private theorem p31_rhoSelect_spec {w C n s : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (cells : 256 ≤ 2 ^ w)
    (sCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w s)))
    (nCell : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)))
    (fCell : m (BitVec.ofNat w (C + 7)) =
      some (.word (BitVec.ofNat w (if n < s then 1 else 0)))) :
    MemSpec (iteCell (C + 7) (copyWordCell (C + 6) 198) (copyWordCell 193 198)) m
      (fun k m' ↦ m' = cellUpdate m 198 (.word (BitVec.ofNat w (if n < s then n else s))) ∧
        k ≤ 8) := by
  by_cases h : n < s
  · simp only [h, ↓reduceIte] at fCell
    refine MemSpec.iteCell_nonzero fCell (ofNat_word_ne_zero one_pos (by omega)) ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec nCell) ?_
    rintro k m' ⟨rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ⟨trivial, by omega⟩
  · simp only [h, ↓reduceIte] at fCell
    refine MemSpec.iteCell_zero fCell ?_ (by omega)
    refine MemSpec.mono (copyWordCell_spec sCell) ?_
    rintro k m' ⟨rfl, rfl⟩
    simp only [h, ↓reduceIte]
    exact ⟨trivial, by omega⟩

public theorem p31DeltaProgram_spec {w C n : ℕ} {m : Mem w} (ctrl : C + 8 ≤ 192)
    (fit : p31Delta n ^ 16 < 2 ^ w) (cells : 256 ≤ 2 ^ w)
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n))) :
    MemSpec (p31DeltaProgram C) m fun k m' ↦
      Holds m' dir74Delta (p31Delta n) ∧ Holds m' dir74Rho (p31Rho n) ∧
      Holds m' dir74A (p31A n) ∧ Delta74Frame C m m' ∧ k ≤ 45 * p31Delta n + 71 := by
  have nFit : n < 2 ^ w := lt_of_le_of_lt (le_p31Delta_pow n) fit
  have hρ : p31Rho n =
      if n < p31Delta n * p31Delta n then n else p31Delta n * p31Delta n := by
    unfold p31Rho
    split_ifs with h
    · rw [sq]; exact min_eq_left h.le
    · rw [sq]; exact min_eq_right (not_lt.mp h)
  have sqFit : p31Delta n * p31Delta n < 2 ^ w := by
    rcases Nat.eq_zero_or_pos (p31Delta n) with h0 | hp
    · rw [h0]; omega
    · calc p31Delta n * p31Delta n = p31Delta n ^ 2 := (sq _).symm
        _ ≤ p31Delta n ^ 16 := Nat.pow_le_pow_right hp (by norm_num)
        _ < 2 ^ w := fit
  have iffLt := fun d : ℕ ↦ lt_p31Delta_iff (d := d) (n := n)
  have iffLe := fun d : ℕ ↦ p31Delta_le_iff (d := d) (n := n)
  unfold p31A
  rw [hρ]
  clear hρ
  generalize p31Delta n = D at fit iffLt iffLe sqFit ⊢
  have nC : m (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := nCell
  unfold p31DeltaProgram Delta74Frame Holds dir74Delta dir74Rho dir74A
  mstep storeConstCell_spec
  refine MemSpec.bind (p31DeltaTest_spec (d := 0) ctrl cells
    (by rw [zero_pow (by norm_num)]; omega) nFit (by cell_read)
    (by unfold dir74N; cell_read)) ?_
  rintro k₁ m₁ ⟨f₁, c₁, K₁, hk₁⟩
  have K₀ : Keeps 0 C (C + 8) m m₁ :=
    (Keeps.cellUpdate m _ (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans
      (K₁.mono le_rfl (by omega) le_rfl)
  refine MemSpec.bind (MemSpec.whileCell (G := ℕ)
    (fun d m' ↦ d ≤ D ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w d)) ∧
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (if d ^ 16 < n then 1 else 0))) ∧
      Keeps 0 C (C + 8) m m')
    (fun d ↦ D - d) (fun d ↦ 45 * (D - d)) (by omega) (fun _ _ h ↦ ⟨_, h.2.2.1⟩) ?_
    (g := 0) ⟨by omega, c₁, f₁, K₀⟩) ?_
  · rintro d m₂ v ⟨hd, hc, hf, hK⟩ hv hz
    have hcond : d ^ 16 < n := by
      by_contra h
      rw [hf] at hv
      simp only [h, ↓reduceIte] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    have hd1 : d + 1 ≤ D := (iffLt d).mpr hcond
    have hn : m₂ (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)) := by
      unfold dir74N
      rw [hK.read (by omega) (by omega) (by omega)]
      exact nC
    unfold p31DeltaBody
    mstep addConstCell_spec hc
    refine MemSpec.mono (p31DeltaTest_spec (d := d + 1) ctrl cells
      (lt_of_le_of_lt (Nat.pow_le_pow_left hd1 16) fit) nFit (by cell_read)
      (by unfold dir74N at hn ⊢; cell_read)) ?_
    rintro k₃ m₃ ⟨f₃, c₃, K₃, hk₃⟩
    refine ⟨d + 1, ⟨hd1, c₃, f₃, ?_⟩, by omega, ?_⟩
    · exact (hK.trans (Keeps.cellUpdate m₂ _ (by omega) (Or.inr ⟨le_rfl, by omega⟩))).trans
        (K₃.mono le_rfl (by omega) le_rfl)
    · have : 45 * (D - (d + 1)) + 45 = 45 * (D - d) := by omega
      omega
  · rintro k₂ m₂ ⟨g, ⟨hg, hc, hf, hK⟩, hzero, hk₂⟩
    have hnot : ¬ g ^ 16 < n := by
      intro h
      have e := Value.word.inj (Option.some.inj (hf.symm.trans hzero))
      simp only [h, ↓reduceIte] at e
      exact ofNat_word_ne_zero one_pos (by omega) e
    have hgD : g = D := le_antisymm hg ((iffLe g).mpr (not_lt.mp hnot))
    subst hgD
    have hn : m₂ (BitVec.ofNat w 193) = some (.word (BitVec.ofNat w n)) := by
      rw [hK.read (by omega) (by omega) (by omega)]; exact nC
    unfold dir74N
    mstep copyWordCell_spec hc
    mstep mulCells_spec (by cell_read) (by cell_read)
    mstep wordOpCells_spec (by cell_read) (by cell_read) (eval_lt_ofNat nFit sqFit)
    refine MemSpec.bind (p31_rhoSelect_spec ctrl cells (by cell_read) (by cell_read)
      (by cell_read)) ?_
    rintro k₄ m₄ ⟨rfl, hk₄⟩
    mlast copyWordCell_spec (by cell_read)
    refine ⟨by cell_read, by cell_read, by cell_read, ?_, by omega⟩
    intro i hi hiC h1 h2 h3
    simp (disch := omega) only [cellUpdate_other]
    exact hK.read hi (by omega) (by omega)

public theorem p31DeltaProgram_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 8 ≤ 192) (nCell : Holds m dir74N n) :
    MemSpec (p31DeltaProgram C) m fun k m' ↦
      Holds m' dir74Delta (p31Delta n) ∧ Holds m' dir74Rho (p31Rho n) ∧
      Holds m' dir74A (p31A n) ∧ Delta74Frame C m m' ∧ k ≤ 45 * p31Delta n + 71 :=
  p31DeltaProgram_spec ctrl (p31Delta_word_fit n) (delta74_cells_fit n) nCell

end Machine

#print axioms p31_exists
#print axioms p31Delta_le_iff
#print axioms le_p31Delta_pow
#print axioms lt_p31Delta_iff
#print axioms p31Delta_eq_iff
#print axioms p31Delta_zero
#print axioms p31Delta_pos
#print axioms p31Delta_pred_pow_lt
#print axioms p31Delta_le_self
#print axioms p31Delta_mono
#print axioms p31Delta_eq_nthRoot
#print axioms p31Delta_pow_le
#print axioms p31Rho_le_self
#print axioms p31Rho_le_sq
#print axioms p31Rho_pos
#print axioms p31_Y_pow
#print axioms p31_Y_nonneg
#print axioms p31_one_le_Y
#print axioms p31_Y_le_iff
#print axioms p31Delta_ge_Y
#print axioms p31Delta_eq_ceil
#print axioms p31Delta_lt_Y_add_one
#print axioms p31Delta_le_two_Y
#print axioms p31Rho_ge_Ysq
#print axioms p31Rho_le_four_Ysq
#print axioms p31_Y_pow31
#print axioms p31_terms_Y
#print axioms p31_terms_le
#print axioms p31_eightTerms_le
#print axioms p31_log_add_one_le
#print axioms p31_log_pow_le
#print axioms p31_log_pow_mul_le
#print axioms p31_clog_le
#print axioms p31HConst_nonneg
#print axioms p31_logFactor_le
#print axioms p31_round_core
#print axioms p31_roundTerms_le
#print axioms p31_ledger_le
#print axioms p31_bd_card_le
#print axioms p31_bdTerm_le
#print axioms p31_ledger_le_bd
#print axioms p31_asymptotic_core
#print axioms p31_ledger_asymptotic
#print axioms p31_B_mul_le
#print axioms p31Delta_word_fit
#print axioms p31DeltaTest_spec
#print axioms p31DeltaProgram_spec
#print axioms p31DeltaProgram_spec_word

end ImproveAudit
