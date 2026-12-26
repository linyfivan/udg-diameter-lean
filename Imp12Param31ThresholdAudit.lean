module

public import Imp12Param31Audit
public import Param74ThresholdAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram

@[expose] public def p31tN0 : ℕ := 2 ^ 208

private theorem p31t_pow_bound {q : ℕ} (hq : 13 ≤ q) : 24 * (16 * q + 17) < 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have big : 8192 ≤ 2 ^ q :=
      calc 8192 = 2 ^ 13 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    rw [pow_succ]
    omega

public theorem p31t_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    24 * Nat.clog 2 (n + 2) < p31Delta n := by
  unfold p31tN0 at hn
  have n0 : n ≠ 0 := by
    have : 0 < 2 ^ 208 := by positivity
    omega
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.log 2 n := ⟨_, rfl⟩
  have hlo : 2 ^ j ≤ n := hj ▸ Nat.pow_log_le_self 2 n0
  have hhi : n < 2 ^ (j + 1) := hj ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  have j208 : 208 ≤ j := hj ▸ Nat.le_log_of_pow_le (by norm_num) hn
  have hclog : Nat.clog 2 (n + 2) ≤ j + 2 := by
    apply Nat.clog_le_of_le_pow
    have one : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    rw [pow_succ 2 (j + 1)]
    omega
  obtain ⟨q, hq⟩ : ∃ q, q = j / 16 := ⟨_, rfl⟩
  have q13 : 13 ≤ q := by omega
  have hd : 2 ^ q ≤ p31Delta n := by
    have h1 : (2 ^ q) ^ 16 ≤ p31Delta n ^ 16 := by
      rw [← pow_mul]
      exact ((Nat.pow_le_pow_right (by norm_num) (by omega)).trans hlo).trans
        (le_p31Delta_pow n)
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have := p31t_pow_bound q13
  omega

public theorem p31t_exists_threshold :
    ∃ N₀ : ℕ, ∀ n, N₀ ≤ n → 24 * Nat.clog 2 (n + 2) < p31Delta n :=
  ⟨p31tN0, fun _ hn ↦ p31t_threshold hn⟩

public theorem p31t_smallFlag_of_threshold {n : ℕ} (hn : p31tN0 ≤ n) :
    smallFlag74 n (p31Delta n) = 0 :=
  smallFlag74_eq_zero_iff.mpr (p31t_threshold hn)

public theorem p31t_smallFlag_zero : smallFlag74 0 (p31Delta 0) = 1 := by
  rw [p31Delta_zero]
  exact smallFlag74_delta_zero 0

public theorem p31t_smallFlag_one : smallFlag74 1 (p31Delta 1) = 1 := by
  have h : p31Delta 1 ≤ 1 := p31Delta_le_self 1
  have : 0 < Nat.clog 2 (1 + 2) := Nat.clog_pos (by norm_num) (by norm_num)
  rw [smallFlag74_eq_le, ite_eq_left_iff]
  omega

public theorem p31t_lt_two_pow_clog (n : ℕ) : n < 2 ^ Nat.clog 2 (n + 2) :=
  (by omega : n < n + 2).trans_le (Nat.le_pow_clog (by norm_num) _)

section mainPath
variable {n : ℕ} (h : smallFlag74 n (p31Delta n) = 0)
include h

public theorem p31t_main_clog_lt : 24 * Nat.clog 2 (n + 2) < p31Delta n :=
  smallFlag74_eq_zero_iff.mp h

public theorem p31t_main_clog_le : 24 * Nat.clog 2 (n + 2) ≤ p31Delta n :=
  (p31t_main_clog_lt h).le

public theorem p31t_main_delta_ge : 25 ≤ p31Delta n := by
  have := p31t_main_clog_lt h
  have : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  omega

public theorem p31t_main_n_gt_pow : 24 ^ 16 < n := by
  have d := p31t_main_delta_ge h
  have n1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [p31Delta_zero] at d; omega
    · exact h0
  have lt := p31Delta_pred_pow_lt n1
  have : 24 ^ 16 ≤ (p31Delta n - 1) ^ 16 := Nat.pow_le_pow_left (by omega) 16
  omega

public theorem p31t_main_two_le : 2 ≤ n := by
  have := p31t_main_n_gt_pow h
  have : (2 : ℕ) ≤ 24 ^ 16 := by norm_num
  omega

public theorem p31t_main_pos : 0 < n := by
  have := p31t_main_two_le h
  omega

public theorem p31t_main_sq_le : p31Delta n ^ 2 ≤ n := by
  have d := p31t_main_delta_ge h
  have lt := p31Delta_pred_pow_lt (by have := p31t_main_two_le h; omega : 1 ≤ n)
  obtain ⟨e, he⟩ : ∃ e, e = p31Delta n - 1 := ⟨_, rfl⟩
  have hΔ : p31Delta n = e + 1 := by omega
  rw [← he] at lt
  rw [hΔ]
  have e24 : 24 ≤ e := by omega
  have h3 : (e + 1) ^ 2 ≤ e ^ 3 := by nlinarith
  have h16 : e ^ 3 ≤ e ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

public theorem p31t_main_rho_eq : p31Rho n = p31Delta n ^ 2 :=
  min_eq_right (p31t_main_sq_le h)

public theorem p31t_main_rho_pos : 0 < p31Rho n :=
  p31Rho_pos (by have := p31t_main_two_le h; omega)

public theorem p31t_main_four_delta_succ_le : 4 * p31Delta n + 1 ≤ n := by
  have d25 := p31t_main_delta_ge h
  have sq := p31t_main_sq_le h
  have : 25 * p31Delta n ≤ p31Delta n ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right _ d25
  omega

public theorem p31t_main_sampler_pos_le : 0 < n ∧ 0 < p31Rho n ∧ p31Rho n ≤ n :=
  ⟨p31t_main_pos h, p31t_main_rho_pos h, p31Rho_le_self n⟩

end mainPath

public theorem p31t_bits_le_seg (n : ℕ) : (5 * p31Delta n + 1) * (73 * n) ≤ seg n := by
  have d := p31Delta_le_self n
  have q := quadratic_le_seg n
  have : (5 * p31Delta n + 1) * (73 * n) ≤ (5 * n + 1) * (73 * n) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

public theorem p31t_smallFlagProgram_spec_word {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2)))
    (dCell : Holds m dir74Delta (p31Delta n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small (smallFlag74 n (p31Delta n)) ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  have cells := delta74_cells_fit n
  have fit : 24 * Nat.clog 2 (n + 2) < 2 ^ wordWidth 96 n := by
    have lt : Nat.clog 2 (n + 2) < 2 ^ Nat.clog 2 (n + 2) := Nat.lt_two_pow_self
    have le : 2 ^ Nat.clog 2 (n + 2) ≤ seg n := by
      rw [seg_eq]
      exact Nat.le_self_pow (by norm_num) _
    have := segments_fit n
    omega
  have dFit : p31Delta n < 2 ^ wordWidth 96 n := by
    have := p31Delta_le_self n
    have := low_le_seg n
    have := seg_lt n
    omega
  exact smallFlag74Program_spec ctrl cells fit dFit lCell dCell

public theorem p31t_smallFlagProgram_spec_main {n C : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 2 ≤ 192) (hn : p31tN0 ≤ n)
    (lCell : Holds m dir74Clog (Nat.clog 2 (n + 2))) (dCell : Holds m dir74Delta (p31Delta n)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 0 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (p31t_smallFlagProgram_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨p31t_smallFlag_of_threshold hn ▸ h, f, hk⟩

public theorem p31t_smallFlagProgram_spec_zero {C : ℕ} {m : Mem (wordWidth 96 0)}
    (ctrl : C + 2 ≤ 192) (lCell : Holds m dir74Clog (Nat.clog 2 (0 + 2)))
    (dCell : Holds m dir74Delta (p31Delta 0)) :
    MemSpec (smallFlag74Program C) m fun k m' ↦
      Holds m' dir74Small 1 ∧ SmallFlag74Frame C m m' ∧ k = 17 := by
  refine MemSpec.mono (p31t_smallFlagProgram_spec_word ctrl lCell dCell) ?_
  rintro k m' ⟨h, f, hk⟩
  exact ⟨p31t_smallFlag_zero ▸ h, f, hk⟩

#print axioms p31t_threshold
#print axioms p31t_exists_threshold
#print axioms p31t_smallFlag_of_threshold
#print axioms p31t_smallFlag_zero
#print axioms p31t_smallFlag_one
#print axioms p31t_lt_two_pow_clog
#print axioms p31t_main_clog_lt
#print axioms p31t_main_clog_le
#print axioms p31t_main_delta_ge
#print axioms p31t_main_n_gt_pow
#print axioms p31t_main_two_le
#print axioms p31t_main_pos
#print axioms p31t_main_sq_le
#print axioms p31t_main_rho_eq
#print axioms p31t_main_rho_pos
#print axioms p31t_main_four_delta_succ_le
#print axioms p31t_main_sampler_pos_le
#print axioms p31t_bits_le_seg
#print axioms p31t_smallFlagProgram_spec_word
#print axioms p31t_smallFlagProgram_spec_main
#print axioms p31t_smallFlagProgram_spec_zero

end ImproveAudit
