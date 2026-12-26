module

public import RankArcParametersAudit
public import RankArcPolylogAsymptoticsAudit
public import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace BaselineAudit

open Filter

private theorem clog_le_log_size (n x k : ℕ) (hx : 1 ≤ x) (hpoly : x ≤ (n + 2) ^ k) :
    (Nat.clog 2 x : ℝ) ≤ 2 * k * Real.log ((n : ℝ) + 2) + 1 := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have logx := Real.log_nonneg hx'
  have logpoly : Real.log (x : ℝ) ≤ k * Real.log ((n : ℝ) + 2) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpoly
  rw [← Real.natCeil_logb_natCast]
  have ceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx')).le
  norm_num only [Nat.cast_ofNat] at *
  apply ceil.trans
  rw [Real.logb]
  have divle : Real.log (x : ℝ) / Real.log 2 ≤ 2 * Real.log (x : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    nlinarith [mul_nonneg logx (sub_nonneg.mpr lower)]
  linarith

public theorem rankArcHeightLimit_le_sqrt_log_size (n : ℕ) :
    (rankArcHeightLimit (2 * n + 1) : ℝ) ≤ 3 * Real.sqrt (Real.log ((n : ℝ) + 2) + 1) := by
  let u := Real.log ((n : ℝ) + 2)
  have hu : 0 ≤ u := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hclog := clog_le_log_size n (2 * n + 1 + 2) 2 (by omega) (by ring_nf; omega)
  have hc : (Nat.clog 2 (2 * n + 1 + 2) : ℝ) ≤ 4 * (u + 1) := by
    dsimp [u]
    norm_num at hclog
    linarith
  have ht := Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt hc)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num] at ht
  have one : 1 ≤ Real.sqrt (u + 1) := Real.one_le_sqrt.mpr (by linarith)
  change ((Nat.sqrt (Nat.clog 2 (2 * n + 1 + 2)) + 1 : ℕ) : ℝ) ≤ 3 * Real.sqrt (u + 1)
  push_cast
  linarith

private theorem merge_level_powers (L D p : ℕ) :
    2 ^ L * (L + 1) ^ p * (16 * (D + 1) ^ 2) ^ L ≤
      ((32 * 2 ^ p) * (D + 1) ^ 2) ^ L := by
  have front : (L + 1) ^ p ≤ (2 ^ p) ^ L := by
    rw [← pow_mul, Nat.mul_comm p L, pow_mul]
    exact Nat.pow_le_pow_left L.lt_two_pow_self p
  calc
    _ ≤ 2 ^ L * (2 ^ p) ^ L * (16 * (D + 1) ^ 2) ^ L :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ front)
    _ = ((2 * 2 ^ p) * (16 * (D + 1) ^ 2)) ^ L := by
      rw [mul_pow (2 * 2 ^ p) (16 * (D + 1) ^ 2), mul_pow 2 (2 ^ p)]
    _ = _ := congrArg (fun a : ℕ => a ^ L) (by ring)

public theorem rankArcGrowthMultiplier_eventually_le_size_rpow (p : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let L := rankArcHeightLimit (2 * n + 1)
      let D := Nat.clog 2 (2 * (n + 2) ^ 4 + 1)
      ((2 ^ L * (L + 1) ^ p * (16 * (D + 1) ^ 2) ^ L : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ ε := by
  let c : ℝ := 32 * 2 ^ p
  have cOne : 1 ≤ c := by
    have hp : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    dsimp [c]
    linarith
  filter_upwards [rankArcPolylog_eventually_le_size_rpow (c * 144) 3 ε 2 (by positivity) (by norm_num) hε]
    with n hn
  let L := rankArcHeightLimit (2 * n + 1)
  let D := Nat.clog 2 (2 * (n + 2) ^ 4 + 1)
  let u := Real.log ((n : ℝ) + 2)
  have hu : 0 ≤ u := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hd := clog_le_log_size n (2 * (n + 2) ^ 4 + 1) 6 (by omega) (by ring_nf; omega)
  have hd' : (D : ℝ) + 1 ≤ 12 * (u + 1) := by
    dsimp [D, u]
    norm_num at hd
    linarith
  have base : c * ((D : ℝ) + 1) ^ 2 ≤ (c * 144) * (u + 1) ^ 2 := by
    calc
      _ ≤ c * (12 * (u + 1)) ^ 2 := by gcongr
      _ = _ := by ring
  have one : 1 ≤ (c * 144) * (u + 1) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith))
  change ((2 ^ L * (L + 1) ^ p * (16 * (D + 1) ^ 2) ^ L : ℕ) : ℝ) ≤ _
  calc
    _ ≤ (((32 * 2 ^ p) * (D + 1) ^ 2 : ℕ) : ℝ) ^ L := by exact_mod_cast merge_level_powers L D p
    _ ≤ ((c * 144) * (u + 1) ^ 2) ^ L := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) base L
    _ = ((c * 144) * (u + 1) ^ 2) ^ (L : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ ((c * 144) * (u + 1) ^ 2) ^ (3 * Real.sqrt (u + 1)) :=
      Real.rpow_le_rpow_of_exponent_le one (rankArcHeightLimit_le_sqrt_log_size n)
    _ ≤ _ := hn

#print axioms rankArcHeightLimit_le_sqrt_log_size
#print axioms rankArcGrowthMultiplier_eventually_le_size_rpow

end BaselineAudit
