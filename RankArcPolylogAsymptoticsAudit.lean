module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace BaselineAudit

open Filter

public theorem rankArcPolylog_eventually_le_exp (A B ε : ℝ) (k : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ u : ℝ in atTop,
      (A * (u + 1) ^ k) ^ (B * Real.sqrt (u + 1)) ≤ Real.exp (ε * u) := by
  let d := ε / (2 * ((k : ℝ) + 1) * B)
  have hd : 0 < d := by dsimp [d]; positivity
  have scale : ((k : ℝ) + 1) * B * d = ε / 2 := by
    dsimp [d]
    field_simp
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound hd)
  filter_upwards [eventually_ge_atTop T, eventually_ge_atTop A, eventually_ge_atTop (1 : ℝ)]
    with u hu hAu hu1
  have hx : 0 < u + 1 := by linarith
  have hlog : Real.log (u + 1) ≤ d * Real.sqrt (u + 1) := by
    have ht := hT (u + 1) (by linarith)
    simpa only [← Real.sqrt_eq_rpow, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ u + 1)),
      abs_of_nonneg (Real.sqrt_nonneg _)] using ht
  have hlogA : Real.log A ≤ Real.log (u + 1) := Real.log_le_log hA (by linarith)
  have hbase : Real.log (A * (u + 1) ^ k) ≤ ((k : ℝ) + 1) * Real.log (u + 1) := by
    rw [Real.log_mul hA.ne' (pow_ne_zero _ hx.ne'), Real.log_pow]
    linarith
  rw [Real.rpow_def_of_pos (mul_pos hA (pow_pos hx k)), Real.exp_le_exp]
  calc
    _ ≤ (((k : ℝ) + 1) * (d * Real.sqrt (u + 1))) * (B * Real.sqrt (u + 1)) := by
      gcongr
      exact hbase.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = (((k : ℝ) + 1) * B * d) * (Real.sqrt (u + 1)) ^ 2 := by ring
    _ = ε / 2 * (u + 1) := by rw [Real.sq_sqrt hx.le, scale]
    _ ≤ ε * u := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hu1)]

public theorem rankArcPolylog_eventually_le_size_rpow (A B ε : ℝ) (k : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (A * (Real.log ((n : ℝ) + 2) + 1) ^ k) ^
      (B * Real.sqrt (Real.log ((n : ℝ) + 2) + 1)) ≤ ((n : ℝ) + 2) ^ ε := by
  have shift : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have levels := (Real.tendsto_log_atTop.comp shift).eventually
    (rankArcPolylog_eventually_le_exp A B ε k hA hB hε)
  filter_upwards [levels] with n hn
  rw [Real.rpow_def_of_pos (by positivity : 0 < (n : ℝ) + 2), mul_comm (Real.log _)]
  exact hn

#print axioms rankArcPolylog_eventually_le_exp
#print axioms rankArcPolylog_eventually_le_size_rpow

end BaselineAudit
