module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Ring

namespace BaselineAudit

public theorem rankArcGrowth_of_capped_step (mass : ℕ → ℕ)
    (height seed factor cap : ℕ) (positive : 0 < factor) (base : mass 0 ≤ seed)
    (fits : seed * (2 * factor) ^ height ≤ cap)
    (step : ∀ j < height, mass j ≤ cap → mass (j + 1) ≤ factor * (mass j + seed)) :
    ∀ j ≤ height, mass j ≤ seed * (2 * factor) ^ j := by
  have width : 0 < 2 * factor := Nat.mul_pos (by decide) positive
  intro j bound
  induction j with
  | zero => simpa using base
  | succ j ih =>
    have before : j < height := bound
    have prior := ih before.le
    have powers := Nat.pow_le_pow_right width before.le
    have capAt := (prior.trans (Nat.mul_le_mul_left seed powers)).trans fits
    have unit : 1 ≤ (2 * factor)^j := Nat.succ_le_of_lt (Nat.pow_pos width)
    have seedAt : seed ≤ seed * (2 * factor)^j := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left seed unit
    calc
      _ ≤ factor * (mass j + seed) := step j before capAt
      _ ≤ factor * (seed * (2 * factor)^j + seed * (2 * factor)^j) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add prior seedAt)
      _ = seed * (2 * factor)^(j+1) := by
        rw [pow_succ]
        ring

#print axioms rankArcGrowth_of_capped_step

end BaselineAudit
