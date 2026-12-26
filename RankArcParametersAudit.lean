module

public import CanonicalRankLayoutAudit
public import Mathlib.Data.Nat.Sqrt

namespace BaselineAudit

@[expose] public def rankArcHeightLimit (n : ℕ) : ℕ :=
  Nat.sqrt (Nat.clog 2 (n + 2)) + 1

@[expose] public def rankArcFanout (n : ℕ) : ℕ :=
  2 ^ rankArcHeightLimit n

@[expose] public def rankArcDepth (n : ℕ) : ℕ :=
  Nat.clog (rankArcFanout n) n

public theorem rankArcFanout_pos (n : ℕ) : 1 < rankArcFanout n := by
  unfold rankArcFanout rankArcHeightLimit
  have le : (2 : ℕ)^1 ≤ 2 ^ (Nat.sqrt (Nat.clog 2 (n + 2)) + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_pos _)
  exact (by decide : 1 < (2 : ℕ)^1).trans_le le

public theorem rankArcDepth_le_heightLimit (n : ℕ) : rankArcDepth n ≤ rankArcHeightLimit n := by
  have fit : n ≤ 2 ^ Nat.clog 2 (n + 2) :=
    (by omega : n ≤ n + 2).trans (Nat.le_pow_clog (by decide) _)
  have large : Nat.clog 2 (n + 2) ≤ rankArcHeightLimit n ^ 2 :=
    (Nat.sqrt_lt'.mp (Nat.lt_succ_self _)).le
  apply (Nat.clog_le_iff_le_pow (rankArcFanout_pos n)).mpr
  calc
    _ ≤ (2 : ℕ) ^ Nat.clog 2 (n + 2) := fit
    _ ≤ (2 : ℕ) ^ rankArcHeightLimit n ^ 2 := Nat.pow_le_pow_right (by decide) large
    _ = rankArcFanout n ^ rankArcHeightLimit n := by rw [rankArcFanout, ← pow_mul, pow_two]

public theorem rankArcParameters_fit (n : ℕ) :
    n ≤ rankArcFanout n ^ rankArcDepth n :=
  Nat.le_pow_clog (rankArcFanout_pos n) n

#print axioms rankArcFanout_pos
#print axioms rankArcDepth_le_heightLimit
#print axioms rankArcParameters_fit

end BaselineAudit
