module

public import RankArcCacheAsymptoticAudit

namespace BaselineAudit

open Filter Set

set_option maxHeartbeats 600000 in

public theorem canonicalRankArcQueryCost_eventually_le {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (records : Finset A) (_ : records.card = n)
        (start stop : A → ℕ) (center : A → ℝ × ℝ) (R left right : ℝ) (_ : left < right)
        (_ : ∀ r ∈ records, start r < stop r)
        (_ : ∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2)
        (length : ℕ) (_ : 0 < length) (_ : length ≤ 2 * n + 1),
        let cache := buildRankArcCache start stop center R left right
          (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) records
        (((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
          (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) ≤
            232 * ((n : ℝ) + 2) ^ ε := by
  filter_upwards [canonicalRankArcCache_eventually_size (A := A) 1 (by norm_num),
    rankArcGrowthMultiplier_eventually_le_size_rpow 1 ε hε,
    Filter.eventually_ge_atTop (3 : ℕ)] with n size growth large
  intro records count start stop center R left right positive intervals full length nonempty lenFits cache
  let N := n + 2
  let L := rankArcHeightLimit (2 * n + 1)
  let D := Nat.clog 2 (2 * N ^ 4 + 1)
  let power := (16 * (D + 1) ^ 2) ^ L
  let multiplier := 2 ^ L * (L + 1) * power
  have polynomial : (rankArcCacheTotalPieces cache : ℝ) ≤ 20 * ((n : ℝ) + 2) ^ (2 : ℕ) := by
    have estimate := size records count start stop center R left right positive intervals full length nonempty lenFits
    simpa only [show (1 + 1 : ℝ) = 2 by norm_num, Real.rpow_two] using estimate
  have polynomialNat : rankArcCacheTotalPieces cache ≤ 20 * N ^ 2 := by
    dsimp only [N]
    exact_mod_cast polynomial
  have Nlarge : 5 ≤ N := by dsimp [N]; omega
  have square : 20 ≤ N ^ 2 := by
    have bound : 5 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left Nlarge 2
    omega
  have quartic : rankArcCacheTotalPieces cache ≤ N ^ 4 := by
    refine polynomialNat.trans ?_
    calc
      _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) square
      _ = N ^ 4 := by rw [← pow_add]
  have digits : Nat.clog 2 (rankArcCacheTotalPieces cache + 1) ≤ D :=
    Nat.clog_mono_right 2 (show rankArcCacheTotalPieces cache + 1 ≤ 2 * N ^ 4 + 1 by omega)
  have height : rankArcHeightLimit length ≤ L :=
    Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.clog_mono_right 2 (Nat.add_le_add_right lenFits 2))) 1
  have fanout : rankArcFanout length ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) height
  have depth : rankArcDepth length ≤ L := (rankArcDepth_le_heightLimit _).trans height
  have twoPositive : 1 ≤ (2 : ℕ) ^ L := Nat.one_le_pow L 2 (by decide)
  have visits : 1 + 2 * rankArcFanout length * rankArcDepth length ≤ 2 * (2 ^ L * (L + 1)) := by
    have scaled : 2 * rankArcFanout length * rankArcDepth length ≤ 2 * (2 ^ L * L) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul fanout depth)
    rw [show 2 * (2 ^ L * (L + 1)) = 2 * (2 ^ L * L) + 2 * 2 ^ L by ring]
    omega
  have Lpos : 1 ≤ L := by dsimp [L, rankArcHeightLimit]; omega
  have powerBound : D + 1 ≤ power := by
    have base : D + 1 ≤ 16 * (D + 1) ^ 2 := by
      calc
        D + 1 ≤ (D + 1) ^ 2 := Nat.le_self_pow (by decide) _
        _ ≤ _ := by simpa only [Nat.one_mul] using
          Nat.mul_le_mul_right ((D + 1) ^ 2) (by decide : 1 ≤ 16)
    have exp : (16 * (D + 1) ^ 2) ^ 1 ≤ power :=
      Nat.pow_le_pow_right (by positivity) Lpos
    exact base.trans (by simpa only [pow_one] using exp)
  have costUnit : 13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115 ≤
      115 * (D + 1) := by omega
  have multiplierPositive : 1 ≤ multiplier := by
    have ph : 0 < power := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos L) (Nat.succ_pos _)) ph
  have arithmetic :
      (13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
        (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 ≤ 232 * multiplier := by
    calc
      _ ≤ (115 * (D + 1)) * (2 * (2 ^ L * (L + 1))) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul costUnit visits) 2
      _ ≤ (115 * power) * (2 * (2 ^ L * (L + 1))) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 115 powerBound)) 2
      _ = 230 * multiplier + 2 := by dsimp [multiplier]; ring
      _ ≤ _ := by omega
  have multiplierReal : (multiplier : ℝ) ≤ ((n : ℝ) + 2) ^ ε := by
    simpa only [multiplier, power, D, L, N, pow_one] using growth
  have coerced : (((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) ≤
      232 * (multiplier : ℝ) := by exact_mod_cast arithmetic
  exact coerced.trans (mul_le_mul_of_nonneg_left multiplierReal (by norm_num))

#print axioms canonicalRankArcQueryCost_eventually_le

end BaselineAudit
