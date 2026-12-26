module

public import RankArcCacheAsymptoticAudit

namespace BaselineAudit

@[expose] public def rankArcExplicitCap (N : ℕ) : ℕ :=
  2 ^ (16 * Nat.clog 2 (2 * N + 3) + 48)

private theorem growthFactor_two_pow_le (M : ℕ) :
    2 * rankArcGrowthFactor (2 ^ M) ≤ 16 * (M + 3) ^ 2 := by
  have clog : Nat.clog 2 (2 * 2 ^ M + 1) ≤ M + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr
      (by have four : 2 ^ (M + 2) = 4 * 2 ^ M := by ring
          have pos := Nat.two_pow_pos M
          omega)
  unfold rankArcGrowthFactor
  have sq : (Nat.clog 2 (2 * 2 ^ M + 1) + 1) ^ 2 ≤ (M + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc 2 * (8 * (Nat.clog 2 (2 * 2 ^ M + 1) + 1) ^ 2)
      = 16 * (Nat.clog 2 (2 * 2 ^ M + 1) + 1) ^ 2 := by ring
    _ ≤ 16 * (M + 3) ^ 2 := Nat.mul_le_mul_left 16 sq

private theorem capCheck_core (N lam s : ℕ) (hX : 2 * N + 3 ≤ 2 ^ lam)
    (hs : s * s ≤ lam) (hs' : lam < (s + 1) * (s + 1)) :
    20 * (N + 2) * (2 ^ (s + 1) * (s + 1 + 1) ^ 2 *
      (2 * rankArcGrowthFactor (2 ^ (16 * lam + 48))) ^ (s + 1)) ≤
      2 ^ (16 * lam + 48) := by

  have a : 20 * (N + 2) ≤ 2 ^ (lam + 4) := by
    have e : 2 ^ (lam + 4) = 16 * 2 ^ lam := by ring
    omega

  have sLt : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
  have b : (s + 1 + 1) ^ 2 ≤ 2 ^ (2 * s + 2) := by
    calc (s + 1 + 1) ^ 2 ≤ (2 ^ (s + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 2 ^ (2 * s + 2) := by rw [← pow_mul]; ring_nf

  have sLt' : s < 2 ^ s := Nat.lt_two_pow_self
  have base : 16 * lam + 48 + 3 ≤ 2 ^ (2 * s + 6) := by
    have sq : (s + 1) * (s + 1) ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul (by omega) (by omega)
    have e : 2 ^ (2 * s + 6) = 64 * (2 ^ s * 2 ^ s) := by ring
    omega
  have c : 2 * rankArcGrowthFactor (2 ^ (16 * lam + 48)) ≤ 2 ^ (4 * s + 16) := by
    refine (growthFactor_two_pow_le _).trans ?_
    calc 16 * (16 * lam + 48 + 3) ^ 2 ≤ 16 * (2 ^ (2 * s + 6)) ^ 2 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left base 2)
      _ = 2 ^ (4 * s + 16) := by rw [← pow_mul]; ring_nf
  have d : (2 * rankArcGrowthFactor (2 ^ (16 * lam + 48))) ^ (s + 1) ≤
      2 ^ ((4 * s + 16) * (s + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left c _

  have expo : lam + 4 + ((s + 1) + (2 * s + 2) + (4 * s + 16) * (s + 1)) ≤ 16 * lam + 48 := by
    nlinarith [hs, sq_nonneg ((s : ℤ) - 1)]
  calc 20 * (N + 2) * (2 ^ (s + 1) * (s + 1 + 1) ^ 2 *
        (2 * rankArcGrowthFactor (2 ^ (16 * lam + 48))) ^ (s + 1))
      ≤ 2 ^ (lam + 4) * (2 ^ (s + 1) * 2 ^ (2 * s + 2) * 2 ^ ((4 * s + 16) * (s + 1))) :=
        Nat.mul_le_mul a (Nat.mul_le_mul (Nat.mul_le_mul_left _ b) d)
    _ = 2 ^ (lam + 4 + ((s + 1) + (2 * s + 2) + (4 * s + 16) * (s + 1))) := by
        rw [← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ (16 * lam + 48) := Nat.pow_le_pow_right (by norm_num) expo

public theorem rankArcExplicitCap_capCheck (N : ℕ) :
    20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
      (rankArcHeightLimit (2 * N + 1) + 1) ^ 2 *
      (2 * rankArcGrowthFactor (rankArcExplicitCap N)) ^ rankArcHeightLimit (2 * N + 1)) ≤
      rankArcExplicitCap N := by
  have hL : rankArcHeightLimit (2 * N + 1) = Nat.sqrt (Nat.clog 2 (2 * N + 3)) + 1 := by
    unfold rankArcHeightLimit
    rw [show 2 * N + 1 + 2 = 2 * N + 3 by ring]
  have hX : 2 * N + 3 ≤ 2 ^ Nat.clog 2 (2 * N + 3) := Nat.le_pow_clog (by norm_num) _
  have hs := Nat.sqrt_le (Nat.clog 2 (2 * N + 3))
  have hs' := Nat.lt_succ_sqrt (Nat.clog 2 (2 * N + 3))
  unfold rankArcExplicitCap
  rw [hL]
  exact capCheck_core N _ _ hX hs hs'

public theorem canonicalRankArcCache_explicit_size {A : Type*} (records : Finset A)
    (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Set.Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1) :
    rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records) ≤
      rankArcExplicitCap records.card :=
  (canonicalRankArcCache_sizeBound records start stop center R lo hi positive sourcePositive
    full nonempty fits (rankArcExplicitCap_capCheck records.card)).trans
    (rankArcExplicitCap_capCheck records.card)

public theorem sixteen_rankArcExplicitCap_le {N n : ℕ} (hN : 2 * N ≤ n ^ 2 + 3 * n) :
    16 * rankArcExplicitCap N ≤ 2 ^ (16 * Nat.clog 2 (n ^ 2 + 3 * n + 3) + 52) := by
  have mono : Nat.clog 2 (2 * N + 3) ≤ Nat.clog 2 (n ^ 2 + 3 * n + 3) :=
    Nat.clog_mono_right 2 (by omega)
  unfold rankArcExplicitCap
  calc 16 * 2 ^ (16 * Nat.clog 2 (2 * N + 3) + 48)
      = 2 ^ (16 * Nat.clog 2 (2 * N + 3) + 52) := by ring
    _ ≤ 2 ^ (16 * Nat.clog 2 (n ^ 2 + 3 * n + 3) + 52) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)

public theorem canonicalRankArcCache_cells_le {A : Type*} (records : Finset A)
    (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Set.Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len n : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1)
    (count : 2 * records.card ≤ n ^ 2 + 3 * n) :
    16 * rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records) ≤
      2 ^ (16 * Nat.clog 2 (n ^ 2 + 3 * n + 3) + 52) :=
  (Nat.mul_le_mul_left 16 (canonicalRankArcCache_explicit_size records start stop center R lo hi
    positive sourcePositive full nonempty fits)).trans (sixteen_rankArcExplicitCap_le count)

#print axioms rankArcExplicitCap_capCheck
#print axioms canonicalRankArcCache_explicit_size
#print axioms sixteen_rankArcExplicitCap_le
#print axioms canonicalRankArcCache_cells_le

end BaselineAudit
