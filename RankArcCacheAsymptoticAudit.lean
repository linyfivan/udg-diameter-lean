module

public import RankArcCacheGrowthAudit
public import RankArcGrowthArithmeticAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def rankArcCacheTotalPieces {depth : ℕ}
    (cache : RankThresholdTree RankArcCacheNode depth) : ℕ :=
  ∑ i ∈ Finset.range (depth + 1), rankArcLayerSum RankArcCacheNode.pieceCount i cache

private theorem rankArcHeightLimit_mono : Monotone rankArcHeightLimit := by
  intro a b order
  exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.clog_mono_right 2
    (Nat.add_le_add_right order 2))) 1

private theorem rankArcSeed_le {n len fanout depth maxFanout maxDepth : ℕ}
    (size : len ≤ 2 * n + 1) (fanoutFits : fanout ≤ maxFanout) (depthFits : depth ≤ maxDepth)
    (pos : 1 ≤ maxFanout) :
    5 * (n * (1 + 2 * fanout * depth)) + 2 * len ≤
      20 * (n + 2) * maxFanout * (maxDepth + 1) := by
  have scaled := Nat.mul_le_mul (Nat.mul_le_mul_left 2 fanoutFits) depthFits
  have initial := Nat.add_le_add (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left n
    (Nat.add_le_add_left scaled 1))) (Nat.mul_le_mul_left 2 size)
  refine initial.trans ?_
  have atLeast := Nat.mul_le_mul_left n pos
  rw [Nat.mul_one] at atLeast
  rw [show 5 * (n * (1 + 2 * maxFanout * maxDepth)) + 2 * (2 * n + 1) =
    10 * (n * maxFanout * maxDepth) + 9 * n + 2 by ring,
    show 20 * (n + 2) * maxFanout * (maxDepth + 1) =
      20 * (n * maxFanout * maxDepth) + 20 * (n * maxFanout) + 40 * (maxFanout * maxDepth) +
        40 * maxFanout by ring]
  omega

public theorem canonicalRankArcCache_sizeBound {A : Type*} (records : Finset A)
    (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len cap : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1)
    (capCheck : 20 * (records.card + 2) * (2 ^ rankArcHeightLimit (2 * records.card + 1) *
      (rankArcHeightLimit (2 * records.card + 1) + 1)^2 *
      (2 * rankArcGrowthFactor cap)^rankArcHeightLimit (2 * records.card + 1)) ≤ cap) :
    let cache := buildRankArcCache start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records
    let L := rankArcHeightLimit (2 * records.card + 1)
    rankArcCacheTotalPieces cache ≤ 20 * (records.card + 2) *
      (2 ^ L * (L + 1)^2 * (2 * rankArcGrowthFactor cap)^L) := by
  let n := records.card
  let L := rankArcHeightLimit (2 * n + 1)
  let b := rankArcFanout len
  let d := rankArcDepth len
  let f := 2 * rankArcGrowthFactor cap
  let tree := canonicalRankLayout b d 0 len
  let cache := buildRankArcCache start stop center R lo hi tree records
  let seed := 5 * (n * (1 + 2 * b * d)) + 2 * len
  have bPos : 0 < b := (Nat.zero_lt_succ 0).trans (rankArcFanout_pos len)
  have fPos : 0 < f := by unfold f rankArcGrowthFactor; positivity
  have capacity : len ≤ b ^ d := rankArcParameters_fit len
  have layout := canonicalRankLayout_valid b d 0 len bPos nonempty capacity
  have branching := canonicalRankLayout_disjointFanout b d 0 len bPos nonempty capacity
  have dLe : d ≤ L := (rankArcDepth_le_heightLimit len).trans (rankArcHeightLimit_mono fits)
  have bLe : b ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (rankArcHeightLimit_mono fits)
  have sLe : seed ≤ 20 * (n + 2) * 2^L * (L + 1) :=
    rankArcSeed_le fits bLe dLe (Nat.pow_pos (by decide))
  have eq : tree.block.2 - tree.block.1 = len := by
    dsimp [tree]
    rw [canonicalRankLayout_block]
    simp
  let budget := 20 * (n + 2) * (2^L * (L + 1)^2 * f^L)
  have seedPower : seed * f^d ≤ 20 * (n + 2) * 2^L * (L + 1) * f^L :=
    Nat.mul_le_mul sLe (Nat.pow_le_pow_right fPos dLe)
  have scaled : (d+1) * (seed*f^d) ≤ budget := by
    apply (Nat.mul_le_mul (Nat.add_le_add_right dLe 1) seedPower).trans_eq
    dsimp [budget]
    ring
  have fitsCap : seed * f^d ≤ cap := by
    apply (Nat.le_mul_of_pos_left (seed * f^d) (Nat.succ_pos d)).trans
    exact scaled.trans capCheck
  have h := buildRankArcCache_cappedGrowth start stop center R lo hi positive
    tree layout branching records sourcePositive full cap (by rw [eq]; exact fitsCap)
  have each (level : ℕ) (inRange : level ∈ Finset.range (d + 1)) :
      rankArcLayerSum RankArcCacheNode.pieceCount level cache ≤ seed * f^d := by
    have bound : level ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp inRange)
    have le := h (d - level) (Nat.sub_le _ _)
    have cancel : d - (d - level) = level := by omega
    change rankArcLayerSum RankArcCacheNode.pieceCount (d - (d - level)) cache ≤
      (5 * (records.card * (1 + 2 * b * d)) + 2 * (tree.block.2 - tree.block.1)) * f ^ (d - level) at le
    rw [cancel, eq] at le
    exact le.trans (Nat.mul_le_mul_left seed (Nat.pow_le_pow_right fPos (Nat.sub_le _ _)))
  exact ((Finset.sum_le_sum each).trans_eq (by simp)).trans scaled

public theorem canonicalRankArcCache_eventually_size {A : Type*} (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (records : Finset A) (_ : records.card = n)
        (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ) (_ : lo < hi)
        (_ : ∀ r ∈ records, start r < stop r)
        (_ : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
        (len : ℕ) (_ : 0 < len) (_ : len ≤ 2 * n + 1),
        let cache := buildRankArcCache start stop center R lo hi
          (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records
        (rankArcCacheTotalPieces cache : ℝ) ≤ 20 * ((n : ℝ) + 2)^(1 + ε) := by
  filter_upwards [rankArcGrowthMultiplier_eventually_le_size_rpow 2 ε he,
    rankArcGrowthMultiplier_eventually_le_size_rpow 2 1 (by norm_num),
    Filter.eventually_ge_atTop (3 : ℕ)] with n outer capOne large
  intro records count start stop center R lo hi positive sourcePositive full len nonempty fits
  subst n
  let n := records.card
  let L := rankArcHeightLimit (2 * n + 1)
  let cap := (n + 2)^4
  let f := 2 * rankArcGrowthFactor cap
  let p := 2^L * (L + 1)^2 * f^L
  let x : ℝ := (n : ℝ) + 2
  have factorEq : f = 16 * (Nat.clog 2 (2 * (n + 2)^4 + 1) + 1)^2 := by
    unfold f rankArcGrowthFactor cap
    ring
  have two : (p : ℝ) ≤ x := by
    dsimp [p, x]
    rw [factorEq]
    simpa only [Real.rpow_one] using capOne
  have realP : (p : ℝ) ≤ x ^ ε := by
    dsimp [p, x]
    rw [factorEq]
    exact outer
  have five : 5 ≤ x := by dsimp [x, n]; exact_mod_cast (by omega : 5 ≤ records.card + 2)
  have xPos : 0 < x := (by norm_num : (0 : ℝ) < 5).trans_le five
  have twenty : 20 ≤ x ^ 2 := by nlinarith only [five, sq_nonneg (x - 5)]
  have capBound : 20 * (n + 2) * p ≤ cap := by
    have aux : 20 * x * (p : ℝ) ≤ x ^ 4 := by
      calc
        _ ≤ 20 * x * x := mul_le_mul_of_nonneg_left two (mul_nonneg (by norm_num) xPos.le)
        _ ≤ x ^ 2 * x * x := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right twenty xPos.le) xPos.le
        _ = _ := by ring
    dsimp [x] at aux
    unfold cap
    exact_mod_cast aux
  have h := canonicalRankArcCache_sizeBound records start stop center R lo hi positive
    sourcePositive full nonempty fits capBound
  change (rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi
    (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records) : ℝ) ≤ 20 * x^(1+ε)
  calc
    _ ≤ 20 * x * (p : ℝ) := by dsimp [x]; exact_mod_cast h
    _ ≤ 20 * x * x^ε := mul_le_mul_of_nonneg_left realP (mul_nonneg (by norm_num) xPos.le)
    _ = _ := by rw [Real.rpow_add xPos, Real.rpow_one, mul_assoc]

#print axioms canonicalRankArcCache_sizeBound
#print axioms canonicalRankArcCache_eventually_size

end BaselineAudit
