module

public import RankArcCanonicalQueryBoundAudit
public import BinaryRankReportRunsAudit
public import Mathlib.Analysis.SpecificLimits.Normed

namespace BaselineAudit

open UDG.Ram Filter Set

private theorem uniform_of_eventually {P : ℕ → ℝ → Prop} (g : ℕ → ℝ)
    (gpos : ∀ N, 0 < g N) (mono : ∀ N a b, a ≤ b → P N a → P N b)
    (each : ∀ N, ∃ b, P N b) (A : ℝ) (ev : ∀ᶠ N in atTop, P N (A * g N)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, P N (C * g N) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ev
  choose b hb using each
  let C : ℝ := max A 1 + ∑ i ∈ Finset.range N₀, |b i| / g i
  have sumNonneg : 0 ≤ ∑ i ∈ Finset.range N₀, |b i| / g i :=
    Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (gpos i).le
  have Cge : max A 1 ≤ C := le_add_of_nonneg_right sumNonneg
  refine ⟨C, (by norm_num : (0 : ℝ) < 1).trans_le ((le_max_right A 1).trans Cge), fun N => ?_⟩
  by_cases large : N₀ ≤ N
  · exact mono N _ _ (mul_le_mul_of_nonneg_right ((le_max_left A 1).trans Cge) (gpos N).le)
      (hN₀ N large)
  · have mem : N ∈ Finset.range N₀ := Finset.mem_range.2 (by omega)
    have single : |b N| / g N ≤ C := by
      have := Finset.single_le_sum (f := fun i => |b i| / g i)
        (fun i _ => div_nonneg (abs_nonneg _) (gpos i).le) mem
      have one : (0 : ℝ) ≤ max A 1 := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right A 1)
      dsimp only [C]
      linarith
    apply mono N (b N) _ _ (hb N)
    calc b N ≤ |b N| := le_abs_self _
      _ = |b N| / g N * g N := by field_simp [(gpos N).ne']
      _ ≤ C * g N := mul_le_mul_of_nonneg_right single (gpos N).le

private theorem exists_two_pow_ge (K L : ℕ) : ∃ M : ℕ, K * (16 * (M + 3) ^ 2) ^ L ≤ 2 ^ M := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt (2 * L) (by norm_num : (1 : ℝ) < 2)
  have small : ∀ᶠ M : ℕ in atTop,
      (M : ℝ) ^ (2 * L) / 2 ^ M < 1 / ((K : ℝ) * 64 ^ L + 1) :=
    lim.eventually (gt_mem_nhds (by positivity))
  obtain ⟨M, hM, h3⟩ := (small.and (eventually_ge_atTop 3)).exists
  refine ⟨M, ?_⟩
  have hM' : (M : ℝ) ^ (2 * L) * ((K : ℝ) * 64 ^ L + 1) < 2 ^ M := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hM
    linarith
  have three : (3 : ℝ) ≤ M := by exact_mod_cast h3
  have key : (K : ℝ) * (16 * ((M : ℝ) + 3) ^ 2) ^ L ≤
      (M : ℝ) ^ (2 * L) * ((K : ℝ) * 64 ^ L + 1) := by
    have sq : 16 * (2 * (M : ℝ)) ^ 2 = 64 * (M : ℝ) ^ 2 := by ring
    calc (K : ℝ) * (16 * ((M : ℝ) + 3) ^ 2) ^ L ≤ (K : ℝ) * (16 * (2 * (M : ℝ)) ^ 2) ^ L := by
          gcongr
          linarith
      _ = (M : ℝ) ^ (2 * L) * ((K : ℝ) * 64 ^ L) := by
          rw [sq, mul_pow, ← pow_mul]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have real := key.trans hM'.le
  exact_mod_cast real

private theorem exists_rankArcCap (N : ℕ) : ∃ cap : ℕ,
    20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
      (rankArcHeightLimit (2 * N + 1) + 1) ^ 2 *
      (2 * rankArcGrowthFactor cap) ^ rankArcHeightLimit (2 * N + 1)) ≤ cap := by
  obtain ⟨M, hM⟩ := exists_two_pow_ge (20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
    (rankArcHeightLimit (2 * N + 1) + 1) ^ 2)) (rankArcHeightLimit (2 * N + 1))
  refine ⟨2 ^ M, ?_⟩
  have clog : Nat.clog 2 (2 * 2 ^ M + 1) ≤ M + 2 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr
      (by have four : 2 ^ (M + 2) = 4 * 2 ^ M := by ring
          have pos := Nat.two_pow_pos M
          omega)
  have factor : 2 * rankArcGrowthFactor (2 ^ M) ≤ 16 * (M + 3) ^ 2 := by
    unfold rankArcGrowthFactor
    have sq : (Nat.clog 2 (2 * 2 ^ M + 1) + 1) ^ 2 ≤ (M + 3) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    calc 2 * (8 * (Nat.clog 2 (2 * 2 ^ M + 1) + 1) ^ 2)
        = 16 * (Nat.clog 2 (2 * 2 ^ M + 1) + 1) ^ 2 := by ring
      _ ≤ 16 * (M + 3) ^ 2 := Nat.mul_le_mul_left 16 sq
  calc _ = 20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
        (rankArcHeightLimit (2 * N + 1) + 1) ^ 2) *
        (2 * rankArcGrowthFactor (2 ^ M)) ^ rankArcHeightLimit (2 * N + 1) := by ring
    _ ≤ 20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
        (rankArcHeightLimit (2 * N + 1) + 1) ^ 2) *
        (16 * (M + 3) ^ 2) ^ rankArcHeightLimit (2 * N + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left factor _)
    _ ≤ 2 ^ M := hM

private def SizeBoundAt (A : Type*) (N : ℕ) (b : ℝ) : Prop :=
  ∀ (records : Finset A), records.card = N →
    ∀ (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ), lo < hi →
      (∀ r ∈ records, start r < stop r) →
      (∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) →
      ∀ len : ℕ, 0 < len → len ≤ 2 * N + 1 →
        (rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi
          (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records) : ℝ) ≤ b

private def VisitBoundAt (A : Type*) (N : ℕ) (b : ℝ) : Prop :=
  ∀ (records : Finset A), records.card = N →
    ∀ (start stop : A → ℕ) (center : A → ℝ × ℝ) (R left right : ℝ), left < right →
      (∀ r ∈ records, start r < stop r) →
      (∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) →
      ∀ length : ℕ, 0 < length → length ≤ 2 * N + 1 →
        (((13 * Nat.clog 2 (rankArcCacheTotalPieces (buildRankArcCache start stop center R left right
          (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) records) + 1) + 115) *
          (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) ≤ b

private theorem sizeBoundAt_exists {A : Type*} (N : ℕ) : ∃ b : ℕ, SizeBoundAt A N b := by
  obtain ⟨cap, hcap⟩ := exists_rankArcCap N
  refine ⟨20 * (N + 2) * (2 ^ rankArcHeightLimit (2 * N + 1) *
      (rankArcHeightLimit (2 * N + 1) + 1) ^ 2 *
      (2 * rankArcGrowthFactor cap) ^ rankArcHeightLimit (2 * N + 1)), ?_⟩
  intro records count start stop center R lo hi positive intervals full len nonempty fits
  subst count
  exact_mod_cast canonicalRankArcCache_sizeBound records start stop center R lo hi positive
    intervals full nonempty fits hcap

private theorem heightLimit_mono : Monotone rankArcHeightLimit := by
  intro a b order
  exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (Nat.clog_mono_right 2
    (Nat.add_le_add_right order 2))) 1

private theorem visitBoundAt_exists {A : Type*} (N : ℕ) : ∃ b : ℝ, VisitBoundAt A N b := by
  obtain ⟨B, hB⟩ := sizeBoundAt_exists (A := A) N
  refine ⟨(((13 * Nat.clog 2 (B + 1) + 115) *
    (1 + 2 * 2 ^ rankArcHeightLimit (2 * N + 1) * rankArcHeightLimit (2 * N + 1)) + 2 : ℕ) : ℝ), ?_⟩
  intro records count start stop center R left right positive intervals full length nonempty fits
  have size := Nat.cast_le.mp
    (hB records count start stop center R left right positive intervals full length nonempty fits)
  have height : rankArcHeightLimit length ≤ rankArcHeightLimit (2 * N + 1) := heightLimit_mono fits
  have fanout : rankArcFanout length ≤ 2 ^ rankArcHeightLimit (2 * N + 1) :=
    Nat.pow_le_pow_right (by decide) height
  have depth : rankArcDepth length ≤ rankArcHeightLimit (2 * N + 1) :=
    (rankArcDepth_le_heightLimit _).trans height
  have digits := Nat.clog_mono_right 2 (Nat.add_le_add_right size 1)
  exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left 13 digits) 115)
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 fanout) depth) 1)) 2

private theorem sizeBound_uniform {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, SizeBoundAt A N (C * ((N : ℝ) + 2) ^ (1 + ε)) := by
  refine uniform_of_eventually (P := SizeBoundAt A) (fun N => ((N : ℝ) + 2) ^ (1 + ε))
    (fun N => by positivity) ?_ ?_ 20 ?_
  · intro N a b hab h records count start stop center R lo hi positive intervals full len nonempty fits
    exact (h records count start stop center R lo hi positive intervals full len nonempty fits).trans hab
  · intro N
    obtain ⟨b, hb⟩ := sizeBoundAt_exists (A := A) N
    exact ⟨b, hb⟩
  · filter_upwards [canonicalRankArcCache_eventually_size (A := A) ε hε] with N h
    intro records count start stop center R lo hi positive intervals full len nonempty fits
    exact h records count start stop center R lo hi positive intervals full len nonempty fits

private theorem visitBound_uniform {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N, VisitBoundAt A N (C * ((N : ℝ) + 2) ^ ε) := by
  refine uniform_of_eventually (P := VisitBoundAt A) (fun N => ((N : ℝ) + 2) ^ ε)
    (fun N => by positivity) ?_ visitBoundAt_exists 232 ?_
  · intro N a b hab h records count start stop center R lo hi positive intervals full len nonempty fits
    exact (h records count start stop center R lo hi positive intervals full len nonempty fits).trans hab
  · filter_upwards [canonicalRankArcQueryCost_eventually_le (A := A) ε hε] with N h
    intro records count start stop center R lo hi positive intervals full len nonempty fits
    exact h records count start stop center R lo hi positive intervals full len nonempty fits

private theorem shifted_rpow_le {n N : ℕ} (hn : 1 ≤ n) (hN : N ≤ 3 * n ^ 2) {δ : ℝ}
    (hδ : 0 ≤ δ) : ((N : ℝ) + 2) ^ δ ≤ 5 ^ δ * (n : ℝ) ^ (2 * δ) := by
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have cube : (N : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by exact_mod_cast hN
  have base : (N : ℝ) + 2 ≤ 5 * (n : ℝ) ^ 2 := by nlinarith
  calc ((N : ℝ) + 2) ^ δ ≤ (5 * (n : ℝ) ^ 2) ^ δ := Real.rpow_le_rpow (by positivity) base hδ
    _ = 5 ^ δ * (n : ℝ) ^ (2 * δ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num

private theorem clog_le_two_log (x : ℕ) (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ 2 * Real.log x + 1 := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have logx := Real.log_nonneg hx'
  rw [← Real.natCeil_logb_natCast]
  have ceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx')).le
  norm_num only [Nat.cast_ofNat] at *
  apply ceil.trans
  rw [Real.logb]
  have divle : Real.log (x : ℝ) / Real.log 2 ≤ 2 * Real.log (x : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    nlinarith [mul_nonneg logx (sub_nonneg.mpr lower)]
  linarith

public theorem clog_six_sq_le_rpow (η : ℝ) (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 (6 * n ^ 2 + 1) : ℝ) ≤ (2 * 7 ^ η / η + 1) * (n : ℝ) ^ (2 * η) := by
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have m7 : ((6 * n ^ 2 + 1 : ℕ) : ℝ) ≤ 7 * (n : ℝ) ^ 2 := by push_cast; nlinarith
  have logBound := Real.log_le_rpow_div (x := ((6 * n ^ 2 + 1 : ℕ) : ℝ)) (by positivity) hη
  have pw : ((6 * n ^ 2 + 1 : ℕ) : ℝ) ^ η ≤ 7 ^ η * (n : ℝ) ^ (2 * η) := by
    calc _ ≤ (7 * (n : ℝ) ^ 2) ^ η := Real.rpow_le_rpow (by positivity) m7 hη.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        norm_num
  have npow : 1 ≤ (n : ℝ) ^ (2 * η) := Real.one_le_rpow one (by positivity)
  have c := clog_le_two_log (6 * n ^ 2 + 1) (by omega)
  have logLe : Real.log ((6 * n ^ 2 + 1 : ℕ) : ℝ) ≤ 7 ^ η * (n : ℝ) ^ (2 * η) / η :=
    logBound.trans (div_le_div_of_nonneg_right pw hη.le)
  calc (Nat.clog 2 (6 * n ^ 2 + 1) : ℝ) ≤ 2 * Real.log ((6 * n ^ 2 + 1 : ℕ) : ℝ) + 1 := c
    _ ≤ 2 * (7 ^ η * (n : ℝ) ^ (2 * η) / η) + (n : ℝ) ^ (2 * η) :=
      add_le_add (mul_le_mul_of_nonneg_left logLe (by norm_num)) npow
    _ = _ := by ring

public theorem canonicalRankArcCache_linear_size {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (records : Finset A), records.card ≤ 3 * n ^ 2 →
      ∀ (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ), lo < hi →
      (∀ r ∈ records, start r < stop r) →
      (∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) →
      ∀ len : ℕ, 0 < len → len ≤ 2 * records.card + 1 →
        (rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi
          (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records) : ℝ) ≤
          C * (n : ℝ) ^ ε * ((records.card : ℝ) + 1) := by
  obtain ⟨C, Cpos, h⟩ := sizeBound_uniform (A := A) (ε / 2) (by positivity)
  refine ⟨2 * C * 5 ^ (ε / 2), by positivity, ?_⟩
  intro n hn records hN start stop center R lo hi positive intervals full len nonempty fits
  have bound := h records.card records rfl start stop center R lo hi positive intervals full
    len nonempty fits
  have x2 : (0 : ℝ) < (records.card : ℝ) + 2 := by positivity
  have split : ((records.card : ℝ) + 2) ^ (1 + ε / 2) =
      ((records.card : ℝ) + 2) * ((records.card : ℝ) + 2) ^ (ε / 2) := by
    rw [Real.rpow_add x2, Real.rpow_one]
  have power := shifted_rpow_le hn hN (δ := ε / 2) (by positivity)
  rw [show 2 * (ε / 2) = ε by ring] at power
  have lin : (records.card : ℝ) + 2 ≤ 2 * ((records.card : ℝ) + 1) := by
    linarith [(Nat.cast_nonneg records.card : (0 : ℝ) ≤ records.card)]
  calc _ ≤ C * ((records.card : ℝ) + 2) ^ (1 + ε / 2) := bound
    _ = C * (((records.card : ℝ) + 2) * ((records.card : ℝ) + 2) ^ (ε / 2)) := by rw [split]
    _ ≤ C * ((2 * ((records.card : ℝ) + 1)) * (5 ^ (ε / 2) * (n : ℝ) ^ ε)) := by gcongr
    _ = _ := by ring

public theorem canonicalRankArcQueryCost_linear {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (records : Finset A), records.card ≤ 3 * n ^ 2 →
      ∀ (start stop : A → ℕ) (center : A → ℝ × ℝ) (R left right : ℝ), left < right →
      (∀ r ∈ records, start r < stop r) →
      (∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) →
      ∀ length : ℕ, 0 < length → length ≤ 2 * records.card + 1 →
        (((13 * Nat.clog 2 (rankArcCacheTotalPieces (buildRankArcCache start stop center R left right
          (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) records) + 1) + 115) *
          (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, Cpos, h⟩ := visitBound_uniform (A := A) (ε / 2) (by positivity)
  refine ⟨C * 5 ^ (ε / 2), by positivity, ?_⟩
  intro n hn records hN start stop center R left right positive intervals full length nonempty fits
  have bound := h records.card records rfl start stop center R left right positive intervals full
    length nonempty fits
  have power := shifted_rpow_le hn hN (δ := ε / 2) (by positivity)
  rw [show 2 * (ε / 2) = ε by ring] at power
  calc _ ≤ C * ((records.card : ℝ) + 2) ^ (ε / 2) := bound
    _ ≤ C * (5 ^ (ε / 2) * (n : ℝ) ^ ε) := by gcongr
    _ = _ := by ring

public theorem queryCanonicalRankArcRange_linear_steps {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (slots : RankArcQuerySlots) (n : ℕ), 1 ≤ n → ∀ (records : Finset A),
        records.card ≤ 3 * n ^ 2 →
        ∀ (start stop : A → ℕ) (center : A → ℝ × ℝ) (R left right : ℝ), left < right →
        (∀ r ∈ records, start r < stop r) →
        (∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) →
        ∀ (length : ℕ), 0 < length → length ≤ 2 * records.card + 1 →
        let fanout := rankArcFanout length
        let depth := rankArcDepth length
        let cache := buildRankArcCache start stop center R left right
          (canonicalRankLayout fanout depth 0 length) records
        ∀ (w maxFrames rootAddress lo hi : ℕ) (x y : ℝ) (σ : Store w)
          (tape : BitTape) (cursor : ℕ) (avoid : Bool),
          RankArcQuerySpace w slots maxFrames →
          RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory →
          x ∈ Icc left right →
          σ.reg 4 = some (.word (BitVec.ofNat w rootAddress)) →
          1 + 2 * fanout * depth ≤ maxFrames →
          RankArcPackedTreeMemory (slots.mutable maxFrames) σ.memory rootAddress cache →
          ∃ (steps : ℕ) (out : Store w),
            Exec tape (queryRankArcRange slots avoid) σ cursor steps (.normal out cursor) ∧
            Steps (machineStep (queryRankArcRange slots avoid).toProgram)
              tape (σ.at 0) cursor steps (out.at (queryRankArcRange slots avoid).size) cursor ∧
            RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
            out.reg 6 = some (comparisonWord w (cachedRankArcRangeCheck avoid R x lo hi y cache ⊤)) ∧
            (steps : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨C, Cpos, cost⟩ := canonicalRankArcQueryCost_linear (A := A) ε hε
  refine ⟨C, Cpos, ?_⟩
  intro slots n hn records hN start stop center R left right positive intervals full length nonempty
    fits fanout depth cache w maxFrames rootAddress lo hi x y σ tape cursor avoid space metaData point
    root scratch packed
  obtain ⟨steps, out, exec, run, written, result, bounded⟩ :=
    queryCanonicalRankArcRange_steps (tape := tape) (cursor := cursor) avoid start stop center records
      (rankArcFanout_pos length).pos nonempty (rankArcParameters_fit length) space
      metaData positive point full root scratch packed
  have realBound : (steps : ℝ) ≤ (((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
      (1 + 2 * fanout * depth) + 2 : ℕ) : ℝ) := by exact_mod_cast bounded
  exact ⟨steps, out, exec, run, written, result, realBound.trans
    (cost n hn records hN start stop center R left right positive intervals full length nonempty fits)⟩

private theorem report_arith {Q h r a Cq Ch : ℝ} (ha : 1 ≤ a) (hQ0 : 0 ≤ Q) (hQ : Q ≤ Cq * a)
    (h0 : 0 ≤ h) (hh : h ≤ Ch * a) (hr : 0 ≤ r) :
    (2 * Q + 91) * (2 * (1 + 4 * h * r) + 1) + 35 ≤
      ((2 * Cq + 91) * (3 + 8 * Ch) + 35) * (a * a) * (r + 1) := by
  have a0 : 0 ≤ a := by linarith
  have Ch0 : 0 ≤ Ch * a := h0.trans hh
  have f1 : 2 * Q + 91 ≤ (2 * Cq + 91) * a := by nlinarith
  have hr1 : 1 ≤ a * (r + 1) := by nlinarith
  have f2 : 2 * (1 + 4 * h * r) + 1 ≤ (3 + 8 * Ch) * a * (r + 1) := by
    have hr' : h * r ≤ Ch * a * r := mul_le_mul_of_nonneg_right hh hr
    have hr'' : Ch * a * r ≤ Ch * a * (r + 1) := mul_le_mul_of_nonneg_left (by linarith) Ch0
    nlinarith
  have prod := mul_le_mul f1 f2 (by nlinarith) (by nlinarith)
  have extra : (35 : ℝ) ≤ 35 * (a * a) * (r + 1) := by nlinarith
  nlinarith

public theorem canonicalReportRuns_linear_steps {A : Type*} (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w length rootAddress lo hi dest outBaseSlot destSlot n : ℕ}
        {L : BinaryReportLayout} {R left right x y : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
        (start stop : A → ℕ) (center : A → ℝ × ℝ) (records : Finset A),
        1 ≤ n → records.card ≤ 3 * n ^ 2 →
        (∀ r ∈ records, start r < stop r) →
        0 < length → length ≤ 2 * records.card + 1 →
        L.height ≤ Nat.clog 2 (6 * n ^ 2 + 1) →
        BinaryReportSpace w L →
        left < right → x ∈ Icc left right →
        (∀ r ∈ records, ∀ a ∈ Icc left right, 0 ≤ R - (a - (center r).1)^2) →
        1 + 2 * rankArcFanout length * rankArcDepth length ≤ L.maxFrames →
        hi ≤ length → lo < hi →
        hi - lo ≤ 2 ^ L.height → hi - lo ≤ L.outCap →
        dest + 3 * L.outCap < 2 ^ w →
        (L.outBase + 3 * L.outCap ≤ dest ∨ dest + 3 * L.outCap ≤ L.outBase) →
        hi < 2 ^ w → L.height < 2 ^ w →
        σ.reg 1 = some (.word (BitVec.ofNat w lo)) →
        σ.reg 2 = some (.word (BitVec.ofNat w hi)) →
        σ.reg 3 = some (.word (BitVec.ofNat w L.height)) →
        σ.reg 4 = some (.word (BitVec.ofNat w L.outBase)) →
        σ.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)) →
        σ.memory (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress)) →
        σ.memory (BitVec.ofNat w L.query.radius) = some (.real R) →
        σ.memory (BitVec.ofNat w L.query.queryX) = some (.real x) →
        σ.memory (BitVec.ofNat w L.query.queryY) = some (.real y) →
        outBaseSlot < 2 ^ w → destSlot < 2 ^ w →
        outBaseSlot ∉ L.writes → destSlot ∉ L.writes →
        σ.memory (BitVec.ofNat w outBaseSlot) = some (.word (BitVec.ofNat w L.outBase)) →
        σ.memory (BitVec.ofNat w destSlot) = some (.word (BitVec.ofNat w dest)) →
        RankArcPackedTreeMemory L.writes σ.memory rootAddress
          (buildRankArcCache start stop center R left right
            (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) records) →
        let cache := buildRankArcCache start stop center R left right
          (canonicalRankLayout (rankArcFanout length) (rankArcDepth length) 0 length) records
        let runs := coalesceRuns (binaryRankReport (cachedRankArcClassifier R x y cache) L.height lo hi).1
        let program := binaryReportRunsProgram L outBaseSlot destSlot
        ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
          Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
          RunPairWords out.memory dest runs ∧
          out.reg 2 = some (.word (BitVec.ofNat w (dest + 3 * runs.length))) ∧
          RankArcMemoryPreserved (L.writes ∪ Ico dest (dest + 3 * L.outCap)) σ.memory out.memory ∧
          (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
          (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
            ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧
              lowerCircularArc R (center r).1 (center r).2 x ≤ y) ∧
          (k : ℝ) ≤ C * (n : ℝ) ^ ε * ((runs.length : ℝ) + 1) := by
  obtain ⟨Cv, Cvpos, visit⟩ := visitBound_uniform (A := A) (ε / 4) (by positivity)
  let Cq : ℝ := Cv * 5 ^ (ε / 4)
  let Ch : ℝ := 2 * 7 ^ (ε / 4) / (ε / 4) + 1
  have Chpos : 0 < Ch := by positivity
  refine ⟨(2 * Cq + 91) * (3 + 8 * Ch) + 35, by positivity, ?_⟩
  intro w length rootAddress lo hi dest outBaseSlot destSlot n L R left right x y σ tape cursor start
    stop center records hn hN intervals nonempty fits heightLe space positive point full budget upper
    proper heightCap outCap destFits apart hiFit heightFit loReg hiReg heightReg outReg baseCell
    rootCell radiusCell xCell yCell outBaseSlotFits destSlotFits outBaseSlotClean destSlotClean
    outBaseCell destCell packed cache runs program
  obtain ⟨k, out, run, compiled, encoded, endP, preserved, positiveRuns, separated, same, cost⟩ :=
    canonicalReportRuns_steps (tape := tape) (cursor := cursor) (dest := dest) (base := 0)
      start stop center records (rankArcFanout_pos length).pos nonempty
      (rankArcParameters_fit length) space positive point full budget (Nat.zero_le lo)
      (by omega) proper heightCap outCap destFits apart hiFit heightFit loReg hiReg heightReg
      outReg baseCell rootCell radiusCell xCell yCell outBaseSlotFits destSlotFits outBaseSlotClean
      destSlotClean outBaseCell destCell packed
  refine ⟨k, out, run, compiled, encoded, endP, preserved, positiveRuns, separated, same, ?_⟩

  have q0 := visit records.card records rfl start stop center R left right positive intervals full
    length nonempty fits
  have power := shifted_rpow_le hn hN (δ := ε / 4) (by positivity)
  rw [show 2 * (ε / 4) = ε / 2 by ring] at power
  have hq : (((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) ≤ Cq * (n : ℝ) ^ (ε / 2) :=
    q0.trans (by
      calc Cv * ((records.card : ℝ) + 2) ^ (ε / 4) ≤ Cv * (5 ^ (ε / 4) * (n : ℝ) ^ (ε / 2)) := by
            gcongr
        _ = Cq * (n : ℝ) ^ (ε / 2) := by ring)
  have hh : (L.height : ℝ) ≤ Ch * (n : ℝ) ^ (ε / 2) := by
    have c := clog_six_sq_le_rpow (ε / 4) (by positivity) hn
    rw [show 2 * (ε / 4) = ε / 2 by ring] at c
    exact (Nat.cast_le.mpr heightLe).trans c
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have a1 : 1 ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow one (by positivity)
  have aa : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  have arith := report_arith a1 (Nat.cast_nonneg _) hq (Nat.cast_nonneg _) hh
    (Nat.cast_nonneg runs.length)
  rw [aa] at arith
  have costReal : (k : ℝ) ≤ (2 * (((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
      (1 + 2 * rankArcFanout length * rankArcDepth length) + 2 : ℕ) : ℝ) + 91) *
      (2 * (1 + 4 * (L.height : ℝ) * (runs.length : ℝ)) + 1) + 35 := by
    have := cost
    push_cast at this ⊢
    exact_mod_cast this
  exact costReal.trans arith

#print axioms canonicalRankArcCache_linear_size
#print axioms canonicalRankArcQueryCost_linear
#print axioms queryCanonicalRankArcRange_linear_steps
#print axioms clog_six_sq_le_rpow
#print axioms canonicalReportRuns_linear_steps
#print axioms uniform_of_eventually
#print axioms exists_two_pow_ge
#print axioms exists_rankArcCap
#print axioms sizeBoundAt_exists
#print axioms heightLimit_mono
#print axioms visitBoundAt_exists
#print axioms sizeBound_uniform
#print axioms visitBound_uniform
#print axioms shifted_rpow_le
#print axioms clog_le_two_log
#print axioms report_arith

end BaselineAudit
