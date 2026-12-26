module

public import RankArcQueryLoopRamAudit
public import RankArcQueryCostAsymptoticAudit

namespace BaselineAudit

open UDG.Ram Filter Set

public theorem queryCanonicalRankArcRange_eventually_steps {A : Type*}
    (slots : RankArcQuerySlots) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (records : Finset A) (_ : records.card = n)
        (start stop : A → ℕ) (center : A → ℝ × ℝ) (R left right : ℝ) (_ : left < right)
        (_ : ∀ r ∈ records, start r < stop r)
        (_ : ∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2)
        (length : ℕ) (_ : 0 < length) (_ : length ≤ 2 * n + 1),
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
            Steps (machineStep (queryRankArcRange slots avoid).toProgram)
              tape (σ.at 0) cursor steps (out.at (queryRankArcRange slots avoid).size) cursor ∧
            RankArcMemoryPreserved (slots.mutable maxFrames) σ.memory out.memory ∧
            out.reg 6 = some (comparisonWord w (cachedRankArcRangeCheck avoid R x lo hi y cache ⊤)) ∧
            (steps : ℝ) ≤ 232 * ((n : ℝ) + 2) ^ ε := by
  filter_upwards [canonicalRankArcQueryCost_eventually_le (A := A) ε hε] with n cost
  intro records count start stop center R left right positive intervals full length nonempty lenFits
    fanout depth cache w maxFrames rootAddress lo hi x y σ tape cursor avoid space metaData point root scratch packed
  obtain ⟨steps, out, _, run, written, result, bounded⟩ :=
    queryCanonicalRankArcRange_steps (tape := tape) (cursor := cursor) avoid start stop center records
      (rankArcFanout_pos length).pos nonempty (rankArcParameters_fit length) space
      metaData positive point full root scratch packed
  have realBound : (steps : ℝ) ≤ (((13 * Nat.clog 2 (rankArcCacheTotalPieces cache + 1) + 115) *
      (1 + 2 * fanout * depth) + 2 : ℕ) : ℝ) := by exact_mod_cast bounded
  exact ⟨steps, out, run, written, result,
    realBound.trans (cost records count start stop center R left right positive intervals full length nonempty lenFits)⟩

#print axioms queryCanonicalRankArcRange_eventually_steps

end BaselineAudit
