module

public import RankArcLayerSeedAudit
public import RankArcGrowthAudit

namespace BaselineAudit

open Set

@[expose] public def rankArcGrowthFactor (cap : ℕ) : ℕ :=
  8 * (Nat.clog 2 (2 * cap + 1) + 1)^2

public theorem buildRankArcCache_cappedGrowth {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    {depth fanout : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (branching : tree.disjointFanout fanout)
    (records : Finset A) (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    (cap : ℕ)
    (fits : (5 * (records.card * (1 + 2 * fanout * depth)) +
      2 * (tree.block.2 - tree.block.1)) * (2 * rankArcGrowthFactor cap)^depth ≤ cap) :
    let cache := buildRankArcCache start stop center R lo hi tree records
    let seed := 5 * (records.card * (1 + 2 * fanout * depth)) + 2 * (tree.block.2 - tree.block.1)
    ∀ j ≤ depth, rankArcLayerSum RankArcCacheNode.pieceCount (depth - j) cache ≤
      seed * (2 * rankArcGrowthFactor cap)^j := by
  let cache := buildRankArcCache start stop center R lo hi tree records
  let mass := fun j ↦ rankArcLayerSum RankArcCacheNode.pieceCount (depth - j) cache
  let copies := records.card * (1 + 2 * fanout * depth)
  let atoms := tree.block.2 - tree.block.1
  let seed := 5 * copies + 2 * atoms
  let digits := Nat.clog 2 (2 * cap + 1)
  let factor := rankArcGrowthFactor cap
  have factorPos : 0 < factor := by unfold factor rankArcGrowthFactor; positivity
  have owned (j) : rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) j cache ≤ copies :=
    (buildRankArcCache_ownedLayer_le start stop center R lo hi positive tree records full j).trans
      (rankAttachedMass_le start stop tree layout branching records sourcePositive)
  have nodes (j) : rankArcLayerSum (fun _ ↦ 1) j cache ≤ atoms :=
    buildRankArcCache_layerNodes_le start stop center R lo hi tree layout branching records j
  have initial : mass 0 ≤ seed := by
    unfold mass
    rw [Nat.sub_zero, buildRankArcCache_leafLayer_eq start stop center R lo hi tree records]
    exact (Nat.mul_le_mul_left 3 (owned depth)).trans (by omega)
  have step (j : ℕ) (before : j < depth) (size : mass j ≤ cap) :
      mass (j + 1) ≤ factor * (mass j + seed) := by
    have earlier : depth - (j + 1) + 1 = depth - j := by omega
    have enough : Nat.clog 2 (2 * rankArcLayerSum RankArcCacheNode.pieceCount
        (depth - (j + 1) + 1) cache + 1) ≤ digits := by
      rw [earlier]
      exact Nat.clog_mono_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 size) 1)
    have bound := buildRankArcCache_layerSize start stop center R lo hi positive tree records
      full (depth - (j + 1)) digits enough
    change mass (j + 1) ≤ 5 * rankArcLayerSum (fun p ↦ arcFieldPieceCount p.own) (depth - (j + 1)) cache +
      factor * (rankArcLayerSum RankArcCacheNode.pieceCount (depth - (j + 1) + 1) cache +
        2 * rankArcLayerSum (fun _ ↦ 1) (depth - (j + 1)) cache) at bound
    rw [earlier] at bound
    calc
      _ ≤ 5 * copies + factor * (mass j + 2 * atoms) := bound.trans
        (Nat.add_le_add (Nat.mul_le_mul_left _ (owned _))
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (nodes _)) (mass j))))
      _ ≤ factor * (5 * copies) + factor * (mass j + 2 * atoms) :=
        Nat.add_le_add_right
          (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (5 * copies) factorPos) _
      _ = _ := by dsimp [seed]; ring
  exact rankArcGrowth_of_capped_step mass depth seed factor cap factorPos initial fits step

#print axioms buildRankArcCache_cappedGrowth

end BaselineAudit
