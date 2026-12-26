module

public import RankArcCacheAsymptoticAudit
public import RankArcCacheFieldsAudit

namespace BaselineAudit

@[expose] public def RankArcTreePieceCap (cap : ℕ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → Prop
  | _, .leaf node => node.pieceCount ≤ cap
  | _, .branch node _ children => node.pieceCount ≤ cap ∧ ∀ i, RankArcTreePieceCap cap (children i)

public theorem RankArcFieldMode.pieceCount_le (mode : RankArcFieldMode) (node : RankArcCacheNode) :
    arcFieldPieceCount (mode.field node) ≤ node.pieceCount := by
  cases mode <;> simp only [RankArcFieldMode.field, RankArcCacheNode.pieceCount] <;> omega

public theorem RankArcTreePieceCap.mono {a b depth : ℕ}
    {tree : RankThresholdTree RankArcCacheNode depth} (cap : RankArcTreePieceCap a tree) (hle : a ≤ b) :
    RankArcTreePieceCap b tree := by
  induction tree with
  | leaf node => exact Nat.le_trans cap hle
  | branch node last children ih => exact ⟨cap.1.trans hle, fun i ↦ ih i (cap.2 i)⟩

public theorem rankArcCacheTotalPieces_root_le {depth : ℕ} (tree : RankThresholdTree RankArcCacheNode depth) :
    tree.rootValue.pieceCount ≤ rankArcCacheTotalPieces tree := by
  unfold rankArcCacheTotalPieces
  exact Finset.single_le_sum (f := fun level ↦ rankArcLayerSum RankArcCacheNode.pieceCount level tree)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega) :
    0 ∈ Finset.range (depth + 1))

public theorem rankArcCacheTotalPieces_child_le {depth last : ℕ} (node : RankArcCacheNode)
    (children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth) (i : Fin (last + 1)) :
    rankArcCacheTotalPieces (children i) ≤ rankArcCacheTotalPieces (.branch node last children) := by
  unfold rankArcCacheTotalPieces
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [rankArcLayerSum]
  exact Nat.le_add_right_of_le (Finset.sum_le_sum fun level _ ↦
    Finset.single_le_sum (f := fun j ↦ rankArcLayerSum RankArcCacheNode.pieceCount level (children j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

public theorem rankArcCacheTotalPieces_caps {depth : ℕ} (tree : RankThresholdTree RankArcCacheNode depth) :
    RankArcTreePieceCap (rankArcCacheTotalPieces tree) tree := by
  induction tree with
  | leaf node => exact rankArcCacheTotalPieces_root_le (.leaf node)
  | branch node last children ih =>
    exact ⟨rankArcCacheTotalPieces_root_le (.branch node last children),
      fun i ↦ (ih i).mono (rankArcCacheTotalPieces_child_le node children i)⟩

#print axioms RankArcFieldMode.pieceCount_le
#print axioms rankArcCacheTotalPieces_caps

end BaselineAudit
