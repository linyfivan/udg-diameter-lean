module

public import RedBlueArcAudit

namespace BaselineAudit

public inductive MedianScanTree
  | empty
  | node (winner : ℕ) (left right : MedianScanTree)

@[expose] public def MedianScanTree.respects : MedianScanTree → ℕ → ℕ → Prop
  | .empty, _, _ => True
  | .node winner left right, low, high =>
    low ≤ winner ∧ winner ≤ high ∧ left.respects low winner ∧ right.respects winner high

@[expose] public def MedianScanTree.height : MedianScanTree → ℕ
  | .empty => 0
  | .node _ left right => max left.height right.height + 1

@[expose] public def MedianScanTree.nodes : MedianScanTree → ℕ
  | .empty => 0
  | .node _ left right => left.nodes + right.nodes + 1

@[expose] public def MedianScanTree.scanBudget : MedianScanTree → ℕ → ℕ → ℕ
  | .empty, _, _ => 0
  | .node winner left right, low, high =>
    high - low + 1 + left.scanBudget low winner + right.scanBudget winner high

public theorem MedianScanTree.scanBudget_le (tree : MedianScanTree) {lo hi : ℕ}
    (valid : tree.respects lo hi) :
    tree.scanBudget lo hi ≤ tree.height * (hi - lo) + tree.nodes := by
  induction tree generalizing lo hi with
  | empty => simp [scanBudget, height, nodes]
  | node win left right leftHyp rightHyp =>
    obtain ⟨lower, upper, leftOk, rightOk⟩ := valid
    have leftBound := leftHyp leftOk
    have rightBound := rightHyp rightOk
    let h := max left.height right.height
    have leftHeight : left.height ≤ h := le_max_left _ _
    have rightHeight : right.height ≤ h := le_max_right _ _
    have leftCost := leftBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (win - lo) leftHeight) _)
    have rightCost := rightBound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (hi - win) rightHeight) _)
    have widths : win - lo + (hi - win) = hi - lo := by omega
    have group : h * (win - lo) + h * (hi - win) = h * (hi - lo) := by
      rw [← Nat.mul_add, widths]
    change hi - lo + 1 + left.scanBudget lo win + right.scanBudget win hi ≤
      (h + 1) * (hi - lo) + (left.nodes + right.nodes + 1)
    rw [Nat.add_mul, Nat.one_mul]
    omega

#print axioms MedianScanTree.scanBudget_le

end BaselineAudit
