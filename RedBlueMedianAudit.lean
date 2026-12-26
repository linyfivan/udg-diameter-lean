module

public import RedBlueArcScanAudit
public import RedBlueScanBudgetAudit

namespace BaselineAudit

@[expose] public def redRankWindow (n lo hi : ℕ) : List (Fin n) :=
  (List.range' lo (hi - lo + 1)).filterMap fun i ↦ if h : i < n then some ⟨i, h⟩ else none

public theorem mem_redRankWindow {n lo hi : ℕ} {i : Fin n} (ordered : lo ≤ hi) :
    i ∈ redRankWindow n lo hi ↔ lo ≤ i.val ∧ i.val ≤ hi := by
  rw [redRankWindow, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, eq⟩
    rw [List.mem_range'_1] at hk
    split at eq
    · have key := congrArg (fun v : Option (Fin n) ↦ v.map Fin.val) eq
      simp only [Option.map_some, Option.some.injEq] at key
      omega
    · contradiction
  · intro valid
    exact ⟨i.val, List.mem_range'_1.mpr (by omega), by simp [i.isLt]⟩

public theorem length_redRankWindow_le (n lo hi : ℕ) :
    (redRankWindow n lo hi).length ≤ hi - lo + 1 := by
  unfold redRankWindow
  simpa only [List.length_range'] using List.length_filterMap_le
    (f := fun i ↦ if h : i < n then some (⟨i, h⟩ : Fin n) else none)
    (l := List.range' lo (hi - lo + 1))

@[expose] public noncomputable def medianArcTree {n : ℕ} (a b : Fin n → ℝ) (x : ℕ → ℝ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → MedianScanTree
  | 0, _, _, _, _ => .empty
  | fuel + 1, start, len, lo, hi =>
    if len = 0 then .empty
    else
      let half := len / 2
      match scanFeasibleArcs a b (x (start + half)) (redRankWindow n lo hi) with
      | none => .empty
      | some red => .node red.val
          (medianArcTree a b x fuel start half lo red.val)
          (medianArcTree a b x fuel (start + half + 1) (len - half - 1) red.val hi)

@[expose] public def MedianScanTree.ranks : MedianScanTree → List ℕ
  | .empty => []
  | .node red left right => left.ranks ++ red :: right.ranks

public theorem medianArcTree_spec {n : ℕ} {a b : Fin n → ℝ} (sortedRed : Monotone a)
    (x : ℕ → ℝ) (expected : ℕ → Fin n) {fuel start len lo hi : ℕ}
    (sortedBlue : ∀ i j, start ≤ i → i ≤ j → j < start + len → x i ≤ x j)
    (feasible : ∀ k, start ≤ k → k < start + len → RightmostArcMaximizer a b (x k) (expected k))
    (bounds : ∀ k, start ≤ k → k < start + len → lo ≤ (expected k).val ∧ (expected k).val ≤ hi)
    (window : len < 2 ^ fuel) :
    let tree := medianArcTree a b x fuel start len lo hi
    tree.respects lo hi ∧ tree.nodes = len ∧ tree.height ≤ fuel ∧
      tree.ranks = (List.range' start len).map (fun k ↦ (expected k).val) := by
  induction fuel generalizing start len lo hi with
  | zero =>
    have empty : len = 0 := by simpa using window
    simp [medianArcTree, MedianScanTree.respects, MedianScanTree.nodes, MedianScanTree.height,
      MedianScanTree.ranks, empty]
  | succ fuel ih =>
    by_cases empty : len = 0
    · simp [medianArcTree, MedianScanTree.respects, MedianScanTree.nodes, MedianScanTree.height,
        MedianScanTree.ranks, empty]
    let half := len / 2
    let middle := start + half
    let red := (expected middle).val
    have leftOfMid : start ≤ middle := by dsimp [middle]; omega
    have midIn : middle < start + len := by dsimp [middle, half]; omega
    obtain ⟨lower, upper⟩ := bounds middle leftOfMid midIn
    have found : scanFeasibleArcs a b (x middle) (redRankWindow n lo hi) = some (expected middle) :=
      scanFeasibleArcs_eq_some_of_mem (feasible middle leftOfMid midIn)
        ((mem_redRankWindow (lower.trans upper)).mpr ⟨lower, upper⟩)
    have before (k : ℕ) (loK : start ≤ k) (hiK : k < start + half) : (expected k).val ≤ red :=
      rightmostArcMaximizer_mono sortedRed (sortedBlue k middle loK (by omega) midIn)
        (feasible k loK (hiK.trans_le (by dsimp [half]; omega))) (feasible middle leftOfMid midIn)
    have after (k : ℕ) (loK : middle + 1 ≤ k) (hiK : k < start + len) : red ≤ (expected k).val :=
      rightmostArcMaximizer_mono sortedRed (sortedBlue middle k leftOfMid (by omega) hiK)
        (feasible middle leftOfMid midIn) (feasible k (by omega) hiK)
    rw [Nat.pow_succ] at window
    have ⟨lOk, lNodes, lHeight, lRanks⟩ := ih (start := start) (len := half) (lo := lo) (hi := red)
      (fun i j li ij hj ↦ sortedBlue i j li ij (by omega))
      (fun k lk hk ↦ feasible k lk (by omega))
      (fun k lk hk ↦ ⟨(bounds k lk (by omega)).1, before k lk hk⟩) (by dsimp [half]; omega)
    let tail := len - half - 1
    have endpoint : middle + 1 + tail = start + len := by dsimp [middle, tail, half]; omega
    have ⟨rOk, rNodes, rHeight, rRanks⟩ := ih (start := middle + 1) (len := tail) (lo := red)
      (hi := hi) (fun i j li ij hj ↦ sortedBlue i j (by omega) ij (by omega))
      (fun k lk hk ↦ feasible k (by omega) (by omega))
      (fun k lk hk ↦ ⟨after k lk (by omega), (bounds k (by omega) (by omega)).2⟩)
      (by dsimp [tail, half]; omega)
    change (if len = 0 then MedianScanTree.empty else _) |> (fun tree ↦
      tree.respects lo hi ∧ tree.nodes = len ∧ tree.height ≤ fuel + 1 ∧
        tree.ranks = (List.range' start len).map (fun k ↦ (expected k).val))
    simp only [ite_eq_right empty]
    change (match scanFeasibleArcs a b (x middle) (redRankWindow n lo hi) with
      | none => MedianScanTree.empty
      | some z => MedianScanTree.node z.val (medianArcTree a b x fuel start half lo z.val)
          (medianArcTree a b x fuel (middle + 1) tail z.val hi)) |> (fun tree ↦
      tree.respects lo hi ∧ tree.nodes = len ∧ tree.height ≤ fuel + 1 ∧
        tree.ranks = (List.range' start len).map (fun k ↦ (expected k).val))
    rw [found]
    refine ⟨⟨lower, upper, lOk, rOk⟩, ?_, ?_, ?_⟩
    · change _ + _ + 1 = len
      rw [lNodes, rNodes]
      omega
    · change max _ _ + 1 ≤ fuel + 1
      exact Nat.succ_le_succ (max_le lHeight rHeight)
    · have splitRange : List.range' start len =
          List.range' start half ++ middle :: List.range' (middle + 1) tail := by
        rw [List.range'_eq_append_iff]
        refine ⟨half, by dsimp [half]; omega, rfl, ?_⟩
        rw [show len - half = tail + 1 by omega, List.range'_succ]
        simp [middle]
      change _ ++ red :: _ = _
      rw [lRanks, rRanks, splitRange, List.map_append, List.map_cons]

public theorem medianArcTree_logBudget {n : ℕ} {a b : Fin n → ℝ} (sortedRed : Monotone a)
    (x : ℕ → ℝ) (expected : ℕ → Fin n) {start len lo hi : ℕ}
    (sortedBlue : ∀ i j, start ≤ i → i ≤ j → j < start + len → x i ≤ x j)
    (feasible : ∀ k, start ≤ k → k < start + len → RightmostArcMaximizer a b (x k) (expected k))
    (bounds : ∀ k, start ≤ k → k < start + len → lo ≤ (expected k).val ∧ (expected k).val ≤ hi) :
    let tree := medianArcTree a b x (Nat.clog 2 (len + 1)) start len lo hi
    tree.ranks = (List.range' start len).map (fun k ↦ (expected k).val) ∧
      tree.scanBudget lo hi ≤ Nat.clog 2 (len + 1) * (hi - lo) + len := by
  have window := Nat.le_pow_clog (by decide : 1 < 2) (len + 1)
  obtain ⟨respect, nodes, height, ranks⟩ :=
    medianArcTree_spec sortedRed x expected (fuel := Nat.clog 2 (len + 1))
      sortedBlue feasible bounds (by omega)
  refine ⟨ranks, ?_⟩
  have visits := MedianScanTree.scanBudget_le _ respect
  rw [nodes] at visits
  exact visits.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ height) _)

#print axioms medianArcTree_logBudget

#print axioms mem_redRankWindow
#print axioms length_redRankWindow_le
#print axioms medianArcTree_spec

end BaselineAudit
