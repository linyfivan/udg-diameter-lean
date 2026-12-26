module

public import RedBlueMedianAudit

namespace BaselineAudit

open Set

public structure MedianFrame where
  start : ℕ
  len : ℕ
  lo : ℕ
  hi : ℕ

public theorem medianArcTree_fuel {n : ℕ} (a b : Fin n → ℝ) (x : ℕ → ℝ) :
    ∀ (F F' start len lo hi : ℕ), len < 2 ^ F → len < 2 ^ F' →
      medianArcTree a b x F start len lo hi = medianArcTree a b x F' start len lo hi := by
  intro F
  induction F with
  | zero =>
    intro F' start len lo hi h _
    have : len = 0 := by simpa using h
    subst this
    cases F' <;> simp [medianArcTree]
  | succ G ih =>
    intro F' start len lo hi h h'
    cases F' with
    | zero =>
      have : len = 0 := by simpa using h'
      subst this
      simp [medianArcTree]
    | succ G' =>
      by_cases zero : len = 0
      · simp [medianArcTree, zero]
      · simp only [medianArcTree, zero, ↓reduceIte]
        rw [pow_succ] at h h'
        cases scanFeasibleArcs a b (x (start + len / 2)) (redRankWindow n lo hi) with
        | none => rfl
        | some red =>
          simp only
          rw [ih G' start (len / 2) lo red.val (by omega) (by omega),
            ih G' (start + len / 2 + 1) (len - len / 2 - 1) red.val hi (by omega) (by omega)]

@[expose] public noncomputable def medianFrameTree {n : ℕ} (a b : Fin n → ℝ) (x : ℕ → ℝ)
    (f : MedianFrame) : MedianScanTree :=
  medianArcTree a b x (Nat.clog 2 (f.len + 1)) f.start f.len f.lo f.hi

@[expose] public noncomputable def medianFrameBudget {n : ℕ} (a b : Fin n → ℝ) (x : ℕ → ℝ)
    (f : MedianFrame) : ℕ :=
  (medianFrameTree a b x f).scanBudget f.lo f.hi

public structure MedianFrameOK {n : ℕ} (a b : Fin n → ℝ) (x : ℕ → ℝ) (expected : ℕ → Fin n)
    (f : MedianFrame) : Prop where
  sortedBlue : ∀ i j, f.start ≤ i → i ≤ j → j < f.start + f.len → x i ≤ x j
  feasible : ∀ k, f.start ≤ k → k < f.start + f.len → RightmostArcMaximizer a b (x k) (expected k)
  bounds : ∀ k, f.start ≤ k → k < f.start + f.len → f.lo ≤ (expected k).val ∧ (expected k).val ≤ f.hi

public theorem medianFrameBudget_empty {n : ℕ} (a b : Fin n → ℝ) (x : ℕ → ℝ) {f : MedianFrame}
    (empty : f.len = 0) : medianFrameBudget a b x f = 0 := by
  simp [medianFrameBudget, medianFrameTree, empty, medianArcTree, MedianScanTree.scanBudget]

public theorem medianFrame_step {n : ℕ} {a b : Fin n → ℝ} (sortedRed : Monotone a) (x : ℕ → ℝ)
    (expected : ℕ → Fin n) {f : MedianFrame} (nonempty : 0 < f.len)
    (ok : MedianFrameOK a b x expected f) :
    let mid := f.start + f.len / 2
    let red := expected mid
    let left : MedianFrame := ⟨f.start, f.len / 2, f.lo, red.val⟩
    let right : MedianFrame := ⟨mid + 1, f.len - f.len / 2 - 1, red.val, f.hi⟩
    scanFeasibleArcs a b (x mid) (redRankWindow n f.lo f.hi) = some red ∧
      f.lo ≤ red.val ∧ red.val ≤ f.hi ∧
      MedianFrameOK a b x expected left ∧ MedianFrameOK a b x expected right ∧
      medianFrameBudget a b x f =
        f.hi - f.lo + 1 + medianFrameBudget a b x left + medianFrameBudget a b x right := by
  intro mid red left right
  obtain ⟨sortedBlue, feasible, bounds⟩ := ok
  have leftOfMid : f.start ≤ mid := by dsimp [mid]; omega
  have midIn : mid < f.start + f.len := by dsimp [mid]; omega
  obtain ⟨lower, upper⟩ := bounds mid leftOfMid midIn
  have found : scanFeasibleArcs a b (x mid) (redRankWindow n f.lo f.hi) = some red :=
    scanFeasibleArcs_eq_some_of_mem (feasible mid leftOfMid midIn)
      ((mem_redRankWindow (lower.trans upper)).mpr ⟨lower, upper⟩)
  have before (k : ℕ) (loK : f.start ≤ k) (hiK : k < f.start + f.len / 2) : (expected k).val ≤ red.val :=
    rightmostArcMaximizer_mono sortedRed (sortedBlue k mid loK (by omega) midIn)
      (feasible k loK (by omega)) (feasible mid leftOfMid midIn)
  have after (k : ℕ) (loK : mid + 1 ≤ k) (hiK : k < f.start + f.len) : red.val ≤ (expected k).val :=
    rightmostArcMaximizer_mono sortedRed (sortedBlue mid k leftOfMid (by omega) hiK)
      (feasible mid leftOfMid midIn) (feasible k (by omega) hiK)
  have leftOK : MedianFrameOK a b x expected left :=
    ⟨fun i j li ij hj ↦ sortedBlue i j li ij (by dsimp [left] at hj; omega),
      fun k lk hk ↦ feasible k lk (by dsimp [left] at hk; omega),
      fun k lk hk ↦ ⟨(bounds k lk (by dsimp [left] at hk; omega)).1, before k lk hk⟩⟩
  have rightOK : MedianFrameOK a b x expected right :=
    ⟨fun i j li ij hj ↦ sortedBlue i j (by dsimp [right, mid] at li; omega) ij
        (by dsimp [right, mid] at hj li; omega),
      fun k lk hk ↦ feasible k (by dsimp [right, mid] at lk; omega) (by dsimp [right, mid] at hk lk; omega),
      fun k lk hk ↦ ⟨after k lk (by dsimp [right, mid] at hk lk; omega),
        (bounds k (by dsimp [right, mid] at lk; omega) (by dsimp [right, mid] at hk lk; omega)).2⟩⟩
  refine ⟨found, lower, upper, leftOK, rightOK, ?_⟩

  have fuelPos : 0 < Nat.clog 2 (f.len + 1) := Nat.clog_pos (by decide) (by omega)
  obtain ⟨G, hG⟩ : ∃ G, Nat.clog 2 (f.len + 1) = G + 1 := ⟨_, (Nat.succ_pred_eq_of_pos fuelPos).symm⟩
  have window := Nat.le_pow_clog (by decide : 1 < 2) (f.len + 1)
  rw [hG, pow_succ] at window
  have tree : medianFrameTree a b x f =
      .node red.val (medianArcTree a b x G f.start (f.len / 2) f.lo red.val)
        (medianArcTree a b x G (mid + 1) (f.len - f.len / 2 - 1) red.val f.hi) := by
    simp only [medianFrameTree, hG, medianArcTree, show f.len ≠ 0 by omega, ↓reduceIte]
    rw [found]
  have leftTree : medianArcTree a b x G f.start (f.len / 2) f.lo red.val = medianFrameTree a b x left :=
    medianArcTree_fuel a b x _ _ _ _ _ _ (by omega) (by
      have := Nat.le_pow_clog (by decide : 1 < 2) (f.len / 2 + 1); simp [left]; omega)
  have rightTree : medianArcTree a b x G (mid + 1) (f.len - f.len / 2 - 1) red.val f.hi =
      medianFrameTree a b x right :=
    medianArcTree_fuel a b x _ _ _ _ _ _ (by omega) (by
      have := Nat.le_pow_clog (by decide : 1 < 2) (f.len - f.len / 2 - 1 + 1); simp [right]; omega)
  simp only [medianFrameBudget, tree, MedianScanTree.scanBudget, leftTree, rightTree]
  rfl

#print axioms medianArcTree_fuel
#print axioms medianFrameBudget_empty
#print axioms medianFrame_step

end BaselineAudit
