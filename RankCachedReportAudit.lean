module

public import RankRangeVisitAudit
public import RankBinaryReportAudit

namespace BaselineAudit

@[expose] public noncomputable def rankQueryHitBit {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) (query : ℝ) (k : ℕ) : Bool := by
  classical
  exact decide (∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query)

@[expose] public noncomputable def cachedRankClassifier (query : ℝ) {depth : ℕ}
    (cache : RankThresholdTree RankQueryNode depth) (lo hi : ℕ) : Option Bool :=
  if cachedRankRangeCheck false lo hi query cache ⊤ then some true
  else if cachedRankRangeCheck true lo hi query cache ⊤ then some false
  else none

public theorem cachedRankClassifier_correct {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) (query : ℝ) {depth : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout) :
    CorrectRankClassifierOn (rankQueryHitBit records start stop height query)
      (cachedRankClassifier query (buildRankQueryCache start stop height tree records))
      tree.block.1 tree.block.2 := by
  classical
  intro lo hi lower upper positive value
  let cache := buildRankQueryCache start stop height tree records
  let bit := rankQueryHitBit records start stop height query
  obtain ⟨coverage, avoidance⟩ :=
    cachedRankRangeTests_exact start stop height (lo := lo) (hi := hi) query tree layout records
  have range (k : ℕ) (a : lo ≤ k) (b : k < hi) :
      k ∈ Set.Ico tree.block.1 tree.block.2 := ⟨lower.trans a, b.trans_le upper⟩
  have yes : cachedRankRangeCheck false lo hi query cache ⊤ = true ↔
      ∀ k, lo ≤ k → k < hi → bit k = true := by
    refine coverage.trans ⟨?_, ?_⟩
    · intro h k a b
      simpa [bit, rankQueryHitBit] using h k (range k a b) a b
    · intro h k _ a b
      simpa [bit, rankQueryHitBit] using h k a b
  have no : cachedRankRangeCheck true lo hi query cache ⊤ = true ↔
      ∀ k, lo ≤ k → k < hi → bit k = false := by
    refine avoidance.trans ⟨?_, ?_⟩
    · intro h k a b
      simpa [bit, rankQueryHitBit] using h k (range k a b) a b
    · intro h k _ a b
      simpa [bit, rankQueryHitBit] using h k a b
  change cachedRankClassifier query cache lo hi = some value ↔ ∀ k, lo ≤ k → k < hi → bit k = value
  cases value
  · constructor
    · intro eq
      apply no.mp
      by_cases covered : cachedRankRangeCheck false lo hi query cache ⊤ = true
      · simp [cachedRankClassifier, covered] at eq
      · by_contra notAvoided
        simp [cachedRankClassifier, covered, notAvoided] at eq
    · intro allFalse
      have notCovered : cachedRankRangeCheck false lo hi query cache ⊤ ≠ true := by
        intro covered
        have a := yes.mp covered lo le_rfl positive
        have b := allFalse lo le_rfl positive
        simp [a] at b
      simp [cachedRankClassifier, notCovered, no.mpr allFalse]
  · constructor
    · intro eq
      apply yes.mp
      by_contra notCovered
      by_cases avoided : cachedRankRangeCheck true lo hi query cache ⊤ = true <;>
        simp [cachedRankClassifier, notCovered, avoided] at eq
    · intro allTrue
      simp [cachedRankClassifier, yes.mpr allTrue]

public theorem cachedRankReport_exact {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) (query : ℝ) {depth lo hi : ℕ}
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (lower : tree.block.1 ≤ lo) (upper : hi ≤ tree.block.2) (positive : lo < hi) :
    let cache := buildRankQueryCache start stop height tree records
    let splitDepth := Nat.clog 2 (hi - lo)
    let report := binaryRankReport (cachedRankClassifier query cache) splitDepth lo hi
    let runs := coalesceRuns report.1
    (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
      ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query) ∧
    report.2 ≤ 1 + 4 * splitDepth * runs.length := by
  classical
  obtain ⟨positiveRuns, separated, same, calls⟩ :=
    binaryRankReport_coalesced_on (cachedRankClassifier_correct records start stop height query tree layout)
      (Nat.clog 2 (hi - lo)) lo hi lower upper positive (Nat.le_pow_clog (by decide) _)
  exact ⟨positiveRuns, separated, by simpa [rankQueryHitBit] using same, calls⟩

#print axioms cachedRankClassifier_correct
#print axioms cachedRankReport_exact

end BaselineAudit
