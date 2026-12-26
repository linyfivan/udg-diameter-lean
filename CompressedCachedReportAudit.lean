module

public import RankCachedReportAudit
public import RankRunExpansionAudit

namespace BaselineAudit

public theorem cachedCompressedRankReport_exact {R : Type*} (records : Finset R)
    (start stop : R → ℕ) (height : R → ℝ) (query : ℝ)
    {cuts : Finset ℕ} (zero : 0 ∈ cuts) {domain lo hi depth : ℕ}
    (terminal : domain ∈ cuts) (positive : lo < hi) (fit : hi ≤ domain)
    (allCuts : ∀ r ∈ records, start r ∈ cuts ∧ stop r ∈ cuts)
    (tree : RankThresholdTree (ℕ × ℕ) depth) (layout : tree.isRankLayout)
    (root : tree.block = (0, rankCutIndex cuts domain)) :
    let denseLo := compressedRank cuts zero lo
    let denseHi := compressedRank cuts zero (hi - 1) + 1
    let splitDepth := Nat.clog 2 (denseHi - denseLo)
    let cache := buildRankQueryCache (rankCutIndex cuts ∘ start) (rankCutIndex cuts ∘ stop) height tree records
    let report := binaryRankReport (cachedRankClassifier query cache) splitDepth denseLo denseHi
    let runs := (coalesceRuns report.1).map (expandRankRun cuts lo hi)
    (∀ r ∈ runs, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧
    runs.Pairwise (fun a b ↦ a.2 < b.1) ∧
    (∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ lo ≤ k ∧ k < hi ∧
      ∃ r ∈ records, (start r ≤ k ∧ k < stop r) ∧ height r ≤ query) ∧
    report.2 ≤ 1 + 4 * splitDepth * runs.length := by
  let denseLo := compressedRank cuts zero lo
  let denseHi := compressedRank cuts zero (hi - 1) + 1
  let splitDepth := Nat.clog 2 (denseHi - denseLo)
  let cache := buildRankQueryCache (rankCutIndex cuts ∘ start) (rankCutIndex cuts ∘ stop) height tree records
  let report := binaryRankReport (cachedRankClassifier query cache) splitDepth denseLo denseHi
  let raw := coalesceRuns report.1
  have below : tree.block.1 ≤ denseLo := by rw [root]; exact Nat.zero_le _
  have above : denseHi ≤ tree.block.2 := by
    rw [root]
    exact (compressedRank_range zero terminal).mpr ⟨hi - 1, by omega, rfl⟩
  have nonempty : denseLo < denseHi := Nat.lt_succ_of_le (compressedRank_mono zero (by omega : lo ≤ hi - 1))
  obtain ⟨rawPositive, rawSeparated, rawCover, calls⟩ :=
    cachedRankReport_exact records (rankCutIndex cuts ∘ start) (rankCutIndex cuts ∘ stop)
      height query tree layout below above nonempty
  change ∀ r ∈ raw, r.1 < r.2 at rawPositive
  have rawBounds (r : ℕ × ℕ) (member : r ∈ raw) : denseLo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ denseHi := by
    have valid := rawPositive r member
    have a := (rawCover r.1).mp ⟨r, member, le_rfl, valid⟩
    have b := (rawCover (r.2 - 1)).mp ⟨r, member, by omega, by omega⟩
    exact ⟨a.1, valid, by have h := b.2.1; omega⟩
  obtain ⟨lengthEq, withinBounds, separated, expandedCover⟩ :=
    expandRankRuns_spec zero terminal positive fit raw rawBounds rawSeparated
  refine ⟨withinBounds, separated, ?_, ?_⟩
  · intro k
    rw [expandedCover, rawCover]
    constructor
    · rintro ⟨a, b, _, _, r, member, dense, close⟩
      obtain ⟨sMem, tMem⟩ := allCuts r member
      exact ⟨a, b, r, member, (compressedRank_fragment_iff zero sMem tMem).mp dense, close⟩
    · rintro ⟨a, b, r, member, original, close⟩
      obtain ⟨lower, upper⟩ := (compressedRank_interval zero terminal positive fit).mpr ⟨k, a, b, rfl⟩
      obtain ⟨sMem, tMem⟩ := allCuts r member
      exact ⟨a, b, lower, upper, r, member, (compressedRank_fragment_iff zero sMem tMem).mpr original, close⟩
  · rw [lengthEq]
    exact calls

#print axioms cachedCompressedRankReport_exact

end BaselineAudit
