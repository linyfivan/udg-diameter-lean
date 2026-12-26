module

public import RankQueryIntervalAudit

namespace BaselineAudit

@[expose] public def rankCutValue (cuts : Finset ℕ) (i : ℕ) : ℕ :=
  ((cuts.sort (· ≤ ·))[i]?).getD 0

private theorem rankCutValue_at {cuts : Finset ℕ} {i : ℕ} (valid : i < cuts.card) :
    rankCutValue cuts i = (cuts.orderEmbOfFin rfl ⟨i, valid⟩) := by
  have fit : i < (cuts.sort (· ≤ ·)).length := by simpa using valid
  rw [rankCutValue, List.getElem?_eq_getElem fit]
  exact (Finset.orderEmbOfFin_apply cuts rfl ⟨i, valid⟩).symm

public theorem rankCutValue_mem_index {cuts : Finset ℕ} {i : ℕ} (valid : i < cuts.card) :
    rankCutValue cuts i ∈ cuts ∧ rankCutIndex cuts (rankCutValue cuts i) = i := by
  let iso := cuts.orderIsoOfFin rfl
  let index : Fin cuts.card := ⟨i, valid⟩
  rw [rankCutValue_at valid, ← Finset.coe_orderIsoOfFin_apply]
  refine ⟨(iso index).property, ?_⟩
  rw [rankCutIndex, ← Finset.orderIsoOfFin_symm_apply cuts rfl (iso index)]
  change (iso.symm (iso index)).val = i
  rw [iso.symm_apply_apply]

public theorem rankCutValue_lt {cuts : Finset ℕ} {i j : ℕ} (order : i < j) (valid : j < cuts.card) :
    rankCutValue cuts i < rankCutValue cuts j := by
  obtain ⟨iMem, iIndex⟩ := rankCutValue_mem_index (order.trans valid)
  obtain ⟨jMem, jIndex⟩ := rankCutValue_mem_index valid
  apply (rankCutIndex_lt_iff iMem jMem).mp
  rwa [iIndex, jIndex]

@[expose] public def expandRankRun (cuts : Finset ℕ) (lo hi : ℕ) (run : ℕ × ℕ) : ℕ × ℕ :=
  (max lo (rankCutValue cuts run.1), min hi (rankCutValue cuts run.2))

public theorem expandRankRun_mem {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {lo hi k : ℕ} {run : ℕ × ℕ} (a : run.1 < cuts.card) (b : run.2 < cuts.card) :
    k ∈ Set.Ico (expandRankRun cuts lo hi run).1 (expandRankRun cuts lo hi run).2 ↔
      lo ≤ k ∧ k < hi ∧ run.1 ≤ compressedRank cuts zero k ∧ compressedRank cuts zero k < run.2 := by
  obtain ⟨startMem, startIndex⟩ := rankCutValue_mem_index a
  obtain ⟨stopMem, stopIndex⟩ := rankCutValue_mem_index b
  have fragment := compressedRank_fragment_iff (k := k) zero startMem stopMem
  rw [startIndex, stopIndex] at fragment
  change (max lo (rankCutValue cuts run.1) ≤ k ∧ k < min hi (rankCutValue cuts run.2)) ↔ _
  rw [max_le_iff, lt_min_iff, fragment]
  tauto

public theorem expandRankRuns_spec {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {domain lo hi : ℕ} (terminal : domain ∈ cuts) (positive : lo < hi) (fit : hi ≤ domain)
    (runs : List (ℕ × ℕ))
    (bounds : ∀ r ∈ runs, compressedRank cuts zero lo ≤ r.1 ∧
      r.1 < r.2 ∧ r.2 ≤ compressedRank cuts zero (hi - 1) + 1)
    (separated : runs.Pairwise (fun a b ↦ a.2 < b.1)) :
    let expanded := runs.map (expandRankRun cuts lo hi)
    expanded.length = runs.length ∧
    (∀ r ∈ expanded, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧
    expanded.Pairwise (fun a b ↦ a.2 < b.1) ∧
    ∀ k, (∃ r ∈ expanded, r.1 ≤ k ∧ k < r.2) ↔
      lo ≤ k ∧ k < hi ∧ ∃ r ∈ runs, r.1 ≤ compressedRank cuts zero k ∧ compressedRank cuts zero k < r.2 := by
  let denseEnd := compressedRank cuts zero (hi - 1) + 1
  have endLE : denseEnd ≤ rankCutIndex cuts domain :=
    (compressedRank_range zero terminal).mpr ⟨hi - 1, by omega, rfl⟩
  have terminalFit : rankCutIndex cuts domain < cuts.card := by
    rw [rankCutIndex, ← Finset.orderIsoOfFin_symm_apply cuts rfl ⟨domain, terminal⟩]
    exact Fin.isLt _
  have valid (r : ℕ × ℕ) (mem : r ∈ runs) : r.1 < cuts.card ∧ r.2 < cuts.card := by
    obtain ⟨_, order, bound⟩ := bounds r mem
    exact ⟨order.trans (bound.trans_lt (endLE.trans_lt terminalFit)), bound.trans_lt (endLE.trans_lt terminalFit)⟩
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro q mem
    obtain ⟨r, rp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨left, order, right⟩ := bounds r rp
    obtain ⟨point, inQuery, before, eq⟩ :=
      (compressedRank_interval zero terminal positive fit).mp ⟨left, order.trans_le right⟩
    have inRun := (expandRankRun_mem zero (valid r rp).1 (valid r rp).2 (k := point)).mpr
      ⟨inQuery, before, eq ▸ le_rfl, eq ▸ order⟩
    exact ⟨le_max_left _ _, inRun.1.trans_lt inRun.2, min_le_left _ _⟩
  · rw [List.pairwise_map]
    apply separated.imp_of_mem
    intro a b ha hb order
    change min hi (rankCutValue cuts a.2) < max lo (rankCutValue cuts b.1)
    exact (min_le_right _ _).trans_lt ((rankCutValue_lt order (valid b hb).1).trans_le (le_max_right _ _))
  · intro k
    constructor
    · rintro ⟨q, mem, a, b⟩
      obtain ⟨r, rp, rfl⟩ := List.mem_map.mp mem
      obtain ⟨loK, hiK, m⟩ := (expandRankRun_mem zero (valid r rp).1 (valid r rp).2).mp ⟨a, b⟩
      exact ⟨loK, hiK, r, rp, m⟩
    · rintro ⟨loK, hiK, r, rp, m⟩
      exact ⟨_, List.mem_map.mpr ⟨r, rp, rfl⟩,
        (expandRankRun_mem zero (valid r rp).1 (valid r rp).2).mpr ⟨loK, hiK, m⟩⟩

#print axioms rankCutValue_mem_index
#print axioms expandRankRun_mem
#print axioms expandRankRuns_spec

end BaselineAudit
