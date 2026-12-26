module

public import DenseRankCompressionAudit

namespace BaselineAudit

public theorem compressedRank_mono {cuts : Finset ℕ} (zero : 0 ∈ cuts) :
    Monotone (compressedRank cuts zero) := by
  intro x y ordered
  exact (rankCutIndex_le_iff (rankAtomLeft_mem_le cuts zero x).1 (rankAtomLeft_mem_le cuts zero y).1).mpr
    (rankAtomLeft_mono cuts zero ordered)

public theorem compressedRank_interval {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {domain lo hi j : ℕ} (terminal : domain ∈ cuts) (positive : lo < hi) (fit : hi ≤ domain) :
    compressedRank cuts zero lo ≤ j ∧ j < compressedRank cuts zero (hi - 1) + 1 ↔
      ∃ k, lo ≤ k ∧ k < hi ∧ compressedRank cuts zero k = j := by
  constructor
  · rintro ⟨lower, upper⟩
    have last : hi - 1 < domain := by omega
    have ending := (compressedRank_range zero terminal).mpr ⟨hi - 1, last, rfl⟩
    obtain ⟨w, _, atW⟩ := (compressedRank_range zero terminal).mp (show j < rankCutIndex cuts domain by omega)
    let cut := rankAtomLeft cuts zero w
    have cMem : cut ∈ cuts := (rankAtomLeft_mem_le cuts zero w).1
    have lastMem := (rankAtomLeft_mem_le cuts zero (hi - 1)).1
    have startMem := (rankAtomLeft_mem_le cuts zero lo).1
    change rankCutIndex cuts cut = j at atW
    change j < rankCutIndex cuts (rankAtomLeft cuts zero (hi - 1)) + 1 at upper
    have cEnd : cut ≤ hi - 1 :=
      ((rankCutIndex_le_iff cMem lastMem).mp (show rankCutIndex cuts cut ≤
        rankCutIndex cuts (rankAtomLeft cuts zero (hi - 1)) by omega)).trans
        (rankAtomLeft_mem_le cuts zero (hi - 1)).2
    by_cases begins : lo ≤ cut
    · refine ⟨cut, begins, by omega, ?_⟩
      rw [compressedRank, rankAtomLeft_eq_self zero cMem, atW]
    · have before : cut ≤ rankAtomLeft cuts zero lo :=
        (rankAtomLeft_cut_iff cuts zero lo cMem).mpr (by omega)
      have after : rankAtomLeft cuts zero lo ≤ cut := by
        apply (rankCutIndex_le_iff startMem cMem).mp
        rw [atW]
        exact lower
      refine ⟨lo, le_rfl, positive, ?_⟩
      rw [compressedRank, le_antisymm after before, atW]
  · rintro ⟨k, lower, upper, rfl⟩
    exact ⟨compressedRank_mono zero lower,
      Nat.lt_succ_of_le (compressedRank_mono zero (by omega))⟩

public theorem compressedRank_interval_forall {cuts : Finset ℕ} (zero : 0 ∈ cuts)
    {domain lo hi : ℕ} (terminal : domain ∈ cuts) (positive : lo < hi) (fit : hi ≤ domain)
    (P : ℕ → Prop) :
    (∀ j, compressedRank cuts zero lo ≤ j → j < compressedRank cuts zero (hi - 1) + 1 → P j) ↔
      ∀ k, lo ≤ k → k < hi → P (compressedRank cuts zero k) := by
  constructor
  · intro h k loK hiK
    obtain ⟨a, b⟩ := (compressedRank_interval zero terminal positive fit).mpr ⟨k, loK, hiK, rfl⟩
    exact h _ a b
  · intro h j loJ hiJ
    obtain ⟨k, loK, hiK, rfl⟩ := (compressedRank_interval zero terminal positive fit).mp ⟨loJ, hiJ⟩
    exact h k loK hiK

#print axioms compressedRank_mono
#print axioms compressedRank_interval
#print axioms compressedRank_interval_forall

end BaselineAudit
