module

public import ArcMicrospanPartitionAudit
public import IntervalRankAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcAtomSearch (cut : ℕ → ℝ)
    (base last : ℕ) (sample : ℝ) : ℕ × ℕ :=
  prefixCut (fun k ↦ decide (cut (k + 1) < sample)) base (last - base)

public theorem arcAtomSearch_microspan {base last : ℕ} (cut : ℕ → ℝ) (sorted : Monotone cut)
    {a b sample : ℝ} (indices : base < last) (left : cut base ≤ a) (right : b ≤ cut last)
    (sampleIn : sample ∈ Ioo a b)
    (noCut : ∀ i, base ≤ i → i ≤ last → cut i ∉ Ioo a b) :
    let result := arcAtomSearch cut base last sample
    base ≤ result.1 ∧ result.1 < last ∧
      cut result.1 ≤ a ∧ b ≤ cut (result.1 + 1) ∧
      result.2 ≤ Nat.clog 2 (last - base + 1) := by
  obtain ⟨k, lo, hi, before, after⟩ := microspan_inside_cutAtom cut indices left right noCut
  have beforeK (i : ℕ) : (decide (cut (i + 1) < sample)) = true ↔ i < k := by
    rw [decide_eq_true_eq]
    constructor
    · intro pass
      by_contra! later
      exact (pass.trans sampleIn.2).not_ge (after.trans (sorted (Nat.succ_le_succ later)))
    · intro earlier
      exact ((sorted (Nat.succ_le_of_lt earlier)).trans before).trans_lt sampleIn.1
  have eq : (arcAtomSearch cut base last sample).1 = k :=
    prefixCut_eq _ _ _ _ lo (by omega) (fun i _ _ ↦ by
      rw [decide_eq_decide]
      simpa only [decide_eq_true_eq] using beforeK i)
  have fit : last - base < 2 ^ Nat.clog 2 (last - base + 1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  dsimp only
  rw [eq]
  exact ⟨lo, hi, before, after, prefixCut_probes_le _ _ _ _ fit⟩

#print axioms arcAtomSearch_microspan

end BaselineAudit
