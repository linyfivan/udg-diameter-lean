module

public import ArcEndLookupAudit
public import ArcBucketMergeAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcBucketBreakpoints {B A : Type*}
    (baseCuts : Finset ℝ) (buckets : Finset B) (saved : B → List (ℝ × A)) : Finset ℝ :=
  baseCuts ∪ buckets.biUnion (fun p ↦ ((saved p).map Prod.fst).toFinset)

public theorem arcBucketBreakpoints_card_le {B A : Type*}
    (baseCuts : Finset ℝ) (buckets : Finset B) (saved : B → List (ℝ × A)) :
    (arcBucketBreakpoints baseCuts buckets saved).card ≤
      baseCuts.card + ∑ p ∈ buckets, (saved p).length := by
  unfold arcBucketBreakpoints
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add_left
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ ↦ ?_)
  simpa only [List.length_map] using (List.toFinset_card_le ((saved p).map Prod.fst))

public theorem arcBucketBreakpoints_card_le_assignments {A : Type*}
    (baseCuts : Finset ℝ) (center : A → ℝ × ℝ) (assignments : Finset ((ℕ × ℕ) × A))
    (saved : (ℕ × ℕ) → List (ℝ × (ℝ × ℝ)))
    (count : ∀ p ∈ assignments.image Prod.fst,
      (saved p).length ≤ (arcBucketCenters center assignments p).length) :
    (arcBucketBreakpoints baseCuts (assignments.image Prod.fst) saved).card ≤
      baseCuts.card + assignments.card := by
  rw [← arcBucketCenters_total_length center assignments]
  exact (arcBucketBreakpoints_card_le baseCuts _ saved).trans
    (Nat.add_le_add_left (Finset.sum_le_sum count) _)

public theorem arcBucketMicrospan_lookup {A : Type*} (baseCuts : Finset ℝ)
    (buckets : Finset (ℕ × ℕ)) (saved : (ℕ × ℕ) → List (ℝ × A))
    (cut : ℕ → ℝ) (order : Monotone cut) (meaning : A → ℝ → Prop)
    {p : ℕ × ℕ} (bucket : p ∈ buckets) {k : ℕ} (active : k ∈ Ico p.1 p.2)
    (valid : arcEndListValid meaning (cut p.1) (cut p.2) (saved p))
    {a b sample : ℝ} (left : cut k ≤ a) (right : b ≤ cut (k + 1))
    (sampleIn : sample ∈ Ioo a b)
    (noneInside : ∀ z ∈ arcBucketBreakpoints baseCuts buckets saved, z ∉ Ioo a b) :
    ∃ q ∈ saved p, arcEndLookup sample (saved p) = some q ∧ ∀ z ∈ Icc a b, meaning q.2 z := by
  have noStop : ∀ q ∈ saved p, q.1 ∉ Ioo a b := by
    intro q present
    apply noneInside
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨p, bucket, List.mem_toFinset.mpr (List.mem_map.mpr ⟨q, present, rfl⟩)⟩))
  exact arcEndLookup_closedMicrospan meaning (saved p) valid
    ((order active.1).trans left) (right.trans (order active.2)) sampleIn noStop

#print axioms arcBucketBreakpoints_card_le
#print axioms arcBucketBreakpoints_card_le_assignments
#print axioms arcBucketMicrospan_lookup

end BaselineAudit
