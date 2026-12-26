module

public import ArcBucketAssignmentAudit
public import BalancedLowerEnvelopeAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcBucketCenters {A : Type*} (center : A → ℝ × ℝ)
    (assignments : Finset ((ℕ × ℕ) × A)) (p : ℕ × ℕ) : List (ℝ × ℝ) :=
  ((assignments.filter (fun entry ↦ entry.1 = p)).toList.map fun entry ↦ center entry.2)

@[expose] public noncomputable def arcBucketMergePlan {A : Type*} (center : A → ℝ × ℝ)
    (assignments : Finset ((ℕ × ℕ) × A)) (p : ℕ × ℕ) : Option LowerEnvelopeMergeTree :=
  let centers := arcBucketCenters center assignments p
  balancedLowerEnvelopeTree (Nat.clog 2 centers.length) centers

public theorem arcBucketMergePlan_envelope {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (cut : ℕ → ℝ) (order : Monotone cut)
    (center : A → ℝ × ℝ) (R : ℝ) (wantMin : Bool)
    (bounds : ∀ r ∈ records, tree.block.1 ≤ start r ∧ start r < stop r ∧ stop r ≤ tree.block.2)
    (full : ∀ r ∈ records, ∀ x ∈ Icc (cut (start r)) (cut (stop r)),
      0 ≤ R - (x - (center r).1)^2)
    (p : ℕ × ℕ) (positive : cut p.1 < cut p.2)
    (occupied : p ∈ (arcBucketAssignments records start stop tree).image Prod.fst) :
    let assignments := arcBucketAssignments records start stop tree
    let centers := arcBucketCenters center assignments p
    ∃ t, arcBucketMergePlan center assignments p = some t ∧
      isCommonLowerEnvelope wantMin R (cut p.1) (cut p.2) centers.toFinset
        (t.value wantMin R) (t.envelope wantMin R (cut p.1) (cut p.2)) ∧
      (t.envelope wantMin R (cut p.1) (cut p.2)).length ≤ centers.length ∧
      t.mergeInputVolume wantMin R (cut p.1) (cut p.2) ≤ Nat.clog 2 centers.length * centers.length := by
  let assignments := arcBucketAssignments records start stop tree
  let centers := arcBucketCenters center assignments p
  have nonempty : centers ≠ [] := by
    obtain ⟨⟨block, record⟩, mem, eq⟩ := Finset.mem_image.mp occupied
    change block = p at eq
    subst block
    have member : center record ∈ centers := List.mem_map.mpr
      ⟨(p, record), Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨mem, rfl⟩), rfl⟩
    exact fun h ↦ by simp [h] at member
  have available : ∀ c ∈ centers, ∀ x ∈ Icc (cut p.1) (cut p.2), 0 ≤ R - (x - c.1)^2 := by
    intro c mem x inside
    obtain ⟨⟨block, record⟩, atBucket, eq⟩ := List.mem_map.mp mem
    obtain ⟨present, blockEq⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp atBucket)
    change block = p at blockEq
    change center record = c at eq
    subst block
    subst c
    have recordMem := ((arcBucketAssignments_mem records start stop tree p record).mp present).1
    obtain ⟨beginning, width, ending⟩ := bounds record recordMem
    have source := (arcBucketAssignments_exact records start stop tree layout cut order record
      beginning ending width x).mp ⟨p, present, inside⟩
    exact full record recordMem x source.2
  obtain ⟨t, built, valid, count, volume⟩ :=
    balancedLowerEnvelopeTree_envelope wantMin R (cut p.1) (cut p.2) centers
      positive nonempty available
  exact ⟨t, built, valid, count.trans (List.toFinset_card_le centers), volume⟩

public theorem arcBucketCenters_total_length {A : Type*} (center : A → ℝ × ℝ)
    (assignments : Finset ((ℕ × ℕ) × A)) :
    (∑ p ∈ assignments.image Prod.fst, (arcBucketCenters center assignments p).length) =
      assignments.card := by
  classical
  simp only [arcBucketCenters, List.length_map, Finset.length_toList]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (fun a mem ↦ Finset.mem_image_of_mem Prod.fst mem)).symm

#print axioms arcBucketMergePlan_envelope
#print axioms arcBucketCenters_total_length

end BaselineAudit
