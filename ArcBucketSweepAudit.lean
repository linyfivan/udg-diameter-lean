module

public import ArcAtomSearchAudit
public import ArcBucketMicrospanAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def sweepLocalArcEnvelope (wantMin : Bool) (R : ℝ)
    (cut : ℕ → ℝ) (base last : ℕ) (occupied : Finset (ℕ × ℕ))
    (saved : (ℕ × ℕ) → List (ℝ × (ℝ × ℝ))) (lo hi : ℝ) :
    List (ℝ × (ℝ × ℝ)) :=
  let sample := (lo + hi) / 2
  let atom := (arcAtomSearch cut base last sample).1
  let active := occupied.filter (fun p ↦ atom ∈ Ico p.1 p.2)
  let centers := arcMicrospanCenters active saved sample
  let plan := balancedLowerEnvelopeTree (Nat.clog 2 centers.length) centers
  (plan.map fun t ↦ t.envelope wantMin R lo hi).getD []

public theorem sweepLocalArcEnvelope_global {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth fanout : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (branching : tree.disjointFanout fanout)
    (cut : ℕ → ℝ) (order : Monotone cut) {base last : ℕ} (indexPositive : base < last)
    (positive : cut base < cut last)
    (baseCuts : Finset ℝ) (hasCuts : ∀ i, base ≤ i → i ≤ last → cut i ∈ baseCuts)
    (center : A → ℝ × ℝ) (R : ℝ) (wantMin : Bool)
    (bounds : ∀ r ∈ records, tree.block.1 ≤ start r ∧ start r < stop r ∧ stop r ≤ tree.block.2)
    (saved : (ℕ × ℕ) → List (ℝ × (ℝ × ℝ))) (value : (ℕ × ℕ) → ℝ → ℝ)
    (bucketValid : ∀ p ∈ (arcBucketAssignments records start stop tree).image Prod.fst,
      isCommonLowerEnvelope wantMin R (cut p.1) (cut p.2)
        (arcBucketCenters center (arcBucketAssignments records start stop tree) p).toFinset
        (value p) (saved p))
    (count : ∀ p ∈ (arcBucketAssignments records start stop tree).image Prod.fst,
      (saved p).length ≤ (arcBucketCenters center (arcBucketAssignments records start stop tree) p).length)
    (target : ℝ → ℝ) (continuousTarget : Continuous target)
    (targetBest : ∀ z ∈ Ioo (cut base) (cut last), attainsArcExtremum wantMin
      (fun r ↦ lowerCircularArc R (center r).1 (center r).2 z)
      {r | r ∈ records ∧ z ∈ Icc (cut (start r)) (cut (stop r))} (target z)) :
    let assignments := arcBucketAssignments records start stop tree
    let occupied := assignments.image Prod.fst
    let breaks := arcBucketBreakpoints baseCuts occupied saved
    let out := assembleMicrospanEnds (sweepLocalArcEnvelope wantMin R cut base last occupied saved)
      (cut base) (microspanStops breaks (cut base) (cut last))
    arcEndListValid (representsLowerHeight R target) (cut base) (cut last) out ∧
      out.length ≤ (baseCuts.card + assignments.card - 1) * (depth + 1) := by
  let assignments := arcBucketAssignments records start stop tree
  let occupied := assignments.image Prod.fst
  let breaks := arcBucketBreakpoints baseCuts occupied saved
  let build := sweepLocalArcEnvelope wantMin R cut base last occupied saved
  have original (i : ℕ) (lo : base ≤ i) (hi : i ≤ last) : cut i ∈ breaks :=
    Finset.mem_union.mpr (Or.inl (hasCuts i lo hi))
  have localCert (a b : ℝ) (left : cut base ≤ a) (right : b ≤ cut last) (positive : a < b)
      (empty : ∀ z ∈ breaks, z ∉ Ioo a b) :
      arcEndListValid (representsLowerHeight R target) a b (build a b) ∧
        (build a b).length ≤ depth + 1 := by
    let sample := (a + b) / 2
    have sampleIn : sample ∈ Ioo a b := ⟨by dsimp [sample]; linarith, by dsimp [sample]; linarith⟩
    let k := (arcAtomSearch cut base last sample).1
    obtain ⟨_, _, insideLo, insideHi, _⟩ := arcAtomSearch_microspan cut order indexPositive
      left right sampleIn (fun i lo hi ↦ empty _ (original i lo hi))
    obtain ⟨t, planned, valid, length, _⟩ :=
      arcBucketMicrospan_envelope records start stop tree layout branching cut order baseCuts
        center R wantMin bounds saved value bucketValid (k := k)
        insideLo insideHi sampleIn empty target continuousTarget
        (fun z inZ ↦ targetBest z ⟨left.trans_lt inZ.1, inZ.2.trans_le right⟩)
    have buildEq : build a b = t.envelope wantMin R a b := by
      unfold build sweepLocalArcEnvelope
      dsimp only
      rw [planned]
      rfl
    rw [buildEq]
    exact ⟨valid, length⟩
  have ⟨valid, length⟩ := assembleMicrospanEnds_spec breaks positive
    (original base le_rfl indexPositive.le) (original last indexPositive.le le_rfl)
    (representsLowerHeight R target) (depth + 1) build localCert
  exact ⟨valid, length.trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right
    (arcBucketBreakpoints_card_le_assignments baseCuts center assignments saved count) 1))⟩

#print axioms sweepLocalArcEnvelope_global

end BaselineAudit
