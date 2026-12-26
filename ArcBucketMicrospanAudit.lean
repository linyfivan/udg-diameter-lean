module

public import ArcBucketBreakpointsAudit
public import ArcBucketInteriorAudit
public import ArcExtremumCoverAudit
public import RankCacheContinuityAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcMicrospanCenters (active : Finset (ℕ × ℕ))
    (saved : (ℕ × ℕ) → List (ℝ × (ℝ × ℝ))) (sample : ℝ) : List (ℝ × ℝ) :=
  active.toList.filterMap fun p ↦ (arcEndLookup sample (saved p)).map Prod.snd

private theorem mem_arcBucketCenter {A : Type*} (center : A → ℝ × ℝ)
    (assignments : Finset ((ℕ × ℕ) × A)) (p : ℕ × ℕ) (c : ℝ × ℝ) :
    c ∈ (arcBucketCenters center assignments p).toFinset ↔
      ∃ r, (p, r) ∈ assignments ∧ center r = c := by
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨⟨q, r⟩, present, same⟩ := List.mem_map.mp h
    obtain ⟨record, eq⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp present)
    change q = p at eq
    subst q
    exact ⟨r, record, same⟩
  · rintro ⟨r, present, eq⟩
    exact List.mem_map.mpr ⟨(p, r), Finset.mem_toList.mpr
      (Finset.mem_filter.mpr ⟨present, rfl⟩), eq⟩

private theorem LowerEnvelopeMergeTree.continuous_value (t : LowerEnvelopeMergeTree)
    (wantMin : Bool) (R : ℝ) : Continuous (t.value wantMin R) := by
  induction t with
  | leaf p => exact continuous_lowerCircularArc R p.1 p.2
  | join l r hl hr =>
    cases wantMin
    · exact hl.max hr
    · exact hl.min hr

public theorem arcBucketMicrospan_envelope {A : Type*} (records : Finset A)
    (start stop : A → ℕ) {depth fanout : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth)
    (layout : tree.isRankLayout) (branching : tree.disjointFanout fanout)
    (cut : ℕ → ℝ) (order : Monotone cut) (baseCuts : Finset ℝ)
    (center : A → ℝ × ℝ) (R : ℝ) (wantMin : Bool)
    (bounds : ∀ r ∈ records, tree.block.1 ≤ start r ∧ start r < stop r ∧ stop r ≤ tree.block.2)
    (saved : (ℕ × ℕ) → List (ℝ × (ℝ × ℝ))) (value : (ℕ × ℕ) → ℝ → ℝ)
    (bucketValid : ∀ p ∈ (arcBucketAssignments records start stop tree).image Prod.fst,
      isCommonLowerEnvelope wantMin R (cut p.1) (cut p.2)
        (arcBucketCenters center (arcBucketAssignments records start stop tree) p).toFinset
        (value p) (saved p))
    {k : ℕ} {a b sample : ℝ} (left : cut k ≤ a) (right : b ≤ cut (k + 1))
    (sampleIn : sample ∈ Ioo a b)
    (noneInside : ∀ z ∈ arcBucketBreakpoints baseCuts
      ((arcBucketAssignments records start stop tree).image Prod.fst) saved, z ∉ Ioo a b)
    (target : ℝ → ℝ) (continuousTarget : Continuous target)
    (targetBest : ∀ z ∈ Ioo a b, attainsArcExtremum wantMin
      (fun r ↦ lowerCircularArc R (center r).1 (center r).2 z)
      {r | r ∈ records ∧ z ∈ Icc (cut (start r)) (cut (stop r))} (target z)) :
    let occupied := (arcBucketAssignments records start stop tree).image Prod.fst
    let active := occupied.filter (fun p ↦ k ∈ Ico p.1 p.2)
    let candidates := arcMicrospanCenters active saved sample
    ∃ t, balancedLowerEnvelopeTree (Nat.clog 2 candidates.length) candidates = some t ∧
      arcEndListValid (representsLowerHeight R target) a b (t.envelope wantMin R a b) ∧
      (t.envelope wantMin R a b).length ≤ depth + 1 ∧
      t.mergeInputVolume wantMin R a b ≤ Nat.clog 2 (depth + 1) * (depth + 1) := by
  let assignments := arcBucketAssignments records start stop tree
  let occupied := assignments.image Prod.fst
  let active := occupied.filter (fun p ↦ k ∈ Ico p.1 p.2)
  let candidates := arcMicrospanCenters active saved sample
  let height := fun (c : ℝ × ℝ) (z : ℝ) ↦ lowerCircularArc R c.1 c.2 z
  have positive : a < b := sampleIn.1.trans sampleIn.2
  have chosen (p : ℕ × ℕ) (mem : p ∈ active) :
      ∃ q ∈ saved p, arcEndLookup sample (saved p) = some q ∧
        q.2 ∈ candidates ∧ ∀ z ∈ Icc a b, representsLowerHeight R (value p) q.2 z := by
    obtain ⟨present, atAtom⟩ := Finset.mem_filter.mp mem
    obtain ⟨q, member, found, meaning⟩ := arcBucketMicrospan_lookup baseCuts occupied saved
      cut order _ present atAtom (bucketValid p present).1 left right sampleIn noneInside
    exact ⟨q, member, found, List.mem_filterMap.mpr
      ⟨p, Finset.mem_toList.mpr mem, Option.map_eq_some_iff.mpr ⟨q, found, rfl⟩⟩, meaning⟩
  have candidateSource (c : ℝ × ℝ) (mem : c ∈ candidates) :
      ∃ p ∈ active, ∀ z ∈ Icc a b, representsLowerHeight R (value p) c z := by
    obtain ⟨p, present, mapped⟩ := List.mem_filterMap.mp mem
    obtain ⟨q, found, eq⟩ := Option.map_eq_some_iff.mp mapped
    have act := Finset.mem_toList.mp present
    obtain ⟨q', _, found', _, meaning⟩ := chosen p act
    have same := Option.some.inj (found.symm.trans found')
    refine ⟨p, act, ?_⟩
    rw [← eq, same]
    exact meaning
  have covers (z : ℝ) (inside : z ∈ Ioo a b) (r : A) :
      r ∈ records ∧ z ∈ Icc (cut (start r)) (cut (stop r)) ↔
        ∃ p ∈ active, (p, r) ∈ assignments := by
    have atom : z ∈ Ioo (cut k) (cut (k + 1)) := ⟨left.trans_lt inside.1, inside.2.trans_le right⟩
    constructor
    · intro mem
      obtain ⟨beginning, width, ending⟩ := bounds r mem.1
      obtain ⟨p, admission, atAtom⟩ := (arcBucketAssignments_interiorAtom records start stop tree
        layout cut order r beginning ending width atom).mpr mem
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem Prod.fst admission, atAtom⟩, admission⟩
    · rintro ⟨p, act, admission⟩
      have rMem := ((arcBucketAssignments_mem records start stop tree p r).mp admission).1
      obtain ⟨beginning, width, ending⟩ := bounds r rMem
      exact (arcBucketAssignments_interiorAtom records start stop tree layout cut order
        r beginning ending width atom).mp ⟨p, admission, (Finset.mem_filter.mp act).2⟩
  have nonempty : candidates ≠ [] := by
    obtain ⟨r, mem, _⟩ := (targetBest sample sampleIn).1
    obtain ⟨p, act, _⟩ := (covers sample sampleIn r).mp mem
    obtain ⟨q, _, _, member, _⟩ := chosen p act
    exact fun h ↦ by simp [h] at member
  have full (c : ℝ × ℝ) (mem : c ∈ candidates) (z : ℝ) (inside : z ∈ Icc a b) :
      0 ≤ R - (z - c.1)^2 := by
    obtain ⟨p, _, meaning⟩ := candidateSource c mem
    exact (meaning z inside).1
  obtain ⟨t, built, valid, length, volume⟩ :=
    balancedLowerEnvelopeTree_envelope wantMin R a b candidates positive nonempty full
  have exactOpen : EqOn (t.value wantMin R) target (Ioo a b) := by
    intro z inside
    have closed : z ∈ Icc a b := ⟨inside.1.le, inside.2.le⟩
    have localBest (p : ℕ × ℕ) (act : p ∈ active) :
        attainsArcExtremum wantMin (fun r ↦ height (center r) z)
          {r | (p, r) ∈ assignments} (value p z) := by
      have bucket := bucketValid p (Finset.mem_filter.mp act).1
      obtain ⟨q, member, _, _, meaning⟩ := chosen p act
      have atBucket : z ∈ Icc (cut p.1) (cut p.2) :=
        ⟨((order (Finset.mem_filter.mp act).2.1).trans left).trans closed.1,
          closed.2.trans (right.trans (order (Finset.mem_filter.mp act).2.2))⟩
      obtain ⟨r, admission, eq⟩ := (mem_arcBucketCenter center assignments p q.2).mp (bucket.2.1 q member)
      refine ⟨⟨r, admission, ?_⟩, ?_⟩
      · change height (center r) z = _
        rw [eq]
        exact (meaning z closed).2
      · intro r admission
        exact bucket.2.2 z atBucket (center r)
          ((mem_arcBucketCenter center assignments p (center r)).mpr ⟨r, admission, rfl⟩)
    have outerBest : attainsArcExtremum wantMin (fun p ↦ value p z)
        (active : Set (ℕ × ℕ)) (t.value wantMin R z) := by
      obtain ⟨q, member, _, meaning⟩ := arcEndLookup_spec _ _ valid.1 positive closed
      have qMem := List.mem_toFinset.mp (valid.2.1 q member)
      obtain ⟨p, act, source⟩ := candidateSource q.2 qMem
      refine ⟨⟨p, act, (source z closed).2.symm.trans meaning.2⟩, ?_⟩
      intro p act
      obtain ⟨r, _, _, rMem, description⟩ := chosen p act
      have best := valid.2.2 z closed r.2 (List.mem_toFinset.mpr rMem)
      change arcHeightCombine wantMin (t.value wantMin R z) (value p z) = _
      rw [← (description z closed).2]
      exact best
    exact attainsArcExtremum_unique
      (attainsArcExtremum_of_cover wantMin (fun r ↦ height (center r) z)
        (active : Set (ℕ × ℕ)) (fun p ↦ {r | (p, r) ∈ assignments})
        {r | r ∈ records ∧ z ∈ Icc (cut (start r)) (cut (stop r))} (covers z inside)
        (fun p ↦ value p z) localBest outerBest)
      (targetBest z inside)
  have n : candidates.length ≤ depth + 1 := by
    apply (List.length_filterMap_le _ _).trans
    rw [Finset.length_toList]
    exact activeArcBuckets_card_le records start stop tree layout branching k
  refine ⟨t, built, arcEndListValid_congr_on_open _ positive
    (t.continuous_value wantMin R) continuousTarget exactOpen valid.1, ?_, ?_⟩
  · exact length.trans ((List.toFinset_card_le _).trans n)
  · exact volume.trans (Nat.mul_le_mul (Nat.clog_mono_right _ n) n)

#print axioms arcBucketMicrospan_envelope

end BaselineAudit
