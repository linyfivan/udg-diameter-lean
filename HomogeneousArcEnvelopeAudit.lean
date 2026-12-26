module

public import ArcBucketSweepAudit
public import ArcRealCutsAudit
import all CanonicalIntervalCoverAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def homogeneousArcEnvelope {A : Type*} (records : Finset A)
    (start stop : A → ℝ) (center : A → ℝ × ℝ) (wantMin : Bool) (R lo hi : ℝ) :
    List (ℝ × (ℝ × ℝ)) :=
  let cuts := arcInputCutSet records start stop lo hi
  let index := arcRealCutIndex cuts
  let cut := arcRealCut cuts hi
  let base := index lo
  let last := index hi
  let len := last - base
  let depth := Nat.clog 2 len
  let tree := canonicalRankLayout 2 depth base len
  let assignments := arcBucketAssignments records (index ∘ start) (index ∘ stop) tree
  let occupied := assignments.image Prod.fst
  let plan := arcBucketMergePlan center assignments
  let saved := fun p ↦ ((plan p).map fun t ↦ t.envelope wantMin R (cut p.1) (cut p.2)).getD []
  let breaks := arcBucketBreakpoints cuts occupied saved
  assembleMicrospanEnds (sweepLocalArcEnvelope wantMin R cut base last occupied saved)
    (cut base) (microspanStops breaks (cut base) (cut last))

public theorem homogeneousArcEnvelope_spec {A : Type*} (records : Finset A)
    (start stop : A → ℝ) (center : A → ℝ × ℝ) (wantMin : Bool) (R lo hi : ℝ)
    (positive : lo < hi)
    (bounds : ∀ r ∈ records, lo ≤ start r ∧ start r < stop r ∧ stop r ≤ hi)
    (full : ∀ r ∈ records, ∀ x ∈ Icc (start r) (stop r), 0 ≤ R - (x - (center r).1)^2)
    (target : ℝ → ℝ) (continuousTarget : Continuous target)
    (targetBest : ∀ x ∈ Ioo lo hi, attainsArcExtremum wantMin
      (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x)
      {r | r ∈ records ∧ x ∈ Icc (start r) (stop r)} (target x)) :
    let out := homogeneousArcEnvelope records start stop center wantMin R lo hi
    let digits := Nat.clog 2 (2 * records.card + 1)
    arcEndListValid (representsLowerHeight R target) lo hi out ∧
      out.length ≤ (2 * records.card + 1 + records.card * (1 + 2 * digits * 2)) * (digits + 1) := by
  let cuts := arcInputCutSet records start stop lo hi
  let index := arcRealCutIndex cuts
  let cut := arcRealCut cuts hi
  let base := index lo
  let last := index hi
  let len := last - base
  let depth := Nat.clog 2 len
  let tree := canonicalRankLayout 2 depth base len
  let startIndex := index ∘ start
  let stopIndex := index ∘ stop
  let assignments := arcBucketAssignments records startIndex stopIndex tree
  let occupied := assignments.image Prod.fst
  let plan := arcBucketMergePlan center assignments
  let saved := fun p ↦ ((plan p).map fun t ↦ t.envelope wantMin R (cut p.1) (cut p.2)).getD []
  let value := fun p ↦ ((plan p).map fun t ↦ t.value wantMin R).getD (fun _ ↦ 0)
  have frame := arcInputCutSet_encoding records start stop positive bounds
  change Monotone cut ∧ base < last ∧ last < cuts.card ∧ cut base = lo ∧ cut last = hi ∧
    (∀ i ≤ last, cut i ∈ cuts) ∧
      (∀ r ∈ records, base ≤ startIndex r ∧ startIndex r < stopIndex r ∧ stopIndex r ≤ last ∧
        cut (startIndex r) = start r ∧ cut (stopIndex r) = stop r) at frame
  obtain ⟨monotone, indexPositive, lastIn, leftEq, rightEq, cutMem, encoded⟩ := frame
  have nonempty : 0 < len := Nat.sub_pos_of_lt indexPositive
  have cap : len ≤ 2 ^ depth := Nat.le_pow_clog (by decide) _
  have root : tree.block = (base, last) := by
    rw [canonicalRankLayout_block]
    congr 1
    exact Nat.add_sub_of_le indexPositive.le
  have layout := canonicalRankLayout_valid 2 depth base len (by decide) nonempty cap
  have branching := canonicalRankLayout_disjointFanout 2 depth base len (by decide) nonempty cap
  have indexBounds (r : A) (mem : r ∈ records) :
      tree.block.1 ≤ startIndex r ∧ startIndex r < stopIndex r ∧ stopIndex r ≤ tree.block.2 := by
    obtain ⟨a, b, c, _, _⟩ := encoded r mem
    simpa only [root] using And.intro a (And.intro b c)
  have geometry (r : A) (mem : r ∈ records) (x : ℝ)
      (within : x ∈ Icc (cut (startIndex r)) (cut (stopIndex r))) : 0 ≤ R - (x - (center r).1)^2 := by
    obtain ⟨_, _, _, startEq, stopEq⟩ := encoded r mem
    rw [startEq, stopEq] at within
    exact full r mem x within
  have settled (p : ℕ × ℕ) (present : p ∈ occupied) :
      isCommonLowerEnvelope wantMin R (cut p.1) (cut p.2)
        (arcBucketCenters center assignments p).toFinset (value p) (saved p) ∧
        (saved p).length ≤ (arcBucketCenters center assignments p).length := by
    obtain ⟨⟨block, r⟩, admission, same⟩ := Finset.mem_image.mp present
    change block = p at same
    subst block
    have pMem := ((arcBucketAssignments_mem records startIndex stopIndex tree p r).mp admission).2
    have width := rankIntervalBlocks_positive tree layout pMem
    have finalRank := ((rankIntervalBlocks_mem_iff (k := p.2 - 1) tree layout).mp
      ⟨p, pMem, by omega, by omega⟩).1.2
    have lastBound : p.2 ≤ last := by rw [root] at finalRank; omega
    have span : cut p.1 < cut p.2 := arcRealCut_strict hi width (lastBound.trans_lt lastIn)
    obtain ⟨t, built, exactBucket, length, _⟩ := arcBucketMergePlan_envelope records startIndex stopIndex tree
      layout cut monotone center R wantMin indexBounds geometry p span present
    change plan p = some t at built
    simpa [saved, value, built] using And.intro exactBucket length
  have domainPositive : cut base < cut last := by rw [leftEq, rightEq]; exact positive
  have codeBest (x : ℝ) (within : x ∈ Ioo (cut base) (cut last)) :
      attainsArcExtremum wantMin (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x)
        {r | r ∈ records ∧ x ∈ Icc (cut (startIndex r)) (cut (stopIndex r))} (target x) := by
    rw [leftEq, rightEq] at within
    have same : {r | r ∈ records ∧ x ∈ Icc (cut (startIndex r)) (cut (stopIndex r))} =
        {r | r ∈ records ∧ x ∈ Icc (start r) (stop r)} := by
      ext r
      apply and_congr_right
      intro mem
      obtain ⟨_, _, _, s, t⟩ := encoded r mem
      rw [s, t]
    rw [same]
    exact targetBest x within
  obtain ⟨valid, length⟩ := sweepLocalArcEnvelope_global records startIndex stopIndex tree layout branching
    cut monotone indexPositive domainPositive cuts (fun i _ h ↦ cutMem i h) center R wantMin indexBounds
    saved value (fun p mem ↦ (settled p mem).1) (fun p mem ↦ (settled p mem).2)
    target continuousTarget codeBest
  let out := homogeneousArcEnvelope records start stop center wantMin R lo hi
  change arcEndListValid (representsLowerHeight R target) (cut base) (cut last) out at valid
  rw [leftEq, rightEq] at valid
  change out.length ≤ (cuts.card + assignments.card - 1) * (depth + 1) at length
  have cutsBound : cuts.card ≤ 2 * records.card + 2 := arcInputCutSet_card_le records start stop lo hi
  have volume := arcBucketAssignments_card_le records startIndex stopIndex depth base len nonempty cap
  have depthBound : depth ≤ Nat.clog 2 (2 * records.card + 1) := by
    apply Nat.clog_mono_right
    change last - base ≤ _
    change last < cuts.card at lastIn
    change cuts.card ≤ _ at cutsBound
    omega
  let digits := Nat.clog 2 (2 * records.card + 1)
  have assignmentBound : assignments.card ≤ records.card * (1 + 2 * digits * 2) :=
    volume.trans (Nat.mul_le_mul_left records.card
      (Nat.add_le_add_left (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_left 2 depthBound)) 1))
  refine ⟨valid, length.trans (Nat.mul_le_mul ?_ (Nat.add_le_add_right depthBound 1))⟩
  calc
    _ ≤ (2 * records.card + 2 + records.card * (1 + 2 * digits * 2)) - 1 :=
      Nat.sub_le_sub_right (Nat.add_le_add cutsBound assignmentBound) 1
    _ = _ := by
      suffices arithmetic : ∀ x y : ℕ, x + 2 + y - 1 = x + 1 + y from arithmetic _ _
      intro x y
      omega

#print axioms homogeneousArcEnvelope_spec

end BaselineAudit
