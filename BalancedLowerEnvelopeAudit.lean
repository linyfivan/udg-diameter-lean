module

public import CommonLowerEnvelopeTreeAudit

namespace BaselineAudit

open Set

@[expose] public def balancedLowerEnvelopeTree :
    ℕ → List (ℝ × ℝ) → Option LowerEnvelopeMergeTree
  | _, [] => none
  | _, [p] => some (.leaf p)
  | 0, _ :: _ :: _ => none
  | fuel + 1, a :: b :: tail => do
    let centers := a :: b :: tail
    let mid := centers.length / 2
    let left ← balancedLowerEnvelopeTree fuel (centers.take mid)
    let right ← balancedLowerEnvelopeTree fuel (centers.drop mid)
    pure (.join left right)

public theorem balancedLowerEnvelopeTree_spec (fuel : ℕ) (centers : List (ℝ × ℝ))
    (positive : 0 < centers.length) (capacity : centers.length ≤ 2 ^ fuel) :
    ∃ t, balancedLowerEnvelopeTree fuel centers = some t ∧
      t.height ≤ fuel ∧ t.leafCount = centers.length ∧ t.family = centers.toFinset := by
  induction fuel generalizing centers with
  | zero =>
    cases centers with
    | nil => simp at positive
    | cons a tail =>
      cases tail with
      | nil => exact ⟨.leaf a, rfl, by simp [LowerEnvelopeMergeTree.height],
          rfl, by simp [LowerEnvelopeMergeTree.family]⟩
      | cons b tail => simp at capacity
  | succ fuel ih =>
    cases centers with
    | nil => simp at positive
    | cons a tail =>
      cases tail with
      | nil => exact ⟨.leaf a, rfl, by simp [LowerEnvelopeMergeTree.height],
          rfl, by simp [LowerEnvelopeMergeTree.family]⟩
      | cons b tail =>
        let entire := a :: b :: tail
        let mid := entire.length / 2
        have large : 2 ≤ entire.length := by simp [entire]
        have cap' : entire.length ≤ 2 ^ fuel * 2 := by
          simpa only [pow_succ] using capacity
        have midLe : mid ≤ entire.length := by omega
        have lSize : (entire.take mid).length = mid := by simp [List.length_take, midLe]
        have rSize : (entire.drop mid).length = entire.length - mid := by simp
        obtain ⟨l, lBuilt, lHeight, lCount, lFamily⟩ :=
          ih (entire.take mid) (by rw [lSize]; omega) (by rw [lSize]; omega)
        obtain ⟨r, rBuilt, rHeight, rCount, rFamily⟩ :=
          ih (entire.drop mid) (by rw [rSize]; omega) (by rw [rSize]; omega)
        refine ⟨.join l r, ?_, ?_, ?_, ?_⟩
        · simp only [balancedLowerEnvelopeTree]
          change (do
            let left ← balancedLowerEnvelopeTree fuel (entire.take mid)
            let right ← balancedLowerEnvelopeTree fuel (entire.drop mid)
            pure (LowerEnvelopeMergeTree.join left right)) = some (LowerEnvelopeMergeTree.join l r)
          simp [lBuilt, rBuilt]
        · exact Nat.succ_le_succ (max_le lHeight rHeight)
        · change l.leafCount + r.leafCount = entire.length
          rw [lCount, rCount, lSize, rSize]
          omega
        · change l.family ∪ r.family = entire.toFinset
          rw [lFamily, rFamily, ← List.toFinset_append, List.take_append_drop]

public theorem balancedLowerEnvelopeTree_envelope (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    let digits := Nat.clog 2 centers.length
    ∃ t, balancedLowerEnvelopeTree digits centers = some t ∧
      isCommonLowerEnvelope wantMin R lo hi centers.toFinset (t.value wantMin R)
        (t.envelope wantMin R lo hi) ∧
      (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
      t.mergeInputVolume wantMin R lo hi ≤ digits * centers.length := by
  obtain ⟨t, built, height, count, family⟩ := balancedLowerEnvelopeTree_spec
    (Nat.clog 2 centers.length) centers (List.length_pos_iff.mpr nonempty) (Nat.le_pow_clog (by decide) _)
  have h : ∀ p ∈ t.family, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2 := by
    intro p mem
    rw [family, List.mem_toFinset] at mem
    exact full p mem
  obtain ⟨valid, length⟩ := t.envelope_spec wantMin R lo hi positive h
  rw [family] at valid length
  have volume := t.mergeInputVolume_le wantMin R lo hi positive h
  rw [count] at volume
  exact ⟨t, built, valid, length, volume.trans (Nat.mul_le_mul_right _ height)⟩

#print axioms balancedLowerEnvelopeTree_spec
#print axioms balancedLowerEnvelopeTree_envelope

end BaselineAudit
