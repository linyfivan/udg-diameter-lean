module

public import CommonLowerEnvelopeMergeAudit

namespace BaselineAudit

open Set

public inductive LowerEnvelopeMergeTree
  | leaf (center : ℝ × ℝ)
  | join (left right : LowerEnvelopeMergeTree)

@[expose] public def LowerEnvelopeMergeTree.leafCount : LowerEnvelopeMergeTree → ℕ
  | .leaf _ => 1
  | .join left right => left.leafCount + right.leafCount

@[expose] public def LowerEnvelopeMergeTree.height : LowerEnvelopeMergeTree → ℕ
  | .leaf _ => 0
  | .join left right => max left.height right.height + 1

@[expose] public noncomputable def LowerEnvelopeMergeTree.family :
    LowerEnvelopeMergeTree → Finset (ℝ × ℝ)
  | .leaf p => {p}
  | .join left right => left.family ∪ right.family

@[expose] public noncomputable def LowerEnvelopeMergeTree.value (wantMin : Bool) (R : ℝ) :
    LowerEnvelopeMergeTree → ℝ → ℝ
  | .leaf p, x => lowerCircularArc R p.1 p.2 x
  | .join left right, x => arcHeightCombine wantMin (left.value wantMin R x) (right.value wantMin R x)

@[expose] public noncomputable def LowerEnvelopeMergeTree.envelope (wantMin : Bool)
    (R lo hi : ℝ) : LowerEnvelopeMergeTree → List (ℝ × (ℝ × ℝ))
  | .leaf p => [(hi, p)]
  | .join left right => coalesceArcEnds
    (mergeLowerEnvelopeLists wantMin R lo (left.envelope wantMin R lo hi) (right.envelope wantMin R lo hi))

@[expose] public noncomputable def LowerEnvelopeMergeTree.mergeInputVolume (wantMin : Bool)
    (R lo hi : ℝ) : LowerEnvelopeMergeTree → ℕ
  | .leaf _ => 0
  | .join left right =>
    left.mergeInputVolume wantMin R lo hi + right.mergeInputVolume wantMin R lo hi +
      ((left.envelope wantMin R lo hi).length + (right.envelope wantMin R lo hi).length)

private theorem LowerEnvelopeMergeTree.family_card_le (t : LowerEnvelopeMergeTree) :
    t.family.card ≤ t.leafCount := by
  induction t with
  | leaf p => simp [family, leafCount]
  | join l r ihL ihR => exact (Finset.card_union_le _ _).trans (Nat.add_le_add ihL ihR)

public theorem LowerEnvelopeMergeTree.envelope_spec (t : LowerEnvelopeMergeTree)
    (wantMin : Bool) (R lo hi : ℝ) (positive : lo < hi)
    (full : ∀ p ∈ t.family, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    isCommonLowerEnvelope wantMin R lo hi t.family (t.value wantMin R)
      (t.envelope wantMin R lo hi) ∧ (t.envelope wantMin R lo hi).length ≤ t.family.card := by
  induction t with
  | leaf p =>
    have pMem : p ∈ (leaf p).family := by simp [family]
    refine ⟨⟨⟨positive, le_rfl, fun x hx ↦ ⟨full p pMem x hx, rfl⟩, rfl⟩, ?_, ?_⟩, ?_⟩
    · intro record mem
      have eq : record = (hi, p) := by simpa [envelope] using mem
      simpa only [eq] using pMem
    · intro x _ q mem
      have eq : q = p := by simpa [family] using mem
      subst q
      cases wantMin <;> simp [arcHeightCombine, value]
    · simp [envelope, family]
  | join l r ihL ihR =>
    have hl := (ihL (fun p mem ↦ full p (Finset.mem_union.mpr (Or.inl mem)))).1
    have hr := (ihR (fun p mem ↦ full p (Finset.mem_union.mpr (Or.inr mem)))).1
    exact mergeCommonLowerEnvelope_spec wantMin R lo hi l.family r.family _ _ _ _ hl hr full

public theorem LowerEnvelopeMergeTree.mergeInputVolume_le (t : LowerEnvelopeMergeTree)
    (wantMin : Bool) (R lo hi : ℝ) (positive : lo < hi)
    (full : ∀ p ∈ t.family, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    t.mergeInputVolume wantMin R lo hi ≤ t.height * t.leafCount := by
  induction t with
  | leaf p => simp [mergeInputVolume]
  | join l r ihL ihR =>
    have fl (p : ℝ × ℝ) (mem : p ∈ l.family) := full p (Finset.mem_union.mpr (Or.inl mem))
    have fr (p : ℝ × ℝ) (mem : p ∈ r.family) := full p (Finset.mem_union.mpr (Or.inr mem))
    have ll := (l.envelope_spec wantMin R lo hi positive fl).2.trans l.family_card_le
    have rr := (r.envelope_spec wantMin R lo hi positive fr).2.trans r.family_card_le
    let h := max l.height r.height
    have vl := (ihL fl).trans (Nat.mul_le_mul_right l.leafCount (le_max_left l.height r.height))
    have vr := (ihR fr).trans (Nat.mul_le_mul_right r.leafCount (le_max_right l.height r.height))
    calc
      _ ≤ h * l.leafCount + h * r.leafCount + (l.leafCount + r.leafCount) :=
        Nat.add_le_add (Nat.add_le_add vl vr) (Nat.add_le_add ll rr)
      _ = (join l r).height * (join l r).leafCount := by
        simp only [height, leafCount, h]
        ring

#print axioms LowerEnvelopeMergeTree.envelope_spec
#print axioms LowerEnvelopeMergeTree.mergeInputVolume_le

end BaselineAudit
