module

public import LowerArcPairEnvelopeAudit
public import ArcSpanAlignmentAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcHeightCombine (wantMin : Bool) (a b : ℝ) : ℝ :=
  if wantMin then min a b else max a b

private theorem arcHeightCombine_comm (wantMin : Bool) (a b : ℝ) :
    arcHeightCombine wantMin a b = arcHeightCombine wantMin b a := by
  cases wantMin <;> simp [arcHeightCombine, min_comm, max_comm]

@[expose] public def representsLowerHeight (R : ℝ) (f : ℝ → ℝ) (center : ℝ × ℝ) (x : ℝ) : Prop :=
  0 ≤ R - (x - center.1)^2 ∧ lowerCircularArc R center.1 center.2 x = f x

private theorem lowerArcPairEnvelope_shape (wantMin : Bool) (R a b c e lo hi : ℝ) :
    let out := lowerArcPairEnvelope wantMin R a b c e lo hi
    (∃ flag : Bool, out = [⟨lo, hi, flag⟩]) ∨
      ∃ mid, lo < mid ∧ mid < hi ∧ out = [⟨lo, mid, wantMin⟩, ⟨mid, hi, !wantMin⟩] := by
  let sample := (lo + hi) / 2
  let f := lowerCircularArc R a b sample
  let g := lowerCircularArc R c e sample
  let wholeFlag := if wantMin then decide (f ≤ g) else decide (g ≤ f)
  cases cross : lowerCircularArcCrossing R a b c e with
  | none => exact Or.inl ⟨wholeFlag, by simp [lowerArcPairEnvelope, cross, wholeFlag, f, g, sample]⟩
  | some location =>
    rcases location with ⟨x, y⟩
    by_cases inside : lo < x ∧ x < hi
    · exact Or.inr ⟨x, inside.1, inside.2, by simp [lowerArcPairEnvelope, cross, inside]⟩
    · exact Or.inl ⟨wholeFlag, by simp [lowerArcPairEnvelope, cross, inside, wholeFlag, f, g, sample]⟩

@[expose] public noncomputable def mergeOrderedLowerArcSpan (wantMin : Bool) (R lo hi : ℝ)
    (a b : ℝ × ℝ) : List (ℝ × (ℝ × ℝ)) :=
  (lowerArcPairEnvelope wantMin R a.1 a.2 b.1 b.2 lo hi).map fun p ↦
    (p.hi, if p.useLeft then a else b)

private theorem mergeOrderedLowerArcSpan_spec (wantMin : Bool) (R lo hi : ℝ) (a b : ℝ × ℝ)
    (f g : ℝ → ℝ) (ordered : a.1 ≤ b.1) (positive : lo < hi)
    (left : ∀ x ∈ Icc lo hi, representsLowerHeight R f a x)
    (right : ∀ x ∈ Icc lo hi, representsLowerHeight R g b x) :
    let out := mergeOrderedLowerArcSpan wantMin R lo hi a b
    arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi out ∧
      out.length ≤ 2 := by
  let pieces := lowerArcPairEnvelope wantMin R a.1 a.2 b.1 b.2 lo hi
  obtain ⟨count, bounds, _, value⟩ := lowerArcPairEnvelope_spec wantMin ordered positive
    (fun x hx ↦ (left x hx).1) (fun x hx ↦ (right x hx).1)
  have pieceValue (p : LowerArcPairPiece) (mem : p ∈ pieces) (x : ℝ) (inside : x ∈ Icc p.lo p.hi) :
      representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))
        (if p.useLeft then a else b) x := by
    obtain ⟨loP, _, hiP⟩ := bounds p mem
    have inSpan : x ∈ Icc lo hi := ⟨loP.trans inside.1, inside.2.trans hiP⟩
    obtain ⟨radA, valA⟩ := left x inSpan
    obtain ⟨radB, valB⟩ := right x inSpan
    have selected := value p mem x inside
    unfold representsLowerHeight arcHeightCombine
    rw [valA, valB] at selected
    by_cases flag : p.useLeft = true
    · simp only [flag, ite_true] at selected ⊢
      exact ⟨radA, valA.trans selected⟩
    · simp only [flag] at selected ⊢
      exact ⟨radB, valB.trans selected⟩
  refine ⟨?_, by simpa [mergeOrderedLowerArcSpan] using count⟩
  change arcEndListValid _ lo hi (pieces.map _)
  rcases lowerArcPairEnvelope_shape wantMin R a.1 a.2 b.1 b.2 lo hi with ⟨flag, one⟩ | ⟨mid, l, h, two⟩
  · change pieces = _ at one
    rw [one]
    refine ⟨positive, le_rfl, ?_, rfl⟩
    exact pieceValue ⟨lo, hi, flag⟩ (by rw [one]; simp)
  · change pieces = _ at two
    rw [two]
    refine ⟨l, h.le, ?_, h, le_rfl, ?_, rfl⟩
    · exact pieceValue ⟨lo, mid, wantMin⟩ (by rw [two]; simp)
    · exact pieceValue ⟨mid, hi, !wantMin⟩ (by rw [two]; simp)

@[expose] public noncomputable def mergeLowerArcSpan (wantMin : Bool) (R lo hi : ℝ) (a b : ℝ × ℝ) :
    List (ℝ × (ℝ × ℝ)) :=
  if a.1 ≤ b.1 then mergeOrderedLowerArcSpan wantMin R lo hi a b
  else mergeOrderedLowerArcSpan wantMin R lo hi b a

private theorem mergeLowerArcSpan_spec (wantMin : Bool) (R lo hi : ℝ) (a b : ℝ × ℝ)
    (f g : ℝ → ℝ) (positive : lo < hi)
    (left : ∀ x ∈ Icc lo hi, representsLowerHeight R f a x)
    (right : ∀ x ∈ Icc lo hi, representsLowerHeight R g b x) :
    let out := mergeLowerArcSpan wantMin R lo hi a b
    arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi out ∧
      out.length ≤ 2 := by
  by_cases ordered : a.1 ≤ b.1
  · simpa [mergeLowerArcSpan, ordered] using mergeOrderedLowerArcSpan_spec wantMin R lo hi a b f g ordered positive left right
  · obtain ⟨valid, size⟩ :=
      mergeOrderedLowerArcSpan_spec wantMin R lo hi b a g f (le_of_not_ge ordered) positive right left
    have functions : (fun x ↦ arcHeightCombine wantMin (g x) (f x)) =
        (fun x ↦ arcHeightCombine wantMin (f x) (g x)) := funext fun _ ↦ arcHeightCombine_comm _ _ _
    rw [functions] at valid
    simpa [mergeLowerArcSpan, ordered] using And.intro valid size

private theorem arcEndListValid_append {A : Type*} {P : A → ℝ → Prop} {lo mid hi : ℝ}
    {first second : List (ℝ × A)} (a : arcEndListValid P lo mid first)
    (b : arcEndListValid P mid hi second) : arcEndListValid P lo hi (first ++ second) := by
  have ending : mid ≤ hi := by
    cases second with
    | nil => exact (show mid = hi from b).le
    | cons _ _ => exact b.1.le.trans b.2.1
  induction first generalizing lo with
  | nil => rw [show lo = mid from a]; exact b
  | cons _ _ ih => exact ⟨a.1, a.2.1.trans ending, a.2.2.1, ih a.2.2.2⟩

@[expose] public noncomputable def resolveAlignedLowerArcs (wantMin : Bool) (R : ℝ) :
    ℝ → List (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) → List (ℝ × (ℝ × ℝ))
  | _, [] => []
  | lo, p :: rest => mergeLowerArcSpan wantMin R lo p.1 p.2.1 p.2.2 ++
    resolveAlignedLowerArcs wantMin R p.1 rest

private theorem resolveAlignedLowerArcs_spec (wantMin : Bool) (R lo hi : ℝ) (f g : ℝ → ℝ)
    (pieces : List (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))))
    (valid : arcEndListValid (fun p x ↦ representsLowerHeight R f p.1 x ∧ representsLowerHeight R g p.2 x)
      lo hi pieces) :
    let out := resolveAlignedLowerArcs wantMin R lo pieces
    arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi out ∧
      out.length ≤ 2 * pieces.length := by
  induction pieces generalizing lo with
  | nil => exact ⟨valid, Nat.zero_le _⟩
  | cons p rest ih =>
    obtain ⟨span, lengthSpan⟩ := mergeLowerArcSpan_spec wantMin R lo p.1 p.2.1 p.2.2 f g valid.1
      (fun x hx ↦ (valid.2.2.1 x hx).1) (fun x hx ↦ (valid.2.2.1 x hx).2)
    obtain ⟨tail, lengthTail⟩ := ih p.1 valid.2.2.2
    refine ⟨arcEndListValid_append span tail, ?_⟩
    simp only [resolveAlignedLowerArcs, List.length_append, List.length_cons]
    omega

@[expose] public noncomputable def mergeLowerEnvelopeLists (wantMin : Bool) (R lo : ℝ)
    (left right : List (ℝ × (ℝ × ℝ))) : List (ℝ × (ℝ × ℝ)) :=
  resolveAlignedLowerArcs wantMin R lo (alignArcEnds (left.length + right.length) left right)

public theorem mergeLowerEnvelopeLists_spec (wantMin : Bool) (R lo hi : ℝ) (f g : ℝ → ℝ)
    (left right : List (ℝ × (ℝ × ℝ)))
    (lv : arcEndListValid (representsLowerHeight R f) lo hi left)
    (rv : arcEndListValid (representsLowerHeight R g) lo hi right) :
    let out := mergeLowerEnvelopeLists wantMin R lo left right
    arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi out ∧
      out.length ≤ 2 * (left.length + right.length) := by
  obtain ⟨valid, overlaps⟩ := alignArcEnds_spec (representsLowerHeight R f) (representsLowerHeight R g)
    (left.length + right.length) lo hi left right lv rv le_rfl
  obtain ⟨meaning, count⟩ := resolveAlignedLowerArcs_spec wantMin R lo hi f g _ valid
  exact ⟨meaning, count.trans (Nat.mul_le_mul_left _ overlaps)⟩

#print axioms mergeLowerEnvelopeLists_spec

end BaselineAudit
