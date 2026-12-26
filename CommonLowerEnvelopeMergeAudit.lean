module

public import CommonLowerEnvelopeSizeAudit

namespace BaselineAudit

open Set

private theorem alignArcEnds_support {A B : Type*} (fuel : ℕ)
    (left : List (ℝ × A)) (right : List (ℝ × B)) (p : ℝ × (A × B))
    (mem : p ∈ alignArcEnds fuel left right) :
    p.2.1 ∈ left.map Prod.snd ∧ p.2.2 ∈ right.map Prod.snd := by
  induction fuel generalizing left right with
  | zero => simp [alignArcEnds] at mem
  | succ fuel ih =>
    cases left with
    | nil => simp [alignArcEnds] at mem
    | cons a ls =>
      cases right with
      | nil => simp [alignArcEnds] at mem
      | cons b rs =>
        simp only [alignArcEnds, List.mem_cons] at mem
        rcases mem with eq | tail
        · subst p
          simp
        · split at tail
          · obtain ⟨l, r⟩ := ih ls (b :: rs) tail
            exact ⟨by simp [l], r⟩
          · split at tail
            · obtain ⟨l, r⟩ := ih (a :: ls) rs tail
              exact ⟨l, by simp [r]⟩
            · obtain ⟨l, r⟩ := ih ls rs tail
              exact ⟨by simp [l], by simp [r]⟩

private theorem mergeLowerArcSpan_support (wantMin : Bool) (R lo hi : ℝ)
    (a b : ℝ × ℝ) (p : ℝ × (ℝ × ℝ)) (mem : p ∈ mergeLowerArcSpan wantMin R lo hi a b) :
    p.2 = a ∨ p.2 = b := by
  unfold mergeLowerArcSpan at mem
  split at mem
  · obtain ⟨piece, _, rfl⟩ := List.mem_map.mp mem
    change (if piece.useLeft then a else b) = a ∨ (if piece.useLeft then a else b) = b
    split <;> simp
  · obtain ⟨piece, _, rfl⟩ := List.mem_map.mp mem
    change (if piece.useLeft then b else a) = a ∨ (if piece.useLeft then b else a) = b
    split <;> simp

private theorem resolveAlignedLowerArcs_support (wantMin : Bool) (R lo : ℝ)
    (aligned : List (ℝ × ((ℝ × ℝ) × (ℝ × ℝ)))) (p : ℝ × (ℝ × ℝ))
    (mem : p ∈ resolveAlignedLowerArcs wantMin R lo aligned) :
    ∃ a ∈ aligned, p.2 = a.2.1 ∨ p.2 = a.2.2 := by
  induction aligned generalizing lo with
  | nil => simp [resolveAlignedLowerArcs] at mem
  | cons a tail ih =>
    simp only [resolveAlignedLowerArcs, List.mem_append] at mem
    rcases mem with first | later
    · exact ⟨a, List.mem_cons_self, mergeLowerArcSpan_support _ _ _ _ _ _ _ first⟩
    · obtain ⟨span, member, support⟩ := ih a.1 later
      exact ⟨span, List.mem_cons_of_mem _ member, support⟩

public theorem mergeLowerEnvelopeLists_support (wantMin : Bool) (R lo : ℝ)
    (left right : List (ℝ × (ℝ × ℝ))) (p : ℝ × (ℝ × ℝ))
    (mem : p ∈ mergeLowerEnvelopeLists wantMin R lo left right) :
    p.2 ∈ left.map Prod.snd ∨ p.2 ∈ right.map Prod.snd := by
  obtain ⟨span, member, support⟩ := resolveAlignedLowerArcs_support _ _ _ _ _ mem
  obtain ⟨inLeft, inRight⟩ := alignArcEnds_support _ _ _ span member
  rcases support with eq | eq
  · exact Or.inl (eq ▸ inLeft)
  · exact Or.inr (eq ▸ inRight)

@[expose] public def isCommonLowerEnvelope (wantMin : Bool) (R lo hi : ℝ)
    (family : Finset (ℝ × ℝ)) (f : ℝ → ℝ) (pieces : List (ℝ × (ℝ × ℝ))) : Prop :=
  arcEndListValid (representsLowerHeight R f) lo hi pieces ∧
    (∀ p ∈ pieces, p.2 ∈ family) ∧
    (∀ x ∈ Icc lo hi, ∀ p ∈ family,
      arcHeightCombine wantMin (f x) (lowerCircularArc R p.1 p.2 x) = f x)

private theorem combine_optimal_left (wantMin : Bool) {a b x : ℝ}
    (ha : arcHeightCombine wantMin a x = a) :
    arcHeightCombine wantMin (arcHeightCombine wantMin a b) x = arcHeightCombine wantMin a b := by
  cases wantMin
  · have h : x ≤ a := max_eq_left_iff.mp ha
    exact max_eq_left (h.trans (le_max_left a b))
  · have h : a ≤ x := min_eq_left_iff.mp ha
    exact min_eq_left ((min_le_left a b).trans h)

private theorem combine_optimal_right (wantMin : Bool) {a b x : ℝ}
    (hb : arcHeightCombine wantMin b x = b) :
    arcHeightCombine wantMin (arcHeightCombine wantMin a b) x = arcHeightCombine wantMin a b := by
  cases wantMin
  · have h : x ≤ b := max_eq_left_iff.mp hb
    exact max_eq_left (h.trans (le_max_right a b))
  · have h : b ≤ x := min_eq_left_iff.mp hb
    exact min_eq_left ((min_le_right a b).trans h)

public theorem mergeCommonLowerEnvelope_spec (wantMin : Bool) (R lo hi : ℝ)
    (leftFamily rightFamily : Finset (ℝ × ℝ)) (f g : ℝ → ℝ)
    (left right : List (ℝ × (ℝ × ℝ)))
    (lv : isCommonLowerEnvelope wantMin R lo hi leftFamily f left)
    (rv : isCommonLowerEnvelope wantMin R lo hi rightFamily g right)
    (full : ∀ p ∈ leftFamily ∪ rightFamily, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    let merged := mergeLowerEnvelopeLists wantMin R lo left right
    let out := coalesceArcEnds merged
    isCommonLowerEnvelope wantMin R lo hi (leftFamily ∪ rightFamily)
      (fun x ↦ arcHeightCombine wantMin (f x) (g x)) out ∧
      out.length ≤ (leftFamily ∪ rightFamily).card := by
  let raw := mergeLowerEnvelopeLists wantMin R lo left right
  have valid := (mergeLowerEnvelopeLists_spec wantMin R lo hi f g left right lv.1 rv.1).1
  have supports : ∀ p ∈ raw, p.2 ∈ leftFamily ∪ rightFamily := by
    intro p mem
    rcases mergeLowerEnvelopeLists_support wantMin R lo left right p mem with onLeft | onRight
    · obtain ⟨l, member, eq⟩ := List.mem_map.mp onLeft
      exact Finset.mem_union.mpr (Or.inl (eq ▸ lv.2.1 l member))
    · obtain ⟨r, member, eq⟩ := List.mem_map.mp onRight
      exact Finset.mem_union.mpr (Or.inr (eq ▸ rv.2.1 r member))
  let value := fun x ↦ arcHeightCombine wantMin (f x) (g x)
  have optimal : ∀ x ∈ Icc lo hi, ∀ p ∈ leftFamily ∪ rightFamily,
      arcHeightCombine wantMin (value x) (lowerCircularArc R p.1 p.2 x) = value x := by
    intro x inside p mem
    rcases Finset.mem_union.mp mem with l | r
    · exact combine_optimal_left wantMin (lv.2.2 x inside p l)
    · exact combine_optimal_right wantMin (rv.2.2 x inside p r)
  obtain ⟨outValid, sublist, _⟩ := coalesceArcEnds_spec _ _ _ raw valid
  exact ⟨⟨outValid, fun p mem ↦ supports p (sublist.subset mem), optimal⟩,
    coalescedCommonLowerEnvelope_length wantMin R lo hi _ value full optimal raw valid supports⟩

#print axioms mergeLowerEnvelopeLists_support
#print axioms mergeCommonLowerEnvelope_spec

end BaselineAudit
