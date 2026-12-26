module

public import LowerEnvelopeMergeAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def lowerArcSpanInteriorCut (R lo hi : ℝ) (left right : ℝ × ℝ) :
    Option ℝ :=
  ((lowerCircularArcCrossing R left.1 left.2 right.1 right.2).map Prod.fst).filter
    (fun x ↦ decide (x ∈ Ioo lo hi))

@[expose] public noncomputable def lowerArcSpanUseLeft (wantMin : Bool) (R lo hi : ℝ)
    (left right : ℝ × ℝ) : Bool :=
  let t := (lo + hi) / 2
  let f := lowerCircularArc R left.1 left.2 t
  let g := lowerCircularArc R right.1 right.2 t
  if wantMin then decide (f ≤ g) else decide (g ≤ f)

public theorem mergeOrderedLowerArcSpan_eq_cases (wantMin : Bool) (R lo hi : ℝ)
    (left right : ℝ × ℝ) :
    mergeOrderedLowerArcSpan wantMin R lo hi left right =
      match lowerArcSpanInteriorCut R lo hi left right with
      | none => [(hi, if lowerArcSpanUseLeft wantMin R lo hi left right then left else right)]
      | some x => [(x, if wantMin then left else right), (hi, if wantMin then right else left)] := by
  unfold mergeOrderedLowerArcSpan lowerArcPairEnvelope lowerArcSpanInteriorCut
  cases found : lowerCircularArcCrossing R left.1 left.2 right.1 right.2 with
  | none => simp [lowerArcSpanUseLeft]
  | some pair =>
    by_cases inside : pair.1 ∈ Ioo lo hi
    · have valid : lo < pair.1 ∧ pair.1 < hi := inside
      cases wantMin <;> simp [Option.filter, valid.1, valid.2]
    · have invalid : ¬ (lo < pair.1 ∧ pair.1 < hi) := inside
      simp [Option.filter, invalid, lowerArcSpanUseLeft]

public theorem lowerArcSpanInteriorCut_isSome (R lo hi : ℝ) (left right : ℝ × ℝ) :
    (lowerArcSpanInteriorCut R lo hi left right).isSome =
      ((lowerCircularArcCrossing R left.1 left.2 right.1 right.2).map Prod.fst).any
        (fun x ↦ decide (x ∈ Ioo lo hi)) := by
  unfold lowerArcSpanInteriorCut
  cases lowerCircularArcCrossing R left.1 left.2 right.1 right.2 with
  | none => rfl
  | some p => by_cases hl : lo < p.1 <;> by_cases hr : p.1 < hi <;> simp [Option.filter, hl, hr]

#print axioms mergeOrderedLowerArcSpan_eq_cases
#print axioms lowerArcSpanInteriorCut_isSome

end BaselineAudit
