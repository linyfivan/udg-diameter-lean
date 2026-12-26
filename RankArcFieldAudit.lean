module

public import ArcEndCoalesceAudit
public import LowerEnvelopeMergeAudit
public import RankCacheContinuityAudit

namespace BaselineAudit

@[expose] public def arcFieldRepresents (R lo hi : ℝ)
    (field : Option (List (ℝ × (ℝ × ℝ)))) (target : ℝ → WithTop ℝ) : Prop :=
  match field with
  | none => ∀ x, target x = ⊤
  | some pieces => ∃ height : ℝ → ℝ, Continuous height ∧
    arcEndListValid (representsLowerHeight R height) lo hi pieces ∧
    ∀ x, target x = (height x : WithTop ℝ)

@[expose] public def arcFieldPieceCount (field : Option (List (ℝ × (ℝ × ℝ)))) : ℕ :=
  (field.map List.length).getD 0

@[expose] public noncomputable def mergeArcFieldMin (R lo : ℝ) :
    Option (List (ℝ × (ℝ × ℝ))) → Option (List (ℝ × (ℝ × ℝ))) →
      Option (List (ℝ × (ℝ × ℝ)))
  | none, other => other
  | other, none => other
  | some left, some right => some (coalesceArcEnds (mergeLowerEnvelopeLists true R lo left right))

public theorem mergeArcFieldMin_spec (R lo hi : ℝ)
    (left right : Option (List (ℝ × (ℝ × ℝ)))) (f g : ℝ → WithTop ℝ)
    (lv : arcFieldRepresents R lo hi left f) (rv : arcFieldRepresents R lo hi right g) :
    let out := mergeArcFieldMin R lo left right
    arcFieldRepresents R lo hi out (fun x ↦ min (f x) (g x)) ∧
      arcFieldPieceCount out ≤ 2 * (arcFieldPieceCount left + arcFieldPieceCount right) := by
  cases left with
  | none =>
    have eq : (fun x ↦ min (f x) (g x)) = g := funext fun x ↦ by
      simp [show f x = ⊤ from lv x]
    refine ⟨?_, ?_⟩
    · rwa [eq]
    · simp only [mergeArcFieldMin, arcFieldPieceCount, Option.map_none, Option.getD_none, zero_add]
      omega
  | some left =>
    cases right with
    | none =>
      have eq : (fun x ↦ min (f x) (g x)) = f := funext fun x ↦ by
        simp [show g x = ⊤ from rv x]
      refine ⟨?_, ?_⟩
      · rwa [eq]
      · simp only [mergeArcFieldMin, arcFieldPieceCount, Option.map_none, Option.getD_none, add_zero]
        omega
    | some right =>
      obtain ⟨a, ca, aspan, af⟩ := lv
      obtain ⟨b, cb, bspan, bg⟩ := rv
      let raw := mergeLowerEnvelopeLists true R lo left right
      obtain ⟨span, length⟩ := mergeLowerEnvelopeLists_spec true R lo hi a b left right aspan bspan
      obtain ⟨coalesced, sublist, _⟩ := coalesceArcEnds_spec _ _ _ raw span
      refine ⟨⟨fun x ↦ min (a x) (b x), ca.min cb, coalesced, ?_⟩, sublist.length_le.trans length⟩
      intro x
      change min (f x) (g x) = ((min (a x) (b x) : ℝ) : WithTop ℝ)
      rw [af x, bg x, WithTop.coe_min]

#print axioms mergeArcFieldMin_spec

end BaselineAudit
