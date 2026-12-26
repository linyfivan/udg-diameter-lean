module

public import GridTypeAudit

namespace BaselineAudit

@[expose] public noncomputable def typeSelectedRecords {A : Type*} (records : Finset A)
    (source : A → ℝ × ℝ) (q : ℝ × ℝ) (kind : ℤ × ℤ) : Finset A := by
  classical
  exact match halfUnitCellForType (halfUnitCell q) kind with
  | none => ∅
  | some cell => records.filter fun r ↦ halfUnitCell (source r) = cell

public theorem typeSelectedRecords_hit_iff {A : Type*} (records : Finset A)
    (source : A → ℝ × ℝ) (q : ℝ × ℝ) (kind : ℤ × ℤ) (P : A → Prop)
    (valid : (0 ≤ kind.1 ∧ kind.1 < 6) ∧ (0 ≤ kind.2 ∧ kind.2 < 6)) :
    (∃ r ∈ typeSelectedRecords records source q kind, P r ∧ squaredSeparation (source r) q ≤ 1) ↔
      ∃ r ∈ records, P r ∧ halfUnitPointType (source r) = kind ∧ squaredSeparation (source r) q ≤ 1 := by
  classical
  unfold typeSelectedRecords
  split
  · rename_i eq
    constructor
    · rintro ⟨r, impossible, _⟩
      simp at impossible
    · rintro ⟨r, _, _, t, near⟩
      have selected := halfUnitCellForType_of_close t near valid
      rw [eq] at selected
      cases selected
  · rename_i cell eq
    have cellType := ((halfUnitCellForType_exact _ _ _ valid).mp eq).2.2
    constructor
    · rintro ⟨r, admitted, property, close⟩
      obtain ⟨row, located⟩ := Finset.mem_filter.mp admitted
      exact ⟨r, row, property, by unfold halfUnitPointType; rw [located, cellType], close⟩
    · rintro ⟨r, row, property, t, close⟩
      have selected := halfUnitCellForType_of_close t close valid
      rw [eq] at selected
      exact ⟨r, Finset.mem_filter.mpr ⟨row, (Option.some.inj selected).symm⟩, property, close⟩

@[expose] public def gridCandidateTargetCells (cell : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.range 5).product (Finset.range 5)).image
    (fun offset ↦ (cell.1 + (offset.1 : ℤ) - 2, cell.2 + (offset.2 : ℤ) - 2))

public theorem gridCandidateTargetCells_card_le (cell : ℤ × ℤ) :
    (gridCandidateTargetCells cell).card ≤ 25 := by
  apply Finset.card_image_le.trans
  simp

public theorem halfUnitCell_mem_candidateTargets {p q : ℝ × ℝ}
    (close : squaredSeparation p q ≤ 1) :
    halfUnitCell q ∈ gridCandidateTargetCells (halfUnitCell p) := by
  obtain ⟨a, b, c, d⟩ := halfUnitCell_stencil close
  apply Finset.mem_image.mpr
  let i := ((halfUnitCell q).1 - (halfUnitCell p).1 + 2).toNat
  let j := ((halfUnitCell q).2 - (halfUnitCell p).2 + 2).toNat
  have iEq : (i : ℤ) = (halfUnitCell q).1 - (halfUnitCell p).1 + 2 :=
    Int.toNat_of_nonneg (by omega)
  have jEq : (j : ℤ) = (halfUnitCell q).2 - (halfUnitCell p).2 + 2 :=
    Int.toNat_of_nonneg (by omega)
  exact ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
    Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
@[expose] public noncomputable def gridTargetCopies {A : Type*} (records : Finset A)
    (source : A → ℝ × ℝ) : Finset ((ℤ × ℤ) × A) := by
  classical
  exact records.biUnion fun r ↦ (gridCandidateTargetCells (halfUnitCell (source r))).image (fun cell ↦ (cell, r))

public theorem gridTargetCopies_card_le {A : Type*} (records : Finset A)
    (source : A → ℝ × ℝ) : (gridTargetCopies records source).card ≤ records.card * 25 := by
  classical
  unfold gridTargetCopies
  calc
    _ ≤ ∑ r ∈ records, ((gridCandidateTargetCells (halfUnitCell (source r))).image (fun c ↦ (c, r))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ records, 25 := Finset.sum_le_sum fun r _ ↦ Finset.card_image_le.trans
      (gridCandidateTargetCells_card_le (halfUnitCell (source r)))
    _ = _ := by simp

#print axioms typeSelectedRecords_hit_iff
#print axioms halfUnitCell_mem_candidateTargets
#print axioms gridTargetCopies_card_le

end BaselineAudit
