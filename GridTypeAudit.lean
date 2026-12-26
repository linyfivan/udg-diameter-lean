module

public import GridSeedBfsAudit

namespace BaselineAudit

@[expose] public def halfUnitCellType (cell : ℤ × ℤ) : ℤ × ℤ :=
  (cell.1 % 6, cell.2 % 6)

@[expose] public noncomputable def halfUnitPointType (p : ℝ × ℝ) : ℤ × ℤ :=
  halfUnitCellType (halfUnitCell p)

private theorem nearResidue_unique {a b focus : ℤ}
    (alo : focus ≤ a + 2) (ahi : a ≤ focus + 2)
    (blo : focus ≤ b + 2) (bhi : b ≤ focus + 2)
    (same : a % 6 = b % 6) : a = b := by
  omega

public theorem halfUnitCellType_stencil_unique {a b target : ℤ × ℤ}
    (left : a.1 ≤ target.1 + 2 ∧ target.1 ≤ a.1 + 2 ∧
      a.2 ≤ target.2 + 2 ∧ target.2 ≤ a.2 + 2)
    (right : b.1 ≤ target.1 + 2 ∧ target.1 ≤ b.1 + 2 ∧
      b.2 ≤ target.2 + 2 ∧ target.2 ≤ b.2 + 2)
    (same : halfUnitCellType a = halfUnitCellType b) : a = b := by
  exact Prod.ext
    (nearResidue_unique left.2.1 left.1 right.2.1 right.1 (congrArg Prod.fst same))
    (nearResidue_unique left.2.2.2 left.2.2.1 right.2.2.2 right.2.2.1 (congrArg Prod.snd same))

public theorem halfUnitPointType_neighborCell_unique {p p' q q' : ℝ × ℝ}
    (queryCell : halfUnitCell q = halfUnitCell q')
    (left : squaredSeparation p q ≤ 1) (right : squaredSeparation p' q' ≤ 1)
    (same : halfUnitPointType p = halfUnitPointType p') :
    halfUnitCell p = halfUnitCell p' := by
  have stencil := halfUnitCell_stencil right
  rw [← queryCell] at stencil
  exact halfUnitCellType_stencil_unique (halfUnitCell_stencil left) stencil same

public theorem halfUnitCellType_realResidue (z : ℤ) :
    (z : ℝ) - 6 * (⌊(z : ℝ) / 6⌋ : ℝ) = ((z % 6 : ℤ) : ℝ) := by
  have remLo : 0 ≤ z % 6 := Int.emod_nonneg _ (by decide)
  have remHi : z % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
  have realLo : (0 : ℝ) ≤ (z % 6 : ℤ) := by exact_mod_cast remLo
  have realHi : ((z % 6 : ℤ) : ℝ) < 6 := by exact_mod_cast remHi
  have realEq : ((z / 6 : ℤ) : ℝ) * 6 + ((z % 6 : ℤ) : ℝ) = (z : ℝ) := by
    exact_mod_cast (show z / 6 * 6 + z % 6 = z by omega)
  have floor : ⌊(z : ℝ) / 6⌋ = z / 6 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith only [realLo, realHi, realEq]
  rw [floor]
  linarith only [realEq]

@[expose] public def cellTypeDisplacement (focus residue : ℤ) : ℤ :=
  (residue - focus + 2) % 6 - 2

private theorem cellTypeDisplacement_exact (focus residue x : ℤ)
    (valid : 0 ≤ residue ∧ residue < 6) :
    (cellTypeDisplacement focus residue ≤ 2 ∧ focus + cellTypeDisplacement focus residue = x) ↔
      x ≤ focus + 2 ∧ focus ≤ x + 2 ∧ x % 6 = residue := by
  unfold cellTypeDisplacement
  omega

@[expose] public def halfUnitCellForType (target kind : ℤ × ℤ) : Option (ℤ × ℤ) :=
  let i := cellTypeDisplacement target.1 kind.1
  let j := cellTypeDisplacement target.2 kind.2
  if i ≤ 2 ∧ j ≤ 2 then some (target.1 + i, target.2 + j) else none

public theorem halfUnitCellForType_exact (target kind cell : ℤ × ℤ)
    (valid : (0 ≤ kind.1 ∧ kind.1 < 6) ∧ (0 ≤ kind.2 ∧ kind.2 < 6)) :
    halfUnitCellForType target kind = some cell ↔
      (cell.1 ≤ target.1 + 2 ∧ target.1 ≤ cell.1 + 2) ∧
      (cell.2 ≤ target.2 + 2 ∧ target.2 ≤ cell.2 + 2) ∧
      halfUnitCellType cell = kind := by
  have left := cellTypeDisplacement_exact target.1 kind.1 cell.1 valid.1
  have right := cellTypeDisplacement_exact target.2 kind.2 cell.2 valid.2
  unfold halfUnitCellForType
  dsimp only
  split
  · rename_i inside
    constructor
    · intro selected
      have pair := Option.some.inj selected
      obtain ⟨a, b, typeA⟩ := left.mp ⟨inside.1, congrArg Prod.fst pair⟩
      obtain ⟨c, d, typeB⟩ := right.mp ⟨inside.2, congrArg Prod.snd pair⟩
      exact ⟨⟨a, b⟩, ⟨c, d⟩, Prod.ext typeA typeB⟩
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩, h⟩
      exact congrArg some (Prod.ext
        (left.mpr ⟨a, b, congrArg Prod.fst h⟩).2 (right.mpr ⟨c, d, congrArg Prod.snd h⟩).2)
  · rename_i outside
    constructor
    · intro selected
      cases selected
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩, h⟩
      exact False.elim (outside
        ⟨(left.mpr ⟨a, b, congrArg Prod.fst h⟩).1, (right.mpr ⟨c, d, congrArg Prod.snd h⟩).1⟩)

public theorem halfUnitCellForType_of_close {p q : ℝ × ℝ} {kind : ℤ × ℤ}
    (typeEq : halfUnitPointType p = kind) (close : squaredSeparation p q ≤ 1)
    (valid : (0 ≤ kind.1 ∧ kind.1 < 6) ∧ (0 ≤ kind.2 ∧ kind.2 < 6)) :
    halfUnitCellForType (halfUnitCell q) kind = some (halfUnitCell p) := by
  obtain ⟨a, b, c, d⟩ := halfUnitCell_stencil close
  exact (halfUnitCellForType_exact _ _ _ valid).mpr ⟨⟨a, b⟩, ⟨c, d⟩, typeEq⟩

#print axioms halfUnitCellForType_exact
#print axioms halfUnitCellForType_of_close

#print axioms halfUnitCellType_stencil_unique
#print axioms halfUnitPointType_neighborCell_unique
#print axioms halfUnitCellType_realResidue

end BaselineAudit
