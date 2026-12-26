module

public import CellOffsetArcAudit
import all GridSeedBfsAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def halfUnitCellCenter (cell : ℤ × ℤ) : ℝ × ℝ :=
  ((cell.1 : ℝ) / 2 + 1 / 4, (cell.2 : ℝ) / 2 + 1 / 4)

@[expose] public noncomputable def cellTransverseHalfWidth (i j : ℤ) : ℝ :=
  (|(i : ℝ)| + |(j : ℝ)|) / 4

@[expose] public noncomputable def cellTransverseSlab (i j : ℤ) (cell : ℤ × ℤ) : ℝ × ℝ :=
  let midpoint := cellTransverse i j (halfUnitCellCenter cell)
  let width := cellTransverseHalfWidth i j
  (midpoint - width, midpoint + width)

private theorem cellTransverseHalfWidth_pos {i j : ℤ} (distinct : i ≠ 0 ∨ j ≠ 0) :
    0 < cellTransverseHalfWidth i j := by
  unfold cellTransverseHalfWidth
  apply div_pos _ (by norm_num)
  rcases distinct with h | h
  · exact add_pos_of_pos_of_nonneg (abs_pos.mpr (by exact_mod_cast h)) (abs_nonneg _)
  · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (by exact_mod_cast h))

public theorem cellTransverseSlab_positive {i j : ℤ} (cell : ℤ × ℤ) (distinct : i ≠ 0 ∨ j ≠ 0) :
    (cellTransverseSlab i j cell).1 < (cellTransverseSlab i j cell).2 := by
  have width := cellTransverseHalfWidth_pos distinct
  dsimp [cellTransverseSlab]
  linarith only [width]

public theorem cellTransverse_mem_slab (i j : ℤ) (p : ℝ × ℝ) :
    cellTransverse i j p ∈ Icc (cellTransverseSlab i j (halfUnitCell p)).1
      (cellTransverseSlab i j (halfUnitCell p)).2 := by
  let center := halfUnitCellCenter (halfUnitCell p)
  have boundX : |p.1 - center.1| ≤ (1 / 4 : ℝ) := by
    obtain ⟨lo, hi⟩ := scaledFloor_bounds p.1
    apply abs_le.mpr
    dsimp [center, halfUnitCellCenter, halfUnitCell]
    constructor <;> linarith only [lo, hi]
  have boundY : |p.2 - center.2| ≤ (1 / 4 : ℝ) := by
    obtain ⟨lo, hi⟩ := scaledFloor_bounds p.2
    apply abs_le.mpr
    dsimp [center, halfUnitCellCenter, halfUnitCell]
    constructor <;> linarith only [lo, hi]
  have rearr : cellTransverse i j p - cellTransverse i j center =
      -(j : ℝ) * (p.1 - center.1) + (i : ℝ) * (p.2 - center.2) := by
    unfold cellTransverse
    ring
  have distance : |cellTransverse i j p - cellTransverse i j center| ≤ cellTransverseHalfWidth i j := by
    rw [rearr]
    calc
      _ ≤ |-(j : ℝ) * (p.1 - center.1)| + |(i : ℝ) * (p.2 - center.2)| := abs_add_le _ _
      _ ≤ |(j : ℝ)| * (1/4) + |(i : ℝ)| * (1/4) := by
        simp only [abs_mul, abs_neg]
        exact add_le_add (mul_le_mul_of_nonneg_left boundX (abs_nonneg _))
          (mul_le_mul_of_nonneg_left boundY (abs_nonneg _))
      _ = _ := by unfold cellTransverseHalfWidth; ring
  obtain ⟨a, b⟩ := abs_le.mp distance
  change cellTransverse i j center - cellTransverseHalfWidth i j ≤ cellTransverse i j p ∧
    cellTransverse i j p ≤ cellTransverse i j center + cellTransverseHalfWidth i j
  constructor <;> linarith only [a, b]

private theorem shiftedCell_slab_eq (i j : ℤ) (cell : ℤ × ℤ) :
    cellTransverseSlab i j (cell.1 + i, cell.2 + j) = cellTransverseSlab i j cell := by
  have center :
      cellTransverse i j (halfUnitCellCenter (cell.1 + i, cell.2 + j)) =
      cellTransverse i j (halfUnitCellCenter cell) := by
    simp only [halfUnitCellCenter, cellTransverse, Int.cast_add]
    ring
  unfold cellTransverseSlab
  rw [center]

public theorem cellTransverseSlab_radicand {i j : ℤ} {p : ℝ × ℝ} {cell : ℤ × ℤ}
    (offset : halfUnitCell p = (cell.1 + i, cell.2 + j)) (distinct : i ≠ 0 ∨ j ≠ 0)
    {x : ℝ} (inSlab : x ∈ Icc (cellTransverseSlab i j cell).1 (cellTransverseSlab i j cell).2) :
    0 < (i : ℝ)^2 + (j : ℝ)^2 - (x - cellTransverse i j p)^2 := by
  have fromSource := cellTransverse_mem_slab i j p
  rw [offset, shiftedCell_slab_eq] at fromSource
  let c := cellTransverse i j (halfUnitCellCenter cell)
  let w := cellTransverseHalfWidth i j
  change c - w ≤ x ∧ x ≤ c + w at inSlab
  change c - w ≤ cellTransverse i j p ∧ cellTransverse i j p ≤ c + w at fromSource
  have range : -(2 * w) ≤ x - cellTransverse i j p ∧ x - cellTransverse i j p ≤ 2 * w :=
    ⟨by linarith only [inSlab.1, fromSource.2], by linarith only [inSlab.2, fromSource.1]⟩
  have squared := sq_le_sq' range.1 range.2
  have wi : (2 * w)^2 ≤ ((i : ℝ)^2 + (j : ℝ)^2) / 2 := by
    unfold w cellTransverseHalfWidth
    have li : |(i : ℝ)|^2 = (i : ℝ)^2 := sq_abs _
    have lj : |(j : ℝ)|^2 = (j : ℝ)^2 := sq_abs _
    nlinarith only [li, lj, sq_nonneg (|(i : ℝ)| - |(j : ℝ)|)]
  have pos : 0 < (i : ℝ)^2 + (j : ℝ)^2 := by
    rcases distinct with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast h))
  linarith only [squared, wi, pos]

#print axioms cellTransverseSlab_positive
#print axioms cellTransverse_mem_slab
#print axioms cellTransverseSlab_radicand

end BaselineAudit
