module

public import GridSeedBfsAudit
import all GridSeedBfsAudit

namespace BaselineAudit

@[expose] public def cellTransverse (i j : ℤ) (p : ℝ × ℝ) : ℝ :=
  -(j : ℝ) * p.1 + (i : ℝ) * p.2

@[expose] public def cellForward (i j : ℤ) (p : ℝ × ℝ) : ℝ :=
  (i : ℝ) * p.1 + (j : ℝ) * p.2

private theorem cellOffset_residual {x y : ℝ} {i : ℤ} (offset : ⌊2 * x⌋ = ⌊2 * y⌋ + i) :
    -(1 / 2 : ℝ) ≤ x - y - (i : ℝ) / 2 ∧ x - y - (i : ℝ) / 2 ≤ 1 / 2 := by
  have floorEq : (⌊2 * x⌋ : ℝ) = (⌊2 * y⌋ : ℝ) + (i : ℝ) := by exact_mod_cast offset
  obtain ⟨lx, ux⟩ := scaledFloor_bounds x
  obtain ⟨ly, uy⟩ := scaledFloor_bounds y
  constructor
  · linarith only [floorEq, lx, uy]
  · linarith only [floorEq, ux, ly]

private theorem cellOffset_forward_one {x y : ℝ} {i : ℤ} (offset : ⌊2 * x⌋ = ⌊2 * y⌋ + i) :
    0 ≤ (i : ℝ) * (x - y) := by
  obtain ⟨lower, upper⟩ := cellOffset_residual offset
  rcases lt_trichotomy i 0 with negative | zero | positive
  · have big : (i : ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [big]) (by linarith only [upper, big])
  · simp [zero]
  · have big : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    exact mul_nonneg (by linarith only [big]) (by linarith only [lower, big])

public theorem cellOffset_projection {p q : ℝ × ℝ} {i j : ℤ}
    (offset : halfUnitCell p = ((halfUnitCell q).1 + i, (halfUnitCell q).2 + j))
    (distinct : i ≠ 0 ∨ j ≠ 0) :
    let d := (i : ℝ)^2 + (j : ℝ)^2
    0 < d - (cellTransverse i j q - cellTransverse i j p)^2 ∧
      cellForward i j q ≤ cellForward i j p := by
  have ox : ⌊2 * p.1⌋ = ⌊2 * q.1⌋ + i := congrArg Prod.fst offset
  have oy : ⌊2 * p.2⌋ = ⌊2 * q.2⌋ + j := congrArg Prod.snd offset
  obtain ⟨lx, ux⟩ := cellOffset_residual ox
  obtain ⟨ly, uy⟩ := cellOffset_residual oy
  let u := p.1 - q.1 - (i : ℝ) / 2
  let v := p.2 - q.2 - (j : ℝ) / 2
  let d := (i : ℝ)^2 + (j : ℝ)^2
  have dx : u ^ 2 ≤ (1 / 2 : ℝ)^2 := sq_le_sq' lx ux
  have dy : v ^ 2 ≤ (1 / 2 : ℝ)^2 := sq_le_sq' ly uy
  have pos : 0 < d := by
    rcases distinct with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast h)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast h))
  have product : d * (u ^ 2 + v ^ 2) ≤ d * (1 / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith only [dx, dy]) pos.le
  have identity :
      (cellTransverse i j q - cellTransverse i j p)^2 +
        ((i : ℝ) * u + (j : ℝ) * v)^2 = d * (u ^ 2 + v ^ 2) := by
    unfold cellTransverse u v d
    ring
  change 0 < d - _ ∧ _
  refine ⟨?_, ?_⟩
  · linarith only [product, identity, sq_nonneg ((i : ℝ) * u + (j : ℝ) * v), pos]
  · have gx := cellOffset_forward_one ox
    have gy := cellOffset_forward_one oy
    unfold cellForward
    nlinarith only [gx, gy]

public theorem cellOffset_lowerArc_iff {p q : ℝ × ℝ} {i j : ℤ}
    (offset : halfUnitCell p = ((halfUnitCell q).1 + i, (halfUnitCell q).2 + j))
    (distinct : i ≠ 0 ∨ j ≠ 0) :
    squaredSeparation p q ≤ 1 ↔
      cellForward i j p - Real.sqrt ((i : ℝ)^2 + (j : ℝ)^2 -
        (cellTransverse i j q - cellTransverse i j p)^2) ≤ cellForward i j q := by
  obtain ⟨rad, below⟩ := cellOffset_projection offset distinct
  let d := (i : ℝ)^2 + (j : ℝ)^2
  let tx := cellTransverse i j q - cellTransverse i j p
  let fy := cellForward i j p - cellForward i j q
  have positive : 0 < d := by
    change 0 < d - tx^2 at rad
    linarith only [rad, sq_nonneg tx]
  have identity : tx^2 + fy^2 = d * squaredSeparation p q := by
    unfold tx fy d cellTransverse cellForward squaredSeparation
    ring
  have realTest : fy ≤ Real.sqrt (d - tx^2) ↔ squaredSeparation p q ≤ 1 := by
    rw [Real.le_sqrt (sub_nonneg.mpr below) rad.le]
    constructor
    · intro bound
      apply le_of_mul_le_mul_left _ positive
      have rhs : d * (1 : ℝ) = d := by ring
      linarith only [identity, bound, rhs]
    · intro close
      have mul := mul_le_mul_of_nonneg_left close positive.le
      have rhs : d * (1 : ℝ) = d := by ring
      linarith only [identity, mul, rhs]
  rw [← realTest]
  change cellForward i j p - cellForward i j q ≤ Real.sqrt (d - tx^2) ↔ _
  constructor <;> intro h <;> linarith only [h]

#print axioms cellOffset_projection
#print axioms cellOffset_lowerArc_iff

end BaselineAudit
