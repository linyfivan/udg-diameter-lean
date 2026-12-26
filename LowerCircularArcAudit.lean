module

public import CellOffsetArcAudit

namespace BaselineAudit

@[expose] public noncomputable def lowerCircularArc (radiusSq a b x : ℝ) : ℝ :=
  b - Real.sqrt (radiusSq - (x - a) ^ 2)

private theorem strictSqrtChord {R p q u v : ℝ}
    (hp : 0 ≤ R - p ^ 2) (hq : 0 ≤ R - q ^ 2) (pq : p ≠ q)
    (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    u * Real.sqrt (R - p ^ 2) + v * Real.sqrt (R - q ^ 2) <
      Real.sqrt (R - (u * p + v * q) ^ 2) := by
  have square : StrictConvexOn ℝ Set.univ (fun z : ℝ ↦ z ^ 2) := even_two.strictConvexOn_pow (by decide)
  have convexSq := square.2 (Set.mem_univ p) (Set.mem_univ q) pq hu hv huv
  have concaveRt := Real.strictConcaveOn_sqrt.concaveOn.2
    (show R - p ^ 2 ∈ Set.Ici (0 : ℝ) from hp) (show R - q ^ 2 ∈ Set.Ici (0 : ℝ) from hq) hu.le hv.le huv
  simp only [smul_eq_mul] at convexSq concaveRt
  apply concaveRt.trans_lt
  apply Real.sqrt_lt_sqrt (add_nonneg (mul_nonneg hu.le hp) (mul_nonneg hv.le hq))
  have balance : u * (R - p ^ 2) + v * (R - q ^ 2) = R - (u * p ^ 2 + v * q ^ 2) := by
    linear_combination R * huv
  linarith only [convexSq, balance]

private theorem strictLowerArcFourPoint {R p h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hp : 0 ≤ R - p ^ 2) (hq : 0 ≤ R - (p + h + k) ^ 2) :
    Real.sqrt (R - p ^ 2) + Real.sqrt (R - (p + h + k) ^ 2) <
      Real.sqrt (R - (p + h) ^ 2) + Real.sqrt (R - (p + k) ^ 2) := by
  have positive := add_pos hh hk
  have first := div_pos hh positive
  have second := div_pos hk positive
  have total : h / (h + k) + k / (h + k) = 1 := by rw [← add_div, div_self positive.ne']
  have reversed : k / (h + k) + h / (h + k) = 1 := by rwa [add_comm]
  have endpoints : p ≠ p + h + k := by linarith only [positive]
  have left := strictSqrtChord hp hq endpoints second first reversed
  have right := strictSqrtChord hp hq endpoints first second total
  have eq₁ : k / (h + k) * p + h / (h + k) * (p + h + k) = p + h := by field_simp; ring
  have eq₂ : h / (h + k) * p + k / (h + k) * (p + h + k) = p + k := by field_simp; ring
  rw [eq₁] at left
  rw [eq₂] at right
  have weights (j l : ℝ) :
      k / (h + k) * j + h / (h + k) * l + (h / (h + k) * j + k / (h + k) * l) = j + l := by
    calc
      _ = (h / (h + k) + k / (h + k)) * (j + l) := by ring
      _ = _ := by rw [total, one_mul]
  linarith only [left, right, weights (Real.sqrt (R - p ^ 2)) (Real.sqrt (R - (p + h + k) ^ 2))]

public theorem strictLowerCircularArcDifference {R a b c e x y : ℝ} (ac : a < c) (xy : x < y)
    (hl : 0 ≤ R - (x - c) ^ 2) (hr : 0 ≤ R - (y - a) ^ 2) :
    lowerCircularArc R a b x - lowerCircularArc R c e x <
      lowerCircularArc R a b y - lowerCircularArc R c e y := by
  have outer : x - c + (c - a) + (y - x) = y - a := by ring
  have h := strictLowerArcFourPoint (p := x - c) (h := c - a) (k := y - x)
    (sub_pos.mpr ac) (sub_pos.mpr xy) hl (by rwa [outer])
  rw [outer, show x - c + (c - a) = x - a by ring, show x - c + (y - x) = y - c by ring] at h
  unfold lowerCircularArc
  linarith only [h]

public theorem lowerCircularArc_sameAbscissa (R a b e x : ℝ) :
    lowerCircularArc R a b x - lowerCircularArc R a e x = b - e := by
  unfold lowerCircularArc
  ring

public theorem lowerCircularArc_crossing_unique {R a b c e x y : ℝ} (ac : a < c)
    (xLeft : 0 ≤ R - (x - a) ^ 2) (xRight : 0 ≤ R - (x - c) ^ 2)
    (yLeft : 0 ≤ R - (y - a) ^ 2) (yRight : 0 ≤ R - (y - c) ^ 2)
    (crossX : lowerCircularArc R a b x = lowerCircularArc R c e x)
    (crossY : lowerCircularArc R a b y = lowerCircularArc R c e y) : x = y := by
  rcases lt_trichotomy x y with xy | same | yx
  · have order := strictLowerCircularArcDifference (b := b) (e := e) ac xy xRight yLeft
    linarith only [order, crossX, crossY]
  · exact same
  · have order := strictLowerCircularArcDifference (b := b) (e := e) ac yx yRight xLeft
    linarith only [order, crossX, crossY]

public theorem cellOffset_lowerCircularArc_iff {p q : ℝ × ℝ} {i j : ℤ}
    (offset : halfUnitCell p = ((halfUnitCell q).1 + i, (halfUnitCell q).2 + j))
    (distinct : i ≠ 0 ∨ j ≠ 0) :
    squaredSeparation p q ≤ 1 ↔
      lowerCircularArc ((i : ℝ)^2 + (j : ℝ)^2) (cellTransverse i j p)
        (cellForward i j p) (cellTransverse i j q) ≤ cellForward i j q :=
  cellOffset_lowerArc_iff offset distinct

#print axioms cellOffset_lowerCircularArc_iff

#print axioms strictLowerCircularArcDifference
#print axioms lowerCircularArc_sameAbscissa
#print axioms lowerCircularArc_crossing_unique

end BaselineAudit
