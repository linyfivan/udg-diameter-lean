module

public import GeometryAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def unitSemicircle (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)

private theorem unitSemicircle_radicand {x : ℝ} :
    x ∈ Icc (-1 : ℝ) 1 ↔ 0 ≤ 1 - x ^ 2 := by
  constructor
  · rintro ⟨lo, hi⟩
    nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + x by linarith only [lo])]
  · intro h
    have square : x ^ 2 ≤ (1 : ℝ) ^ 2 := by
      simpa only [one_pow] using (show x ^ 2 ≤ 1 by linarith only [h])
    exact abs_le.mp (abs_le_of_sq_le_sq square zero_le_one)

public theorem unitSemicircle_concave : ConcaveOn ℝ (Icc (-1 : ℝ) 1) unitSemicircle := by
  have square : ConvexOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ x ^ 2) :=
    ((even_two.strictConvexOn_pow (by decide)).convexOn).subset
      (Set.subset_univ _) (convex_Icc ..)
  have inside : ConcaveOn ℝ (Icc (-1 : ℝ) 1) (fun x : ℝ ↦ 1 - x ^ 2) :=
    (concaveOn_const (1 : ℝ) (convex_Icc ..)).sub square
  refine ⟨inside.1, ?_⟩
  intro x hx y hy a b ha hb sum
  have nonneg {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) : 1 - z ^ 2 ∈ Ici (0 : ℝ) :=
    unitSemicircle_radicand.mp hz
  exact (Real.strictConcaveOn_sqrt.concaveOn.2 (nonneg hx) (nonneg hy) ha hb sum).trans
    (Real.sqrt_le_sqrt (inside.2 hx hy ha hb sum))

public theorem unitSemicircle_four_point {p h d : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d)
    (lo : -1 ≤ p) (hi : p + h + d ≤ 1) :
    unitSemicircle p + unitSemicircle (p + h + d) ≤
      unitSemicircle (p + h) + unitSemicircle (p + d) := by
  by_cases zero : h + d = 0
  · have hzero : h = 0 := by linarith
    have dzero : d = 0 := by linarith
    simp [hzero, dzero]
  have positive : 0 < h + d := lt_of_le_of_ne (add_nonneg hh hd) (Ne.symm zero)
  have pdom : p ∈ Icc (-1 : ℝ) 1 := ⟨lo, by linarith⟩
  have qdom : p + h + d ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hi⟩
  have hnon := div_nonneg hh positive.le
  have dnon := div_nonneg hd positive.le
  have coeff : h / (h + d) + d / (h + d) = 1 := by rw [← add_div, div_self zero]
  have flip : d / (h + d) + h / (h + d) = 1 := by rw [add_comm]; exact coeff
  have left := unitSemicircle_concave.2 pdom qdom dnon hnon flip
  have right := unitSemicircle_concave.2 pdom qdom hnon dnon coeff
  simp only [smul_eq_mul] at left right
  have xp : d / (h + d) * p + h / (h + d) * (p + h + d) = p + h := by field_simp; ring
  have xq : h / (h + d) * p + d / (h + d) * (p + h + d) = p + d := by field_simp; ring
  rw [xp] at left
  rw [xq] at right
  have lhs : d / (h + d) * unitSemicircle p + h / (h + d) * unitSemicircle (p + h + d) +
      (h / (h + d) * unitSemicircle p + d / (h + d) * unitSemicircle (p + h + d)) =
        unitSemicircle p + unitSemicircle (p + h + d) := by
    calc
      _ = (h / (h + d) + d / (h + d)) *
          (unitSemicircle p + unitSemicircle (p + h + d)) := by ring
      _ = _ := by rw [coeff, one_mul]
  linarith only [left, right, lhs]

@[expose] public noncomputable def unitArcHeight (a b x : ℝ) : ℝ := b + unitSemicircle (x - a)

public theorem unitArcDifference_mono {a c b e x y : ℝ} (ac : a ≤ c) (xy : x ≤ y)
    (left : -1 ≤ x - c) (right : y - a ≤ 1) :
    unitArcHeight c e x - unitArcHeight a b x ≤ unitArcHeight c e y - unitArcHeight a b y := by
  have h := unitSemicircle_four_point (p := x - c) (h := c - a) (d := y - x)
    (sub_nonneg.mpr ac) (sub_nonneg.mpr xy) left (by linarith only [right])
  have outer : x - c + (c - a) + (y - x) = y - a := by ring
  have innerLeft : x - c + (c - a) = x - a := by ring
  have innerRight : x - c + (y - x) = y - c := by ring
  rw [outer, innerLeft, innerRight] at h
  unfold unitArcHeight
  linarith only [h]

public structure RightmostArcMaximizer {n : ℕ} (a b : Fin n → ℝ) (x : ℝ) (i : Fin n) : Prop where
  feasible : x - a i ∈ Icc (-1 : ℝ) 1
  maximal : ∀ k, x - a k ∈ Icc (-1 : ℝ) 1 → unitArcHeight (a k) (b k) x ≤ unitArcHeight (a i) (b i) x
  tie : ∀ k, x - a k ∈ Icc (-1 : ℝ) 1 →
    unitArcHeight (a k) (b k) x = unitArcHeight (a i) (b i) x → k ≤ i

public theorem rightmostArcMaximizer_mono {n : ℕ} {a b : Fin n → ℝ} (sorted : Monotone a)
    {x y : ℝ} (xy : x ≤ y) {i j : Fin n}
    (wx : RightmostArcMaximizer a b x i) (wy : RightmostArcMaximizer a b y j) : i ≤ j := by
  by_contra! reversed
  have ac := sorted reversed.le
  have xj : x - a j ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith only [wx.feasible.1, ac], by linarith only [wy.feasible.2, xy]⟩
  have yi : y - a i ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith only [wx.feasible.1, xy], by linarith only [wy.feasible.2, ac]⟩
  have diff := unitArcDifference_mono (b := b j) (e := b i) ac xy wx.feasible.1 wy.feasible.2
  have lo := wx.maximal j xj
  have hi := wy.maximal i yi
  have tied : unitArcHeight (a i) (b i) y = unitArcHeight (a j) (b j) y := by
    linarith only [lo, hi, diff]
  exact reversed.not_ge (wy.tie i yi tied)

public theorem feasibleArc_between {n : ℕ} {a : Fin n → ℝ} (sorted : Monotone a)
    {x : ℝ} {i j k : Fin n} (ij : i ≤ j) (jk : j ≤ k)
    (left : x - a i ∈ Icc (-1 : ℝ) 1) (right : x - a k ∈ Icc (-1 : ℝ) 1) :
    x - a j ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith only [right.1, sorted jk], by linarith only [left.2, sorted ij]⟩

public theorem rightmostArcMaximizer_threshold {n : ℕ} {a b : Fin n → ℝ} {x y : ℝ}
    {i : Fin n} (winner : RightmostArcMaximizer a b x i) (above : ∀ j, b j ≤ y) :
    (∃ j, squaredSeparation (a j, b j) (x, y) ≤ 1) ↔ y ≤ unitArcHeight (a i) (b i) x := by
  constructor
  · rintro ⟨j, near⟩
    obtain ⟨rad, upper⟩ := (unitDisk_upper_arc_iff (above j)).mp near
    exact upper.trans (winner.maximal j (unitSemicircle_radicand.mpr rad))
  · intro upper
    exact ⟨i, (unitDisk_upper_arc_iff (above i)).mpr
      ⟨unitSemicircle_radicand.mp winner.feasible, upper⟩⟩

#print axioms unitSemicircle_concave
#print axioms unitSemicircle_four_point
#print axioms unitArcDifference_mono
#print axioms rightmostArcMaximizer_mono
#print axioms feasibleArc_between
#print axioms rightmostArcMaximizer_threshold

end BaselineAudit
