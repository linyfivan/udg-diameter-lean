module

public import LowerCircularArcAudit

namespace BaselineAudit

@[expose] public def OnLowerCircularArc (radiusSq a b x y : ℝ) : Prop :=
  0 ≤ radiusSq - (x - a) ^ 2 ∧ y = lowerCircularArc radiusSq a b x

public theorem onLowerCircularArc_iff {R a b x y : ℝ} :
    OnLowerCircularArc R a b x y ↔ (x - a) ^ 2 + (y - b) ^ 2 = R ∧ y ≤ b := by
  constructor
  · rintro ⟨rad, rfl⟩
    unfold lowerCircularArc
    constructor
    · nlinarith only [Real.sq_sqrt rad]
    · linarith only [Real.sqrt_nonneg (R - (x - a) ^ 2)]
  · rintro ⟨circle, below⟩
    have eqs : R - (x - a) ^ 2 = (b - y) ^ 2 := by nlinarith only [circle]
    refine ⟨by rw [eqs]; exact sq_nonneg _, ?_⟩
    unfold lowerCircularArc
    rw [eqs, Real.sqrt_sq (sub_nonneg.mpr below)]
    ring

private theorem midpointIntersection {d k R u v : ℝ} (hd : 0 < d) (hv : 0 ≤ v) :
    let q := d ^ 2 + k ^ 2
    let t := Real.sqrt ((R - q / 4) / q)
    ((u + d / 2) ^ 2 + (v - k / 2) ^ 2 = R ∧ (u - d / 2) ^ 2 + (v + k / 2) ^ 2 = R) ↔
      q ≤ 4 * R ∧ u = k * t ∧ v = d * t := by
  let q := d ^ 2 + k ^ 2
  let t := Real.sqrt ((R - q / 4) / q)
  change _ ↔ q ≤ 4 * R ∧ u = k * t ∧ v = d * t
  have hq : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) (sq_nonneg k)
  constructor
  · rintro ⟨one, two⟩
    have perpendicular : u * d = v * k := by nlinarith only [one, two]
    have norm : u ^ 2 + v ^ 2 = R - q / 4 := by
      dsimp only [q]
      nlinarith only [one, two]
    have hrad : 0 ≤ R - q / 4 := by linarith only [norm, sq_nonneg u, sq_nonneg v]
    let z := v / d
    have hz : 0 ≤ z := div_nonneg hv hd.le
    have ueq : u = k * z := by
      dsimp only [z]
      field_simp [hd.ne']
      nlinarith only [perpendicular]
    have veq : v = d * z := by
      dsimp only [z]
      field_simp [hd.ne']
    have ht : t = z := by
      apply (Real.sqrt_eq_iff_eq_sq (div_nonneg hrad hq.le) hz).2
      apply (div_eq_iff hq.ne').2
      calc
        _ = u ^ 2 + v ^ 2 := norm.symm
        _ = z ^ 2 * q := by rw [ueq, veq]; dsimp only [q]; ring
    rw [ht]
    exact ⟨by linarith only [hrad], ueq, veq⟩
  · rintro ⟨guard, hu, hv'⟩
    have hrad : 0 ≤ R - q / 4 := by linarith only [guard]
    have ht : t ^ 2 * q = R - q / 4 :=
      (eq_div_iff hq.ne').mp (Real.sq_sqrt (div_nonneg hrad hq.le))
    rw [hu, hv']
    have one : (k * t + d / 2) ^ 2 + (d * t - k / 2) ^ 2 = t ^ 2 * q + q / 4 := by dsimp only [q]; ring
    have two : (k * t - d / 2) ^ 2 + (d * t + k / 2) ^ 2 = t ^ 2 * q + q / 4 := by dsimp only [q]; ring
    exact ⟨by linarith only [one, ht], by linarith only [two, ht]⟩

public theorem lowerCircularArcIntersection_iff {R a b c e x y : ℝ} (ordered : a < c) :
    let d := c - a
    let k := e - b
    let q := d ^ 2 + k ^ 2
    let t := Real.sqrt ((R - q / 4) / q)
    let mx := (a + c) / 2
    let my := (b + e) / 2
    let cx := mx + k * t
    let cy := my - d * t
    OnLowerCircularArc R a b x y ∧ OnLowerCircularArc R c e x y ↔
      q ≤ 4 * R ∧ cy ≤ b ∧ cy ≤ e ∧ x = cx ∧ y = cy := by
  let d := c - a
  let k := e - b
  let q := d ^ 2 + k ^ 2
  let t := Real.sqrt ((R - q / 4) / q)
  let mx := (a + c) / 2
  let my := (b + e) / 2
  let u := x - mx
  let v := my - y
  change _ ↔ q ≤ 4 * R ∧ my - d * t ≤ b ∧ my - d * t ≤ e ∧ x = mx + k * t ∧ y = my - d * t
  rw [onLowerCircularArc_iff, onLowerCircularArc_iff]
  have leftCircle : (x - a) ^ 2 + (y - b) ^ 2 = (u + d / 2) ^ 2 + (v - k / 2) ^ 2 := by
    dsimp only [u, mx, v, my, d, k]
    ring
  have rightCircle : (x - c) ^ 2 + (y - e) ^ 2 = (u - d / 2) ^ 2 + (v + k / 2) ^ 2 := by
    dsimp only [u, mx, v, my, d, k]
    ring
  rw [leftCircle, rightCircle]
  have hd : 0 < d := sub_pos.mpr ordered
  have fromMid (hv : 0 ≤ v) :
      ((u + d / 2) ^ 2 + (v - k / 2) ^ 2 = R ∧ (u - d / 2) ^ 2 + (v + k / 2) ^ 2 = R) ↔
        q ≤ 4 * R ∧ u = k * t ∧ v = d * t := midpointIntersection hd hv
  constructor
  · rintro ⟨⟨one, lb⟩, ⟨two, rb⟩⟩
    have hv : 0 ≤ v := by dsimp only [v, my]; linarith only [lb, rb]
    obtain ⟨guard, px, py⟩ := (fromMid hv).mp ⟨one, two⟩
    change x - mx = _ at px
    change my - y = _ at py
    refine ⟨guard, ?_, ?_, ?_, ?_⟩ <;> linarith only [py, px, lb, rb]
  · rintro ⟨guard, lb, rb, px, py⟩
    have below₁ : y ≤ b := by rw [py]; exact lb
    have below₂ : y ≤ e := by rw [py]; exact rb
    have hv : 0 ≤ v := by dsimp only [v, my]; linarith only [below₁, below₂]
    obtain ⟨one, two⟩ := (fromMid hv).mpr
      ⟨guard, by dsimp only [u]; linarith only [px], by dsimp only [v]; linarith only [py]⟩
    exact ⟨⟨one, below₁⟩, ⟨two, below₂⟩⟩

@[expose] public noncomputable def lowerCircularArcCrossing (R a b c e : ℝ) : Option (ℝ × ℝ) :=
  if a < c then
    let d := c - a
    let k := e - b
    let q := d ^ 2 + k ^ 2
    if q ≤ 4 * R then
      let t := Real.sqrt ((R - q / 4) / q)
      let y := (b + e) / 2 - d * t
      if y ≤ b ∧ y ≤ e then some ((a + c) / 2 + k * t, y) else none
    else none
  else none

public theorem lowerCircularArcCrossing_guards {R a b c e : ℝ} (ordered : a < c)
    (near : (c - a) ^ 2 + (e - b) ^ 2 ≤ 4 * R) :
    let q := (c - a) ^ 2 + (e - b) ^ 2
    0 < q ∧ 0 ≤ (R - q / 4) / q := by
  have positive := add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr ordered)) (sq_nonneg (e - b))
  exact ⟨positive, div_nonneg (by linarith only [near]) positive.le⟩

public theorem lowerCircularArcCrossing_exact {R a b c e x y : ℝ} (ordered : a < c) :
    lowerCircularArcCrossing R a b c e = some (x, y) ↔
      OnLowerCircularArc R a b x y ∧ OnLowerCircularArc R c e x y := by
  let q := (c - a) ^ 2 + (e - b) ^ 2
  let t := Real.sqrt ((R - q / 4) / q)
  let cx := (a + c) / 2 + (e - b) * t
  let cy := (b + e) / 2 - (c - a) * t
  have shape := lowerCircularArcIntersection_iff (R := R) (b := b) (e := e) (x := x) (y := y) ordered
  change OnLowerCircularArc R a b x y ∧ OnLowerCircularArc R c e x y ↔
    q ≤ 4 * R ∧ cy ≤ b ∧ cy ≤ e ∧ x = cx ∧ y = cy at shape
  refine Iff.trans ?_ shape.symm
  unfold lowerCircularArcCrossing
  rw [ite_eq_left ordered]
  change (if q ≤ 4 * R then if cy ≤ b ∧ cy ≤ e then some (cx, cy) else none
    else none) = some (x, y) ↔ _
  by_cases near : q ≤ 4 * R
  · by_cases both : cy ≤ b ∧ cy ≤ e
    · simp [near, both.1, both.2, eq_comm]
    · rw [ite_eq_left near, ite_eq_right both]
      constructor
      · intro impossible
        cases impossible
      · intro h
        exact False.elim (both ⟨h.2.1, h.2.2.1⟩)
  · simp [near]

#print axioms onLowerCircularArc_iff
#print axioms lowerCircularArcIntersection_iff
#print axioms lowerCircularArcCrossing_guards
#print axioms lowerCircularArcCrossing_exact

end BaselineAudit
