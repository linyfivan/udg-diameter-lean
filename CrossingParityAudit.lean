module

public import GeometryAudit

namespace BaselineAudit

noncomputable section
open Classical

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

@[expose] public def segmentHeight (a b : Plane) (x : ℝ) : ℝ :=
  a 1 + (x - a 0) / (b 0 - a 0) * (b 1 - a 1)

private theorem segmentHeight_left (a b : Plane) : segmentHeight a b (a 0) = a 1 := by
  simp [segmentHeight]

private theorem segmentHeight_right {a b : Plane} (different : b 0 ≠ a 0) :
    segmentHeight a b (b 0) = b 1 := by
  rw [segmentHeight, div_self (sub_ne_zero.mpr different)]
  ring

private theorem segmentHeight_swap (a b : Plane) (different : b 0 ≠ a 0) :
    segmentHeight b a = segmentHeight a b := by
  funext x
  unfold segmentHeight
  field_simp [sub_ne_zero.mpr different, sub_ne_zero.mpr different.symm]
  ring

private theorem segmentHeight_ne_of_orientation {a b c : Plane} (different : b 0 ≠ a 0)
    (orientation : planeOrientation a b c ≠ 0) : segmentHeight a b (c 0) ≠ c 1 := by
  intro equal
  apply orientation
  unfold segmentHeight at equal
  field_simp [sub_ne_zero.mpr different] at equal
  unfold planeOrientation
  linear_combination -equal

public theorem mem_segment_iff_coordinate_height {a b p : Plane} (ordered : a 0 < b 0) :
    p ∈ segment ℝ a b ↔ p 0 ∈ Set.Icc (a 0) (b 0) ∧ p 1 = segmentHeight a b (p 0) := by
  constructor
  · rintro ⟨u, v, hu, hv, sum, eq⟩
    have first := congrArg (fun z : Plane ↦ z 0) eq
    have second := congrArg (fun z : Plane ↦ z 1) eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at first second
    have denominator : 0 < b 0 - a 0 := sub_pos.mpr ordered
    have ratio : (p 0 - a 0) / (b 0 - a 0) = v := by
      apply (div_eq_iff denominator.ne').mpr
      linear_combination -first + (a 0) * sum
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have delta : p 0 - a 0 = v * (b 0 - a 0) := by
        linear_combination -first + (a 0) * sum
      linarith only [delta, mul_nonneg hv denominator.le]
    · have delta : b 0 - p 0 = u * (b 0 - a 0) := by
        linear_combination first - (b 0) * sum
      linarith only [delta, mul_nonneg hu denominator.le]
    · rw [segmentHeight, ratio]
      linear_combination -second + (a 1) * sum
  · rintro ⟨⟨hlo, hhi⟩, height⟩
    let v := (p 0 - a 0) / (b 0 - a 0)
    have denom := sub_pos.mpr ordered
    have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hlo) denom.le
    have vh : v ≤ 1 := (div_le_one denom).mpr (by linarith)
    have first : v * (b 0 - a 0) = p 0 - a 0 := div_mul_cancel₀ _ denom.ne'
    refine ⟨1 - v, v, sub_nonneg.mpr vh, hv, by ring, ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · change (1 - v) * a 0 + v * b 0 = p 0
      linear_combination first
    · change (1 - v) * a 1 + v * b 1 = p 1
      change p 1 = a 1 + v * (b 1 - a 1) at height
      linear_combination -height

@[expose] public def upwardRayParity (a b p : Plane) : ZMod 2 :=
  if p 0 ∈ Set.Ioo (min (a 0) (b 0)) (max (a 0) (b 0)) ∧
      p 1 < segmentHeight a b (p 0) then 1 else 0

@[expose] public def downwardRayParity (a b p : Plane) : ZMod 2 :=
  if p 0 ∈ Set.Ioo (min (a 0) (b 0)) (max (a 0) (b 0)) ∧
      segmentHeight a b (p 0) < p 1 then 1 else 0

@[expose] public def segmentCrossingParity (a b c d : Plane) : ZMod 2 :=
  if (segment ℝ a b ∩ segment ℝ c d).Nonempty then 1 else 0

private theorem upwardRayParity_swap {a b p : Plane} (different : b 0 ≠ a 0) :
    upwardRayParity b a p = upwardRayParity a b p := by
  simp only [upwardRayParity, min_comm (b 0) (a 0), max_comm (b 0) (a 0),
    segmentHeight_swap a b different]

private theorem downwardRayParity_swap {a b p : Plane} (different : b 0 ≠ a 0) :
    downwardRayParity b a p = downwardRayParity a b p := by
  simp only [downwardRayParity, min_comm (b 0) (a 0), max_comm (b 0) (a 0),
    segmentHeight_swap a b different]

private theorem segmentHeight_sub_affine (a b c d : Plane) :
    ∃ m q : ℝ, ∀ x, segmentHeight c d x - segmentHeight a b x = m * x + q := by
  refine ⟨(d 1 - c 1) / (d 0 - c 0) - (b 1 - a 1) / (b 0 - a 0),
    segmentHeight c d 0 - segmentHeight a b 0, fun x ↦ ?_⟩
  simp only [segmentHeight, div_eq_mul_inv]
  ring

private theorem affine_root_parity {f : ℝ → ℝ} {l r : ℝ}
    (affine : ∃ m q : ℝ, ∀ x, f x = m * x + q)
    (ordered : l < r) (lne : f l ≠ 0) (rne : f r ≠ 0) :
    (if ∃ x ∈ Set.Icc l r, f x = 0 then (1 : ZMod 2) else 0) =
      (if 0 < f l then 1 else 0) + (if 0 < f r then 1 else 0) := by
  obtain ⟨m, q, formula⟩ := affine
  have cont : Continuous f := by
    have eq : f = fun x ↦ m * x + q := funext formula
    rw [eq]
    fun_prop
  have weighted (x : ℝ) : f x * (r - l) = (r - x) * f l + (x - l) * f r := by
    simp only [formula]
    ring
  have avoid (hp : 0 < f l) (hq : 0 < f r) :
      ¬∃ x ∈ Set.Icc l r, f x = 0 := by
    rintro ⟨x, ⟨hx, hx'⟩, zero⟩
    have eq := weighted x
    rw [zero, zero_mul] at eq
    rcases hx.eq_or_lt with same | strict
    · exact lne (same ▸ zero)
    · linarith [mul_nonneg (sub_nonneg.mpr hx') hp.le, mul_pos (sub_pos.mpr strict) hq]
  have avoidNeg (hp : f l < 0) (hq : f r < 0) :
      ¬∃ x ∈ Set.Icc l r, f x = 0 := by
    rintro ⟨x, ⟨hx, hx'⟩, zero⟩
    have eq := weighted x
    rw [zero, zero_mul] at eq
    rcases hx.eq_or_lt with same | strict
    · exact lne (same ▸ zero)
    · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx') hp.le,
        mul_neg_of_pos_of_neg (sub_pos.mpr strict) hq]
  by_cases hl : 0 < f l <;> by_cases hr : 0 < f r
  · rw [ite_eq_right (avoid hl hr), ite_eq_left hl, ite_eq_left hr]
    decide
  · have negative : f r < 0 := lt_of_le_of_ne (le_of_not_gt hr) rne
    have hit := intermediate_value_Icc' ordered.le cont.continuousOn
      (show 0 ∈ Set.Icc (f r) (f l) from ⟨negative.le, hl.le⟩)
    have root : ∃ x ∈ Set.Icc l r, f x = 0 := hit
    rw [ite_eq_left root, ite_eq_left hl, ite_eq_right hr, add_zero]
  · have negative : f l < 0 := lt_of_le_of_ne (le_of_not_gt hl) lne
    have hit := intermediate_value_Icc ordered.le cont.continuousOn
      (show 0 ∈ Set.Icc (f l) (f r) from ⟨negative.le, hr.le⟩)
    have root : ∃ x ∈ Set.Icc l r, f x = 0 := hit
    rw [ite_eq_left root, ite_eq_right hl, ite_eq_left hr, zero_add]
  · rw [ite_eq_right (avoidNeg (lt_of_le_of_ne (le_of_not_gt hl) lne)
      (lt_of_le_of_ne (le_of_not_gt hr) rne)), ite_eq_right hl, ite_eq_right hr, zero_add]

private theorem segments_contact_iff_height_root {a b c d : Plane}
    (ab : a 0 < b 0) (cd : c 0 < d 0) :
    (segment ℝ a b ∩ segment ℝ c d).Nonempty ↔
      ∃ x ∈ Set.Icc (max (a 0) (c 0)) (min (b 0) (d 0)),
        segmentHeight c d x - segmentHeight a b x = 0 := by
  constructor
  · rintro ⟨p, hab, hcd⟩
    obtain ⟨⟨al, ar⟩, ha⟩ := (mem_segment_iff_coordinate_height ab).mp hab
    obtain ⟨⟨cl, cr⟩, hc⟩ := (mem_segment_iff_coordinate_height cd).mp hcd
    exact ⟨p 0, ⟨max_le al cl, le_min ar cr⟩, sub_eq_zero.mpr (hc.symm.trans ha)⟩
  · rintro ⟨x, ⟨lo, hi⟩, equal⟩
    let p := euclideanCoordinates (x, segmentHeight a b x)
    refine ⟨p, (mem_segment_iff_coordinate_height ab).mpr ⟨⟨?_, ?_⟩, rfl⟩,
      (mem_segment_iff_coordinate_height cd).mpr ⟨⟨?_, ?_⟩, ?_⟩⟩
    · exact (le_max_left _ _).trans lo
    · exact hi.trans (min_le_left _ _)
    · exact (le_max_right _ _).trans lo
    · exact hi.trans (min_le_right _ _)
    · exact (sub_eq_zero.mp equal).symm

public theorem segmentCrossingParity_eq_rays_ordered {a b c d : Plane}
    (ab : a 0 < b 0) (cd : c 0 < d 0)
    (ac : a 0 ≠ c 0) (ad : a 0 ≠ d 0) (bc : b 0 ≠ c 0) (bd : b 0 ≠ d 0)
    (abc : planeOrientation a b c ≠ 0) (abd : planeOrientation a b d ≠ 0)
    (cda : planeOrientation c d a ≠ 0) (cdb : planeOrientation c d b ≠ 0) :
    segmentCrossingParity a b c d =
      upwardRayParity c d a + upwardRayParity c d b +
        downwardRayParity a b c + downwardRayParity a b d := by
  let left := max (a 0) (c 0)
  let right := min (b 0) (d 0)
  let heightDiff := fun x ↦ segmentHeight c d x - segmentHeight a b x
  have nonzeroA : heightDiff (a 0) ≠ 0 := by
    rw [show heightDiff (a 0) = segmentHeight c d (a 0) - a 1 by
      simp [heightDiff, segmentHeight_left]]
    exact sub_ne_zero.mpr (segmentHeight_ne_of_orientation cd.ne' cda)
  have nonzeroB : heightDiff (b 0) ≠ 0 := by
    rw [show heightDiff (b 0) = segmentHeight c d (b 0) - b 1 by
      simp [heightDiff, segmentHeight_right ab.ne']]
    exact sub_ne_zero.mpr (segmentHeight_ne_of_orientation cd.ne' cdb)
  have nonzeroC : heightDiff (c 0) ≠ 0 := by
    rw [show heightDiff (c 0) = c 1 - segmentHeight a b (c 0) by
      simp [heightDiff, segmentHeight_left]]
    exact sub_ne_zero.mpr (segmentHeight_ne_of_orientation ab.ne' abc).symm
  have nonzeroD : heightDiff (d 0) ≠ 0 := by
    rw [show heightDiff (d 0) = d 1 - segmentHeight a b (d 0) by
      simp [heightDiff, segmentHeight_right cd.ne']]
    exact sub_ne_zero.mpr (segmentHeight_ne_of_orientation ab.ne' abd).symm
  have crossing :
      segmentCrossingParity a b c d = if ∃ x ∈ Set.Icc left right, heightDiff x = 0 then 1 else 0 := by
    unfold segmentCrossingParity
    rw [propext (segments_contact_iff_height_root ab cd)]
  rw [crossing]
  simp only [upwardRayParity, downwardRayParity, min_eq_left ab.le, max_eq_right ab.le,
    min_eq_left cd.le, max_eq_right cd.le, Set.mem_Ioo]
  by_cases gap₁ : b 0 < c 0
  · have noRoot : ¬∃ x ∈ Set.Icc left right, heightDiff x = 0 := by
      rintro ⟨x, ⟨lo, hi⟩, _⟩
      exact (not_lt_of_ge (((le_max_right _ _).trans lo).trans
        (hi.trans (min_le_left _ _)))) gap₁
    rw [ite_eq_right noRoot]
    simp [not_lt_of_ge (ab.le.trans gap₁.le), not_lt_of_ge gap₁.le,
      not_lt_of_ge (gap₁.le.trans cd.le)]
  · by_cases gap₂ : d 0 < a 0
    · have noRoot : ¬∃ x ∈ Set.Icc left right, heightDiff x = 0 := by
        rintro ⟨x, ⟨lo, hi⟩, _⟩
        exact (not_lt_of_ge (((le_max_left _ _).trans lo).trans
          (hi.trans (min_le_right _ _)))) gap₂
      rw [ite_eq_right noRoot]
      simp [not_lt_of_ge gap₂.le, not_lt_of_ge (gap₂.le.trans ab.le),
        not_lt_of_ge (cd.le.trans gap₂.le)]
    · have cb : c 0 < b 0 := lt_of_le_of_ne (le_of_not_gt gap₁) bc.symm
      have da : a 0 < d 0 := lt_of_le_of_ne (le_of_not_gt gap₂) ad
      have overlap : left < right := max_lt (lt_min ab da) (lt_min cb cd)
      have hnL : heightDiff left ≠ 0 := (max_choice (a 0) (c 0)).elim
        (fun e ↦ by simpa only [left, e] using nonzeroA)
        (fun e ↦ by simpa only [left, e] using nonzeroC)
      have hnR : heightDiff right ≠ 0 := (min_choice (b 0) (d 0)).elim
        (fun e ↦ by simpa only [right, e] using nonzeroB)
        (fun e ↦ by simpa only [right, e] using nonzeroD)
      rw [affine_root_parity (segmentHeight_sub_affine a b c d) overlap hnL hnR]
      rcases lt_or_gt_of_ne ac with ac' | ca <;> rcases lt_or_gt_of_ne bd with bd' | db
      · simp [left, right, max_eq_right ac'.le, min_eq_left bd'.le,
          segmentHeight_left, segmentHeight_right ab.ne',
          not_lt_of_ge ac'.le, not_lt_of_ge bd'.le, ac', cb, bd', add_comm]
      · simp [left, right, max_eq_right ac'.le, min_eq_right db.le,
          segmentHeight_left, segmentHeight_right cd.ne',
          not_lt_of_ge ac'.le, not_lt_of_ge db.le, ac', cb, da, db]
      · simp [left, right, max_eq_left ca.le, min_eq_left bd'.le,
          segmentHeight_left, segmentHeight_right ab.ne',
          not_lt_of_ge ca.le, not_lt_of_ge bd'.le, ca, da, cb, bd']
      · simp [left, right, max_eq_left ca.le, min_eq_right db.le,
          segmentHeight_left, segmentHeight_right cd.ne',
          not_lt_of_ge ca.le, not_lt_of_ge db.le, ca, da, db]

private theorem planeOrientation_ne_zero_swap {a b c : Plane} (h : planeOrientation a b c ≠ 0) :
    planeOrientation b a c ≠ 0 := by
  have reverse : planeOrientation b a c = -planeOrientation a b c := by
    unfold planeOrientation
    ring
  rwa [reverse, neg_ne_zero]

private theorem segmentCrossingParity_swap_left (a b c d : Plane) :
    segmentCrossingParity b a c d = segmentCrossingParity a b c d := by
  simp only [segmentCrossingParity, segment_symm ℝ b a]

private theorem segmentCrossingParity_swap_right (a b c d : Plane) :
    segmentCrossingParity a b d c = segmentCrossingParity a b c d := by
  simp only [segmentCrossingParity, segment_symm ℝ d c]

public theorem segmentCrossingParity_eq_rays {a b c d : Plane}
    (ab : a 0 ≠ b 0) (cd : c 0 ≠ d 0)
    (ac : a 0 ≠ c 0) (ad : a 0 ≠ d 0) (bc : b 0 ≠ c 0) (bd : b 0 ≠ d 0)
    (abc : planeOrientation a b c ≠ 0) (abd : planeOrientation a b d ≠ 0)
    (cda : planeOrientation c d a ≠ 0) (cdb : planeOrientation c d b ≠ 0) :
    segmentCrossingParity a b c d =
      upwardRayParity c d a + upwardRayParity c d b +
        downwardRayParity a b c + downwardRayParity a b d := by
  rcases lt_or_gt_of_ne ab with ab' | ba <;> rcases lt_or_gt_of_ne cd with cd' | dc
  · exact segmentCrossingParity_eq_rays_ordered ab' cd' ac ad bc bd abc abd cda cdb
  · simpa only [segmentCrossingParity_swap_right a b c d, upwardRayParity_swap cd.symm,
      add_right_comm] using segmentCrossingParity_eq_rays_ordered ab' dc ad ac bd bc abd abc
        (planeOrientation_ne_zero_swap cda) (planeOrientation_ne_zero_swap cdb)
  · simpa only [segmentCrossingParity_swap_left a b c d, downwardRayParity_swap ab.symm,
      add_comm (upwardRayParity c d b) (upwardRayParity c d a)] using
        segmentCrossingParity_eq_rays_ordered ba cd' bc bd ac ad (planeOrientation_ne_zero_swap abc)
          (planeOrientation_ne_zero_swap abd) cdb cda
  · simpa only [segmentCrossingParity_swap_left a b d c, segmentCrossingParity_swap_right a b c d,
      upwardRayParity_swap cd.symm, downwardRayParity_swap ab.symm,
      add_comm (upwardRayParity c d b) (upwardRayParity c d a), add_right_comm] using
        segmentCrossingParity_eq_rays_ordered ba dc bd bc ad ac (planeOrientation_ne_zero_swap abd)
          (planeOrientation_ne_zero_swap abc) (planeOrientation_ne_zero_swap cdb)
          (planeOrientation_ne_zero_swap cda)

private theorem parity_add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

private theorem sum_adjacent_parity (f : ℕ → ZMod 2) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f i + f (i + 1))) = f 0 + f n := by
  induction n with
  | zero => simp [parity_add_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    calc
      (f 0 + f n) + (f n + f (n + 1)) = f 0 + ((f n + f n) + f (n + 1)) := by abel
      _ = f 0 + f (n + 1) := by rw [parity_add_self, zero_add]

@[expose] public def chainCrossingParity (left right : ℕ → Plane) (n m : ℕ) : ZMod 2 :=
  ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
    segmentCrossingParity (left i) (left (i + 1)) (right j) (right (j + 1))

@[expose] public def chainUpwardRayParity (path : ℕ → Plane) (n : ℕ) (p : Plane) : ZMod 2 :=
  ∑ i ∈ Finset.range n, upwardRayParity (path i) (path (i + 1)) p

@[expose] public def chainDownwardRayParity (path : ℕ → Plane) (n : ℕ) (p : Plane) : ZMod 2 :=
  ∑ i ∈ Finset.range n, downwardRayParity (path i) (path (i + 1)) p

@[expose] public def firstIntervalParity (a b x : ℝ) : ZMod 2 :=
  if x ∈ Set.Ioo (min a b) (max a b) then 1 else 0

public theorem chainCrossingParity_eq_endpoint_rays {I : Type*} (point : I → Plane)
    (first : Function.Injective (fun i ↦ point i 0))
    (orientation : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      planeOrientation (point i) (point j) (point k) ≠ 0)
    (u v : ℕ → I) (n m : ℕ)
    (stepsU : ∀ i < n, u i ≠ u (i + 1)) (stepsV : ∀ j < m, v j ≠ v (j + 1))
    (apart : ∀ i ≤ n, ∀ j ≤ m, u i ≠ v j) :
    chainCrossingParity (point ∘ u) (point ∘ v) n m =
      (chainUpwardRayParity (point ∘ v) m (point (u 0)) +
        chainUpwardRayParity (point ∘ v) m (point (u n))) +
      (chainDownwardRayParity (point ∘ u) n (point (v 0)) +
        chainDownwardRayParity (point ∘ u) n (point (v m))) := by
  let up (j i : ℕ) := upwardRayParity (point (v j)) (point (v (j + 1))) (point (u i))
  let down (i j : ℕ) := downwardRayParity (point (u i)) (point (u (i + 1))) (point (v j))
  have rays (i j : ℕ) (hi : i < n) (hj : j < m) :
      segmentCrossingParity (point (u i)) (point (u (i + 1))) (point (v j)) (point (v (j + 1))) =
        (up j i + up j (i + 1)) + (down i j + down i (j + 1)) := by
    have ab := stepsU i hi
    have cd := stepsV j hj
    have ac := apart i hi.le j hj.le
    have ad := apart i hi.le (j + 1) (Nat.succ_le_of_lt hj)
    have bc := apart (i + 1) (Nat.succ_le_of_lt hi) j hj.le
    have bd := apart (i + 1) (Nat.succ_le_of_lt hi) (j + 1) (Nat.succ_le_of_lt hj)
    have h := segmentCrossingParity_eq_rays (first.ne ab) (first.ne cd) (first.ne ac)
      (first.ne ad) (first.ne bc) (first.ne bd)
      (orientation _ _ _ ab ac bc) (orientation _ _ _ ab ad bd)
      (orientation _ _ _ cd ac.symm ad.symm) (orientation _ _ _ cd bc.symm bd.symm)
    simpa only [up, down, add_assoc] using h
  have upEnd (j : ℕ) : (∑ i ∈ Finset.range n, (up j i + up j (i + 1))) =
      up j 0 + up j n := sum_adjacent_parity (up j) n
  have downEnd (i : ℕ) : (∑ j ∈ Finset.range m, (down i j + down i (j + 1))) =
      down i 0 + down i m := sum_adjacent_parity (down i) m
  calc
    chainCrossingParity (point ∘ u) (point ∘ v) n m =
        ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n,
          ((up j i + up j (i + 1)) + (down i j + down i (j + 1))) := by
        exact Finset.sum_congr rfl (fun j hj ↦ Finset.sum_congr rfl (fun i hi ↦
          rays i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)))
    _ = (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, (up j i + up j (i + 1))) +
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, (down i j + down i (j + 1))) := by
        simp_rw [Finset.sum_add_distrib]
        have commute (f : ℕ → ℕ → ZMod 2) :
            (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, f i j) =
              ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f i j := Finset.sum_comm
        rw [commute down, commute (fun i j ↦ down i (j + 1))]
    _ = _ := by simp only [upEnd, downEnd, Finset.sum_add_distrib,
      up, down, chainUpwardRayParity, chainDownwardRayParity, Function.comp_apply]

public theorem chainCrossingParity_eq_zero_of_closed {I : Type*} (point : I → Plane)
    (first : Function.Injective (fun i ↦ point i 0))
    (orientation : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      planeOrientation (point i) (point j) (point k) ≠ 0)
    (u v : ℕ → I) (n m : ℕ) (closedU : u 0 = u n) (closedV : v 0 = v m)
    (stepsU : ∀ i < n, u i ≠ u (i + 1)) (stepsV : ∀ j < m, v j ≠ v (j + 1))
    (apart : ∀ i ≤ n, ∀ j ≤ m, u i ≠ v j) :
    chainCrossingParity (point ∘ u) (point ∘ v) n m = 0 := by
  rw [chainCrossingParity_eq_endpoint_rays point first orientation u v n m stepsU stepsV apart]
  simp only [closedU, closedV, parity_add_self, zero_add]

private theorem firstIntervalParity_eq_sides {a b x : ℝ} (ax : a ≠ x) (bx : b ≠ x) :
    firstIntervalParity a b x =
      (if a < x then 1 else 0) + (if b < x then 1 else 0) := by
  unfold firstIntervalParity
  by_cases ha : a < x <;> by_cases hb : b < x
  · simp [ha, hb, Set.mem_Ioo, lt_max_iff, not_lt_of_ge ha.le, not_lt_of_ge hb.le,
      show (1 : ZMod 2) + 1 = 0 by decide]
  · have hxb := lt_of_le_of_ne (le_of_not_gt hb) bx.symm
    simp [ha, hb, hxb, Set.mem_Ioo, min_lt_iff, lt_max_iff]
  · have hxa := lt_of_le_of_ne (le_of_not_gt ha) ax.symm
    simp [ha, hb, hxa, Set.mem_Ioo, min_lt_iff, lt_max_iff]
  · simp [ha, hb, Set.mem_Ioo, min_lt_iff]

public theorem intervalCorrections_four_eq_one {a b c d : ℝ}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (firstIntervalParity a b c + firstIntervalParity a b d) +
      (firstIntervalParity a c b + firstIntervalParity a c d) +
      (firstIntervalParity a d b + firstIntervalParity a d c) = 1 := by
  let side (x y : ℝ) : ZMod 2 := if x < y then 1 else 0
  have opposite {x y : ℝ} (different : x ≠ y) : side x y + side y x = 1 := by
    rcases lt_or_gt_of_ne different with h | h
    · simp [side, h, h.not_gt]
    · simp [side, h, h.not_gt]
  rw [firstIntervalParity_eq_sides ac bc, firstIntervalParity_eq_sides ad bd,
    firstIntervalParity_eq_sides ab bc.symm, firstIntervalParity_eq_sides ad cd,
    firstIntervalParity_eq_sides ab bd.symm, firstIntervalParity_eq_sides ac cd.symm]
  change (side a c + side b c + (side a d + side b d)) +
    (side a b + side c b + (side a d + side c d)) +
    (side a b + side d b + (side a c + side d c)) = 1
  calc
    _ = (side a b + side a b) + (side a c + side a c) + (side a d + side a d) +
      (side b c + side c b) + (side b d + side d b) + (side c d + side d c) := by abel
    _ = 1 := by
      simp only [parity_add_self, opposite bc, opposite bd, opposite cd, zero_add]

private theorem rayParities_add_eq_interval {a b p : Plane}
    (ab : b 0 ≠ a 0) (orient : planeOrientation a b p ≠ 0) :
    upwardRayParity a b p + downwardRayParity a b p = firstIntervalParity (a 0) (b 0) (p 0) := by
  unfold upwardRayParity downwardRayParity firstIntervalParity
  by_cases inRange : p 0 ∈ Set.Ioo (min (a 0) (b 0)) (max (a 0) (b 0))
  · rcases lt_or_gt_of_ne (segmentHeight_ne_of_orientation ab orient) with low | high
    · simp only [inRange, true_and, low, low.not_gt, ite_eq_left, ite_false, zero_add]
    · simp only [inRange, true_and, high, high.not_gt, ite_eq_left, ite_false, add_zero]
  · simp only [inRange, false_and, ite_false, zero_add]

public theorem chainDownwardRayParity_eq_upward_add_interval {I : Type*} (point : I → Plane)
    (first : Function.Injective (fun i ↦ point i 0))
    (orientation : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      planeOrientation (point i) (point j) (point k) ≠ 0)
    (u : ℕ → I) (n : ℕ) (p : I)
    (steps : ∀ i < n, u i ≠ u (i + 1)) (apart : ∀ i ≤ n, u i ≠ p) :
    chainDownwardRayParity (point ∘ u) n (point p) =
      chainUpwardRayParity (point ∘ u) n (point p) +
        firstIntervalParity (point (u 0) 0) (point (u n) 0) (point p 0) := by
  let side (i : ℕ) : ZMod 2 := if point (u i) 0 < point p 0 then 1 else 0
  let up := chainUpwardRayParity (point ∘ u) n (point p)
  let down := chainDownwardRayParity (point ∘ u) n (point p)
  have eq : up + down = firstIntervalParity (point (u 0) 0) (point (u n) 0) (point p 0) := by
    change (∑ i ∈ Finset.range n, _) + (∑ i ∈ Finset.range n, _) = _
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ i ∈ Finset.range n, (side i + side (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have bound := Finset.mem_range.mp hi
        have ip := apart i bound.le
        have jp := apart (i + 1) (Nat.succ_le_of_lt bound)
        simp only [Function.comp_apply]
        rw [rayParities_add_eq_interval (first.ne (steps i bound).symm)
          (orientation _ _ _ (steps i bound) ip jp)]
        exact firstIntervalParity_eq_sides (first.ne ip) (first.ne jp)
      _ = _ := by
        rw [sum_adjacent_parity]
        exact (firstIntervalParity_eq_sides (first.ne (apart 0 (Nat.zero_le n)))
          (first.ne (apart n le_rfl))).symm
  change down = up + _
  rw [← eq, ← add_assoc, parity_add_self, zero_add]

#print axioms mem_segment_iff_coordinate_height
#print axioms affine_root_parity
#print axioms segments_contact_iff_height_root
#print axioms segmentCrossingParity_eq_rays_ordered
#print axioms segmentCrossingParity_eq_rays
#print axioms chainCrossingParity_eq_endpoint_rays
#print axioms chainCrossingParity_eq_zero_of_closed
#print axioms intervalCorrections_four_eq_one
#print axioms chainDownwardRayParity_eq_upward_add_interval

end

end BaselineAudit
