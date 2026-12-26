module

public import Mathlib

namespace BaselineAudit

@[expose] public def squaredSeparation (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

public theorem closedUnitDisks_intersect_iff (p q : ℝ × ℝ) :
    (∃ z : ℝ × ℝ, squaredSeparation p z ≤ 1 ∧ squaredSeparation q z ≤ 1) ↔
      squaredSeparation p q ≤ 4 := by
  constructor
  · rintro ⟨z, hp, hq⟩
    unfold squaredSeparation at hp hq ⊢
    nlinarith only [hp, hq, sq_nonneg (p.1 + q.1 - 2 * z.1),
      sq_nonneg (p.2 + q.2 - 2 * z.2)]
  · intro h
    refine ⟨((p.1 + q.1) / 2, (p.2 + q.2) / 2), ?_, ?_⟩
    · unfold squaredSeparation at h ⊢
      nlinarith only [h]
    · unfold squaredSeparation at h ⊢
      nlinarith only [h]

public theorem unitDisk_upper_arc_iff {a b x y : ℝ} (above : b ≤ y) :
    squaredSeparation (a, b) (x, y) ≤ 1 ↔
      0 ≤ 1 - (x - a) ^ 2 ∧ y ≤ b + Real.sqrt (1 - (x - a) ^ 2) := by
  constructor
  · intro inside
    have radicand : 0 ≤ 1 - (x - a) ^ 2 := by
      unfold squaredSeparation at inside
      nlinarith only [inside, sq_nonneg (b - y)]
    have height : y - b ≤ Real.sqrt (1 - (x - a) ^ 2) := by
      apply (Real.le_sqrt (sub_nonneg.mpr above) radicand).2
      unfold squaredSeparation at inside
      nlinarith only [inside]
    exact ⟨radicand, by linarith only [height]⟩
  · rintro ⟨radicand, height⟩
    have square := (Real.le_sqrt (sub_nonneg.mpr above) radicand).1
      (show y - b ≤ Real.sqrt (1 - (x - a) ^ 2) by linarith only [height])
    unfold squaredSeparation
    nlinarith only [square]

public theorem unitDisk_closed_chord_iff {a b x h : ℝ} (radicand : 0 ≤ 1 - (h - b) ^ 2) :
    squaredSeparation (a, b) (x, h) ≤ 1 ↔
      a - Real.sqrt (1 - (h - b) ^ 2) ≤ x ∧ x ≤ a + Real.sqrt (1 - (h - b) ^ 2) := by
  have endpoints : |x - a| ≤ Real.sqrt (1 - (h - b) ^ 2) ↔
      a - Real.sqrt (1 - (h - b) ^ 2) ≤ x ∧ x ≤ a + Real.sqrt (1 - (h - b) ^ 2) := by
    rw [abs_le]
    constructor <;> rintro ⟨left, right⟩ <;> constructor <;> linarith only [left, right]
  rw [← endpoints, Real.le_sqrt (abs_nonneg _) radicand, sq_abs]
  unfold squaredSeparation
  constructor <;> intro bound <;> nlinarith only [bound]

public noncomputable def halfCoordinates (p : ℝ × ℝ) : ℝ × ℝ := (p.1 / 2, p.2 / 2)

public theorem squaredSeparation_half (p q : ℝ × ℝ) :
    squaredSeparation (halfCoordinates p) (halfCoordinates q) = squaredSeparation p q / 4 := by
  unfold squaredSeparation halfCoordinates
  ring

public def thresholdGraph {V : Type*} (point : V → ℝ × ℝ) (threshold : ℝ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ squaredSeparation (point u) (point v) ≤ threshold
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by unfold squaredSeparation at *; nlinarith only [h.2]⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

public theorem thresholdGraph_half {V : Type*} (point : V → ℝ × ℝ) :
    thresholdGraph (fun v ↦ halfCoordinates (point v)) 1 = thresholdGraph point 4 := by
  ext u v
  change (_ ∧ squaredSeparation (halfCoordinates (point u)) (halfCoordinates (point v)) ≤ 1) ↔
    (_ ∧ squaredSeparation (point u) (point v) ≤ 4)
  rw [squaredSeparation_half]
  constructor
  · intro h
    exact ⟨h.1, by linarith [h.2]⟩
  · intro h
    exact ⟨h.1, by linarith [h.2]⟩

public theorem segmentContact_endpointDistances {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a b c d z : E} {radius : ℝ}
    (ab : dist a b ≤ radius) (cd : dist c d ≤ radius)
    (left : z ∈ segment ℝ a b) (right : z ∈ segment ℝ c d) :
    (dist a c ≤ radius ∨ dist b d ≤ radius) ∧
      (dist a d ≤ radius ∨ dist b c ≤ radius) := by
  have zab : dist a z + dist b z ≤ radius := by
    rw [dist_comm b z, dist_add_dist_of_mem_segment left]
    exact ab
  have zcd : dist c z + dist d z ≤ radius := by
    rw [dist_comm d z, dist_add_dist_of_mem_segment right]
    exact cd
  have via (u v : E) : dist u v ≤ dist u z + dist v z := by
    rw [dist_comm v z]
    exact dist_triangle _ _ _
  constructor
  · by_contra! h
    linarith [via a c, via b d, h.1, h.2]
  · by_contra! h
    linarith [via a d, via b c, h.1, h.2]

@[expose] public noncomputable def euclideanCoordinates (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1, p.2]

public theorem euclideanCoordinates_dist_sq (p q : ℝ × ℝ) :
    dist (euclideanCoordinates p) (euclideanCoordinates q) ^ 2 = squaredSeparation p q := by
  simp [euclideanCoordinates, EuclideanSpace.dist_sq_eq, Fin.sum_univ_succ,
    Real.dist_eq, sq_abs, squaredSeparation]

public theorem thresholdGraph_edist_le_one_iff {V : Type*}
    (point : V → ℝ × ℝ) (u v : V) :
    (thresholdGraph point 1).edist u v ≤ 1 ↔
      dist (euclideanCoordinates (point u)) (euclideanCoordinates (point v)) ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq, ← sq_le_sq₀ dist_nonneg zero_le_one,
    euclideanCoordinates_dist_sq, one_pow]
  by_cases same : u = v
  · subst v
    simp [squaredSeparation]
  · simp [thresholdGraph, same]

public theorem unitThreshold_segmentContact {V : Type*} (point : V → ℝ × ℝ)
    {a b c d : V} {z : EuclideanSpace ℝ (Fin 2)}
    (ab : (thresholdGraph point 1).edist a b ≤ 1)
    (cd : (thresholdGraph point 1).edist c d ≤ 1)
    (left : z ∈ segment ℝ (euclideanCoordinates (point a)) (euclideanCoordinates (point b)))
    (right : z ∈ segment ℝ (euclideanCoordinates (point c)) (euclideanCoordinates (point d))) :
    ((thresholdGraph point 1).edist a c ≤ 1 ∨ (thresholdGraph point 1).edist b d ≤ 1) ∧
      ((thresholdGraph point 1).edist a d ≤ 1 ∨ (thresholdGraph point 1).edist b c ≤ 1) := by
  simp only [thresholdGraph_edist_le_one_iff] at ab cd ⊢
  exact segmentContact_endpointDistances ab cd left right

@[expose] public def planeOrientation (a b c : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private theorem exists_parameter_avoiding_roots {I : Type*} [Finite I]
    (poly : I → Polynomial ℝ) (nonzero : ∀ i, poly i ≠ 0) {δ : ℝ} (positive : 0 < δ) :
    ∃ t ∈ Set.Ioo 0 δ, ∀ i, (poly i).eval t ≠ 0 := by
  let roots := ⋃ i, {x : ℝ | (poly i).IsRoot x}
  have finite : roots.Finite :=
    Set.finite_iUnion (fun i ↦ Polynomial.finite_setOfPred_isRoot (nonzero i))
  obtain ⟨t, ht, avoids⟩ := (Set.Ioo_infinite positive).exists_notMem_finite finite
  exact ⟨t, ht, fun i root ↦ avoids (Set.mem_iUnion.mpr ⟨i, root⟩)⟩

open Polynomial in
private noncomputable def coordinatePolynomial (p d : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    Polynomial ℝ := C (p i) + X * C (d i)

private theorem coordinatePolynomial_eval (p d : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (t : ℝ) : (coordinatePolynomial p d i).eval t = (p + t • d) i := by
  simp only [coordinatePolynomial, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private noncomputable def orientationPolynomial (a b c da db dc : EuclideanSpace ℝ (Fin 2)) :
    Polynomial ℝ :=
  let x := coordinatePolynomial a da
  let y := coordinatePolynomial b db
  let z := coordinatePolynomial c dc
  (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

private theorem orientationPolynomial_eval (a b c da db dc : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) : (orientationPolynomial a b c da db dc).eval t =
      planeOrientation (a + t • da) (b + t • db) (c + t • dc) := by
  simp only [orientationPolynomial, Polynomial.eval_sub, Polynomial.eval_mul,
    coordinatePolynomial_eval, planeOrientation]

private theorem orientationPolynomial_ne_zero (a b c da db dc : EuclideanSpace ℝ (Fin 2))
    (orient : planeOrientation da db dc ≠ 0) : orientationPolynomial a b c da db dc ≠ 0 := by
  intro zero
  apply orient
  have value (t : ℝ) : planeOrientation (a + t • da) (b + t • db) (c + t • dc) = 0 := by
    rw [← orientationPolynomial_eval, zero, Polynomial.eval_zero]
  have h0 := value 0
  have h1 := value 1
  have hm := value (-1)
  simp only [planeOrientation, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1 hm ⊢
  linear_combination h1 / 2 + hm / 2 - h0

private theorem coordinateDifference_ne_zero
    (a b da db : EuclideanSpace ℝ (Fin 2)) (different : da 0 ≠ db 0) :
    coordinatePolynomial a da 0 - coordinatePolynomial b db 0 ≠ 0 := by
  intro zero
  apply different
  have value (t : ℝ) : (a + t • da) 0 - (b + t • db) 0 = 0 := by
    rw [← coordinatePolynomial_eval, ← coordinatePolynomial_eval, ← Polynomial.eval_sub, zero,
      Polynomial.eval_zero]
  have h0 := value 0
  have h1 := value 1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  linarith

public theorem exists_plane_perturbation {I : Type*} [Finite I]
    (point : I → EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (positive : 0 < ε) :
    ∃ moved : I → EuclideanSpace ℝ (Fin 2),
      (∀ i, dist (moved i) (point i) < ε) ∧ Function.Injective (fun i ↦ moved i 0) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → planeOrientation (moved i) (moved j) (moved k) ≠ 0 := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let code (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ)
  have codeInjective : Function.Injective code := by
    intro i j eq
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    dsimp only [code] at eq
    exact_mod_cast eq
  let direction (i : I) := euclideanCoordinates (code i, code i ^ 2)
  have first (i : I) : direction i 0 = code i := rfl
  have second (i : I) : direction i 1 = code i ^ 2 := rfl
  have area (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      planeOrientation (direction i) (direction j) (direction k) ≠ 0 := by
    have factored : planeOrientation (direction i) (direction j) (direction k) =
        (code j - code i) * (code k - code i) * (code k - code j) := by
      simp only [planeOrientation, first, second]
      ring
    rw [factored]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (fun h ↦ ij.symm (codeInjective h)))
      (sub_ne_zero.mpr (fun h ↦ ik.symm (codeInjective h))))
      (sub_ne_zero.mpr (fun h ↦ jk.symm (codeInjective h)))
  let Pair := {p : I × I // p.1 ≠ p.2}
  let Triple := {p : I × I × I // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  let forbidden : Pair ⊕ Triple → Polynomial ℝ
    | .inl ⟨(i, j), _⟩ => coordinatePolynomial (point i) (direction i) 0 -
        coordinatePolynomial (point j) (direction j) 0
    | .inr ⟨(i, j, k), _⟩ => orientationPolynomial (point i) (point j) (point k)
        (direction i) (direction j) (direction k)
  have nonzero : ∀ p, forbidden p ≠ 0 := by
    rintro (⟨⟨i, j⟩, ij⟩ | ⟨⟨i, j, k⟩, ij, ik, jk⟩)
    · apply coordinateDifference_ne_zero
      simpa only [first] using (fun h ↦ ij (codeInjective h) : code i ≠ code j)
    · exact orientationPolynomial_ne_zero _ _ _ _ _ _ (area i j k ij ik jk)
  let normBound := ∑ i, ‖direction i‖
  have bound (i : I) : ‖direction i‖ ≤ normBound :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (direction j)) (Finset.mem_univ i)
  have normBoundNonneg : 0 ≤ normBound := Finset.sum_nonneg (fun i _ ↦ norm_nonneg (direction i))
  have denominator : 0 < normBound + 1 := by linarith
  obtain ⟨t, ht, avoids⟩ := exists_parameter_avoiding_roots forbidden nonzero
    (div_pos positive denominator)
  let moved (i : I) := point i + t • direction i
  refine ⟨moved, ?_, ?_, ?_⟩
  · intro i
    have dose := (lt_div_iff₀ denominator).mp ht.2
    have sumBound := mul_le_mul_of_nonneg_left (bound i) ht.1.le
    have distEq : dist (moved i) (point i) = t * ‖direction i‖ := by
      simp [moved, dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    rw [distEq]
    linarith [show t * (normBound + 1) = t * normBound + t by ring, ht.1]
  · intro i j same
    by_contra! distinct
    have cannot := avoids (.inl ⟨(i, j), distinct⟩)
    apply cannot
    change (coordinatePolynomial (point i) (direction i) 0 -
      coordinatePolynomial (point j) (direction j) 0).eval t = 0
    rw [Polynomial.eval_sub, coordinatePolynomial_eval, coordinatePolynomial_eval]
    exact sub_eq_zero.mpr same
  · intro i j k ij ik jk
    have cannot := avoids (.inr ⟨(i, j, k), ij, ik, jk⟩)
    change (orientationPolynomial (point i) (point j) (point k)
      (direction i) (direction j) (direction k)).eval t ≠ 0 at cannot
    rw [orientationPolynomial_eval] at cannot
    exact cannot

#print axioms squaredSeparation_half
#print axioms closedUnitDisks_intersect_iff
#print axioms unitDisk_upper_arc_iff
#print axioms unitDisk_closed_chord_iff
#print axioms thresholdGraph_half
#print axioms segmentContact_endpointDistances
#print axioms euclideanCoordinates_dist_sq
#print axioms thresholdGraph_edist_le_one_iff
#print axioms unitThreshold_segmentContact
#print axioms exists_plane_perturbation

end BaselineAudit
