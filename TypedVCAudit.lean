module

public import CrossingParityAudit
public import Section74ShatterAudit

namespace BaselineAudit

open scoped ENat

@[expose] public def LastTickTrajectory.geometricTrace {V : Type*}
    {point : V → ℝ × ℝ} {M : Set V} {s t : V} {k : ℕ}
    (path : LastTickTrajectory (thresholdGraph point 1) M s t k) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin (k + 1), segment ℝ (euclideanCoordinates (point (path.vertex i.val)))
    (euclideanCoordinates (point (path.vertex (i.val + 1))))

public theorem LastTickTrajectory.crossed_of_trace_contact {V : Type*}
    {point : V → ℝ × ℝ} {M : Set V} {s t a d : V} {k l : ℕ}
    (left : LastTickTrajectory (thresholdGraph point 1) M s a k)
    (right : LastTickTrajectory (thresholdGraph point 1) M t d l)
    (contact : (left.geometricTrace ∩ right.geometricTrace).Nonempty) :
    HasTypedLastTick (thresholdGraph point 1) M s d k ∨
      HasTypedLastTick (thresholdGraph point 1) M t a l := by
  obtain ⟨z, zl, zr⟩ := contact
  obtain ⟨i, zi⟩ := Set.mem_iUnion.mp zl
  obtain ⟨j, zj⟩ := Set.mem_iUnion.mp zr
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ l := Nat.le_of_lt_succ j.isLt
  obtain ⟨prefixL, tailL⟩ := left.cut i.val hi
  obtain ⟨prefixR, tailR⟩ := right.cut j.val hj
  have leftStep := left.step i.val hi
  have rightStep := right.step j.val hj
  obtain ⟨parallel, diagonal⟩ := unitThreshold_segmentContact point leftStep rightStep zi zj
  simpa only [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj] using
    lastTick_splice_from_sources prefixL prefixR tailL tailR leftStep rightStep parallel diagonal

public structure PolygonalRoute (a b : EuclideanSpace ℝ (Fin 2)) where
  length : ℕ
  positive : 0 < length
  vertex : ℕ → EuclideanSpace ℝ (Fin 2)
  start : vertex 0 = a
  finish : vertex length = b

@[expose] public def PolygonalRoute.trace {a b : EuclideanSpace ℝ (Fin 2)}
    (route : PolygonalRoute a b) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i : Fin route.length, segment ℝ (route.vertex i.val) (route.vertex (i.val + 1))

public theorem PolygonalRoute.isCompact_trace {a b : EuclideanSpace ℝ (Fin 2)}
    (route : PolygonalRoute a b) : IsCompact route.trace := by
  apply isCompact_iUnion
  intro i
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (AffineMap.lineMap_continuous)

public theorem PolygonalRoute.trace_nonempty {a b : EuclideanSpace ℝ (Fin 2)}
    (route : PolygonalRoute a b) : route.trace.Nonempty := by
  let first : Fin route.length := ⟨0, route.positive⟩
  exact ⟨route.vertex 0, Set.mem_iUnion.mpr ⟨first, left_mem_segment ℝ _ _⟩⟩

private theorem point_near_original_segment {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {a b a' b' z : E} {ε : ℝ}
    (ha : dist a' a < ε) (hb : dist b' b < ε) (hz : z ∈ segment ℝ a' b') :
    ∃ w ∈ segment ℝ a b, dist z w ≤ ε := by
  obtain ⟨u, v, hu, hv, sum, rfl⟩ := hz
  refine ⟨u • a + v • b, ⟨u, v, hu, hv, sum, rfl⟩, ?_⟩
  have displacement : (u • a' + v • b') - (u • a + v • b) =
      u • (a' - a) + v • (b' - b) := by simp only [smul_sub]; abel
  calc
    _ = ‖u • (a' - a) + v • (b' - b)‖ := by rw [dist_eq_norm, displacement]
    _ ≤ ‖u • (a' - a)‖ + ‖v • (b' - b)‖ := norm_add_le _ _
    _ = u * dist a' a + v * dist b' b := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hu, abs_of_nonneg hv, dist_eq_norm, dist_eq_norm]
    _ ≤ u * ε + v * ε := add_le_add
      (mul_le_mul_of_nonneg_left ha.le hu) (mul_le_mul_of_nonneg_left hb.le hv)
    _ = ε := by rw [← add_mul, sum, one_mul]

public theorem PolygonalRoute.trace_near_original
    {a b a' b' : EuclideanSpace ℝ (Fin 2)}
    (old : PolygonalRoute a b) (new : PolygonalRoute a' b') {ε : ℝ}
    (sameLength : new.length = old.length)
    (close : ∀ i ≤ old.length, dist (new.vertex i) (old.vertex i) < ε)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ new.trace) :
    ∃ w ∈ old.trace, dist z w ≤ ε := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
  have inside : i.val < old.length := sameLength ▸ i.isLt
  obtain ⟨w, hw, bound⟩ := point_near_original_segment
    (close i.val inside.le) (close (i.val + 1) (Nat.succ_le_of_lt inside)) hi
  exact ⟨w, Set.mem_iUnion.mpr ⟨⟨i.val, inside⟩, hw⟩, bound⟩

private theorem PolygonalRoute.exists_pos_clearance {a b c d : EuclideanSpace ℝ (Fin 2)}
    (left : PolygonalRoute a b) (right : PolygonalRoute c d)
    (separated : Disjoint left.trace right.trace) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ left.trace, ∀ y ∈ right.trace, δ ≤ dist x y := by
  let separation := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ dist p.1 p.2
  obtain ⟨⟨x, y⟩, hx, hmin⟩ := (left.isCompact_trace.prod right.isCompact_trace).exists_isMinOn
    (left.trace_nonempty.prod right.trace_nonempty)
    ((continuous_fst.dist continuous_snd).continuousOn (f := separation))
  refine ⟨dist x y, dist_pos.mpr ?_, fun u hu v hv ↦ ?_⟩
  · rintro rfl
    exact Set.disjoint_left.mp separated hx.1 hx.2
  · have pairMem : (u, v) ∈ left.trace ×ˢ right.trace := ⟨hu, hv⟩
    change separation (x, y) ≤ separation (u, v)
    exact isMinOn_iff.mp hmin (u, v) pairMem

public theorem PolygonalRoute.exists_uniform_disjoint_perturbation_radius {I : Type*} [Finite I]
    {a b : I → EuclideanSpace ℝ (Fin 2)} (old : ∀ e, PolygonalRoute (a e) (b e))
    (independent : I → I → Prop)
    (separated : ∀ e f, independent e f → Disjoint (old e).trace (old f).trace) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {a' b' : I → EuclideanSpace ℝ (Fin 2)}
      (new : ∀ e, PolygonalRoute (a' e) (b' e)),
      (∀ e, (new e).length = (old e).length) →
      (∀ e i, i ≤ (old e).length → dist ((new e).vertex i) ((old e).vertex i) < ε) →
      ∀ e f, independent e f → Disjoint (new e).trace (new f).trace := by
  classical
  have localClearance (e f : I) : ∃ δ : ℝ, 0 < δ ∧
      (independent e f → ∀ x ∈ (old e).trace, ∀ y ∈ (old f).trace, δ ≤ dist x y) := by
    by_cases ind : independent e f
    · obtain ⟨δ, hδ, bound⟩ := (old e).exists_pos_clearance (old f) (separated e f ind)
      exact ⟨δ, hδ, fun _ ↦ bound⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (ind h).elim⟩
  choose clearance pos bound using localClearance
  let margin : Option (I × I) → ℝ
    | none => 1
    | some (e, f) => clearance e f
  have marginPos (o : Option (I × I)) : 0 < margin o := by
    rcases o with _ | ⟨e, f⟩
    · exact zero_lt_one
    · exact pos e f
  obtain ⟨minimizer, minimum⟩ := Finite.exists_min margin
  refine ⟨margin minimizer / 3, div_pos (marginPos minimizer) (by norm_num), ?_⟩
  intro a' b' new len close e f ind
  apply Set.disjoint_left.mpr
  intro z he hf
  obtain ⟨x, hx, hdist⟩ := (old e).trace_near_original (new e) (len e) (close e) he
  obtain ⟨y, hy, hdist'⟩ := (old f).trace_near_original (new f) (len f) (close f) hf
  have near := dist_triangle x z y
  rw [dist_comm x z] at near
  have lower := (minimum (some (e, f))).trans (bound e f ind x hx y hy)
  linarith [marginPos minimizer]

@[expose] public def K5PolygonalContact : Prop :=
  ∀ (vertex : Fin 5 → EuclideanSpace ℝ (Fin 2))
    (edge : ∀ (i j : Fin 5), i < j → PolygonalRoute (vertex i) (vertex j)),
    ∃ (i j u v : Fin 5) (ij : i < j) (uv : u < v),
      i ≠ u ∧ i ≠ v ∧ j ≠ u ∧ j ≠ v ∧ ((edge i j ij).trace ∩ (edge u v uv).trace).Nonempty

public abbrev K5Edge := {p : Fin 5 × Fin 5 // p.1 < p.2}

@[expose] public def K5Edge.Independent (e f : K5Edge) : Prop :=
  e.val.1 ≠ f.val.1 ∧ e.val.1 ≠ f.val.2 ∧ e.val.2 ≠ f.val.1 ∧ e.val.2 ≠ f.val.2

public abbrev K5RouteLabel (length : K5Edge → ℕ) :=
  Fin 5 ⊕ ((e : K5Edge) × {i : Fin (length e) // 0 < i.val})

@[expose] public def K5RouteLabel.atTick {length : K5Edge → ℕ} (e : K5Edge)
    (i : ℕ) : K5RouteLabel length :=
  if start : i = 0 then .inl e.val.1
  else if inside : i < length e then .inr ⟨e, ⟨⟨i, inside⟩, Nat.pos_of_ne_zero start⟩⟩
  else .inl e.val.2

@[expose] public def K5RouteLabel.route {length : K5Edge → ℕ}
    (positive : ∀ e, 0 < length e) (point : K5RouteLabel length → EuclideanSpace ℝ (Fin 2))
    (e : K5Edge) : PolygonalRoute (point (.inl e.val.1)) (point (.inl e.val.2)) :=
  ⟨length e, positive e, fun i ↦ point (K5RouteLabel.atTick e i),
    by simp [K5RouteLabel.atTick],
    by simp [K5RouteLabel.atTick, (positive e).ne']⟩

public theorem K5RouteLabel.atTick_ne_of_independent {length : K5Edge → ℕ}
    {e f : K5Edge} (independent : e.Independent f) (i j : ℕ) :
    (K5RouteLabel.atTick (length := length) e i) ≠ K5RouteLabel.atTick f j := by
  classical
  have different : e ≠ f := fun h ↦ independent.1 (congrArg (fun g : K5Edge ↦ g.val.1) h)
  by_cases ei : i = 0 <;> by_cases fj : j = 0 <;> by_cases il : i < length e <;>
    by_cases jl : j < length f <;>
    simp [K5RouteLabel.atTick, ei, fj, il, jl, independent.1, independent.2.1,
      independent.2.2.1, independent.2.2.2, different]

public theorem K5RouteLabel.atTick_ne_succ {length : K5Edge → ℕ} (e : K5Edge)
    (i : ℕ) (within : i < length e) :
    K5RouteLabel.atTick (length := length) e i ≠ K5RouteLabel.atTick e (i + 1) := by
  by_cases start : i = 0
  · subst i
    by_cases next : 1 < length e
    · simp [K5RouteLabel.atTick, next]
    · simp [K5RouteLabel.atTick, next, e.property.ne]
  · by_cases next : i + 1 < length e <;>
      simp [K5RouteLabel.atTick, start, next, within]

@[expose] public def K5GenericContact : Prop :=
  ∀ (length : K5Edge → ℕ) (positive : ∀ e, 0 < length e)
    (point : K5RouteLabel length → EuclideanSpace ℝ (Fin 2)),
    Function.Injective (fun i ↦ point i 0) →
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → planeOrientation (point i) (point j) (point k) ≠ 0) →
    ∃ e f : K5Edge, e.Independent f ∧
      ((K5RouteLabel.route positive point e).trace ∩
        (K5RouteLabel.route positive point f).trace).Nonempty

public theorem k5PolygonalContact_of_generic (generic : K5GenericContact) : K5PolygonalContact := by
  classical
  intro vertex edge
  by_contra! noContact
  let old (e : K5Edge) := edge e.val.1 e.val.2 e.property
  have separated (e f : K5Edge) (ind : e.Independent f) :
      Disjoint (old e).trace (old f).trace := by
    apply Set.disjoint_iff_inter_eq_empty.mpr
    exact noContact e.val.1 e.val.2 f.val.1 f.val.2 e.property f.property
      ind.1 ind.2.1 ind.2.2.1 ind.2.2.2
  obtain ⟨ε, positive, preserve⟩ :=
    PolygonalRoute.exists_uniform_disjoint_perturbation_radius old K5Edge.Independent separated
  let length (e : K5Edge) := (old e).length
  let location : K5RouteLabel length → EuclideanSpace ℝ (Fin 2)
    | .inl v => vertex v
    | .inr ⟨e, i⟩ => (old e).vertex i.val.val
  have oldVertex (e : K5Edge) (i : ℕ) (within : i ≤ length e) :
      location (K5RouteLabel.atTick e i) = (old e).vertex i := by
    by_cases start : i = 0
    · subst i
      simpa [location, K5RouteLabel.atTick] using (old e).start.symm
    · by_cases inside : i < length e
      · simp [location, K5RouteLabel.atTick, start, inside]
      · have last : i = length e := le_antisymm within (le_of_not_gt inside)
        rw [last]
        simp [location, K5RouteLabel.atTick, ((old e).positive).ne', length, (old e).finish]
  obtain ⟨moved, close, first, orientation⟩ := exists_plane_perturbation location positive
  let new := K5RouteLabel.route (fun e ↦ (old e).positive) moved
  have newSeparated (e f : K5Edge) (ind : e.Independent f) :
      Disjoint (new e).trace (new f).trace := by
    apply preserve new (fun _ ↦ rfl) ?_ e f ind
    intro e i within
    change dist (moved (K5RouteLabel.atTick e i)) ((old e).vertex i) < ε
    rw [← oldVertex e i within]
    exact close _
  obtain ⟨e, f, ind, hit⟩ := generic length (fun e ↦ (old e).positive) moved first orientation
  obtain ⟨z, hz₁, hz₂⟩ := hit
  exact Set.disjoint_left.mp (newSeparated e f ind) hz₁ hz₂

public theorem LastTickTrajectory.exists_pair_route {V : Type*}
    {point : V → ℝ × ℝ} {M : Set V} {s a b : V} {k l : ℕ}
    (left : LastTickTrajectory (thresholdGraph point 1) M s a k)
    (right : LastTickTrajectory (thresholdGraph point 1) M s b l) :
    ∃ route : PolygonalRoute (euclideanCoordinates (point a)) (euclideanCoordinates (point b)),
      route.trace ⊆ left.geometricTrace ∪ right.geometricTrace := by
  let vertex (i : ℕ) := if i ≤ k + 1 then left.vertex (k + 1 - i) else right.vertex (i - (k + 1))
  have onLeft (i : ℕ) (hi : i ≤ k + 1) : vertex i = left.vertex (k + 1 - i) := ite_eq_left hi
  have onRight (i : ℕ) (hi : k + 1 ≤ i) : vertex i = right.vertex (i - (k + 1)) := by
    by_cases mid : i ≤ k + 1
    · have eq : i = k + 1 := by omega
      subst i
      simp [vertex, left.start, right.start]
    · exact ite_eq_right mid
  let route : PolygonalRoute (euclideanCoordinates (point a)) (euclideanCoordinates (point b)) :=
    ⟨k + 1 + (l + 1), by omega, fun i ↦ euclideanCoordinates (point (vertex i)),
      by simp [vertex, left.finish],
      by rw [onRight _ (by omega), Nat.add_sub_cancel_left, right.finish]⟩
  refine ⟨route, ?_⟩
  intro z hz
  obtain ⟨i, hz⟩ := Set.mem_iUnion.mp hz
  have within : i.val < k + 1 + (l + 1) := i.isLt
  by_cases first : i.val < k + 1
  · apply Or.inl
    let j : Fin (k + 1) := ⟨k + 1 - (i.val + 1), by omega⟩
    apply Set.mem_iUnion.mpr ⟨j, ?_⟩
    change z ∈ segment ℝ (euclideanCoordinates (point (vertex i.val)))
      (euclideanCoordinates (point (vertex (i.val + 1)))) at hz
    rw [onLeft _ (by omega), onLeft _ (by omega), segment_symm] at hz
    have index : j.val + 1 = k + 1 - i.val := by dsimp [j]; omega
    simpa only [index] using hz
  · apply Or.inr
    let j : Fin (l + 1) := ⟨i.val - (k + 1), by omega⟩
    apply Set.mem_iUnion.mpr ⟨j, ?_⟩
    change z ∈ segment ℝ (euclideanCoordinates (point (vertex i.val)))
      (euclideanCoordinates (point (vertex (i.val + 1)))) at hz
    rw [onRight _ (by omega), onRight _ (by omega)] at hz
    have index : j.val + 1 = i.val + 1 - (k + 1) := by dsimp [j]; omega
    simpa only [index] using hz

public theorem lastTickDimensionFour_of_k5Contact {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (crossing : K5PolygonalContact) :
    LastTickDimensionFour (thresholdGraph point 1) := by
  classical
  intro types ticks columns rows shatters
  by_contra! large
  let G := thresholdGraph point 1
  have enough : 5 ≤ Fintype.card rows := by rw [Fintype.card_coe]; omega
  let embed : Fin 5 ↪ rows := (Fin.castLEEmb enough).trans (Fintype.equivFin rows).symm.toEmbedding
  let sample (i : Fin 5) : V := (embed i).val
  have distinct : Function.Injective sample := fun _ _ h ↦ embed.injective (Subtype.ext h)
  have witness (i j : Fin 5) :
      ∃ center : V, ∀ x ∈ rows,
        HasTypedLastTick G types center x ticks ↔ x = sample i ∨ x = sample j := by
    obtain ⟨trace, member, exactTrace⟩ := shatters (t := {sample i, sample j}) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (embed i).property
      · exact (embed j).property)
    obtain ⟨center, _, rfl⟩ := Finset.mem_image.mp member
    refine ⟨center, fun x hx ↦ ?_⟩
    have bit : lastTickBit G types ticks x center = true ↔ x = sample i ∨ x = sample j := by
      have h := Finset.ext_iff.mp exactTrace x
      simpa [hx] using h
    exact ⟨fun h ↦ bit.mp (decide_eq_true h), fun h ↦ of_decide_eq_true (bit.mpr h)⟩
  choose center membership using witness
  have paths (i j : Fin 5) :
      Nonempty (LastTickTrajectory G types (center i j) (sample i) ticks ×
        LastTickTrajectory G types (center i j) (sample j) ticks) := by
    obtain ⟨left⟩ := ((membership i j (sample i) (embed i).property).mpr (Or.inl rfl)).exists_trajectory
    obtain ⟨right⟩ := ((membership i j (sample j) (embed j).property).mpr (Or.inr rfl)).exists_trajectory
    exact ⟨(left, right)⟩
  let w (i j : Fin 5) := (paths i j).some
  have routes (i j : Fin 5) := (w i j).1.exists_pair_route (w i j).2
  choose route covered using routes
  obtain ⟨i, j, u, v, _, _, hiu, hiv, hju, hjv, z, hz₁, hz₂⟩ :=
    crossing (fun i ↦ euclideanCoordinates (point (sample i))) (fun i j _ ↦ route i j)
  have excluded {h f g : Fin 5} (hf : h ≠ f) (hg : h ≠ g) :
      ¬HasTypedLastTick G types (center f g) (sample h) ticks := by
    intro hmem
    rcases (membership f g (sample h) (embed h).property).mp hmem with same | same
    · exact hf (distinct same)
    · exact hg (distinct same)
  rcases covered i j hz₁ with zl | zl <;> rcases covered u v hz₂ with zr | zr
  · exact ((w i j).1.crossed_of_trace_contact (w u v).1 ⟨z, zl, zr⟩).elim
      (excluded hiu.symm hju.symm) (excluded hiu hiv)
  · exact ((w i j).1.crossed_of_trace_contact (w u v).2 ⟨z, zl, zr⟩).elim
      (excluded hiv.symm hjv.symm) (excluded hiu hiv)
  · exact ((w i j).2.crossed_of_trace_contact (w u v).1 ⟨z, zl, zr⟩).elim
      (excluded hiu.symm hju.symm) (excluded hju hjv)
  · exact ((w i j).2.crossed_of_trace_contact (w u v).2 ⟨z, zl, zr⟩).elim
      (excluded hiv.symm hjv.symm) (excluded hju hjv)

private def pairEndpointRaySum (ray : Fin 5 → Fin 5 → Fin 5 → ZMod 2)
    (a b c d : Fin 5) : ZMod 2 :=
  ray c d a + ray c d b + (ray a b c + ray a b d)

private def quartetRaySum (ray : Fin 5 → Fin 5 → Fin 5 → ZMod 2)
    (a b c d : Fin 5) : ZMod 2 :=
  pairEndpointRaySum ray a b c d + pairEndpointRaySum ray a c b d +
    pairEndpointRaySum ray a d b c

private theorem k5_quartet_rays_cancel (ray : Fin 5 → Fin 5 → Fin 5 → ZMod 2) :
    quartetRaySum ray 0 1 2 3 + quartetRaySum ray 0 1 2 4 +
      quartetRaySum ray 0 1 3 4 + quartetRaySum ray 0 2 3 4 +
      quartetRaySum ray 1 2 3 4 = 0 := by
  unfold quartetRaySum pairEndpointRaySum
  abel_nf
  simp [show (2 : ZMod 2) = 0 by decide]

public theorem k5GenericContact : K5GenericContact := by
  classical
  intro length positive point first orientation
  by_contra noContact
  let x (a : Fin 5) := point (.inl a) 0
  have xInjective : Function.Injective x := fun _ _ h ↦ Sum.inl.inj (first h)
  let ray (a b c : Fin 5) : ZMod 2 :=
    if ordered : a < b then
      chainUpwardRayParity (point ∘ K5RouteLabel.atTick ⟨(a, b), ordered⟩)
        (length ⟨(a, b), ordered⟩) (point (.inl c))
    else 0
  have pair (a b c d : Fin 5) (ab : a < b) (cd : c < d)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
      pairEndpointRaySum ray a b c d +
        (firstIntervalParity (x a) (x b) (x c) + firstIntervalParity (x a) (x b) (x d)) = 0 := by
    let e : K5Edge := ⟨(a, b), ab⟩
    let f : K5Edge := ⟨(c, d), cd⟩
    have ind : e.Independent f := ⟨ac, ad, bc, bd⟩
    let u := K5RouteLabel.atTick (length := length) e
    let v := K5RouteLabel.atTick (length := length) f
    have startU : u 0 = .inl a := by simp [u, K5RouteLabel.atTick, e]
    have startV : v 0 = .inl c := by simp [v, K5RouteLabel.atTick, f]
    have endU : u (length e) = .inl b := by
      simp [u, K5RouteLabel.atTick, (positive e).ne', e]
    have endV : v (length f) = .inl d := by
      simp [v, K5RouteLabel.atTick, (positive f).ne', f]
    have apart (i j : ℕ) : u i ≠ v j := K5RouteLabel.atTick_ne_of_independent ind i j
    have stepsU (i : ℕ) (hi : i < length e) : u i ≠ u (i + 1) :=
      K5RouteLabel.atTick_ne_succ e i hi
    have stepsV (j : ℕ) (hj : j < length f) : v j ≠ v (j + 1) :=
      K5RouteLabel.atTick_ne_succ f j hj
    have zero : chainCrossingParity (point ∘ u) (point ∘ v) (length e) (length f) = 0 := by
      unfold chainCrossingParity
      apply Finset.sum_eq_zero
      intro j hj
      apply Finset.sum_eq_zero
      intro i hi
      unfold segmentCrossingParity
      apply ite_eq_right
      rintro ⟨p, hp, hp'⟩
      apply noContact
      exact ⟨e, f, ind, p,
        Set.mem_iUnion.mpr ⟨⟨i, Finset.mem_range.mp hi⟩, hp⟩,
        Set.mem_iUnion.mpr ⟨⟨j, Finset.mem_range.mp hj⟩, hp'⟩⟩
    have formula := chainCrossingParity_eq_endpoint_rays point first orientation u v
      (length e) (length f) stepsU stepsV (fun i _ j _ ↦ apart i j)
    have downC := chainDownwardRayParity_eq_upward_add_interval point first orientation u
      (length e) (v 0) stepsU (fun i _ ↦ apart i 0)
    have downD := chainDownwardRayParity_eq_upward_add_interval point first orientation u
      (length e) (v (length f)) stepsU (fun i _ ↦ apart i (length f))
    rw [downC, downD] at formula
    have rayZero := formula.symm.trans zero
    simp only [startU, startV, endU, endV] at rayZero
    unfold pairEndpointRaySum
    simp only [ray, dite_eq_left ab, dite_eq_left cd]
    change _ + (firstIntervalParity (point (.inl a) 0) (point (.inl b) 0) (point (.inl c) 0) +
      firstIntervalParity (point (.inl a) 0) (point (.inl b) 0) (point (.inl d) 0)) = 0
    rw [← rayZero]
    abel
  have quartet (a b c d : Fin 5) (ab : a < b) (bc : b < c) (cd : c < d) :
      quartetRaySum ray a b c d = 1 := by
    have ac := ab.trans bc
    have bd := bc.trans cd
    have ad := ac.trans cd
    have correction := intervalCorrections_four_eq_one (xInjective.ne ab.ne)
      (xInjective.ne ac.ne) (xInjective.ne ad.ne) (xInjective.ne bc.ne)
      (xInjective.ne bd.ne) (xInjective.ne cd.ne)
    have q₁ := pair a b c d ab cd ac.ne ad.ne bc.ne bd.ne
    have q₂ := pair a c b d ac bd ab.ne ad.ne bc.ne' cd.ne
    have q₃ := pair a d b c ad bc ab.ne ac.ne bd.ne' cd.ne'
    have total : quartetRaySum ray a b c d + 1 = 0 := by
      rw [← correction]
      unfold quartetRaySum
      linear_combination q₁ + q₂ + q₃
    calc
      _ = quartetRaySum ray a b c d + 1 + 1 := by
        rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      _ = 1 := by rw [total, zero_add]
  have total := k5_quartet_rays_cancel ray
  rw [quartet 0 1 2 3 (by decide) (by decide) (by decide),
    quartet 0 1 2 4 (by decide) (by decide) (by decide),
    quartet 0 1 3 4 (by decide) (by decide) (by decide),
    quartet 0 2 3 4 (by decide) (by decide) (by decide),
    quartet 1 2 3 4 (by decide) (by decide) (by decide)] at total
  exact (by decide : (1 : ZMod 2) + 1 + 1 + 1 + 1 ≠ 0) total

public theorem k5PolygonalContact : K5PolygonalContact :=
  k5PolygonalContact_of_generic k5GenericContact

public theorem unitThreshold_lastTickDimensionFour {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) : LastTickDimensionFour (thresholdGraph point 1) :=
  lastTickDimensionFour_of_k5Contact point k5PolygonalContact

public theorem unitThreshold_roundBallBit_dualTraceBound {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ) (columns : Finset V) (tag : RoundRowFamily) :
    DualTraceBound columns (roundBallBit (thresholdGraph point 1) kind r tag) 5 4 :=
  roundBallBit_dualTraceBound _ (unitThreshold_lastTickDimensionFour point) kind r columns tag

public theorem unitThreshold_auxiliaryRound_dualTraceBound {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ) (k : ℕ) (columns : Finset V) :
    DualTraceBound columns
      (fun (i : AuxiliaryRow V) x ↦ roundBallBit (thresholdGraph point 1) kind r (i.tag k) i.center x)
      25 8 :=
  auxiliaryRound_dualTraceBound _ kind r k columns
    (unitThreshold_roundBallBit_dualTraceBound point kind r columns (.cumulative k))
    (unitThreshold_roundBallBit_dualTraceBound point kind r columns (.typed (k + 1)))

private theorem dualTraces_le_reindex {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (columns : Finset X) (sample : Finset I) (row : I → X → Bool)
    (project : I → J) (target : J → X → Bool) {a d : ℕ}
    (same : ∀ i ∈ sample, ∀ x, row i x = target (project i) x)
    (bound : DualTraceBound columns target a d) :
    (dualTraces columns sample row).card ≤ a * (sample.card + 1)^d := by
  let decode (trace : Finset J) := sample.filter fun i ↦ project i ∈ trace
  have included : dualTraces columns sample row ⊆
      (dualTraces columns (sample.image project) target).image decode := by
    intro trace measured
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp measured
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    ext i
    simp only [decode, Finset.mem_filter]
    constructor
    · rintro ⟨hi, _, bit⟩
      exact ⟨hi, (same i hi x).trans bit⟩
    · rintro ⟨hi, bit⟩
      exact ⟨hi, Finset.mem_image_of_mem _ hi, (same i hi x).symm.trans bit⟩
  calc
    _ ≤ ((dualTraces columns (sample.image project) target).image decode).card :=
      Finset.card_le_card included
    _ ≤ (dualTraces columns (sample.image project) target).card := Finset.card_image_le
    _ ≤ _ := (bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ Finset.card_image_le) _))

public theorem unitThreshold_roundView_dualTraces_le {V I : Type*}
    [DecidableEq V] [DecidableEq I] (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ)
    (columns : Finset V) (tag : I → RoundRowFamily) (center : I → V) (view : RoundPathView)
    (sample : Finset I) (valid : ∀ i ∈ sample, tag i ∈ view.families) :
    (dualTraces columns sample
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)).card ≤
        25 * (sample.card + 1)^8 := by
  classical
  let bit := roundBallBit (thresholdGraph point 1) kind r
  let row := fun i x ↦ bit (tag i) (center i) x
  change (dualTraces columns sample row).card ≤ _
  have base (f : RoundRowFamily) : DualTraceBound columns (bit f) 5 4 :=
    unitThreshold_roundBallBit_dualTraceBound point kind r columns f
  have one (f : RoundRowFamily) (same : ∀ i ∈ sample, tag i = f) :
      (dualTraces columns sample row).card ≤ 25 * (sample.card + 1)^8 := by
    refine (dualTraces_le_reindex columns sample row center (bit f)
      (fun i hi x ↦ by simp only [row, same i hi]) (base f)).trans ?_
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
  have pair (f g : RoundRowFamily) (same : ∀ i ∈ sample, tag i = f ∨ tag i = g) :
      (dualTraces columns sample row).card ≤ 25 * (sample.card + 1)^8 := by
    let project (i : I) : V ⊕ V := if tag i = f then .inl (center i) else .inr (center i)
    apply dualTraces_le_reindex columns sample row project
      (fun j x ↦ j.elim (fun v ↦ bit f v x) (fun v ↦ bit g v x)) ?_
      (dualTraceBound_taggedPair columns (bit f) (bit g) (base f) (base g))
    intro i hi x
    by_cases left : tag i = f
    · simp [row, project, left]
    · have right := (same i hi).resolve_left left
      rw [show project i = .inr (center i) from ite_eq_right left]
      simp [row, right]
  cases view with
  | previousFull =>
    exact one .previousFull (fun i hi ↦ by simpa [RoundPathView.families] using valid i hi)
  | typed t =>
    exact one (.typed t) (fun i hi ↦ by simpa [RoundPathView.families] using valid i hi)
  | cumulative t =>
    exact one (.cumulative t) (fun i hi ↦ by simpa [RoundPathView.families] using valid i hi)
  | search t =>
    exact pair .previousFull (.typed t)
      (fun i hi ↦ by simpa [RoundPathView.families] using valid i hi)
  | boundaryBridge t =>
    exact pair .previousFull (.cumulative t)
      (fun i hi ↦ by simpa [RoundPathView.families] using valid i hi)
  | auxiliary t =>
    cases t with
    | zero =>
      apply pair (.cumulative 0) (.typed 0)
      intro i hi
      have mem := valid i hi
      simpa [RoundPathView.families, or_left_comm, or_comm] using mem
    | succ k =>
      let project (i : I) : AuxiliaryRow V :=
        if tag i = .cumulative k then .previous (center i)
        else if tag i = .typed (k + 1) then .typed (center i)
        else .cumulative (center i)
      apply dualTraces_le_reindex columns sample row project (fun j x ↦ bit (j.tag k) j.center x) ?_
        (unitThreshold_auxiliaryRound_dualTraceBound point kind r k columns)
      intro i hi x
      by_cases prev : tag i = .cumulative k
      · simp [row, project, prev, AuxiliaryRow.tag, AuxiliaryRow.center]
      · by_cases typed : tag i = .typed (k + 1)
        · simp [row, project, typed, AuxiliaryRow.tag, AuxiliaryRow.center]
        · have mem : tag i = .cumulative k ∨ tag i = .typed (k + 1) ∨
              tag i = .cumulative (k + 1) := by
            simpa [RoundPathView.families] using valid i hi
          have cumulative := ((mem.resolve_left prev).resolve_left typed)
          simp [row, project, cumulative, AuxiliaryRow.tag, AuxiliaryRow.center]

public theorem unitThreshold_viewSample_dualTraces_le {V : Type*} [DecidableEq V] {m : ℕ}
    (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ) (columns : Finset V)
    (tag : Fin m → RoundRowFamily) (center : Fin m → V) (draw : Fin m → Bool) (view : RoundPathView) :
    let sample := Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)
    (dualTraces columns sample
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)).card ≤
        25 * (sample.card + 1)^8 := by
  dsimp
  apply unitThreshold_roundView_dualTraces_le point kind r columns tag center view
  intro i hi
  have picked := (Finset.mem_filter.mp hi).2
  have both : tag i ∈ view.families ∧ draw i = true := by
    simpa [viewSample, viewRows] using picked
  exact both.1

public theorem unitThreshold_viewSample_signatureCount_le {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (columns : Finset (Fin n))
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (view : RoundPathView) :
    let sample := viewSample tag draw view
    (columns.image (sampleSignature sample
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x))).card ≤
      25 * ((Finset.univ.filter (fun i ↦ sample i = true)).card + 1)^8 := by
  let sample := viewSample tag draw view
  let selected := Finset.univ.filter (fun i ↦ sample i = true)
  let row := fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x
  let encode (trace : Finset (Fin m)) :=
    ((List.finRange m).filter sample).map (fun i ↦ decide (i ∈ trace))
  have included : columns.image (sampleSignature sample row) ⊆
      (dualTraces columns selected row).image encode := by
    intro key hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    apply List.map_congr_left
    intro i hi
    have chosen : sample i = true := (List.mem_filter.mp hi).2
    change decide (i ∈ selected.filter (fun j ↦ row j x = true)) = row i x
    have present : i ∈ selected := Finset.mem_filter.mpr ⟨Finset.mem_univ _, chosen⟩
    cases h : row i x <;> simp [present, h]
  exact (Finset.card_le_card included).trans
    (Finset.card_image_le.trans
      (unitThreshold_viewSample_dualTraces_le point kind r columns tag center draw view))

#print axioms LastTickTrajectory.crossed_of_trace_contact
#print axioms PolygonalRoute.isCompact_trace
#print axioms PolygonalRoute.trace_near_original
#print axioms PolygonalRoute.exists_uniform_disjoint_perturbation_radius
#print axioms K5RouteLabel.atTick_ne_of_independent
#print axioms K5RouteLabel.atTick_ne_succ
#print axioms k5PolygonalContact_of_generic
#print axioms LastTickTrajectory.exists_pair_route
#print axioms lastTickDimensionFour_of_k5Contact
#print axioms k5GenericContact
#print axioms k5PolygonalContact
#print axioms unitThreshold_lastTickDimensionFour
#print axioms unitThreshold_roundBallBit_dualTraceBound
#print axioms unitThreshold_auxiliaryRound_dualTraceBound
#print axioms unitThreshold_roundView_dualTraces_le
#print axioms unitThreshold_viewSample_dualTraces_le
#print axioms unitThreshold_viewSample_signatureCount_le

end BaselineAudit
