module

public import GeometryAudit
public import TypedWalkAudit
import all GeometryAudit

namespace BaselineAudit

open scoped ENat

public noncomputable def halfUnitCell (p : ℝ × ℝ) : ℤ × ℤ := (⌊2 * p.1⌋, ⌊2 * p.2⌋)

private theorem scaledFloor_bounds (x : ℝ) :
    (⌊2 * x⌋ : ℝ) ≤ 2 * x ∧ 2 * x < (⌊2 * x⌋ : ℝ) + 1 :=
  ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

public theorem squaredSeparation_lt_one_of_halfUnitCell_eq {p q : ℝ × ℝ}
    (same : halfUnitCell p = halfUnitCell q) : squaredSeparation p q < 1 := by
  have hx : ⌊2 * p.1⌋ = ⌊2 * q.1⌋ := congrArg Prod.fst same
  have hy : ⌊2 * p.2⌋ = ⌊2 * q.2⌋ := congrArg Prod.snd same
  have ⟨px, px'⟩ := scaledFloor_bounds p.1
  have ⟨qx, qx'⟩ := scaledFloor_bounds q.1
  have ⟨py, py'⟩ := scaledFloor_bounds p.2
  have ⟨qy, qy'⟩ := scaledFloor_bounds q.2
  rw [hx] at px px'
  rw [hy] at py py'
  have bx : |p.1 - q.1| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [px, qx'], by linarith only [px', qx]⟩
  have by' : |p.2 - q.2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [py, qy'], by linarith only [py', qy]⟩
  have xx := mul_self_le_mul_self (abs_nonneg _) bx
  have yy := mul_self_le_mul_self (abs_nonneg _) by'
  rw [← pow_two, sq_abs, ← pow_two] at xx yy
  unfold squaredSeparation
  nlinarith only [xx, yy]

private theorem scaledFloor_stencil {x y : ℝ} (close : x - y ≤ 1) :
    ⌊2 * x⌋ ≤ ⌊2 * y⌋ + 2 := by
  by_contra! tooFar
  have intGap : ⌊2 * y⌋ + 3 ≤ ⌊2 * x⌋ := by omega
  have realGap : (⌊2 * y⌋ : ℝ) + 3 ≤ (⌊2 * x⌋ : ℝ) := by exact_mod_cast intGap
  linarith only [realGap, (scaledFloor_bounds y).2, (scaledFloor_bounds x).1, close]

public theorem halfUnitCell_stencil {p q : ℝ × ℝ} (close : squaredSeparation p q ≤ 1) :
    (halfUnitCell p).1 ≤ (halfUnitCell q).1 + 2 ∧
    (halfUnitCell q).1 ≤ (halfUnitCell p).1 + 2 ∧
    (halfUnitCell p).2 ≤ (halfUnitCell q).2 + 2 ∧
    (halfUnitCell q).2 ≤ (halfUnitCell p).2 + 2 := by
  unfold squaredSeparation at close
  have hx : (p.1 - q.1)^2 ≤ 1 := by nlinarith only [close, sq_nonneg (p.2 - q.2)]
  have hy : (p.2 - q.2)^2 ≤ 1 := by nlinarith only [close, sq_nonneg (p.1 - q.1)]
  have ax : |p.1 - q.1| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hx) zero_le_one
  have ay : |p.2 - q.2| ≤ 1 := abs_le_of_sq_le_sq (by simpa using hy) zero_le_one
  exact ⟨scaledFloor_stencil (abs_le.mp ax).2, scaledFloor_stencil (by linarith [(abs_le.mp ax).1]),
    scaledFloor_stencil (abs_le.mp ay).2, scaledFloor_stencil (by linarith [(abs_le.mp ay).1])⟩

@[expose] public def reachedBySeeds {V : Type*} (G : SimpleGraph V) (seeds : Set V)
    (k : ℕ) (v : V) : Prop :=
  ∃ s ∈ seeds, G.edist s v ≤ k

@[expose] public def seedLayer {V : Type*} (G : SimpleGraph V) (seeds : Set V)
    (k : ℕ) (v : V) : Prop :=
  reachedBySeeds G seeds k v ∧ ∀ j < k, ¬reachedBySeeds G seeds j v

private theorem seedLayer_le_of_edist_le_one {V : Type*} {G : SimpleGraph V} {seeds : Set V}
    {i j : ℕ} {u v : V} (left : seedLayer G seeds i u) (right : seedLayer G seeds j v)
    (near : G.edist u v ≤ 1) : j ≤ i + 1 := by
  by_contra! later
  apply right.2 (i + 1) later
  obtain ⟨s, hs, reach⟩ := left.1
  refine ⟨s, hs, ?_⟩
  have bound := G.edist_triangle (u := s) (v := u) (w := v)
  simpa only [Nat.cast_add, Nat.cast_one] using bound.trans (add_le_add reach near)

public theorem halfUnitCell_seedLayers_consecutive {V : Type*} (point : V → ℝ × ℝ)
    (seeds : Set V) {i j : ℕ} {u v : V}
    (left : seedLayer (thresholdGraph point 1) seeds i u)
    (right : seedLayer (thresholdGraph point 1) seeds j v)
    (same : halfUnitCell (point u) = halfUnitCell (point v)) :
    j ≤ i + 1 ∧ i ≤ j + 1 := by
  let G := thresholdGraph point 1
  have near : G.edist u v ≤ 1 := by
    by_cases eq : u = v
    · simp [eq]
    · have edge : G.Adj u v := ⟨eq, (squaredSeparation_lt_one_of_halfUnitCell_eq same).le⟩
      exact (SimpleGraph.edist_eq_one_iff_adj.mpr edge).le
  have rev : G.edist v u ≤ 1 := by simpa only [SimpleGraph.edist_comm] using near
  exact ⟨seedLayer_le_of_edist_le_one left right near, seedLayer_le_of_edist_le_one right left rev⟩

public theorem halfUnitCell_seedLayer_count {V : Type*} (point : V → ℝ × ℝ) (seeds : Set V)
    (cell : ℤ × ℤ) (layers : Finset ℕ)
    (active : ∀ k ∈ layers, ∃ v, halfUnitCell (point v) = cell ∧
      seedLayer (thresholdGraph point 1) seeds k v) :
    layers.card ≤ 2 := by
  by_cases empty : layers.Nonempty
  · let lo := layers.min' empty
    have loMem : lo ∈ layers := Finset.min'_mem _ _
    obtain ⟨u, hu, reach⟩ := active lo loMem
    have sub : layers ⊆ {lo, lo + 1} := by
      intro k hk
      obtain ⟨v, hv, layer⟩ := active k hk
      have lower : lo ≤ k := Finset.min'_le _ _ hk
      have upper := (halfUnitCell_seedLayers_consecutive point seeds reach layer (hu.trans hv.symm)).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card sub).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

#print axioms halfUnitCell_seedLayer_count

#print axioms squaredSeparation_lt_one_of_halfUnitCell_eq
#print axioms halfUnitCell_stencil
#print axioms halfUnitCell_seedLayers_consecutive

end BaselineAudit
