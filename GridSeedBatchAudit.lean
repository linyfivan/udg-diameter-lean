module

public import GridSeedBfsAudit

namespace BaselineAudit

open scoped BigOperators ENat

private theorem reachedBySeeds_mono {V : Type*} {G : SimpleGraph V} {seeds : Set V}
    {i j : ℕ} {v : V} (le : i ≤ j) (h : reachedBySeeds G seeds i v) :
    reachedBySeeds G seeds j v := by
  obtain ⟨s, hs, d⟩ := h
  exact ⟨s, hs, d.trans (by exact_mod_cast le)⟩

private theorem reachedBySeeds_alongEdge {V : Type*} {G : SimpleGraph V} {seeds : Set V}
    {i : ℕ} {u v : V} (h : reachedBySeeds G seeds i u) (edge : G.Adj u v) :
    reachedBySeeds G seeds (i + 1) v := by
  obtain ⟨s, hs, reach⟩ := h
  refine ⟨s, hs, ?_⟩
  have triangle := G.edist_triangle (u := s) (v := u) (w := v)
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr edge] at triangle
  simpa only [Nat.cast_add, Nat.cast_one] using triangle.trans (add_le_add reach (le_refl 1))

public theorem seedLayer_zero_iff {V : Type*} {G : SimpleGraph V} {seeds : Set V} {v : V} :
    seedLayer G seeds 0 v ↔ v ∈ seeds := by
  simp [seedLayer, reachedBySeeds, SimpleGraph.edist_eq_zero_iff]

public theorem seedLayer_succ_iff {V : Type*} {G : SimpleGraph V} {seeds : Set V}
    {k : ℕ} {v : V} : seedLayer G seeds (k + 1) v ↔
      ¬reachedBySeeds G seeds k v ∧ ∃ u, seedLayer G seeds k u ∧ G.Adj u v := by
  constructor
  · rintro ⟨reached, unseen⟩
    have unseenNow := unseen k (by omega)
    refine ⟨unseenNow, ?_⟩
    obtain ⟨s, hs, near⟩ := reached
    have back : G.edist v s ≤ (↑(k + 1) : ℕ∞) := by simpa only [SimpleGraph.edist_comm] using near
    have path := walkWithStays_iff_edist_le.mpr back
    cases path with
    | stay path =>
      apply False.elim (unseenNow ⟨s, hs, ?_⟩)
      simpa only [SimpleGraph.edist_comm] using walkWithStays_iff_edist_le.mp path
    | @step _ u _ _ edge tail =>
      refine ⟨u, ⟨⟨s, hs, ?_⟩, ?_⟩, edge.symm⟩
      · simpa only [SimpleGraph.edist_comm] using walkWithStays_iff_edist_le.mp tail
      · intro j hj h
        exact unseenNow (reachedBySeeds_mono (by omega) (reachedBySeeds_alongEdge h edge.symm))
  · rintro ⟨unseen, u, layer, edge⟩
    exact ⟨reachedBySeeds_alongEdge layer.1 edge,
      fun j hj seen ↦ unseen (reachedBySeeds_mono (by omega) seen)⟩

public def halfUnitStencil (target : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (target.1 - 2) (target.1 + 2)).product (Finset.Icc (target.2 - 2) (target.2 + 2))

public theorem halfUnitStencil_card (target : ℤ × ℤ) : (halfUnitStencil target).card = 25 := by
  rw [halfUnitStencil, Finset.product_eq_sprod, Finset.card_product, Int.card_Icc, Int.card_Icc,
    show target.1 + 2 + 1 - (target.1 - 2) = 5 by omega,
    show target.2 + 2 + 1 - (target.2 - 2) = 5 by omega]
  rfl

public theorem halfUnitCell_mem_stencil {p q : ℝ × ℝ} (reach : squaredSeparation p q ≤ 1) :
    halfUnitCell p ∈ halfUnitStencil (halfUnitCell q) := by
  obtain ⟨a, b, c, d⟩ := halfUnitCell_stencil reach
  simp only [halfUnitStencil, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
  omega

public theorem seedLayer_stencil_batch_count {V : Type*} (point : V → ℝ × ℝ)
    (seeds : Set V) (target : ℤ × ℤ) (batches : Finset ((ℤ × ℤ) × ℕ))
    (near : ∀ entry ∈ batches, entry.1 ∈ halfUnitStencil target)
    (active : ∀ entry ∈ batches, ∃ v, halfUnitCell (point v) = entry.1 ∧
      seedLayer (thresholdGraph point 1) seeds entry.2 v) : batches.card ≤ 50 := by
  classical
  have map : (batches : Set ((ℤ × ℤ) × ℕ)).MapsTo Prod.fst (halfUnitStencil target) := near
  rw [Finset.card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _cell ∈ halfUnitStencil target, 2 := by
      apply Finset.sum_le_sum
      intro cell _
      let fiber := batches.filter (fun e ↦ e.1 = cell)
      have injective : Set.InjOn Prod.snd (fiber : Set ((ℤ × ℤ) × ℕ)) := by
        intro x hx y hy equal
        have firstX := (Finset.mem_filter.mp hx).2
        have firstY := (Finset.mem_filter.mp hy).2
        exact Prod.ext (firstX.trans firstY.symm) equal
      change fiber.card ≤ 2
      rw [← Finset.card_image_of_injOn injective]
      apply halfUnitCell_seedLayer_count point seeds cell
      intro k hk
      obtain ⟨e, he, eq⟩ := Finset.mem_image.mp hk
      obtain ⟨v, hcell, layer⟩ := active e (Finset.mem_filter.mp he).1
      exact ⟨v, hcell.trans (Finset.mem_filter.mp he).2, eq ▸ layer⟩
    _ = 50 := by simp [halfUnitStencil_card]

public theorem seedLayer_total_target_visits {V : Type*} (point : V → ℝ × ℝ)
    (seeds : Set V) (targets : Finset V) (scans : (ℤ × ℤ) → Finset ((ℤ × ℤ) × ℕ))
    (near : ∀ target entry, entry ∈ scans target → entry.1 ∈ halfUnitStencil target)
    (active : ∀ target entry, entry ∈ scans target → ∃ v, halfUnitCell (point v) = entry.1 ∧
      seedLayer (thresholdGraph point 1) seeds entry.2 v) :
    (∑ v ∈ targets, (scans (halfUnitCell (point v))).card) ≤ 50 * targets.card := by
  calc
    _ ≤ ∑ _v ∈ targets, 50 := by
      apply Finset.sum_le_sum
      intro v _
      apply seedLayer_stencil_batch_count point seeds (halfUnitCell (point v))
      · exact near _
      · exact active _
    _ = _ := by simp [Nat.mul_comm]

#print axioms seedLayer_total_target_visits

#print axioms seedLayer_zero_iff
#print axioms seedLayer_succ_iff
#print axioms halfUnitCell_mem_stencil
#print axioms seedLayer_stencil_batch_count

end BaselineAudit
