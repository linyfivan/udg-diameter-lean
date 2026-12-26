module

public import Bfs74SpecAudit
public import Bfs74BatchLogicAudit
import all GeometryAudit

namespace BaselineAudit

open scoped ENat

public theorem maskedGraph_reachable_survives {V : Type*} {G : SimpleGraph V} {mask : V → ℕ}
    {u v : V} (reach : (maskedGraph G mask).Reachable u v) (hu : mask u ≠ 2) : mask v ≠ 2 := by
  obtain ⟨p⟩ := reach.symm
  cases p with
  | nil => exact hu
  | cons h _ => exact h.2.1

public theorem maskedSeedLayer_survives {V : Type*} {G : SimpleGraph V} {mask : V → ℕ} {k : ℕ}
    {v : V} (h : seedLayer (maskedGraph G mask) (maskSeeds mask) k v) : mask v ≠ 2 := by
  obtain ⟨⟨s, hs, reach⟩, -⟩ := h
  have hs' : mask s = 1 := hs
  have ne : (maskedGraph G mask).edist s v ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top k) reach
  exact maskedGraph_reachable_survives (SimpleGraph.edist_ne_top_iff_reachable.mp ne) (by omega)

public theorem not_maskedSeedLayer_of_deleted {V : Type*} {G : SimpleGraph V} {mask : V → ℕ}
    {k : ℕ} {v : V} (hv : mask v = 2) :
    ¬seedLayer (maskedGraph G mask) (maskSeeds mask) k v :=
  fun h ↦ maskedSeedLayer_survives h hv

public theorem maskedSeedLayer_zero_iff {V : Type*} {G : SimpleGraph V} {mask : V → ℕ} {v : V} :
    seedLayer (maskedGraph G mask) (maskSeeds mask) 0 v ↔ mask v = 1 := by
  rw [seedLayer_zero_iff]
  rfl

public theorem maskedGraph_adj_of_halfUnitCell_eq {V : Type*} {point : V → ℝ × ℝ}
    {mask : V → ℕ} {u v : V} (hu : mask u ≠ 2) (hv : mask v ≠ 2) (ne : u ≠ v)
    (same : halfUnitCell (point u) = halfUnitCell (point v)) :
    (maskedGraph (thresholdGraph point 1) mask).Adj u v :=
  ⟨⟨ne, (squaredSeparation_lt_one_of_halfUnitCell_eq same).le⟩, hu, hv⟩

public theorem maskedSeedLayer_succ_iff {V : Type*} {point : V → ℝ × ℝ} {mask : V → ℕ} {i : ℕ}
    {v : V} :
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v ↔
      mask v ≠ 2 ∧
      ¬reachedBySeeds (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v ∧
      ∃ u, seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u ∧
        squaredSeparation (point u) (point v) ≤ 1 := by
  rw [seedLayer_succ_iff]
  constructor
  · rintro ⟨unseen, u, layer, adj⟩
    exact ⟨adj.2.2, unseen, u, layer, adj.1.2⟩
  · rintro ⟨alive, unseen, u, layer, close⟩
    refine ⟨unseen, u, layer, ⟨⟨?_, close⟩, maskedSeedLayer_survives layer, alive⟩⟩
    rintro rfl
    exact unseen layer.1

public theorem not_reachedBySeeds_iff {V : Type*} {G : SimpleGraph V} {seeds : Set V} {i : ℕ}
    {v : V} : ¬reachedBySeeds G seeds i v ↔ ∀ j ≤ i, ¬seedLayer G seeds j v := by
  classical
  constructor
  · intro h j hj layer
    obtain ⟨s, hs, d⟩ := layer.1
    exact h ⟨s, hs, d.trans (by exact_mod_cast hj)⟩
  · intro h reach
    have ex : ∃ j, reachedBySeeds G seeds j v := ⟨i, reach⟩
    exact h (Nat.find ex) (Nat.find_min' ex reach)
      ⟨Nat.find_spec ex, fun j hj ↦ Nat.find_min ex hj⟩

public theorem maskedSeedLayer_unique {V : Type*} {G : SimpleGraph V} {mask : V → ℕ}
    {j k : ℕ} {v : V} (hj : seedLayer (maskedGraph G mask) (maskSeeds mask) j v)
    (hk : seedLayer (maskedGraph G mask) (maskSeeds mask) k v) : j = k :=
  seedLayer_unique hj hk

public theorem maskedSeedLayers_consecutive {V : Type*} {point : V → ℝ × ℝ} {mask : V → ℕ}
    {i j : ℕ} {u v : V}
    (left : seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u)
    (right : seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) j v)
    (same : halfUnitCell (point u) = halfUnitCell (point v)) :
    j ≤ i + 1 ∧ i ≤ j + 1 := by
  have near : ∀ {a b : V} {p q : ℕ},
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) p a →
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) q b →
      halfUnitCell (point a) = halfUnitCell (point b) → q ≤ p + 1 := by
    intro a b p q la lb sab
    by_contra! later
    apply lb.2 (p + 1) later
    obtain ⟨s, hs, d⟩ := la.1
    refine ⟨s, hs, ?_⟩
    by_cases eq : a = b
    · subst eq
      exact d.trans (by exact_mod_cast Nat.le_succ p)
    · have edge := maskedGraph_adj_of_halfUnitCell_eq (maskedSeedLayer_survives la)
        (maskedSeedLayer_survives lb) eq sab
      have tri := (maskedGraph (thresholdGraph point 1) mask).edist_triangle
        (u := s) (v := a) (w := b)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr edge] at tri
      simpa only [Nat.cast_add, Nat.cast_one] using tri.trans (add_le_add d (le_refl 1))
  exact ⟨near left right same, near right left same.symm⟩

public theorem maskedSeedLayer_count {V : Type*} (point : V → ℝ × ℝ) (mask : V → ℕ)
    (cell : ℤ × ℤ) (layers : Finset ℕ)
    (active : ∀ k ∈ layers, ∃ v, halfUnitCell (point v) = cell ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) k v) :
    layers.card ≤ 2 := by
  by_cases empty : layers.Nonempty
  · let lo := layers.min' empty
    have loMem : lo ∈ layers := Finset.min'_mem _ _
    obtain ⟨u, hu, reach⟩ := active lo loMem
    have sub : layers ⊆ {lo, lo + 1} := by
      intro k hk
      obtain ⟨v, hv, layer⟩ := active k hk
      have lower : lo ≤ k := Finset.min'_le _ _ hk
      have upper := (maskedSeedLayers_consecutive reach layer (hu.trans hv.symm)).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card sub).trans (by simp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

public theorem maskedSeedLayer_twoLayers {V : Type*} (point : V → ℝ × ℝ) (mask : V → ℕ)
    (verts : Finset V) (cell : ℤ × ℤ) (ls : Finset ℕ)
    (active : ∀ k ∈ ls, ∃ v ∈ verts, halfUnitCell (point v) = cell ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) k v) :
    ls.card ≤ 2 :=
  maskedSeedLayer_count point mask cell ls fun k hk ↦ by
    obtain ⟨v, -, hc, hl⟩ := active k hk
    exact ⟨v, hc, hl⟩

public theorem maskedSeedLayer_succ_iff_cellOffset {V : Type*} {point : V → ℝ × ℝ}
    {mask : V → ℕ} {i : ℕ} {v : V} (alive : mask v ≠ 2)
    (unseen : ¬reachedBySeeds (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v) :
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v ↔
      (∃ u, seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u ∧
          halfUnitCell (point u) = halfUnitCell (point v)) ∨
      ∃ o : ℤ × ℤ, (o ≠ (0, 0) ∧ -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2) ∧
        ∃ u, seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u ∧
          halfUnitCell (point v) = halfUnitCell (point u) + o ∧
          squaredSeparation (point u) (point v) ≤ 1 := by
  rw [maskedSeedLayer_succ_iff]
  constructor
  · rintro ⟨-, -, u, layer, close⟩
    by_cases same : halfUnitCell (point u) = halfUnitCell (point v)
    · exact Or.inl ⟨u, layer, same⟩
    · right
      obtain ⟨a, b, c, d⟩ := halfUnitCell_stencil close
      refine ⟨halfUnitCell (point v) - halfUnitCell (point u), ⟨?_, ?_, ?_, ?_, ?_⟩, u, layer,
        by abel, close⟩
      · intro h
        apply same
        simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at h
        exact Prod.ext (by omega) (by omega)
      all_goals simp only [Prod.fst_sub, Prod.snd_sub]; omega
  · intro h
    refine ⟨alive, unseen, ?_⟩
    rcases h with ⟨u, layer, same⟩ | ⟨o, -, u, layer, -, close⟩
    · exact ⟨u, layer, (squaredSeparation_lt_one_of_halfUnitCell_eq same).le⟩
    · exact ⟨u, layer, close⟩

public theorem maskedSeedLayer_succ_iff_gridOffset {V : Type*} {point : V → ℝ × ℝ}
    {mask : V → ℕ} {i : ℕ} {v : V} (alive : mask v ≠ 2)
    (unseen : ¬reachedBySeeds (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v) :
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v ↔
      (∃ u, seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u ∧
          halfUnitCell (point u) = halfUnitCell (point v)) ∨
      ∃ o < 25, o ≠ 12 ∧
        ∃ u, seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u ∧
          halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point u)) o ∧
          squaredSeparation (point u) (point v) ≤ 1 := by
  rw [maskedSeedLayer_succ_iff_cellOffset alive unseen]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨o1, o2⟩, ⟨ne, a, b, c, d⟩, u, layer, cell, close⟩
    simp only at a b c d
    refine ⟨5 * (o1 + 2).toNat + (o2 + 2).toNat, by omega, ?_, u, layer, ?_, close⟩
    · intro h
      apply ne
      simp only [Prod.mk.injEq]
      omega
    · rw [cell]
      unfold gridOffsetCell
      exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
  · rintro ⟨o, lt, ne, u, layer, cell, close⟩
    refine ⟨(((o / 5 : ℕ) : ℤ) - 2, ((o % 5 : ℕ) : ℤ) - 2), ⟨?_, ?_, ?_, ?_, ?_⟩, u, layer, ?_,
      close⟩
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
    all_goals try (simp only; omega)
    rw [cell]
    unfold gridOffsetCell
    exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)

public theorem reachedBySeeds_iff_iInf_le {V : Type*} {G : SimpleGraph V} {seeds : Set V}
    {j : ℕ} {v : V} : reachedBySeeds G seeds j v ↔ (⨅ s ∈ seeds, G.edist s v) ≤ j := by
  constructor
  · rintro ⟨s, hs, d⟩
    exact (iInf₂_le s hs).trans d
  · intro h
    by_contra none
    have big : ((j + 1 : ℕ) : ℕ∞) ≤ ⨅ s ∈ seeds, G.edist s v := by
      refine le_iInf₂ fun s hs ↦ ?_
      by_contra! lt
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt lt)
      rw [← hm, ENat.natCast_lt_natCast] at lt
      exact none ⟨s, hs, by rw [← hm]; exact_mod_cast (by omega : m ≤ j)⟩
    have : j + 1 ≤ j := by exact_mod_cast big.trans h
    omega

public theorem seedLayer_iff_iInf_eq {V : Type*} {G : SimpleGraph V} {seeds : Set V} {i : ℕ}
    {v : V} : seedLayer G seeds i v ↔ (⨅ s ∈ seeds, G.edist s v) = i := by
  constructor
  · rintro ⟨reach, minimal⟩
    have le := reachedBySeeds_iff_iInf_le.mp reach
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top i) le)
    have rm : reachedBySeeds G seeds m v := reachedBySeeds_iff_iInf_le.mpr hm.ge
    rw [← hm] at le ⊢
    have mi : m ≤ i := by exact_mod_cast le
    have nlt : ¬m < i := fun lt ↦ minimal m lt rm
    exact_mod_cast (by omega : m = i)
  · intro h
    refine ⟨reachedBySeeds_iff_iInf_le.mpr h.le, fun j hj r ↦ ?_⟩
    have le := reachedBySeeds_iff_iInf_le.mp r
    rw [h] at le
    have : i ≤ j := by exact_mod_cast le
    omega

public theorem seedDist_eq_of_seedLayer {n : ℕ} {G : SimpleGraph (Fin n)} {seeds : Set (Fin n)}
    {k i : ℕ} {v : Fin n} (layer : seedLayer G seeds i v) (le : i ≤ k) :
    seedDist G seeds k v = i := by
  have ex : ∃ j, j ≤ k ∧ seedLayer G seeds j v := ⟨i, le, layer⟩
  unfold seedDist
  rw [dite_eq_left ex]
  exact seedLayer_unique (@Nat.find_spec _ (Classical.decPred _) ex).2 layer

public theorem seedDist_eq_of_not_reached {n : ℕ} {G : SimpleGraph (Fin n)}
    {seeds : Set (Fin n)} {k : ℕ} {v : Fin n} (h : ¬reachedBySeeds G seeds k v) :
    seedDist G seeds k v = n := by
  have none : ¬∃ i, i ≤ k ∧ seedLayer G seeds i v :=
    fun ⟨i, hi, layer⟩ ↦ not_reachedBySeeds_iff.mp h i hi layer
  unfold seedDist
  rw [dite_eq_right none]

public theorem seedDist_eq_iInf_edist {n : ℕ} {G : SimpleGraph (Fin n)} {seeds : Set (Fin n)}
    {k : ℕ} {v : Fin n} (within : (⨅ s ∈ seeds, G.edist s v) ≤ k) :
    (seedDist G seeds k v : ℕ∞) = ⨅ s ∈ seeds, G.edist s v := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) within)
  have layer : seedLayer G seeds m v := seedLayer_iff_iInf_eq.mpr hm.symm
  have mk : m ≤ k := by
    rw [← hm] at within
    exact_mod_cast within
  rw [seedDist_eq_of_seedLayer layer mk, hm]

public theorem seedDist_eq_of_lt_iInf {n : ℕ} {G : SimpleGraph (Fin n)} {seeds : Set (Fin n)}
    {k : ℕ} {v : Fin n} (beyond : (k : ℕ∞) < ⨅ s ∈ seeds, G.edist s v) :
    seedDist G seeds k v = n :=
  seedDist_eq_of_not_reached fun r ↦ (not_le.mpr beyond) (reachedBySeeds_iff_iInf_le.mp r)

public theorem seedDist_singleton_eq_dist {n : ℕ} {G : SimpleGraph (Fin n)} {s v : Fin n}
    {k : ℕ} (reach : G.Reachable s v) (le : G.dist s v ≤ k) :
    seedDist G {s} k v = G.dist s v := by
  have layer : seedLayer G {s} (G.dist s v) v := by
    rw [seedLayer_iff_iInf_eq]
    simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
    exact reach.coe_dist_eq_edist.symm
  exact seedDist_eq_of_seedLayer layer le

public theorem seedDist_singleton_eq_dist_of_le {n : ℕ} {G : SimpleGraph (Fin n)} {s v : Fin n}
    {k : ℕ} (reach : G.Reachable s v) (deep : n ≤ k + 1) :
    seedDist G {s} k v = G.dist s v := by
  obtain ⟨p, path, len⟩ := reach.exists_path_of_dist
  have short : p.length < n := by simpa using path.length_lt
  exact seedDist_singleton_eq_dist reach (by omega)

public theorem bfsMaskedCallCost74_le {n : ℕ} {γ : Type*} (point : Fin n → ℝ × ℝ)
    (mask : Fin n → ℕ)
    [∀ k, DecidablePred
      (seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) k)]
    (verts : Finset (Fin n)) (alive : ∀ v, mask v ≠ 2 → v ∈ verts)
    (offs : List (ℤ × ℤ)) (offsNodup : offs.Nodup)
    (offsNear : ∀ o ∈ offs, o ≠ (0, 0) ∧ -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2)
    (layers : List γ) (pairsOf : γ → List ((ℤ × ℤ) × ℕ))
    (layersNonempty : ∀ l ∈ layers, pairsOf l ≠ [])
    (pairsNodup : (layers.flatMap pairsOf).Nodup)
    (active : ∀ a ∈ layers.flatMap pairsOf, ∃ v, halfUnitCell (point v) = a.1 ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) a.2 v)
    (pieces : (ℤ × ℤ) × ℕ → ℤ × ℤ → ℕ)
    (pieceLe : ∀ a ∈ layers.flatMap pairsOf, ∀ o ∈ offs, pieces a o ≤ n)
    (C0 Lc A B Q : ℕ) :
    bfsCallCost74 C0 Lc A B Q n layers pairsOf
        (fun a ↦ (verts.filter fun v ↦ halfUnitCell (point v) = a.1).card)
        (fun a ↦ (verts.filter fun v ↦ halfUnitCell (point v) = a.1 ∧
          seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) a.2 v).card)
        (fun a ↦ offs.map fun o ↦ (a, o))
        (fun b ↦ (verts.filter fun v ↦ halfUnitCell (point v) = b.1.1 + b.2).card)
        (fun b ↦ pieces b.1 b.2) ≤
      (C0 + 2 * Lc + 4 * A + 72 * B + 50 * Q + 56650) * (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
  bfsCellCallCost74_le verts n ((Finset.card_le_univ verts).trans (Fintype.card_fin n).le)
    (fun v ↦ halfUnitCell (point v))
    (fun k v ↦ seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) k v)
    (fun _ _ _ hj hk ↦ seedLayer_unique hj hk)
    (fun c ls h ↦ maskedSeedLayer_twoLayers point mask verts c ls h)
    offs offsNodup offsNear layers pairsOf layersNonempty pairsNodup
    (fun a ha ↦ by
      obtain ⟨v, hc, hl⟩ := active a ha
      exact ⟨v, alive v (maskedSeedLayer_survives hl), hc, hl⟩)
    pieces pieceLe C0 Lc A B Q

#print axioms maskedGraph_reachable_survives
#print axioms maskedSeedLayer_survives
#print axioms not_maskedSeedLayer_of_deleted
#print axioms maskedSeedLayer_zero_iff
#print axioms maskedGraph_adj_of_halfUnitCell_eq
#print axioms maskedSeedLayer_succ_iff
#print axioms not_reachedBySeeds_iff
#print axioms maskedSeedLayer_unique
#print axioms maskedSeedLayers_consecutive
#print axioms maskedSeedLayer_count
#print axioms maskedSeedLayer_twoLayers
#print axioms maskedSeedLayer_succ_iff_cellOffset
#print axioms maskedSeedLayer_succ_iff_gridOffset
#print axioms reachedBySeeds_iff_iInf_le
#print axioms seedLayer_iff_iInf_eq
#print axioms seedDist_eq_of_seedLayer
#print axioms seedDist_eq_of_not_reached
#print axioms seedDist_eq_iInf_edist
#print axioms seedDist_eq_of_lt_iInf
#print axioms seedDist_singleton_eq_dist
#print axioms seedDist_singleton_eq_dist_of_le
#print axioms bfsMaskedCallCost74_le

end BaselineAudit
