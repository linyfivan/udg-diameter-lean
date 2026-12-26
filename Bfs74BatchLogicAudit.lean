module

public import Cache74OwnAudit
public import CellOffsetSlabAudit
public import GridSeedBatchAudit
import all GeometryAudit
import all GridSeedBfsAudit
import all GridSeedBatchAudit

namespace BaselineAudit

open Set
open scoped BigOperators

public theorem bfsBatchHit_iff {A : Type*} (reds : Finset A) (pt : A → ℝ × ℝ) (q : ℝ × ℝ) {i j : ℤ}
    (distinct : i ≠ 0 ∨ j ≠ 0)
    (offset : ∀ r ∈ reds, halfUnitCell (pt r) = ((halfUnitCell q).1 + i, (halfUnitCell q).2 + j)) :
    attachedArcThreshold reds (fun r ↦ lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
        (cellTransverse i j (pt r)) (cellForward i j (pt r)) (cellTransverse i j q)) ≤
      ((cellForward i j q : ℝ) : WithTop ℝ) ↔ ∃ r ∈ reds, squaredSeparation (pt r) q ≤ 1 := by
  rw [attachedArcThreshold_hit]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (cellOffset_lowerArc_iff (offset r hr) distinct).mpr h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr, (cellOffset_lowerArc_iff (offset r hr) distinct).mp h⟩

public theorem bfsBatch_full {A : Type*} (reds : Finset A) (pt : A → ℝ × ℝ) (cell : ℤ × ℤ) {i j : ℤ}
    (distinct : i ≠ 0 ∨ j ≠ 0)
    (offset : ∀ r ∈ reds, halfUnitCell (pt r) = (cell.1 + i, cell.2 + j)) :
    (cellTransverseSlab i j cell).1 < (cellTransverseSlab i j cell).2 ∧
      ∀ r ∈ reds, ∀ x ∈ Icc (cellTransverseSlab i j cell).1 (cellTransverseSlab i j cell).2,
        0 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (x - cellTransverse i j (pt r)) ^ 2 :=
  ⟨cellTransverseSlab_positive cell distinct,
    fun r hr _ hx ↦ (cellTransverseSlab_radicand (offset r hr) distinct hx).le⟩

public theorem bfsBatch_cacheOwn74_premises (pts : List (ℝ × ℝ)) (cell : ℤ × ℤ) {i j : ℤ}
    (distinct : i ≠ 0 ∨ j ≠ 0)
    (offset : ∀ p ∈ pts, halfUnitCell p = (cell.1 + i, cell.2 + j)) :
    (cellTransverseSlab i j cell).1 < (cellTransverseSlab i j cell).2 ∧
      ∀ c ∈ pts.map (fun p ↦ (cellTransverse i j p, cellForward i j p)),
        ∀ x ∈ Icc (cellTransverseSlab i j cell).1 (cellTransverseSlab i j cell).2,
          0 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 - (x - c.1) ^ 2 := by
  refine ⟨cellTransverseSlab_positive cell distinct, ?_⟩
  intro c hc x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact (cellTransverseSlab_radicand (offset p hp) distinct hx).le

public theorem bfsBatchField_hit {A : Type*} (recs : List A) (reds : Finset A)
    (same : ∀ r, r ∈ recs ↔ r ∈ reds) (pt : A → ℝ × ℝ) (cell : ℤ × ℤ) {i j : ℤ}
    (distinct : i ≠ 0 ∨ j ≠ 0)
    (offset : ∀ r ∈ reds, halfUnitCell (pt r) = (cell.1 + i, cell.2 + j)) :
    arcFieldRepresents ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) (cellTransverseSlab i j cell).1
        (cellTransverseSlab i j cell).2
        (ownArcFieldList (recs.map fun r ↦ (cellTransverse i j (pt r), cellForward i j (pt r)))
          ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) (cellTransverseSlab i j cell).1 (cellTransverseSlab i j cell).2)
        (fun x ↦ attachedArcThreshold reds (fun r ↦ lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
          (cellTransverse i j (pt r)) (cellForward i j (pt r)) x)) ∧
      arcFieldPieceCount
          (ownArcFieldList (recs.map fun r ↦ (cellTransverse i j (pt r), cellForward i j (pt r)))
            ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) (cellTransverseSlab i j cell).1
            (cellTransverseSlab i j cell).2) ≤ reds.card ∧
      ∀ q : ℝ × ℝ, halfUnitCell q = cell →
        cellTransverse i j q ∈ Icc (cellTransverseSlab i j cell).1 (cellTransverseSlab i j cell).2 ∧
        (attachedArcThreshold reds (fun r ↦ lowerCircularArc ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
            (cellTransverse i j (pt r)) (cellForward i j (pt r)) (cellTransverse i j q)) ≤
          ((cellForward i j q : ℝ) : WithTop ℝ) ↔ ∃ r ∈ reds, squaredSeparation (pt r) q ≤ 1) := by
  obtain ⟨positive, full⟩ := bfsBatch_full reds pt cell distinct offset
  obtain ⟨rep, count⟩ := ownArcFieldList_spec recs reds same
    (fun r ↦ (cellTransverse i j (pt r), cellForward i j (pt r))) ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)
    _ _ positive full
  refine ⟨rep, count, ?_⟩
  intro q hq
  subst hq
  exact ⟨cellTransverse_mem_slab i j q, bfsBatchHit_iff reds pt q distinct offset⟩

public theorem thresholdWalk_fst_le {V : Type*} (point : V → ℝ × ℝ) {u v : V}
    (p : (thresholdGraph point 1).Walk u v) : (point u).1 ≤ (point v).1 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have near : squaredSeparation (point a) (point b) ≤ 1 := h.2
    unfold squaredSeparation at near
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    nlinarith [sq_nonneg ((point a).2 - (point b).2), sq_nonneg ((point a).1 - (point b).1 - 1),
      near, ih]

public theorem thresholdWalk_snd_le {V : Type*} (point : V → ℝ × ℝ) {u v : V}
    (p : (thresholdGraph point 1).Walk u v) : (point u).2 ≤ (point v).2 + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have near : squaredSeparation (point a) (point b) ≤ 1 := h.2
    unfold squaredSeparation at near
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    nlinarith [sq_nonneg ((point a).1 - (point b).1), sq_nonneg ((point a).2 - (point b).2 - 1),
      near, ih]

private theorem floor_span_of_le {x y : ℝ} {n : ℕ} (close : x ≤ y + (n : ℝ) - 1) :
    ⌊2 * x⌋ ≤ ⌊2 * y⌋ + 2 * (n : ℤ) := by
  have lo := Int.floor_le (2 * x)
  have hi := Int.lt_floor_add_one (2 * y)
  have := Int.cast_lt.mp (by push_cast; linarith :
    ((⌊2 * x⌋ : ℤ) : ℝ) < ((⌊2 * y⌋ + 2 * n + 1 : ℤ) : ℝ))
  omega

public theorem halfUnitCell_span_fst_of_connected {n : ℕ} (point : Fin n → ℝ × ℝ)
    (conn : (thresholdGraph point 1).Connected) (u v : Fin n) :
    (halfUnitCell (point u)).1 ≤ (halfUnitCell (point v)).1 + 2 * n := by
  obtain ⟨p, path, -⟩ := (conn u v).exists_path_of_dist
  have short : p.length < n := by simpa using path.length_lt
  have step := thresholdWalk_fst_le point p
  have shortR : (p.length : ℝ) + 1 ≤ n := by exact_mod_cast short
  exact floor_span_of_le (by linarith)

public theorem halfUnitCell_span_snd_of_connected {n : ℕ} (point : Fin n → ℝ × ℝ)
    (conn : (thresholdGraph point 1).Connected) (u v : Fin n) :
    (halfUnitCell (point u)).2 ≤ (halfUnitCell (point v)).2 + 2 * n := by
  obtain ⟨p, path, -⟩ := (conn u v).exists_path_of_dist
  have short : p.length < n := by simpa using path.length_lt
  have step := thresholdWalk_snd_le point p
  have shortR : (p.length : ℝ) + 1 ≤ n := by exact_mod_cast short
  exact floor_span_of_le (by linarith)

@[expose] public def bfsBatchCost74 (B Q m t K : ℕ) : ℕ :=
  B * (m + 1) + 750 * ((m + 1) * (Nat.clog 2 m + 1)) + t * (Q + (13 * Nat.clog 2 (K + 1) + 40))

@[expose] public def bfsPairCost74 {β : Type*} (A B Q s m : ℕ) (batches : List β)
    (tsize pieces : β → ℕ) : ℕ :=
  A * (s + 1) + (batches.map fun b ↦ bfsBatchCost74 B Q m (tsize b) (pieces b)).sum

@[expose] public def bfsCallCost74 {γ α β : Type*} (C0 Lc A B Q n : ℕ) (layers : List γ)
    (pairsOf : γ → List α) (size red : α → ℕ) (batchesOf : α → List β)
    (tsize pieces : β → ℕ) : ℕ :=
  C0 * (n + 1) + (layers.map fun l ↦ Lc + ((pairsOf l).map fun a ↦
    bfsPairCost74 A B Q (size a) (red a) (batchesOf a) tsize pieces).sum).sum

public theorem bfsBatchCost74_mono {B Q m t K m' t' K' : ℕ} (hm : m ≤ m') (ht : t ≤ t')
    (hK : K ≤ K') : bfsBatchCost74 B Q m t K ≤ bfsBatchCost74 B Q m' t' K' := by
  unfold bfsBatchCost74
  have c1 := Nat.clog_mono_right 2 hm
  have c2 := Nat.clog_mono_right 2 (Nat.succ_le_succ hK)
  gcongr

private theorem list_sum_le_lin {α : Type*} (l : List α) (f s r t : α → ℕ) (c1 c2 c3 c4 : ℕ)
    (h : ∀ a ∈ l, f a ≤ c1 * s a + c2 * r a + c3 * t a + c4) :
    (l.map f).sum ≤ c1 * (l.map s).sum + c2 * (l.map r).sum + c3 * (l.map t).sum +
      c4 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun b hb ↦ h b (by simp [hb])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem layers_sum_eq {γ α : Type*} (Lc : ℕ) (layers : List γ) (pairsOf : γ → List α)
    (g : α → ℕ) :
    (layers.map fun l ↦ Lc + ((pairsOf l).map g).sum).sum =
      Lc * layers.length + ((layers.flatMap pairsOf).map g).sum := by
  induction layers with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.length_cons, Nat.mul_add, Nat.mul_one, ih]
    omega

private theorem layers_length_le {γ α : Type*} (layers : List γ) (pairsOf : γ → List α)
    (nonempty : ∀ l ∈ layers, pairsOf l ≠ []) :
    layers.length ≤ (layers.flatMap pairsOf).length := by
  induction layers with
  | nil => simp
  | cons l ls ih =>
    have pos := List.length_pos_of_ne_nil (nonempty l (by simp))
    have rest := ih fun k hk ↦ nonempty k (by simp [hk])
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

public theorem bfsCallCost74_le {γ α β : Type*} (C0 Lc A B Q n : ℕ) (layers : List γ)
    (pairsOf : γ → List α) (size red : α → ℕ) (batchesOf : α → List β) (tsize pieces : β → ℕ)
    (layersNonempty : ∀ l ∈ layers, pairsOf l ≠ [])
    (pairCount : (layers.flatMap pairsOf).length ≤ 2 * n)
    (sizeSum : ((layers.flatMap pairsOf).map size).sum ≤ 2 * n)
    (redSum : ((layers.flatMap pairsOf).map red).sum ≤ n)
    (redLe : ∀ a ∈ layers.flatMap pairsOf, red a ≤ n)
    (batchCount : ∀ a ∈ layers.flatMap pairsOf, (batchesOf a).length ≤ 24)
    (pieceLe : ∀ a ∈ layers.flatMap pairsOf, ∀ b ∈ batchesOf a, pieces b ≤ n)
    (targetSum : ((layers.flatMap pairsOf).map fun a ↦ ((batchesOf a).map tsize).sum).sum ≤ 50 * n) :
    bfsCallCost74 C0 Lc A B Q n layers pairsOf size red batchesOf tsize pieces ≤
      (C0 + 2 * Lc + 4 * A + 72 * B + 50 * Q + 56650) * (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
  set P := layers.flatMap pairsOf with hP
  set ℓ := Nat.clog 2 (n + 2) with hℓ
  set Y := Q + (13 * ℓ + 40) with hY
  set K1 := B + 750 * (ℓ + 1) with hK1

  have batch : ∀ a ∈ P, ∀ b ∈ batchesOf a,
      bfsBatchCost74 B Q (red a) (tsize b) (pieces b) ≤
        Y * tsize b + 0 * 0 + 0 * 0 + K1 * (red a + 1) := by
    intro a ha b hb
    have cm : Nat.clog 2 (red a) ≤ ℓ := Nat.clog_mono_right 2 (by have := redLe a ha; omega)
    have cK : Nat.clog 2 (pieces b + 1) ≤ ℓ :=
      Nat.clog_mono_right 2 (by have := pieceLe a ha b hb; omega)
    have e1 : (red a + 1) * (Nat.clog 2 (red a) + 1) ≤ (red a + 1) * (ℓ + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : tsize b * (Q + (13 * Nat.clog 2 (pieces b + 1) + 40)) ≤ tsize b * Y :=
      Nat.mul_le_mul_left _ (by omega)
    have e3 : K1 * (red a + 1) = B * (red a + 1) + 750 * ((red a + 1) * (ℓ + 1)) := by
      rw [hK1]; ring
    unfold bfsBatchCost74
    rw [Nat.mul_comm Y]
    omega

  have pair : ∀ a ∈ P, bfsPairCost74 A B Q (size a) (red a) (batchesOf a) tsize pieces ≤
      A * size a + (24 * K1) * red a + Y * ((batchesOf a).map tsize).sum + (A + 24 * K1) := by
    intro a ha
    have sum := list_sum_le_lin (batchesOf a)
      (fun b ↦ bfsBatchCost74 B Q (red a) (tsize b) (pieces b)) tsize (fun _ ↦ 0) (fun _ ↦ 0)
      Y 0 0 (K1 * (red a + 1)) (batch a ha)
    have len := Nat.mul_le_mul_left (K1 * (red a + 1)) (batchCount a ha)
    have e : K1 * (red a + 1) * 24 = 24 * K1 * red a + 24 * K1 := by ring
    have e' : A * (size a + 1) = A * size a + A := by ring
    unfold bfsPairCost74
    simp only [Nat.zero_mul, Nat.add_zero] at sum
    omega
  have total := list_sum_le_lin P
    (fun a ↦ bfsPairCost74 A B Q (size a) (red a) (batchesOf a) tsize pieces) size red
    (fun a ↦ ((batchesOf a).map tsize).sum) A (24 * K1) Y (A + 24 * K1) pair
  have layersLen := layers_length_le layers pairsOf layersNonempty
  unfold bfsCallCost74
  rw [layers_sum_eq]
  rw [← hP]

  have t1 := Nat.mul_le_mul_left A sizeSum
  have t2 := Nat.mul_le_mul_left (24 * K1) redSum
  have t3 := Nat.mul_le_mul_left Y targetSum
  have t4 := Nat.mul_le_mul_left (A + 24 * K1) pairCount
  have t5 := Nat.mul_le_mul_left Lc (layersLen.trans pairCount)

  obtain ⟨N, hN⟩ : ∃ N, N = (n + 1) * (ℓ + 1) := ⟨_, rfl⟩
  have nN : n + 1 ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega)
  have lnN : (ℓ + 1) * n ≤ N := by rw [hN, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  have s0 := Nat.mul_le_mul_left C0 nN
  have s1 := Nat.mul_le_mul_left Lc nN
  have s2 := Nat.mul_le_mul_left A nN
  have s3 := Nat.mul_le_mul_left B nN
  have s4 := Nat.mul_le_mul_left Q nN
  have rhs : (C0 + 2 * Lc + 4 * A + 72 * B + 50 * Q + 56650) * (n + 1) * (ℓ + 1) =
      C0 * N + 2 * (Lc * N) + 4 * (A * N) + 72 * (B * N) + 50 * (Q * N) + 56650 * N := by
    rw [hN]; ring
  rw [rhs]
  have expand : A * (2 * n) + 24 * K1 * n + Y * (50 * n) + (A + 24 * K1) * (2 * n) + Lc * (2 * n) =
      2 * (Lc * n) + 4 * (A * n) + 72 * (B * n) + 50 * (Q * n) + 54000 * ((ℓ + 1) * n) +
        650 * (ℓ * n) + 2000 * n := by
    rw [hY, hK1]; ring
  have lN : ℓ * n ≤ N := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ ℓ)) lnN
  have nN' : n ≤ N := by omega
  have a1 : Lc * n ≤ Lc * N := Nat.mul_le_mul_left Lc nN'
  have a2 : A * n ≤ A * N := Nat.mul_le_mul_left A nN'
  have a3 : B * n ≤ B * N := Nat.mul_le_mul_left B nN'
  have a4 : Q * n ≤ Q * N := Nat.mul_le_mul_left Q nN'
  have a0 : C0 * (n + 1) ≤ C0 * N := s0
  omega

private theorem sum_card_filter_comm {X Y : Type*} (s : Finset X) (t : Finset Y)
    (r : X → Y → Prop) [∀ x y, Decidable (r x y)] :
    ∑ x ∈ s, (t.filter (r x)).card = ∑ y ∈ t, (s.filter (fun x ↦ r x y)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private theorem fiber_card_le_two {V : Type*} {verts : Finset V} {cellOf : V → ℤ × ℤ}
    {layer : ℕ → V → Prop}
    (twoLayers : ∀ (c : ℤ × ℤ) (ls : Finset ℕ),
      (∀ k ∈ ls, ∃ v ∈ verts, cellOf v = c ∧ layer k v) → ls.card ≤ 2)
    (P : Finset ((ℤ × ℤ) × ℕ)) (active : ∀ a ∈ P, ∃ v ∈ verts, cellOf v = a.1 ∧ layer a.2 v)
    (c : ℤ × ℤ) : (P.filter (fun a ↦ a.1 = c)).card ≤ 2 := by
  have inj : Set.InjOn Prod.snd ((P.filter (fun a ↦ a.1 = c) : Finset _) : Set ((ℤ × ℤ) × ℕ)) := by
    intro x hx y hy e
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) e
  rw [← Finset.card_image_of_injOn inj]
  apply twoLayers c
  intro k hk
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨v, hv, hc, hl⟩ := active a (Finset.mem_filter.mp ha).1
  exact ⟨v, hv, hc.trans (Finset.mem_filter.mp ha).2, hl⟩

private theorem stencil_card_le_fifty {V : Type*} {verts : Finset V} {cellOf : V → ℤ × ℤ}
    {layer : ℕ → V → Prop}
    (twoLayers : ∀ (c : ℤ × ℤ) (ls : Finset ℕ),
      (∀ k ∈ ls, ∃ v ∈ verts, cellOf v = c ∧ layer k v) → ls.card ≤ 2)
    (P : Finset ((ℤ × ℤ) × ℕ)) (active : ∀ a ∈ P, ∃ v ∈ verts, cellOf v = a.1 ∧ layer a.2 v)
    (target : ℤ × ℤ) : (P.filter (fun a ↦ a.1 ∈ halfUnitStencil target)).card ≤ 50 := by
  let S := P.filter (fun a ↦ a.1 ∈ halfUnitStencil target)
  have map : (S : Set ((ℤ × ℤ) × ℕ)).MapsTo Prod.fst (halfUnitStencil target) :=
    fun a ha ↦ (Finset.mem_filter.mp ha).2
  change S.card ≤ 50
  rw [Finset.card_eq_sum_card_fiberwise map]
  calc
    _ ≤ ∑ _cell ∈ halfUnitStencil target, 2 :=
      Finset.sum_le_sum fun c _ ↦ fiber_card_le_two twoLayers S
        (fun a ha ↦ active a (Finset.mem_filter.mp ha).1) c
    _ = 50 := by simp [halfUnitStencil_card]

private theorem offsets_length_le {offs : List (ℤ × ℤ)} (nodup : offs.Nodup)
    (near : ∀ o ∈ offs, o ≠ (0, 0) ∧ -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2) :
    offs.length ≤ 24 := by
  rw [← List.toFinset_card_of_nodup nodup]
  have sub : offs.toFinset ⊆ ((Finset.Icc (-2 : ℤ) 2) ×ˢ (Finset.Icc (-2 : ℤ) 2)).erase (0, 0) := by
    intro o ho
    obtain ⟨ne, a, b, c, d⟩ := near o (List.mem_toFinset.mp ho)
    simp only [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc]
    exact ⟨ne, ⟨a, b⟩, c, d⟩
  exact (Finset.card_le_card sub).trans (by decide)

public theorem bfsCellCallCost74_le {V γ : Type*} (verts : Finset V) (n : ℕ)
    (card : verts.card ≤ n) (cellOf : V → ℤ × ℤ)
    (layer : ℕ → V → Prop) [∀ k, DecidablePred (layer k)]
    (unique : ∀ v j k, layer j v → layer k v → j = k)
    (twoLayers : ∀ (c : ℤ × ℤ) (ls : Finset ℕ),
      (∀ k ∈ ls, ∃ v ∈ verts, cellOf v = c ∧ layer k v) → ls.card ≤ 2)
    (offs : List (ℤ × ℤ)) (offsNodup : offs.Nodup)
    (offsNear : ∀ o ∈ offs, o ≠ (0, 0) ∧ -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2)
    (layers : List γ) (pairsOf : γ → List ((ℤ × ℤ) × ℕ))
    (layersNonempty : ∀ l ∈ layers, pairsOf l ≠ [])
    (pairsNodup : (layers.flatMap pairsOf).Nodup)
    (active : ∀ a ∈ layers.flatMap pairsOf, ∃ v ∈ verts, cellOf v = a.1 ∧ layer a.2 v)
    (pieces : (ℤ × ℤ) × ℕ → ℤ × ℤ → ℕ)
    (pieceLe : ∀ a ∈ layers.flatMap pairsOf, ∀ o ∈ offs, pieces a o ≤ n)
    (C0 Lc A B Q : ℕ) :
    bfsCallCost74 C0 Lc A B Q n layers pairsOf
        (fun a ↦ (verts.filter fun v ↦ cellOf v = a.1).card)
        (fun a ↦ (verts.filter fun v ↦ cellOf v = a.1 ∧ layer a.2 v).card)
        (fun a ↦ offs.map fun o ↦ (a, o))
        (fun b ↦ (verts.filter fun v ↦ cellOf v = b.1.1 + b.2).card)
        (fun b ↦ pieces b.1 b.2) ≤
      (C0 + 2 * Lc + 4 * A + 72 * B + 50 * Q + 56650) * (n + 1) * (Nat.clog 2 (n + 2) + 1) := by
  set L := layers.flatMap pairsOf with hL
  set P := L.toFinset with hP
  have activeP : ∀ a ∈ P, ∃ v ∈ verts, cellOf v = a.1 ∧ layer a.2 v :=
    fun a ha ↦ active a (List.mem_toFinset.mp ha)
  have toP (f : (ℤ × ℤ) × ℕ → ℕ) : (L.map f).sum = ∑ a ∈ P, f a :=
    (List.sum_toFinset f pairsNodup).symm

  have sizeSum : (L.map fun a ↦ (verts.filter fun v ↦ cellOf v = a.1).card).sum ≤ 2 * n := by
    rw [toP, sum_card_filter_comm P verts (fun a v ↦ cellOf v = a.1)]
    calc
      _ ≤ ∑ _v ∈ verts, 2 := Finset.sum_le_sum fun v _ ↦ by
        have := fiber_card_le_two twoLayers P activeP (cellOf v)
        simpa only [eq_comm] using this
      _ ≤ 2 * n := by simp only [Finset.sum_const, smul_eq_mul]; omega

  have pairCount : L.length ≤ 2 * n := by
    have ones : (L.map fun _ ↦ 1).sum ≤
        (L.map fun a ↦ (verts.filter fun v ↦ cellOf v = a.1).card).sum := by
      apply List.sum_le_sum
      intro a ha
      obtain ⟨v, hv, hc, -⟩ := active a ha
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hc⟩⟩
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_one] at ones
    omega

  have redSum : (L.map fun a ↦ (verts.filter fun v ↦ cellOf v = a.1 ∧ layer a.2 v).card).sum ≤ n := by
    rw [toP, sum_card_filter_comm P verts (fun a v ↦ cellOf v = a.1 ∧ layer a.2 v)]
    calc
      _ ≤ ∑ _v ∈ verts, 1 := Finset.sum_le_sum fun v _ ↦ by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨-, cx, lx⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, cy, ly⟩ := Finset.mem_filter.mp hy
        exact Prod.ext (cx.symm.trans cy) (unique v _ _ lx ly)
      _ ≤ n := by simp only [Finset.sum_const, smul_eq_mul, Nat.mul_one]; omega

  have targetSum : (L.map fun a ↦ ((offs.map fun o ↦ (a, o)).map
      fun b ↦ (verts.filter fun v ↦ cellOf v = b.1.1 + b.2).card).sum).sum ≤ 50 * n := by
    have inner (a : (ℤ × ℤ) × ℕ) : ((offs.map fun o ↦ (a, o)).map
        fun b ↦ (verts.filter fun v ↦ cellOf v = b.1.1 + b.2).card).sum ≤
        ∑ v ∈ verts, if a.1 ∈ halfUnitStencil (cellOf v) then 1 else 0 := by
      rw [List.map_map, ← List.sum_toFinset _ offsNodup]
      change ∑ o ∈ offs.toFinset, (verts.filter fun v ↦ cellOf v = a.1 + o).card ≤ _
      rw [sum_card_filter_comm offs.toFinset verts (fun o v ↦ cellOf v = a.1 + o)]
      apply Finset.sum_le_sum
      intro v _
      by_cases h : a.1 ∈ halfUnitStencil (cellOf v)
      · simp only [h, ↓reduceIte]
        apply Finset.card_le_one.mpr
        intro x hx y hy
        have ex := (Finset.mem_filter.mp hx).2
        have ey := (Finset.mem_filter.mp hy).2
        exact add_left_cancel (ex.symm.trans ey)
      · simp only [h, ↓reduceIte]
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro o ho e
        apply h
        obtain ⟨-, b1, b2, b3, b4⟩ := offsNear o (List.mem_toFinset.mp ho)
        rw [e]
        simp only [halfUnitStencil, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc,
          Prod.fst_add, Prod.snd_add]
        omega
    calc
      _ ≤ (L.map fun a ↦ ∑ v ∈ verts, if a.1 ∈ halfUnitStencil (cellOf v) then 1 else 0).sum :=
        List.sum_le_sum fun a _ ↦ inner a
      _ = ∑ v ∈ verts, (P.filter fun a ↦ a.1 ∈ halfUnitStencil (cellOf v)).card := by
        rw [toP, Finset.sum_comm]
        simp only [Finset.card_filter]
      _ ≤ ∑ _v ∈ verts, 50 :=
        Finset.sum_le_sum fun v _ ↦ stencil_card_le_fifty twoLayers P activeP (cellOf v)
      _ ≤ 50 * n := by simp only [Finset.sum_const, smul_eq_mul]; omega
  apply bfsCallCost74_le C0 Lc A B Q n layers pairsOf _ _ _ _ _ layersNonempty pairCount sizeSum
    redSum _ _ _ targetSum
  · intro a _
    exact (Finset.card_filter_le _ _).trans card
  · intro a _
    rw [List.length_map]
    exact offsets_length_le offsNodup offsNear
  · intro a ha b hb
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hb
    exact pieceLe a ha o ho

public theorem seedLayer_unique {V : Type*} {G : SimpleGraph V} {seeds : Set V} {j k : ℕ} {v : V}
    (hj : seedLayer G seeds j v) (hk : seedLayer G seeds k v) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact absurd hj.1 (hk.2 j h)
  · exact h
  · exact absurd hk.1 (hj.2 k h)

public theorem bfsSeedCallCost74_le {n : ℕ} {γ : Type*} (point : Fin n → ℝ × ℝ)
    (seeds : Set (Fin n)) [∀ k, DecidablePred (seedLayer (thresholdGraph point 1) seeds k)]
    (offs : List (ℤ × ℤ)) (offsNodup : offs.Nodup)
    (offsNear : ∀ o ∈ offs, o ≠ (0, 0) ∧ -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2 ∧ o.2 ≤ 2)
    (layers : List γ) (pairsOf : γ → List ((ℤ × ℤ) × ℕ))
    (layersNonempty : ∀ l ∈ layers, pairsOf l ≠ [])
    (pairsNodup : (layers.flatMap pairsOf).Nodup)
    (active : ∀ a ∈ layers.flatMap pairsOf, ∃ v, halfUnitCell (point v) = a.1 ∧
      seedLayer (thresholdGraph point 1) seeds a.2 v)
    (pieces : (ℤ × ℤ) × ℕ → ℤ × ℤ → ℕ)
    (pieceLe : ∀ a ∈ layers.flatMap pairsOf, ∀ o ∈ offs, pieces a o ≤ n)
    (C0 Lc A B Q : ℕ) :
    bfsCallCost74 C0 Lc A B Q n layers pairsOf
        (fun a ↦ (Finset.univ.filter fun v ↦ halfUnitCell (point v) = a.1).card)
        (fun a ↦ (Finset.univ.filter fun v ↦ halfUnitCell (point v) = a.1 ∧
          seedLayer (thresholdGraph point 1) seeds a.2 v).card)
        (fun a ↦ offs.map fun o ↦ (a, o))
        (fun b ↦ (Finset.univ.filter fun v ↦ halfUnitCell (point v) = b.1.1 + b.2).card)
        (fun b ↦ pieces b.1 b.2) ≤
      (C0 + 2 * Lc + 4 * A + 72 * B + 50 * Q + 56650) * (n + 1) * (Nat.clog 2 (n + 2) + 1) :=
  bfsCellCallCost74_le Finset.univ n (by simp) (fun v ↦ halfUnitCell (point v))
    (fun k v ↦ seedLayer (thresholdGraph point 1) seeds k v)
    (fun _ _ _ hj hk ↦ seedLayer_unique hj hk)
    (fun c ls h ↦ halfUnitCell_seedLayer_count point seeds c ls fun k hk ↦ by
      obtain ⟨v, -, hc, hl⟩ := h k hk
      exact ⟨v, hc, hl⟩)
    offs offsNodup offsNear layers pairsOf layersNonempty pairsNodup
    (fun a ha ↦ by
      obtain ⟨v, hc, hl⟩ := active a ha
      exact ⟨v, Finset.mem_univ v, hc, hl⟩)
    pieces pieceLe C0 Lc A B Q

#print axioms bfsBatchHit_iff
#print axioms bfsBatch_full
#print axioms bfsBatch_cacheOwn74_premises
#print axioms bfsBatchField_hit
#print axioms thresholdWalk_fst_le
#print axioms thresholdWalk_snd_le
#print axioms halfUnitCell_span_fst_of_connected
#print axioms halfUnitCell_span_snd_of_connected
#print axioms bfsBatchCost74_mono
#print axioms bfsCallCost74_le
#print axioms bfsCellCallCost74_le
#print axioms seedLayer_unique
#print axioms bfsSeedCallCost74_le

end BaselineAudit
