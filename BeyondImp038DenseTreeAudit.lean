module

public import BeyondImp038DenseColumnsAudit
public import BeyondImp036PartitionAudit
public import BeyondImp035PartitionAudit

set_option autoImplicit false

namespace BeyondImp038DenseTree

open Finset BaselineAudit BeyondImp036Dense BeyondImp038DenseColumns

public theorem min_le_block {c s D : ℕ} (hs : 1 ≤ s) (hD : 1 ≤ D) (hc : c ≤ D ^ 8) :
    min (4 * c + 2) (25 * (s + 1) ^ 8) ≤ 6400 * s * D ^ 7 := by
  by_cases h : s ≤ D
  · refine (min_le_right _ _).trans ?_
    have h1 : (s + 1) ^ 8 ≤ (2 * s) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have h2 : s ^ 7 ≤ D ^ 7 := Nat.pow_le_pow_left h 7
    calc 25 * (s + 1) ^ 8 ≤ 25 * (2 * s) ^ 8 := Nat.mul_le_mul_left _ h1
      _ = 6400 * s * s ^ 7 := by ring
      _ ≤ 6400 * s * D ^ 7 := Nat.mul_le_mul_left _ h2
  · push Not at h
    refine (min_le_left _ _).trans ?_
    have hD8 : 1 ≤ D ^ 8 := Nat.one_le_pow _ _ hD
    have h3 : D * D ^ 7 ≤ s * D ^ 7 := Nat.mul_le_mul_right _ h.le
    calc 4 * c + 2 ≤ 6 * D ^ 8 := by omega
      _ = 6 * (D * D ^ 7) := by ring
      _ ≤ 6 * (s * D ^ 7) := Nat.mul_le_mul_left _ h3
      _ ≤ 6400 * s * D ^ 7 := by rw [Nat.mul_assoc 6400]; exact Nat.mul_le_mul_right _ (by norm_num)

public theorem pairColumns_block_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (J : Finset V) (R : Finset ℤ) (C : Finset V) {a : V}
    (near : ∀ s ∈ J, (thresholdGraph point 1).edist a s ≤ 1) {n D : ℕ} (hD : 1 ≤ D)
    (hn : n ≤ D ^ 8) (hC : C.card ≤ n) (hJ : J.Nonempty) :
    (pairColumns (thresholdGraph point 1) M₁ M₂ J R C).card ≤ 6400 * J.card * D ^ 7 :=
  (card_pairColumns_le_min point M₁ M₂ J R C near).trans
    (min_le_block (card_pos.mpr hJ) hD (hC.trans hn))

section Tree

variable {V : Type*} [DecidableEq V]

@[expose] public def treeBlock (rows : List V) (h k : ℕ) : Finset V :=
  ((rows.drop (k * 2 ^ h)).take (2 ^ h)).toFinset

@[expose] public noncomputable def treeColumnSum (G : SimpleGraph V) (M₁ M₂ : Set V)
    (rows : List V) (H : ℕ) (R : Finset ℤ) (C : Finset V) : ℕ :=
  ∑ h ∈ range (H + 1), ∑ k ∈ (range (2 ^ (H - h))).filter (fun k ↦ (treeBlock rows h k).Nonempty),
    (pairColumns G M₁ M₂ (treeBlock rows h k) R C).card

public theorem treeBlock_succ (rows : List V) (h k : ℕ) :
    treeBlock rows (h + 1) k = treeBlock rows h (2 * k) ∪ treeBlock rows h (2 * k + 1) := by
  unfold treeBlock
  rw [pow_succ, Nat.mul_two, List.take_add, List.toFinset_append, List.drop_drop]
  congr 4 <;> ring

public theorem treeBlock_root (rows : List V) {H : ℕ} (hfit : rows.length ≤ 2 ^ H) :
    treeBlock rows H 0 = rows.toFinset := by
  unfold treeBlock
  rw [Nat.zero_mul, List.drop_zero, List.take_of_length_le hfit]

public theorem treeBlock_subset (rows : List V) (h k : ℕ) : treeBlock rows h k ⊆ rows.toFinset := by
  intro s hs
  unfold treeBlock at hs
  rw [List.mem_toFinset] at hs ⊢
  exact List.mem_of_mem_drop (List.mem_of_mem_take hs)

omit [DecidableEq V] in
private theorem sum_length_chunks (rows : List V) (b : ℕ) :
    ∀ K : ℕ, ∑ k ∈ range K, ((rows.drop (k * b)).take b).length = (rows.take (K * b)).length
  | 0 => by simp
  | K + 1 => by
    rw [sum_range_succ, sum_length_chunks rows b K, Nat.succ_mul, List.take_add, List.length_append]

public theorem sum_card_treeBlock_le (rows : List V) (h K : ℕ) :
    ∑ k ∈ range K, (treeBlock rows h k).card ≤ rows.length :=
  calc ∑ k ∈ range K, (treeBlock rows h k).card
      ≤ ∑ k ∈ range K, ((rows.drop (k * 2 ^ h)).take (2 ^ h)).length :=
        sum_le_sum fun _ _ ↦ List.toFinset_card_le _
    _ = (rows.take (K * 2 ^ h)).length := sum_length_chunks rows _ K
    _ ≤ rows.length := by rw [List.length_take]; exact min_le_right _ _

public theorem tree_sum_le_of_node (rows : List V) (H c : ℕ) (f : ℕ → ℕ → ℕ)
    (hf : ∀ h k, (treeBlock rows h k).Nonempty → f h k ≤ c * (treeBlock rows h k).card) :
    ∑ h ∈ range (H + 1), ∑ k ∈ (range (2 ^ (H - h))).filter
      (fun k ↦ (treeBlock rows h k).Nonempty), f h k ≤ c * (H + 1) * rows.length := by
  have per : ∀ h, ∑ k ∈ (range (2 ^ (H - h))).filter (fun k ↦ (treeBlock rows h k).Nonempty),
      f h k ≤ c * rows.length := by
    intro h
    calc _ ≤ ∑ k ∈ (range (2 ^ (H - h))).filter (fun k ↦ (treeBlock rows h k).Nonempty),
          c * (treeBlock rows h k).card := sum_le_sum fun k hk ↦ hf h k (mem_filter.mp hk).2
      _ ≤ ∑ k ∈ range (2 ^ (H - h)), c * (treeBlock rows h k).card :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
      _ = c * ∑ k ∈ range (2 ^ (H - h)), (treeBlock rows h k).card := (mul_sum _ _ _).symm
      _ ≤ c * rows.length := Nat.mul_le_mul_left _ (sum_card_treeBlock_le rows h _)
  calc _ ≤ ∑ h ∈ range (H + 1), c * rows.length := sum_le_sum fun h _ ↦ per h
    _ = c * (H + 1) * rows.length := by rw [sum_const, card_range, smul_eq_mul]; ring

end Tree

public theorem pairColumns_tree_sum_le {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (rows : List V) (H : ℕ) (R : Finset ℤ) (C : Finset V)
    (cell : ∀ s ∈ rows, ∀ s' ∈ rows, halfUnitCell (point s) = halfUnitCell (point s'))
    {n D : ℕ} (hD : 1 ≤ D) (hn : n ≤ D ^ 8) (hC : C.card ≤ n) :
    treeColumnSum (thresholdGraph point 1) M₁ M₂ rows H R C ≤
      6400 * (H + 1) * rows.length * D ^ 7 := by
  unfold treeColumnSum
  refine (tree_sum_le_of_node rows H (6400 * D ^ 7) _ fun h k hne ↦ ?_).trans
    (le_of_eq (by ring))
  obtain ⟨a, ha⟩ := hne
  have mem : ∀ s ∈ treeBlock rows h k, s ∈ rows := fun s hs ↦
    List.mem_toFinset.mp (treeBlock_subset rows h k hs)
  have near : ∀ s ∈ treeBlock rows h k, (thresholdGraph point 1).edist a s ≤ 1 := fun s hs ↦
    edist_le_one_of_halfUnitCell_eq point (cell a (mem a ha) s (mem s hs))
  calc _ ≤ 6400 * (treeBlock rows h k).card * D ^ 7 :=
        pairColumns_block_le point M₁ M₂ _ R C near hD hn hC ⟨a, ha⟩
    _ = 6400 * D ^ 7 * (treeBlock rows h k).card := by ring

section Dense

open BeyondImp036Partition BeyondImp035Partition

variable {n : ℕ}

@[expose] public def groupSites (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G) :
    Finset (Fin n) :=
  (L.piece p).filter fun s ↦ s ∉ L.bd ∧ L.grpOf s = g

public theorem mem_groupSites {L : StaticData74 n} {p : Fin L.count} {g : Fin L.G} {s : Fin n} :
    s ∈ groupSites L p g ↔ L.pieceOf s = p ∧ s ∉ L.bd ∧ L.grpOf s = g := by
  simp [groupSites, StaticData74.piece]

public theorem groupSites_cell {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {g : Fin L.G} {s s' : Fin n}
    (hs : s ∈ groupSites L p g) (hs' : s' ∈ groupSites L p g) :
    halfUnitCell (point s) = halfUnitCell (point s') :=
  ((hv.grp_spec s s').mp ((mem_groupSites.mp hs).2.2.trans (mem_groupSites.mp hs').2.2.symm)).2

public theorem groupSites_near {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}
    (hv : L.Valid point Δ) {p : Fin L.count} {g : Fin L.G} {a : Fin n}
    (ha : a ∈ groupSites L p g) :
    ∀ s ∈ groupSites L p g, (thresholdGraph point 1).edist a s ≤ 1 := fun _ hs ↦
  edist_le_one_of_halfUnitCell_eq point (groupSites_cell hv ha hs)

public theorem sum_card_groupSites_le (L : StaticData74 n) (Ps : Finset (Fin L.count))
    (Gs : Finset (Fin L.G)) : ∑ p ∈ Ps, ∑ g ∈ Gs, (groupSites L p g).card ≤ n := by
  classical
  rw [← sum_product' Ps Gs fun p g ↦ (groupSites L p g).card, ← card_biUnion]
  · exact (card_le_univ _).trans (by simp)
  · rintro ⟨p, g⟩ - ⟨p', g'⟩ - hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro v hv hv'
    rw [mem_groupSites] at hv hv'
    exact hne (Prod.ext (hv.1.symm.trans hv'.1) (hv.2.2.symm.trans hv'.2.2))

@[expose] public def RowsOk (L : StaticData74 n) (rows : Fin L.count → Fin L.G → List (Fin n)) :
    Prop :=
  ∀ p g, (rows p g).Nodup ∧ ∀ s ∈ rows p g, s ∈ groupSites L p g

@[expose] public def groupRows (L : StaticData74 n) (p : Fin L.count) (g : Fin L.G) :
    List (Fin n) :=
  (groupSites L p g).sort (· ≤ ·)

public theorem groupRows_ok (L : StaticData74 n) : RowsOk L (groupRows L) := fun _ _ ↦
  ⟨sort_nodup _ _, fun _ hs ↦ (mem_sort _).mp hs⟩

public theorem length_le_of_rowsOk {L : StaticData74 n}
    {rows : Fin L.count → Fin L.G → List (Fin n)} (hr : RowsOk L rows) (p : Fin L.count)
    (g : Fin L.G) : (rows p g).length ≤ (groupSites L p g).card := by
  rw [← List.toFinset_card_of_nodup (hr p g).1]
  exact card_le_card fun s hs ↦ (hr p g).2 s (List.mem_toFinset.mp hs)

@[expose] public noncomputable def denseTreeTotal (ctx : Section74Context n) (L : StaticData74 n)
    (D : ℕ) (rows : Fin L.count → Fin L.G → List (Fin n)) (H : ℕ) (R : Finset ℤ) : ℕ :=
  ∑ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
    treeColumnSum (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (rows p g) H R
      (pieceGround74 ctx L p)

public theorem denseTreeTotal_le (ctx : Section74Context n) {L : StaticData74 n} {Δ' : ℕ}
    (hv : L.Valid ctx.point Δ') {D : ℕ} (hD : 1 ≤ D) (hn : n ≤ D ^ 8)
    {rows : Fin L.count → Fin L.G → List (Fin n)} (hr : RowsOk L rows) (H : ℕ) (R : Finset ℤ) :
    denseTreeTotal ctx L D rows H R ≤ 6400 * ctx.σ * (H + 1) * n * D ^ 7 := by
  have node : ∀ (t : Fin ctx.σ) (p : Fin L.count) (g : Fin L.G),
      treeColumnSum (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (rows p g) H R
        (pieceGround74 ctx L p) ≤ 6400 * D ^ 7 * (H + 1) * (groupSites L p g).card := by
    intro t p g
    refine (pairColumns_tree_sum_le ctx.point _ _ (rows p g) H R _ (fun s hs s' hs' ↦
      groupSites_cell hv ((hr p g).2 s hs) ((hr p g).2 s' hs')) hD hn
      ((card_le_univ _).trans (by simp))).trans ?_
    calc 6400 * (H + 1) * (rows p g).length * D ^ 7
        = 6400 * D ^ 7 * (H + 1) * (rows p g).length := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (length_le_of_rowsOk hr p g)
  have perType : ∀ t : Fin ctx.σ, ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
      treeColumnSum (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t) (rows p g) H R
        (pieceGround74 ctx L p) ≤ 6400 * D ^ 7 * (H + 1) * n := by
    intro t
    calc _ ≤ ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
          6400 * D ^ 7 * (H + 1) * (groupSites L p g).card :=
          sum_le_sum fun p _ ↦ sum_le_sum fun g _ ↦ node t p g
      _ = 6400 * D ^ 7 * (H + 1) * ∑ p ∈ selected35 ctx L, ∑ g ∈ denseGroups L D,
          (groupSites L p g).card := by simp only [mul_sum]
      _ ≤ 6400 * D ^ 7 * (H + 1) * n :=
          Nat.mul_le_mul_left _ (sum_card_groupSites_le L _ _)
  unfold denseTreeTotal
  calc _ ≤ ∑ _t : Fin ctx.σ, 6400 * D ^ 7 * (H + 1) * n := sum_le_sum fun t _ ↦ perType t
    _ = 6400 * ctx.σ * (H + 1) * n * D ^ 7 := by
        rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

public theorem groupRows_fit {L : StaticData74 n} {rows : Fin L.count → Fin L.G → List (Fin n)}
    (hr : RowsOk L rows) (p : Fin L.count) (g : Fin L.G) :
    (rows p g).length ≤ 2 ^ Nat.clog 2 (n + 2) :=
  calc (rows p g).length ≤ (groupSites L p g).card := length_le_of_rowsOk hr p g
    _ ≤ n := (card_le_univ _).trans (by simp)
    _ ≤ n + 2 := Nat.le_add_right _ _
    _ ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _

public theorem denseTreeTotal_le_ell (ctx : Section74Context n) {L : StaticData74 n} {Δ' : ℕ}
    (hv : L.Valid ctx.point Δ') {D : ℕ} (hD : 1 ≤ D) (hn : n ≤ D ^ 8) (R : Finset ℤ) :
    (∀ p g, treeBlock (groupRows L p g) (Nat.clog 2 (n + 2)) 0 = groupSites L p g) ∧
    denseTreeTotal ctx L D (groupRows L) (Nat.clog 2 (n + 2)) R ≤
      6400 * ctx.σ * (Nat.clog 2 (n + 2) + 1) * n * D ^ 7 := by
  refine ⟨fun p g ↦ ?_, denseTreeTotal_le ctx hv hD hn (groupRows_ok L) _ R⟩
  rw [treeBlock_root _ (groupRows_fit (groupRows_ok L) p g)]
  ext s
  simp [groupRows]

end Dense

public theorem treeColumnSum_example_pos :
    2 ≤ treeColumnSum (thresholdGraph BeyondImp038VariableTick.linePoint 1) Set.univ ∅
      [(0 : Fin 3), 1] 1 {0, 3} {0} := by
  have root : treeBlock [(0 : Fin 3), 1] 1 0 = {0, 1} := by decide
  have h2 := pairColumns_example_two_le.2.2
  rw [← root] at h2
  unfold treeColumnSum
  refine h2.trans ?_
  rw [sum_range_succ, sum_range_succ, sum_range_zero]
  have mem : (0 : ℕ) ∈ (range (2 ^ (1 - 1))).filter
      (fun k ↦ (treeBlock [(0 : Fin 3), 1] 1 k).Nonempty) := by
    rw [mem_filter, root]
    exact ⟨by simp, ⟨0, by simp⟩⟩
  have := single_le_sum (f := fun k ↦ (pairColumns (thresholdGraph
    BeyondImp038VariableTick.linePoint 1) Set.univ ∅ (treeBlock [(0 : Fin 3), 1] 1 k) {0, 3}
    {0}).card) (fun _ _ ↦ Nat.zero_le _) mem
  omega

end BeyondImp038DenseTree

#print axioms BeyondImp038DenseTree.min_le_block
#print axioms BeyondImp038DenseTree.pairColumns_block_le
#print axioms BeyondImp038DenseTree.treeBlock_succ
#print axioms BeyondImp038DenseTree.treeBlock_root
#print axioms BeyondImp038DenseTree.sum_card_treeBlock_le
#print axioms BeyondImp038DenseTree.tree_sum_le_of_node
#print axioms BeyondImp038DenseTree.pairColumns_tree_sum_le
#print axioms BeyondImp038DenseTree.groupSites_cell
#print axioms BeyondImp038DenseTree.groupSites_near
#print axioms BeyondImp038DenseTree.sum_card_groupSites_le
#print axioms BeyondImp038DenseTree.groupRows_ok
#print axioms BeyondImp038DenseTree.denseTreeTotal_le
#print axioms BeyondImp038DenseTree.groupRows_fit
#print axioms BeyondImp038DenseTree.denseTreeTotal_le_ell
#print axioms BeyondImp038DenseTree.treeColumnSum_example_pos
