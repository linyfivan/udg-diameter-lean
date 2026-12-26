module

public import BeyondImp036PartitionAudit
public import BeyondImp033LsdAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Order

open Finset BaselineAudit BeyondImp033Order BeyondImp033Expect BeyondImp033Lsd
  BeyondImp036SparseVar BeyondImp036DenseVar BeyondImp036Sample BeyondImp036Partition
  BeyondImp036Anchor

section Lex

variable {α : Type*} [LinearOrder α]

public theorem cons_lt_cons_iff' {a b : α} {l m : List α} :
    a :: l < b :: m ↔ a < b ∨ a = b ∧ l < m := by
  constructor
  · intro h
    have h' : List.Lex (· < ·) (a :: l) (b :: m) := h
    cases h' with
    | cons h => exact Or.inr ⟨rfl, h⟩
    | rel h => exact Or.inl h
  · rintro (h | ⟨rfl, h⟩)
    · exact List.Lex.rel h
    · exact List.Lex.cons h

public theorem cons_le_cons_iff' {a b : α} {l m : List α} :
    a :: l ≤ b :: m ↔ a < b ∨ a = b ∧ l ≤ m := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, cons_lt_cons_iff', List.cons.injEq]
  constructor
  · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inl h2⟩
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩

public theorem map_filter_le_iff {R : Type*} (p : R → Bool) (F G : R → α) :
    ∀ (l : List R), (∀ s ∈ l, p s = false → F s = G s) →
      ((l.filter p).map F ≤ (l.filter p).map G ↔ l.map F ≤ l.map G)
  | [], _ => Iff.rfl
  | s :: l, h => by
    have ih := map_filter_le_iff p F G l fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
    cases hp : p s
    · have e := h s List.mem_cons_self hp
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.map_cons, e]
      rw [cons_le_cons_iff']
      simp only [lt_irrefl, false_or, true_and]
      exact ih
    · simp only [List.filter_cons, hp, ↓reduceIte, List.map_cons]
      rw [cons_le_cons_iff', cons_le_cons_iff', ih]

public theorem sampleKey_get {n : ℕ} (W : Fin n → Fin n → α) (l : List (Fin n)) (x : Fin n) :
    sampleKey W l.get x = l.map fun s => W s x := by
  unfold sampleKey
  rw [List.ofFn_comp' l.get (fun s => W s x), List.ofFn_get]

public theorem sampleKey_ofFn {n K : ℕ} (W : Fin n → Fin n → α) (u : Fin K → Fin n) (x : Fin n) :
    sampleKey W u x = (List.ofFn u).map fun s => W s x := by
  unfold sampleKey
  rw [List.ofFn_comp' u (fun s => W s x)]

public theorem sorted_prefix_of_sorted {n : ℕ} (W : Fin n → Fin n → α) (S pad : List (Fin n))
    {l : List (Fin n)}
    (h : l.Pairwise fun x y => sampleKey W (S ++ pad).get x ≤ sampleKey W (S ++ pad).get y) :
    l.Pairwise fun x y => S.map (fun s => W s x) ≤ S.map (fun s => W s y) := by
  refine h.imp fun hxy => ?_
  have := take_le_take_of_le hxy S.length
  rwa [sampleKey_get, sampleKey_get, List.map_append, List.map_append,
    List.take_left' (List.length_map _), List.take_left' (List.length_map _)] at this

end Lex

section Orders

variable {n : ℕ}

public theorem ordList_perm_finRange (π : Fin n ≃ Fin n) : (ordList π).Perm (List.finRange n) := by
  refine (List.perm_ext_iff_of_nodup (ordList_nodup π) (List.nodup_finRange n)).2 fun x => ?_
  simp only [ordList, List.mem_map, List.mem_finRange, true_and, iff_true]
  exact ⟨π x, by simp⟩

public theorem ordList_order33 (ctx : Section74Context n) (j : ℕ) (v : View33 ctx.σ) {K : ℕ}
    (w : Fin K → Fin n) : ordList (order33 ctx j v w) = orderList33 ctx j v w :=
  order33_listing ctx j v w

end Orders

section Sparse

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public def sparseSample36 {K : ℕ} (u : Fin K → Fin n) : List (Fin n) :=
  (List.ofFn u).filter fun s => decide (SparseCentre L D s)

public theorem mem_sparseSample36 {K : ℕ} (u : Fin K → Fin n) {s : Fin n} :
    s ∈ sparseSample36 L D u ↔ (∃ i, u i = s) ∧ SparseCentre L D s := by
  unfold sparseSample36
  rw [List.mem_filter, List.mem_ofFn, decide_eq_true_iff]

public theorem sparseSample36_length_le {K : ℕ} (u : Fin K → Fin n) :
    (sparseSample36 L D u).length ≤ K := by
  unfold sparseSample36
  exact (List.length_filter_le _ _).trans (by simp)

@[expose] public noncomputable def sparseOrd36 (t : Fin ctx.σ) (j : ℕ) {K : ℕ}
    (u : Fin K → Fin n) (pad : List (Fin n)) : Fin n ≃ Fin n :=
  order33 ctx j (.auxiliary t) (sparseSample36 L D u ++ pad).get

public theorem sparseOrd36_lsd (t : Fin ctx.σ) (j : ℕ) {K : ℕ} (u : Fin K → Fin n)
    (pad : List (Fin n)) :
    ordList (sparseOrd36 ctx L D t j u pad) =
      lsdFrom (symbol33 ctx j (.auxiliary t)) (sparseSample36 L D u ++ pad).get 0
        (List.finRange n) :=
  (lsdFrom_zero_order33 ctx j (.auxiliary t) _).2

public theorem sparseW_of_sparse (t : Fin ctx.σ) (j : ℕ) {s : Fin n} (hs : SparseCentre L D s)
    (x : Fin n) :
    sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D) s x =
      symbol33 ctx j (.auxiliary t) s x := by
  simp only [sparseW, sparseSymbol, hs, ↓reduceIte]
  rfl

public theorem sparseW_of_not_sparse (t : Fin ctx.σ) (j : ℕ) {s : Fin n}
    (hs : ¬ SparseCentre L D s) (x : Fin n) :
    sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D) s x =
      sym4 (false, false) := by
  simp only [sparseW, sparseSymbol, hs, ↓reduceIte]

public theorem sparse_key_filter (t : Fin ctx.σ) (j : ℕ) {K : ℕ} (u : Fin K → Fin n)
    (x y : Fin n) :
    (sparseSample36 L D u).map (fun s => symbol33 ctx j (.auxiliary t) s x) ≤
        (sparseSample36 L D u).map (fun s => symbol33 ctx j (.auxiliary t) s y) ↔
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y := by
  have e : ∀ z, (sparseSample36 L D u).map (fun s => symbol33 ctx j (.auxiliary t) s z) =
      (sparseSample36 L D u).map (fun s => sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t)
        (ctx.radius j) (SparseCentre L D) s z) := by
    intro z
    refine List.map_congr_left fun s hs => ?_
    exact (sparseW_of_sparse ctx L D t j ((mem_sparseSample36 L D u).1 hs).2 z).symm
  rw [e, e, sampleKey_ofFn, sampleKey_ofFn]
  refine map_filter_le_iff _ _ _ _ fun s _ hp => ?_
  have hs : ¬ SparseCentre L D s := by simpa using hp
  rw [sparseW_of_not_sparse ctx L D t j hs, sparseW_of_not_sparse ctx L D t j hs]

public theorem sparseOrd36_sorted (t : Fin ctx.σ) (j : ℕ) {K : ℕ} (u : Fin K → Fin n)
    (pad : List (Fin n)) :
    (ordList (sparseOrd36 ctx L D t j u pad)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y := by
  unfold sparseOrd36
  rw [ordList_order33]
  exact (sorted_prefix_of_sorted (symbol33 ctx j (.auxiliary t)) (sparseSample36 L D u) pad
    (orderList_sorted_key (symbol33 ctx j (.auxiliary t)) _)).imp fun h =>
      (sparse_key_filter ctx L D t j u _ _).1 h

end Sparse

section Dense

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)

@[expose] public noncomputable def denseSample36 (I : Finset (Fin n)) (h : I.Nonempty) {K : ℕ}
    (u : Fin K → Fin n) (k : ℕ) : List (Fin n) :=
  ((List.ofFn u).take k).map fun v => denseMem L I (modMap (card_pos.2 h) v)

public theorem denseSample36_length (I : Finset (Fin n)) (h : I.Nonempty) {K : ℕ}
    (u : Fin K → Fin n) (k : ℕ) : (denseSample36 L I h u k).length = min k K := by
  simp [denseSample36]

public theorem denseSample36_getElem (I : Finset (Fin n)) (h : I.Nonempty) {K : ℕ}
    (u : Fin K → Fin n) (k : ℕ) (i : ℕ) (hi : i < (denseSample36 L I h u k).length) :
    (denseSample36 L I h u k)[i] =
      denseMem L I ⟨(u ⟨i, by rw [denseSample36_length] at hi; omega⟩).val % I.card,
        Nat.mod_lt _ (card_pos.2 h)⟩ := by
  simp [denseSample36, modMap]

public theorem mem_denseSample36 (I : Finset (Fin n)) (h : I.Nonempty) {K : ℕ}
    (u : Fin K → Fin n) (k : ℕ) {s : Fin n} (hs : s ∈ denseSample36 L I h u k) : s ∈ I := by
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hs
  exact denseMem_mem L I _

@[expose] public noncomputable def denseOrd36 (t : Fin ctx.σ) (j : ℕ) (I : Finset (Fin n))
    (k : ℕ) {K : ℕ} (u : Fin K → Fin n) (pad : List (Fin n)) : Fin n ≃ Fin n :=
  if h : I.Nonempty then order33 ctx j (.auxiliary t) (denseSample36 L I h u k ++ pad).get
  else Equiv.refl _

public theorem denseOrd36_lsd (t : Fin ctx.σ) (j : ℕ) (I : Finset (Fin n)) (h : I.Nonempty)
    (k : ℕ) {K : ℕ} (u : Fin K → Fin n) (pad : List (Fin n)) :
    ordList (denseOrd36 ctx L t j I k u pad) =
      lsdFrom (symbol33 ctx j (.auxiliary t)) (denseSample36 L I h u k ++ pad).get 0
        (List.finRange n) := by
  unfold denseOrd36
  rw [dite_eq_left h]
  exact (lsdFrom_zero_order33 ctx j (.auxiliary t) _).2

public theorem dense_key_eq (t : Fin ctx.σ) (j : ℕ) (I : Finset (Fin n)) (h : I.Nonempty)
    (k : ℕ) {K : ℕ} (u : Fin K → Fin n) (x : Fin n) :
    (denseSample36 L I h u k).map (fun s => symbol33 ctx j (.auxiliary t) s x) =
      prefixWord (memberMatrix (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
        (ctx.radius j) (denseMem L I)) (fun i => modMap (card_pos.2 h) (u i)) k x := by
  unfold prefixWord sampleKey denseSample36
  rw [List.ofFn_comp' u (fun v => memberMatrix (thresholdGraph ctx.point 1) (auxM₁ ctx t)
    (auxM₂ ctx t) (ctx.radius j) (denseMem L I) (modMap (card_pos.2 h) v) x), ← List.map_take,
    List.map_map]
  rfl

public theorem denseOrd36_sorted (t : Fin ctx.σ) (j : ℕ) (I : Finset (Fin n)) (h : I.Nonempty)
    (k : ℕ) {K : ℕ} (u : Fin K → Fin n) (pad : List (Fin n)) :
    ((ordList (denseOrd36 ctx L t j I k u pad)).map
      (prefixWord (memberMatrix (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
        (ctx.radius j) (denseMem L I)) (fun i => modMap (card_pos.2 h) (u i)) k)).Pairwise
      (· ≤ ·) := by
  unfold denseOrd36
  rw [dite_eq_left h, ordList_order33, List.pairwise_map]
  refine (sorted_prefix_of_sorted (symbol33 ctx j (.auxiliary t)) (denseSample36 L I h u k) pad
    (orderList_sorted_key (symbol33 ctx j (.auxiliary t)) _)).imp fun hxy => ?_
  rwa [dense_key_eq, dense_key_eq] at hxy

end Dense

section Pi

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public noncomputable abbrev denseMembers36 (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (j : ℕ) (g : Fin L.G) : Fin (denseSet ctx L D j (t.val + 1) (Ps j) g).card → Fin n :=
  denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)

@[expose] public noncomputable def pi36 (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) :
    ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n
  | j, none, u => sparseOrd36 ctx L D t j u (padS j u)
  | j, some g, u => denseOrd36 ctx L t j (denseSet ctx L D j (t.val + 1) (Ps j) g) D u (padD j g u)

public theorem pi36_nodup (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) (j : ℕ) (b : Option (Fin L.G))
    (u : Fin (D ^ 2) → Fin n) :
    (ordList (pi36 ctx L D t Ps padS padD j b u)).Nodup ∧
      (ordList (pi36 ctx L D t Ps padS padD j b u)).Perm (List.finRange n) :=
  ⟨ordList_nodup _, ordList_perm_finRange _⟩

public theorem pi36_hsp (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) (j : ℕ)
    (u : Fin (D ^ 2) → Fin n) :
    (ordList (pi36 ctx L D t Ps padS padD j none u)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y :=
  sparseOrd36_sorted ctx L D t j u (padS j u)

public theorem pi36_hde (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) (j : ℕ) (g : Fin L.G)
    (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n) :
    ((ordList (pi36 ctx L D t Ps padS padD j (some g) u)).map
      (prefixWord (memberMatrix (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
        (ctx.radius j) (denseMembers36 ctx L D t Ps j g))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·) :=
  denseOrd36_sorted ctx L t j _ h D u (padD j g u)

public theorem hRuns_uavg_le_D_pi36 (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    (t : Fin ctx.σ) (Js : Finset ℕ) (hJs : Js.card ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) :
    ((n : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j)
          (fun b => pi36 ctx L D t Ps padS padD j b u) : ℝ)) ≤
      ((n : ℝ) + 2) ^ 8 * ((288 * (anchorConst 81 : ℝ) + 115236) * n * (D : ℝ) ^ 9 +
        528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) + 36 * D * (n : ℝ) ^ 3 :=
  hRuns_uavg_le_D ctx L D hn hD hval t Js hJs Ps (pi36 ctx L D t Ps padS padD)
    (fun j _ u => pi36_hsp ctx L D t Ps padS padD j u)
    (fun j _ g h u => pi36_hde ctx L D t Ps padS padD j g h u)

public theorem hRuns_uavg_le_types_pi36 (hn : 0 < n) (hD : 0 < D)
    (hval : L.Valid ctx.point ctx.Δ) (Js : Finset ℕ) (hJs : Js.card ≤ 5 * D + 1)
    (Ps : ℕ → Finset (Fin L.count))
    (padS : Fin ctx.σ → ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : Fin ctx.σ → ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) :
    ((n : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ t : Fin ctx.σ, ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j)
          (fun b => pi36 ctx L D t Ps (padS t) (padD t) j b u) : ℝ)) ≤
      ctx.σ * (((n : ℝ) + 2) ^ 8 * ((288 * (anchorConst 81 : ℝ) + 115236) * n * (D : ℝ) ^ 9 +
        528 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) + 36 * D * (n : ℝ) ^ 3) :=
  hRuns_uavg_le_types ctx L D hn hD hval Js hJs Ps
    (fun t => pi36 ctx L D t Ps (padS t) (padD t))
    (fun t j _ u => pi36_hsp ctx L D t Ps (padS t) (padD t) j u)
    (fun t j _ g h u => pi36_hde ctx L D t Ps (padS t) (padD t) j g h u)

end Pi

section Enum

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def denseEnum36 (j τ : ℕ) (p : Fin L.count) : List (Fin L.G) :=
  (List.finRange L.G).filter fun g =>
    decide (DenseGrp L D g ∧ (hBatch ctx L D j τ p (some g)).Nonempty)

public theorem mem_denseEnum36 (j τ : ℕ) (p : Fin L.count) (g : Fin L.G) :
    g ∈ denseEnum36 ctx L D j τ p ↔ (hBatch ctx L D j τ p (some g)).Nonempty := by
  unfold denseEnum36
  rw [List.mem_filter, decide_eq_true_iff]
  simp only [List.mem_finRange, true_and, and_iff_right_iff_imp]
  rintro ⟨v, hv⟩
  exact ((mem_hBatch_some ctx L D j τ p).1 hv).2.1

public theorem denseEnum36_nodup (j τ : ℕ) (p : Fin L.count) :
    (denseEnum36 ctx L D j τ p).Nodup :=
  (List.nodup_finRange _).filter _

public theorem denseEnum36_card_bounds (j τ : ℕ) (p : Fin L.count) {g : Fin L.G}
    (hg : g ∈ denseEnum36 ctx L D j τ p) :
    1 ≤ (hBatch ctx L D j τ p (some g)).card ∧ (hBatch ctx L D j τ p (some g)).card ≤ n := by
  refine ⟨card_pos.2 ((mem_denseEnum36 ctx L D j τ p g).1 hg), ?_⟩
  exact (card_le_univ _).trans (by simp)

public theorem length_denseEnum36 (j τ : ℕ) (p : Fin L.count) :
    (denseEnum36 ctx L D j τ p).length =
      ((denseGroups L D).filter fun g ↦ (hBatch ctx L D j τ p (some g)).Nonempty).card := by
  rw [← List.toFinset_card_of_nodup (denseEnum36_nodup ctx L D j τ p)]
  congr 1
  ext g
  rw [List.mem_toFinset, mem_denseEnum36, mem_filter]
  simp only [denseGroups, mem_filter, mem_univ, true_and, iff_and_self]
  rintro ⟨v, hv⟩
  exact ((mem_hBatch_some ctx L D j τ p).1 hv).2.1

public theorem sum_length_denseEnum36_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hval : L.Valid point Δ)
    (j τ : ℕ) (Ps : Finset (Fin L.count)) :
    ∑ p ∈ Ps, (denseEnum36 ctx L D j τ p).length ≤ (denseGroups L D).card := by
  simp only [length_denseEnum36]
  exact sum_card_denseBatches_le ctx L D j τ hval Ps

public theorem sum_length_denseEnum36_lt {point : Fin n → ℝ × ℝ} {Δ : ℕ} (hval : L.Valid point Δ)
    (hD : 0 < D) (j τ : ℕ) (Ps : Finset (Fin L.count)) :
    ∑ p ∈ Ps, (denseEnum36 ctx L D j τ p).length < D ^ 2 :=
  (sum_length_denseEnum36_le ctx L D hval j τ Ps).trans_lt (card_denseGroups_lt L hD)

public theorem denseSet_eq_of_mem_denseEnum36 {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (hval : L.Valid point Δ) (j τ : ℕ) {Ps : Finset (Fin L.count)} {p : Fin L.count} (hp : p ∈ Ps)
    {g : Fin L.G} (hg : g ∈ denseEnum36 ctx L D j τ p) :
    denseSet ctx L D j τ Ps g = hBatch ctx L D j τ p (some g) := by
  obtain ⟨v, hv⟩ := (mem_denseEnum36 ctx L D j τ p g).1 hg
  exact denseSet_eq_hBatch ctx L D hval j τ hp hv

public theorem exists_mem_denseEnum36_of_nonempty (j τ : ℕ) (Ps : Finset (Fin L.count))
    {g : Fin L.G} (h : (denseSet ctx L D j τ Ps g).Nonempty) :
    ∃ p ∈ Ps, g ∈ denseEnum36 ctx L D j τ p := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨hA, hb⟩ := mem_filter.1 hv
  obtain ⟨p, hp, hvp⟩ := mem_biUnion.1 hA
  exact ⟨p, hp, (mem_denseEnum36 ctx L D j τ p g).2 ⟨v, (mem_hBatch ctx L D j τ p).2 ⟨hvp, hb⟩⟩⟩

public theorem pi36_some_of_empty (t : Fin ctx.σ) (Ps : ℕ → Finset (Fin L.count))
    (padS : ℕ → (Fin (D ^ 2) → Fin n) → List (Fin n))
    (padD : ℕ → Fin L.G → (Fin (D ^ 2) → Fin n) → List (Fin n)) (j : ℕ) (g : Fin L.G)
    (h : ¬ (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n) :
    pi36 ctx L D t Ps padS padD j (some g) u = Equiv.refl _ := by
  simp only [pi36, denseOrd36, dite_eq_right h]

end Enum

end BeyondImp036Order

#print axioms BeyondImp036Order.cons_lt_cons_iff'
#print axioms BeyondImp036Order.cons_le_cons_iff'
#print axioms BeyondImp036Order.map_filter_le_iff
#print axioms BeyondImp036Order.sampleKey_get
#print axioms BeyondImp036Order.sampleKey_ofFn
#print axioms BeyondImp036Order.sorted_prefix_of_sorted
#print axioms BeyondImp036Order.ordList_perm_finRange
#print axioms BeyondImp036Order.ordList_order33
#print axioms BeyondImp036Order.mem_sparseSample36
#print axioms BeyondImp036Order.sparseSample36_length_le
#print axioms BeyondImp036Order.sparseOrd36_lsd
#print axioms BeyondImp036Order.sparseW_of_sparse
#print axioms BeyondImp036Order.sparseW_of_not_sparse
#print axioms BeyondImp036Order.sparse_key_filter
#print axioms BeyondImp036Order.sparseOrd36_sorted
#print axioms BeyondImp036Order.denseSample36_length
#print axioms BeyondImp036Order.denseSample36_getElem
#print axioms BeyondImp036Order.mem_denseSample36
#print axioms BeyondImp036Order.denseOrd36_lsd
#print axioms BeyondImp036Order.dense_key_eq
#print axioms BeyondImp036Order.denseOrd36_sorted
#print axioms BeyondImp036Order.pi36_nodup
#print axioms BeyondImp036Order.pi36_hsp
#print axioms BeyondImp036Order.pi36_hde
#print axioms BeyondImp036Order.hRuns_uavg_le_D_pi36
#print axioms BeyondImp036Order.hRuns_uavg_le_types_pi36
#print axioms BeyondImp036Order.mem_denseEnum36
#print axioms BeyondImp036Order.denseEnum36_nodup
#print axioms BeyondImp036Order.denseEnum36_card_bounds
#print axioms BeyondImp036Order.length_denseEnum36
#print axioms BeyondImp036Order.sum_length_denseEnum36_le
#print axioms BeyondImp036Order.sum_length_denseEnum36_lt
#print axioms BeyondImp036Order.denseSet_eq_of_mem_denseEnum36
#print axioms BeyondImp036Order.exists_mem_denseEnum36_of_nonempty
#print axioms BeyondImp036Order.pi36_some_of_empty
