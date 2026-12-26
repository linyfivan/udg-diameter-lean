module

public import BeyondImp036DenseAudit
public import BeyondImp036SampleAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036DenseVar

open Finset BaselineAudit BeyondImp033D BeyondImp033S4 BeyondImp033Order BeyondImp033Expect
  BeyondImp036Dense BeyondImp036Sample

section Split

variable {R X α : Type*} [Fintype R] [Fintype X] [DecidableEq X] [LinearOrder α]

@[expose] public def diffPart (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ) (x y : X) : ℝ :=
  if prefixWord W v k x = prefixWord W v k y then 0 else (colDist W x y : ℝ)

@[expose] public noncomputable def smallPart (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (τ : ℝ) (x y : X) : ℝ :=
  if prefixWord W v k x = prefixWord W v k y ∧ (colDist W x y : ℝ) ≤ τ then
    (colDist W x y : ℝ) else 0

@[expose] public noncomputable def bigPart (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (τ : ℝ) (x y : X) : ℝ :=
  if prefixWord W v k x = prefixWord W v k y ∧ τ < (colDist W x y : ℝ) then
    (colDist W x y : ℝ) else 0

public theorem colDist_eq_split (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ) (τ : ℝ)
    (x y : X) :
    (colDist W x y : ℝ) = diffPart W v k x y + smallPart W v k τ x y + bigPart W v k τ x y := by
  unfold diffPart smallPart bigPart
  by_cases he : prefixWord W v k x = prefixWord W v k y
  · rw [ite_eq_left_of_eq_true _ _ (eq_true he)]
    by_cases ht : (colDist W x y : ℝ) ≤ τ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨he, ht⟩),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => absurd h.2 (not_lt.2 ht)))]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.2)),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨he, lt_of_not_ge ht⟩)]
      ring
  · rw [ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false (fun h => he h.1)),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => he h.1))]
    ring

public theorem variation_eq_split (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ) (τ : ℝ)
    (l : List X) :
    variation W l =
      adjSum (diffPart W v k) l + adjSum (smallPart W v k τ) l + adjSum (bigPart W v k τ) l := by
  have e : (fun x y => (colDist W x y : ℝ)) =
      fun x y => diffPart W v k x y + smallPart W v k τ x y + bigPart W v k τ x y := by
    funext x y
    exact colDist_eq_split W v k τ x y
  unfold variation
  rw [e]
  simp only [adjSum_add]

public theorem diffPart_le (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ) (x y : X) :
    diffPart W v k x y ≤ Fintype.card R * chg W v k x y := by
  unfold diffPart chg
  have hd : (colDist W x y : ℝ) ≤ Fintype.card R := by exact_mod_cast colDist_le W x y
  split_ifs <;> linarith

public theorem adjSum_chg_add_one_le (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (C : Finset X) (l : List X) (hne : l ≠ []) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord W v k)).Pairwise (· ≤ ·)) :
    adjSum (chg W v k) l + 1 ≤ ((C.image (prefixWord W v k)).card : ℝ) := by
  have h := adjSum_changes_add_one_le (prefixWord W v k) l hne hs
  have h2 : (l.map (prefixWord W v k)).toFinset.card ≤ (C.image (prefixWord W v k)).card := by
    refine card_le_card fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
    exact mem_image_of_mem _ (hC x hx)
  have h2' : ((l.map (prefixWord W v k)).toFinset.card : ℝ) ≤
      (C.image (prefixWord W v k)).card := by exact_mod_cast h2
  exact h.trans h2'

public theorem adjSum_chg_le (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (C : Finset X) (l : List X) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord W v k)).Pairwise (· ≤ ·)) :
    adjSum (chg W v k) l ≤ ((C.image (prefixWord W v k)).card : ℝ) := by
  rcases eq_or_ne l [] with rfl | hne
  · simp
  · have := adjSum_chg_add_one_le W v k C l hne hC hs
    linarith

public theorem adjSum_diffPart_le (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (C : Finset X) (l : List X) (hne : l ≠ []) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord W v k)).Pairwise (· ≤ ·)) :
    adjSum (diffPart W v k) l ≤
      (Fintype.card R : ℝ) * (((C.image (prefixWord W v k)).card : ℝ) - 1) := by
  have h1 := adjSum_mono (diffPart_le W v k) l
  rw [adjSum_mul_left] at h1
  have h2 := adjSum_chg_add_one_le W v k C l hne hC hs
  have hR : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left (show adjSum (chg W v k) l ≤
    ((C.image (prefixWord W v k)).card : ℝ) - 1 by linarith) hR
  linarith

public theorem adjSum_diffPart_le' (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (C : Finset X) (l : List X) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord W v k)).Pairwise (· ≤ ·)) :
    adjSum (diffPart W v k) l ≤
      (Fintype.card R : ℝ) * ((C.image (prefixWord W v k)).card : ℝ) := by
  have h1 := adjSum_mono (diffPart_le W v k) l
  rw [adjSum_mul_left] at h1
  have h2 := adjSum_chg_le W v k C l hC hs
  have hR : (0 : ℝ) ≤ Fintype.card R := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h2 hR
  linarith

public theorem adjSum_bigPart_le (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ) (τ : ℝ)
    (l : List X) (hl : l.Nodup) :
    adjSum (bigPart W v k τ) l ≤ badMass W v τ k :=
  adjSum_le_sum_pairs (fun x y => by unfold bigPart; split_ifs <;> positivity) l hl

public theorem card_image_le_prefixCount (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    (C : Finset X) : (C.image (prefixWord W v k)).card ≤ prefixCount W v k :=
  card_le_card (image_subset_image (subset_univ C))

end Split

section Member

variable {V : Type*}

@[expose] public noncomputable def memberMatrix (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    {m : ℕ} (mem : Fin m → V) (i : Fin m) (x : V) : Fin 4 :=
  sym4 (pairSymbol G M₁ M₂ r (mem i) x)

@[expose] public def GroupHyp (G : SimpleGraph V) (M₁ M₂ : Set V) (a : V) {m : ℕ}
    (mem : Fin m → V) : Prop :=
  ∀ i, G.edist a (mem i) ≤ 1 ∧ Live G M₁ (mem i) ∧ Live G M₂ (mem i)

variable [Fintype V] [DecidableEq V]

public theorem colDist_eq_zero_of_inactive (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V)
    {m : ℕ} (mem : Fin m → V) (hS : GroupHyp G M₁ M₂ a mem) {K k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ K) (v : Fin K → Fin m) {x y : V}
    (hx : x ∉ activeShell G a r) (hy : y ∉ activeShell G a r)
    (hkey : prefixWord (memberMatrix G M₁ M₂ r mem) v k x =
      prefixWord (memberMatrix G M₁ M₂ r mem) v k y) :
    colDist (memberMatrix G M₁ M₂ r mem) x y = 0 := by
  have h0 := (prefixWord_eq_iff _ hk v x y).1 hkey ⟨0, by omega⟩ hk0
  have h1 : pairSymbol G M₁ M₂ r (mem (v ⟨0, by omega⟩)) x =
      pairSymbol G M₁ M₂ r (mem (v ⟨0, by omega⟩)) y := sym4_injective h0
  have hS' : ∀ s ∈ Set.range mem, G.edist a s ≤ 1 ∧ Live G M₁ s ∧ Live G M₂ s := by
    rintro _ ⟨i, rfl⟩
    exact hS i
  have hall := dense_inactive_pair_constant_of_agree G M₁ M₂ r a (Set.range mem) hS' hx hy
    ⟨_, rfl⟩ h1
  rw [colDist, card_eq_zero, filter_eq_empty_iff]
  intro i _ hne
  exact hne (congrArg sym4 (hall (mem i) ⟨i, rfl⟩))

open Classical in

public theorem adjSum_smallPart_le (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V)
    {m : ℕ} (mem : Fin m → V) (hS : GroupHyp G M₁ M₂ a mem) {K k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ K) (v : Fin K → Fin m) (C : Finset V) (l : List V) (hl : l.Nodup)
    (hC : ∀ x ∈ l, x ∈ C) {τ : ℝ} (hτ : 0 ≤ τ) :
    adjSum (smallPart (memberMatrix G M₁ M₂ r mem) v k τ) l ≤
      2 * ((C.filter fun x => x ∈ activeShell G a r).card : ℝ) * τ := by
  refine adjSum_le_two_mul_card_mul _ hτ ?_ l hl _ ?_
  · intro x y
    unfold smallPart
    split_ifs with h
    · exact h.2
    · exact hτ
  · rintro ⟨x, y⟩ hp hne
    have hp1 : x ∈ l := (List.of_mem_zip hp).1
    have hp2 : y ∈ l := List.mem_of_mem_tail (List.of_mem_zip hp).2
    simp only at hne ⊢
    unfold smallPart at hne
    split_ifs at hne with h
    · have hpos : colDist (memberMatrix G M₁ M₂ r mem) x y ≠ 0 := by
        intro h0
        apply hne
        rw [h0]
        simp
      by_contra hno
      rw [not_or] at hno
      apply hpos
      refine colDist_eq_zero_of_inactive G M₁ M₂ r a mem hS hk0 hk v ?_ ?_ h.1
      · intro hx
        exact hno.1 (mem_filter.2 ⟨hC _ hp1, hx⟩)
      · intro hy
        exact hno.2 (mem_filter.2 ⟨hC _ hp2, hy⟩)
    · exact absurd rfl hne

open Classical in

public theorem dense_variation_pointwise (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V)
    {m : ℕ} (mem : Fin m → V) (hS : GroupHyp G M₁ M₂ a mem) {K k : ℕ} (hk0 : 0 < k)
    (hk : k ≤ K) (v : Fin K → Fin m) (C : Finset V) (l : List V) (hl : l.Nodup)
    (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord (memberMatrix G M₁ M₂ r mem) v k)).Pairwise (· ≤ ·))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    variation (memberMatrix G M₁ M₂ r mem) l ≤
      m * ((C.image (prefixWord (memberMatrix G M₁ M₂ r mem) v k)).card : ℝ) +
        2 * ((C.filter fun x => x ∈ activeShell G a r).card : ℝ) * τ +
        badMass (memberMatrix G M₁ M₂ r mem) v τ k := by
  rw [variation_eq_split _ v k τ l]
  have h1 := adjSum_diffPart_le' (memberMatrix G M₁ M₂ r mem) v k C l hC hs
  rw [Fintype.card_fin] at h1
  have h2 := adjSum_smallPart_le G M₁ M₂ r a mem hS hk0 hk v C l hl hC hτ
  have h3 := adjSum_bigPart_le (memberMatrix G M₁ M₂ r mem) v k τ l hl
  linarith

public theorem memberMatrix_prefixCount_le (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    {m : ℕ} (mem : Fin m → V) {K k : ℕ} (v : Fin K → Fin m) (hk : k ≤ K) :
    prefixCount (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) v k ≤ 25 * (k + 1) ^ 8 := by
  classical
  set G := thresholdGraph point 1 with hG
  have e : prefixCount (memberMatrix G M₁ M₂ r mem) v k =
      (univ.image fun x => Fin.take k hk fun i => pairSymbol G M₁ M₂ r (mem (v i)) x).card :=
    prefixCount_encode (fun s x => pairSymbol G M₁ M₂ r (mem s) x) sym4 sym4_injective v hk
  rw [e]
  let c : Fin k → V := fun i => mem (v (Fin.castLE hk i))
  let mb : Set V → Fin k → V → Bool := fun M i x => decide (x ∈ signedTypedBall G M r (c i))
  let F : Finset (Fin k) × Finset (Fin k) → (Fin k → Bool × Bool) := fun p i =>
    if Live G M₁ (c i) ∧ Live G M₂ (c i) then (decide (i ∈ p.1), decide (i ∈ p.2))
    else (false, false)
  have hfac : ∀ x, (Fin.take k hk fun i => pairSymbol G M₁ M₂ r (mem (v i)) x) =
      F (univ.filter (fun i => mb M₁ i x = true), univ.filter (fun i => mb M₂ i x = true)) := by
    intro x
    funext i
    simp only [Fin.take_apply, F, mb, pairSymbol, auxWord, mem_filter, mem_univ, true_and,
      decide_eq_true_eq]
    by_cases h : Live G M₁ (c i) ∧ Live G M₂ (c i)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
  have hsub : (univ.image fun x => Fin.take k hk fun i => pairSymbol G M₁ M₂ r (mem (v i)) x) ⊆
      ((dualTraces univ univ (mb M₁)) ×ˢ (dualTraces univ univ (mb M₂))).image F := by
    intro w hw
    obtain ⟨x, -, rfl⟩ := mem_image.1 hw
    rw [hfac x]
    exact mem_image_of_mem F (mem_product.2
      ⟨mem_image_of_mem _ (mem_univ x), mem_image_of_mem _ (mem_univ x)⟩)
  have hcomp : ∀ M : Set V, (dualTraces univ univ (mb M)).card ≤ 5 * (k + 1) ^ 4 := by
    intro M
    by_cases hr : 0 < r
    · have h := BeyondAudit.dualTraces_card_le_reindex_bound (univ : Finset V)
        (univ : Finset (Fin k)) (mb M) (fun i => (Sum.inr (c i) : V ⊕ V))
        (BeyondAudit.mixedBit G M (r - 1).toNat) ?_
        (BeyondAudit.mixed_dualTraceBound point M _ univ)
      · simpa using h
      · intro i _ x _
        apply Bool.eq_iff_iff.mpr
        rw [BeyondAudit.mixedBit_inr_iff G M hr]
        simp [mb]
    · refine (BeyondAudit.dualTraces_card_le_one_of_false univ univ _ ?_).trans ?_
      · intro i _ x _
        simp [mb, signedTypedBall, hr]
      · have : 1 ≤ (k + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega
  calc (univ.image fun x => Fin.take k hk fun i => pairSymbol G M₁ M₂ r (mem (v i)) x).card
      ≤ (((dualTraces univ univ (mb M₁)) ×ˢ (dualTraces univ univ (mb M₂))).image F).card :=
        card_le_card hsub
    _ ≤ ((dualTraces univ univ (mb M₁)) ×ˢ (dualTraces univ univ (mb M₂))).card := card_image_le
    _ = (dualTraces univ univ (mb M₁)).card * (dualTraces univ univ (mb M₂)).card :=
        card_product _ _
    _ ≤ (5 * (k + 1) ^ 4) * (5 * (k + 1) ^ 4) := Nat.mul_le_mul (hcomp M₁) (hcomp M₂)
    _ = 25 * (k + 1) ^ 8 := by ring

public theorem dense_diffKey_le (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ) {m : ℕ}
    (mem : Fin m → V) {K k : ℕ} (v : Fin K → Fin m) (hk : k ≤ K) (C : Finset V) (l : List V)
    (hne : l ≠ []) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) v k)).Pairwise
      (· ≤ ·)) :
    adjSum (diffPart (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) v k) l ≤
      m * (25 * ((k : ℝ) + 1) ^ 8 - 1) := by
  have h1 := adjSum_diffPart_le _ v k C l hne hC hs
  rw [Fintype.card_fin] at h1
  have h2 := (card_image_le_prefixCount (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) v k
    C).trans (memberMatrix_prefixCount_le point M₁ M₂ r mem v hk)
  have h2' : ((C.image (prefixWord (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) v k)).card
      : ℝ) ≤ 25 * ((k : ℝ) + 1) ^ 8 := by exact_mod_cast h2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left (sub_le_sub_right h2' 1) hm
  linarith

public theorem tauMod_nonneg (m L k : ℕ) : 0 ≤ tauMod m L k := by
  unfold tauMod
  have : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  positivity

open Classical in

public theorem dense_uavg_variation_le {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V) (mem : Fin m → V)
    (hS : GroupHyp G M₁ M₂ a mem) {K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K) (C : Finset V)
    (ord : (Fin K → Fin N) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hC : ∀ u, ∀ x ∈ ord u, x ∈ C)
    (hs : ∀ u, ((ord u).map (prefixWord (memberMatrix G M₁ M₂ r mem)
      (fun i => modMap hm (u i)) k)).Pairwise (· ≤ ·))
    (Q : ℝ) (hQ : ∀ u : Fin K → Fin N, ((C.image (prefixWord (memberMatrix G M₁ M₂ r mem)
      (fun i => modMap hm (u i)) k)).card : ℝ) ≤ Q)
    (L : ℕ) :
    ((L : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix G M₁ M₂ r mem) (ord u)) ≤
      ((L : ℝ) + 2) ^ 8 * (m * Q +
        2 * ((C.filter fun x => x ∈ activeShell G a r).card : ℝ) * tauMod m L k) +
        (Fintype.card V : ℝ) ^ 2 * m := by
  set W := memberMatrix G M₁ M₂ r mem with hW
  set A : ℝ := m * Q + 2 * ((C.filter fun x => x ∈ activeShell G a r).card : ℝ) *
    tauMod m L k with hA
  have hτ := tauMod_nonneg m L k
  have hpt : ∀ u : Fin K → Fin N, variation W (ord u) ≤
      A + badMass W (fun i => modMap hm (u i)) (tauMod m L k) k := by
    intro u
    have h := dense_variation_pointwise G M₁ M₂ r a mem hS hk0 hk (fun i => modMap hm (u i)) C
      (ord u) (hnd u) (hC u) (hs u) hτ
    have := mul_le_mul_of_nonneg_left (hQ u) (Nat.cast_nonneg m)
    linarith
  have : Nonempty (Fin K → Fin N) := ⟨fun _ => ⟨0, by omega⟩⟩
  have havg := ImproveAudit.uavg_mono hpt
  rw [ImproveAudit.uavg_add, ImproveAudit.uavg_const] at havg
  have hb := bad_mod hm hmN W L hk0 hk
  have hP : (0 : ℝ) ≤ ((L : ℝ) + 2) ^ 8 := by positivity
  have h2 := mul_le_mul_of_nonneg_left havg hP
  rw [mul_add] at h2
  linarith

open Classical in

public theorem dense_uavg_variation_le_threshold {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ) (a : V) (mem : Fin m → V)
    (hS : GroupHyp (thresholdGraph point 1) M₁ M₂ a mem) {K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K)
    (C : Finset V) (ord : (Fin K → Fin N) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hC : ∀ u, ∀ x ∈ ord u, x ∈ C)
    (hs : ∀ u, ((ord u).map (prefixWord (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem)
      (fun i => modMap hm (u i)) k)).Pairwise (· ≤ ·))
    (L : ℕ) :
    ((L : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) (ord u)) ≤
      ((L : ℝ) + 2) ^ 8 * (m * (25 * ((k : ℝ) + 1) ^ 8) +
        2 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
          tauMod m L k) +
        (Fintype.card V : ℝ) ^ 2 * m := by
  refine dense_uavg_variation_le hm hmN _ M₁ M₂ r a mem hS hk0 hk C ord hnd hC hs _ ?_ L
  intro u
  have h := (card_image_le_prefixCount _ (fun i => modMap hm (u i)) k C).trans
    (memberMatrix_prefixCount_le point M₁ M₂ r mem (fun i => modMap hm (u i)) hk)
  exact_mod_cast h

public structure DenseBatch (G : SimpleGraph V) (M₁ M₂ : Set V) (a : V) (r : ℤ) (N K k : ℕ)
    (C : Finset V) where

  m : ℕ
  pos : 0 < m
  le : m ≤ N

  mem : Fin m → V
  hyp : GroupHyp G M₁ M₂ a mem

  ord : (Fin K → Fin N) → List V
  nodup : ∀ u, (ord u).Nodup
  sub : ∀ u, ∀ x ∈ ord u, x ∈ C
  sorted : ∀ u, ((ord u).map (prefixWord (memberMatrix G M₁ M₂ r mem)
    (fun i => modMap pos (u i)) k)).Pairwise (· ≤ ·)

public theorem sum_fiber_mul {β ι : Type*} [DecidableEq ι] (batches : Finset β)
    (groups : Finset ι) (grp : β → ι) (hgrp : ∀ b ∈ batches, grp b ∈ groups) (f : ι → ℝ)
    (h : β → ℝ) :
    ∑ b ∈ batches, f (grp b) * h b =
      ∑ g ∈ groups, f g * ∑ b ∈ batches.filter (fun b => grp b = g), h b := by
  rw [← Finset.sum_fiberwise_of_maps_to hgrp]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [(mem_filter.1 hb).2]

open Classical in

public theorem fiber_active_le {β ι : Type*} [DecidableEq ι] (G : SimpleGraph V)
    (batches : Finset β) (grp : β → ι) (rad : β → ℤ) (anchor : ι → V)
    (hinj : ∀ b ∈ batches, ∀ b' ∈ batches, grp b = grp b' → rad b = rad b' → b = b')
    (C : Finset V) (g : ι) :
    ∑ b ∈ batches.filter (fun b => grp b = g),
        ((C.filter fun x => x ∈ activeShell G (anchor (grp b)) (rad b)).card : ℝ) ≤
      4 * C.card := by
  have e : ∑ b ∈ batches.filter (fun b => grp b = g),
        ((C.filter fun x => x ∈ activeShell G (anchor (grp b)) (rad b)).card : ℝ) =
      ∑ b ∈ batches.filter (fun b => grp b = g),
        ((C.filter fun x => x ∈ activeShell G (anchor g) (rad b)).card : ℝ) :=
    sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2]
  rw [e]
  rw [← sum_image (f := fun r => ((C.filter fun x => x ∈ activeShell G (anchor g) r).card : ℝ))
    (fun b hb b' hb' h => hinj b (mem_filter.1 hb).1 b' (mem_filter.1 hb').1
      ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm) h)]
  have := sum_card_activeShell_le G (anchor g) ((batches.filter fun b => grp b = g).image rad) C
  exact_mod_cast this

open Classical in

public theorem dense_total_uavg_le {β ι : Type*} [DecidableEq ι] (G : SimpleGraph V)
    (M₁ M₂ : Set V) {N K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K) (C : Finset V) (L : ℕ)
    (groups : Finset ι) (anchor : ι → V) (w : ι → ℕ) (ρ : ℕ)
    (batches : Finset β) (grp : β → ι) (rad : β → ℤ)
    (B : (b : β) → DenseBatch G M₁ M₂ (anchor (grp b)) (rad b) N K k C)
    (hgrp : ∀ b ∈ batches, grp b ∈ groups)
    (hinj : ∀ b ∈ batches, ∀ b' ∈ batches, grp b = grp b' → rad b = rad b' → b = b')
    (hw : ∀ b ∈ batches, (B b).m ≤ w (grp b))
    (hρ : ∀ g ∈ groups, (batches.filter fun b => grp b = g).card ≤ ρ)
    (Q : ℝ) (hQ0 : 0 ≤ Q)
    (hQ : ∀ b ∈ batches, ∀ u : Fin K → Fin N, ((C.image (prefixWord
      (memberMatrix G M₁ M₂ (rad b) (B b).mem) (fun i => modMap (B b).pos (u i)) k)).card : ℝ)
        ≤ Q) :
    ((L : ℝ) + 2) ^ 8 * ∑ b ∈ batches, ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix G M₁ M₂ (rad b) (B b).mem) ((B b).ord u)) ≤
      ((L : ℝ) + 2) ^ 8 * ((ρ * Q + 128 * C.card * Real.log ((L : ℝ) + 2) / k) *
          ∑ g ∈ groups, (w g : ℝ)) +
        ρ * (Fintype.card V : ℝ) ^ 2 * ∑ g ∈ groups, (w g : ℝ) := by
  set P : ℝ := ((L : ℝ) + 2) ^ 8 with hPdef
  set lam : ℝ := Real.log ((L : ℝ) + 2) with hlam
  set V2 : ℝ := (Fintype.card V : ℝ) ^ 2 with hV2
  set c : ℝ := 32 * lam / k with hc
  set act : β → ℝ := fun b =>
    ((C.filter fun x => x ∈ activeShell G (anchor (grp b)) (rad b)).card : ℝ) with hact
  set sw : ℝ := ∑ g ∈ groups, (w g : ℝ) with hsw
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have hP : 0 ≤ P := by positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hc0 : 0 ≤ c := by positivity
  have hV20 : 0 ≤ V2 := by positivity

  have hb : ∀ b ∈ batches, P * ImproveAudit.uavg (fun u : Fin K → Fin N =>
      variation (memberMatrix G M₁ M₂ (rad b) (B b).mem) ((B b).ord u)) ≤
      P * Q * (w (grp b) : ℝ) + P * c * ((w (grp b) : ℝ) * act b) + V2 * (w (grp b) : ℝ) := by
    intro b hbm
    have h := dense_uavg_variation_le (B b).pos (B b).le G M₁ M₂ (rad b) (anchor (grp b))
      (B b).mem (B b).hyp hk0 hk C (B b).ord (B b).nodup (B b).sub (B b).sorted Q (hQ b hbm) L
    have hmw : ((B b).m : ℝ) ≤ w (grp b) := by exact_mod_cast hw b hbm
    have hact0 : 0 ≤ act b := Nat.cast_nonneg _
    have ht : 2 * act b * tauMod (B b).m L k = c * ((B b).m * act b) := by
      rw [hc]
      unfold tauMod
      field_simp
      ring
    have h1 : ((B b).m : ℝ) * Q ≤ w (grp b) * Q := mul_le_mul_of_nonneg_right hmw hQ0
    have h2 : c * ((B b).m * act b) ≤ c * ((w (grp b) : ℝ) * act b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmw hact0) hc0
    have h3 : V2 * (B b).m ≤ V2 * w (grp b) := mul_le_mul_of_nonneg_left hmw hV20
    have h' : P * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix G M₁ M₂ (rad b) (B b).mem) ((B b).ord u)) ≤
        P * ((B b).m * Q + c * ((B b).m * act b)) + V2 * (B b).m := by
      rw [← ht]
      exact h
    have h4 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hP
    nlinarith
  have hsum := sum_le_sum hb
  rw [← mul_sum] at hsum
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at hsum

  have hS1 : ∑ b ∈ batches, (w (grp b) : ℝ) ≤ ρ * sw := by
    have e := sum_fiber_mul batches groups grp hgrp (fun g => (w g : ℝ)) (fun _ => 1)
    simp only [mul_one] at e
    rw [e, hsw, mul_sum]
    refine sum_le_sum fun g hg => ?_
    rw [sum_const, nsmul_eq_mul, mul_one, mul_comm]
    have : ((batches.filter fun b => grp b = g).card : ℝ) ≤ ρ := by exact_mod_cast hρ g hg
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  have hS2 : ∑ b ∈ batches, (w (grp b) : ℝ) * act b ≤ 4 * C.card * sw := by
    rw [sum_fiber_mul batches groups grp hgrp (fun g => (w g : ℝ)) act, hsw, mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [mul_comm (4 * (C.card : ℝ))]
    exact mul_le_mul_of_nonneg_left (fiber_active_le G batches grp rad anchor hinj C g)
      (Nat.cast_nonneg _)
  have hPQ : 0 ≤ P * Q := mul_nonneg hP hQ0
  have hPc : 0 ≤ P * c := mul_nonneg hP hc0
  have k1 := mul_le_mul_of_nonneg_left hS1 hPQ
  have k2 := mul_le_mul_of_nonneg_left hS2 hPc
  have k3 := mul_le_mul_of_nonneg_left hS1 hV20
  have eq : P * ((ρ * Q + 128 * C.card * lam / k) * sw) + ρ * V2 * sw =
      P * Q * (ρ * sw) + P * c * (4 * C.card * sw) + V2 * (ρ * sw) := by
    rw [hc]
    ring
  rw [eq]
  linarith

open Classical in

public theorem dense_total_uavg_le_threshold {β ι : Type*} [DecidableEq ι]
    (point : V → ℝ × ℝ) (M₁ M₂ : Set V) {N K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K)
    (C : Finset V) (L : ℕ) (groups : Finset ι) (anchor : ι → V) (w : ι → ℕ) (ρ : ℕ)
    (batches : Finset β) (grp : β → ι) (rad : β → ℤ)
    (B : (b : β) → DenseBatch (thresholdGraph point 1) M₁ M₂ (anchor (grp b)) (rad b) N K k C)
    (hgrp : ∀ b ∈ batches, grp b ∈ groups)
    (hinj : ∀ b ∈ batches, ∀ b' ∈ batches, grp b = grp b' → rad b = rad b' → b = b')
    (hw : ∀ b ∈ batches, (B b).m ≤ w (grp b))
    (hρ : ∀ g ∈ groups, (batches.filter fun b => grp b = g).card ≤ ρ) :
    ((L : ℝ) + 2) ^ 8 * ∑ b ∈ batches, ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ (rad b) (B b).mem)
          ((B b).ord u)) ≤
      ((L : ℝ) + 2) ^ 8 * ((ρ * (25 * ((k : ℝ) + 1) ^ 8) +
          128 * C.card * Real.log ((L : ℝ) + 2) / k) * ∑ g ∈ groups, (w g : ℝ)) +
        ρ * (Fintype.card V : ℝ) ^ 2 * ∑ g ∈ groups, (w g : ℝ) := by
  refine dense_total_uavg_le _ M₁ M₂ hk0 hk C L groups anchor w ρ batches grp rad B hgrp hinj hw
    hρ _ (by positivity) ?_
  intro b _ u
  have h := (card_image_le_prefixCount _ (fun i => modMap (B b).pos (u i)) k C).trans
    (memberMatrix_prefixCount_le point M₁ M₂ (rad b) (B b).mem (fun i => modMap (B b).pos (u i))
      hk)
  exact_mod_cast h

end Member

end BeyondImp036DenseVar

#print axioms BeyondImp036DenseVar.colDist_eq_split
#print axioms BeyondImp036DenseVar.variation_eq_split
#print axioms BeyondImp036DenseVar.diffPart_le
#print axioms BeyondImp036DenseVar.adjSum_chg_add_one_le
#print axioms BeyondImp036DenseVar.adjSum_chg_le
#print axioms BeyondImp036DenseVar.adjSum_diffPart_le
#print axioms BeyondImp036DenseVar.adjSum_diffPart_le'
#print axioms BeyondImp036DenseVar.adjSum_bigPart_le
#print axioms BeyondImp036DenseVar.card_image_le_prefixCount
#print axioms BeyondImp036DenseVar.colDist_eq_zero_of_inactive
#print axioms BeyondImp036DenseVar.adjSum_smallPart_le
#print axioms BeyondImp036DenseVar.dense_variation_pointwise
#print axioms BeyondImp036DenseVar.memberMatrix_prefixCount_le
#print axioms BeyondImp036DenseVar.dense_diffKey_le
#print axioms BeyondImp036DenseVar.tauMod_nonneg
#print axioms BeyondImp036DenseVar.dense_uavg_variation_le
#print axioms BeyondImp036DenseVar.dense_uavg_variation_le_threshold
#print axioms BeyondImp036DenseVar.sum_fiber_mul
#print axioms BeyondImp036DenseVar.fiber_active_le
#print axioms BeyondImp036DenseVar.dense_total_uavg_le
#print axioms BeyondImp036DenseVar.dense_total_uavg_le_threshold
