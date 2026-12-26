module

public import BeyondImp033ExpectAudit
public import BeyondImp036AnchorAudit

set_option autoImplicit false

namespace BeyondImp036SparseVar

open Finset BaselineAudit BeyondAudit BeyondImp033D BeyondImp033S4 BeyondImp033Order
  BeyondImp033Expect BeyondImp036Anchor

section SingleScale

variable {R X α : Type*} [Fintype R] [Fintype X] [DecidableEq X] [LinearOrder α]

@[expose] public def agreeK (W : R → X → α) {K : ℕ} (u : Fin K → R) (k : ℕ) (x y : X) : ℝ :=
  if prefixWord W u k x = prefixWord W u k y then 1 else 0

@[expose] public noncomputable def badPartK (W : R → X → α) {K : ℕ} (u : Fin K → R) (t : ℝ)
    (k : ℕ) (x y : X) : ℝ :=
  if prefixWord W u k x = prefixWord W u k y ∧ t < colDist W x y then (colDist W x y : ℝ) else 0

omit [Fintype X] [DecidableEq X] in
public theorem badPartK_nonneg (W : R → X → α) {K : ℕ} (u : Fin K → R) (t : ℝ) (k : ℕ)
    (x y : X) : 0 ≤ badPartK W u t k x y := by
  unfold badPartK; split_ifs <;> positivity

public theorem colDist_le_single (W : R → X → α) {K : ℕ} (u : Fin K → R) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) (x y : X) :
    (colDist W x y : ℝ) ≤ (Fintype.card R : ℝ) * chg W u k x y + t * agreeK W u k x y +
      badPartK W u t k x y := by
  have hdN : (colDist W x y : ℝ) ≤ Fintype.card R := by exact_mod_cast colDist_le W x y
  unfold chg agreeK badPartK
  by_cases h : prefixWord W u k x = prefixWord W u k y
  · by_cases h2 : t < colDist W x y
    · simp only [h, h2, and_self, ↓reduceIte, mul_zero, mul_one, zero_add]
      linarith
    · simp only [h, h2, and_false, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
      linarith
  · simp only [h, false_and, ↓reduceIte, mul_one, mul_zero, add_zero]
    exact hdN

public theorem singleScale_variation_le (W : R → X → α) {K : ℕ} (u : Fin K → R) (l : List X)
    (hnd : l.Nodup) (hs : l.Pairwise fun x y => sampleKey W u x ≤ sampleKey W u y) (k : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    variation W l ≤
      (Fintype.card R : ℝ) * prefixCount W u k + (Fintype.card X : ℝ) * t + badMass W u t k := by
  have step := adjSum_mono (colDist_le_single W u k ht) l
  simp only [adjSum_add, adjSum_mul_left] at step
  have h0 : adjSum (chg W u k) l ≤ prefixCount W u k :=
    adjSum_changes_le (prefixWord W u k) l (pairwise_prefixWord W u hs k)
  have h1 : adjSum (agreeK W u k) l ≤ Fintype.card X := by
    refine le_trans (adjSum_mono (g := fun _ _ => (1 : ℝ)) ?_ l)
      ((adjSum_one_le l).trans (by exact_mod_cast hnd.length_le_card))
    intro x y
    simp only [agreeK]
    split_ifs <;> norm_num
  have h2 : adjSum (badPartK W u t k) l ≤ badMass W u t k :=
    adjSum_le_sum_pairs (badPartK_nonneg W u t k) l hnd
  have hN : (Fintype.card R : ℝ) * adjSum (chg W u k) l ≤
      (Fintype.card R : ℝ) * prefixCount W u k :=
    mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  have hX : t * adjSum (agreeK W u k) l ≤ t * Fintype.card X :=
    mul_le_mul_of_nonneg_left h1 ht
  unfold variation
  linarith

public theorem singleScale_variation_le' (W : R → X → α) {K : ℕ} (u : Fin K → R) (l : List X)
    (hl : l ≠ []) (hnd : l.Nodup)
    (hs : l.Pairwise fun x y => sampleKey W u x ≤ sampleKey W u y) (k : ℕ) {t : ℝ}
    (ht : 0 ≤ t) :
    variation W l + Fintype.card R ≤
      (Fintype.card R : ℝ) * prefixCount W u k + (Fintype.card X : ℝ) * t + badMass W u t k := by
  have step := adjSum_mono (colDist_le_single W u k ht) l
  simp only [adjSum_add, adjSum_mul_left] at step
  have h0 : adjSum (chg W u k) l + 1 ≤ prefixCount W u k := by
    have h := adjSum_changes_add_one_le (prefixWord W u k) l hl (pairwise_prefixWord W u hs k)
    have hsub : ((l.map (prefixWord W u k)).toFinset.card : ℝ) ≤ prefixCount W u k := by
      unfold prefixCount
      refine Nat.cast_le.2 (card_le_card fun z hz => ?_)
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
      exact mem_image_of_mem _ (mem_univ x)
    exact h.trans hsub
  have h1 : adjSum (agreeK W u k) l ≤ Fintype.card X := by
    refine le_trans (adjSum_mono (g := fun _ _ => (1 : ℝ)) ?_ l)
      ((adjSum_one_le l).trans (by exact_mod_cast hnd.length_le_card))
    intro x y
    simp only [agreeK]
    split_ifs <;> norm_num
  have h2 : adjSum (badPartK W u t k) l ≤ badMass W u t k :=
    adjSum_le_sum_pairs (badPartK_nonneg W u t k) l hnd
  have hN : (Fintype.card R : ℝ) * (adjSum (chg W u k) l + 1) ≤
      (Fintype.card R : ℝ) * prefixCount W u k :=
    mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  have hX : t * adjSum (agreeK W u k) l ≤ t * Fintype.card X :=
    mul_le_mul_of_nonneg_left h1 ht
  unfold variation
  nlinarith

end SingleScale

section Sparse

variable {V : Type*}

@[expose] public def pairTypes (M₁ M₂ : Set V) : Bool → Set V := fun b => if b then M₂ else M₁

open Classical in

@[expose] public noncomputable def sparseSymbol (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) (s x : V) : Bool × Bool :=
  if sparse s then pairSymbol (thresholdGraph point 1) M₁ M₂ r s x else (false, false)

@[expose] public noncomputable def sparseW (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) (s x : V) : Fin 4 :=
  sym4 (sparseSymbol point M₁ M₂ r sparse s x)

@[expose] public def SparseEligible (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) (s : V) : Prop :=
  sparse s ∧ Live (thresholdGraph point 1) M₁ s ∧ Live (thresholdGraph point 1) M₂ s ∧ 0 < r

open Classical in

public theorem decide_mem_signedTypedBall (G : SimpleGraph V) (M : Bool → Set V) {r : ℤ}
    (hr : 0 < r) (s x : V) (b : Bool) :
    decide (x ∈ signedTypedBall G (M b) r s) = unionBit G M (r - 1).toNat (s, b) x := by
  classical
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_iff, unionBit_iff]
  simp only [signedTypedBall, Set.mem_ofPred_eq, hr, true_and, UnionRow]
  exact hasTypedFirstTick_iff_hasTypedLastTick_reverse

public theorem pairBits_sparseSymbol (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) {K k : ℕ} (hk : k ≤ K) (u : Fin K → V) (ic : Fin k × Bool) (x : V) :
    pairBits (sparseSymbol point M₁ M₂ r sparse) hk u ic x =
      maskedBit point (pairTypes M₁ M₂) (r - 1).toNat (SparseEligible point M₁ M₂ r sparse) u
        (Fin.castLE hk ic.1, ic.2) x := by
  classical
  rcases ic with ⟨i, b⟩
  by_cases he : SparseEligible point M₁ M₂ r sparse (u (Fin.castLE hk i))
  · rw [maskedBit_of_eligible he]
    obtain ⟨hsp, h1, h2, hr⟩ := he
    have := decide_mem_signedTypedBall (thresholdGraph point 1) (pairTypes M₁ M₂) hr
      (u (Fin.castLE hk i)) x b
    cases b
    · simp only [pairTypes, Bool.false_eq_true, ↓reduceIte] at this
      simp only [pairBits, sparseSymbol, pairSymbol, auxWord, Bool.false_eq_true, ↓reduceIte]
      simp only [hsp, h1, h2, and_self, ↓reduceIte]
      exact this
    · simp only [pairTypes, ↓reduceIte] at this
      simp only [pairBits, sparseSymbol, pairSymbol, auxWord, ↓reduceIte]
      simp only [hsp, h1, h2, and_self, ↓reduceIte]
      exact this
  · have hm : maskedBit point (pairTypes M₁ M₂) (r - 1).toNat
        (SparseEligible point M₁ M₂ r sparse) u (Fin.castLE hk i, b) x = false := by
      simp [maskedBit, he]
    rw [hm]
    simp only [SparseEligible, not_and_or, not_lt] at he
    rcases he with h | h | h | h
    · cases b <;> simp [pairBits, sparseSymbol, h]
    · cases b <;> simp [pairBits, sparseSymbol, pairSymbol, auxWord, h]
    · cases b <;> simp [pairBits, sparseSymbol, pairSymbol, auxWord, h]
    · have hr : ¬ 0 < r := not_lt.2 h
      cases b <;> simp [pairBits, sparseSymbol, pairSymbol, auxWord, signedTypedBall, hr]

public theorem image_castLE_eq_prefixRows {K k : ℕ} (hk : k ≤ K) :
    (univ : Finset (Fin k × Bool)).image (fun ic => (Fin.castLE hk ic.1, ic.2)) =
      prefixRows K k := by
  ext ⟨i, b⟩
  simp only [mem_image, mem_univ, true_and, prefixRows, mem_product, mem_filter, and_true,
    Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨j, b', hj, rfl⟩
    rw [← hj]
    simp [Fin.castLE]
  · intro hi
    exact ⟨⟨i.val, hi⟩, b, Fin.ext rfl, rfl⟩

variable [Fintype V] [DecidableEq V]

public theorem sparse_prefixCount_le_traces (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) {K k : ℕ} (hk : k ≤ K) (u : Fin K → V) :
    prefixCount (sparseW point M₁ M₂ r sparse) u k ≤
      (dualTraces univ (prefixRows K k)
        (maskedBit point (pairTypes M₁ M₂) (r - 1).toNat (SparseEligible point M₁ M₂ r sparse)
          u)).card := by
  have h1 := prefixCount_sym4_le_dualTraces (sparseSymbol point M₁ M₂ r sparse) hk u univ
    (by intro ic hic; exact absurd (mem_univ ic) hic)
  have h2 := dualTraces_card_le_reindex univ univ
    (pairBits (sparseSymbol point M₁ M₂ r sparse) hk u) (fun ic => (Fin.castLE hk ic.1, ic.2))
    (maskedBit point (pairTypes M₁ M₂) (r - 1).toNat (SparseEligible point M₁ M₂ r sparse) u)
    (fun ic _ x _ => pairBits_sparseSymbol point M₁ M₂ r sparse hk u ic x)
  rw [image_castLE_eq_prefixRows hk] at h2
  exact h1.trans h2

omit [DecidableEq V] in

public theorem occ_sparseEligible (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) [DecidablePred sparse] [DecidablePred (SparseEligible point M₁ M₂ r sparse)]
    {K : ℕ}
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (c : ℤ × ℤ) :
    K * (univ.filter fun v ↦ SparseEligible point M₁ M₂ r sparse v ∧
      halfUnitCell (point v) = c).card ≤ Fintype.card V := by
  refine le_trans (Nat.mul_le_mul_left K (card_le_card ?_)) (occ c)
  intro v hv
  simp only [mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨hv.1.1, hv.2⟩

public theorem uavg_sparse_prefixCount_le [Nonempty V] (point : V → ℝ × ℝ) (M₁ M₂ : Set V)
    (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K k : ℕ} (hk : k ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V) :
    ImproveAudit.uavg (fun u : Fin K → V ↦
        (prefixCount (sparseW point M₁ M₂ r sparse) u k : ℝ)) ≤
      anchorConst 81 * (k + 1) ^ 4 := by
  classical
  refine (ImproveAudit.uavg_mono fun u ↦ ?_).trans
    (d2_uavg_prefix_traces_le point (pairTypes M₁ M₂) (r - 1).toNat
      (SparseEligible point M₁ M₂ r sparse) univ hk
      (occ_sparseEligible point M₁ M₂ r sparse occ))
  exact_mod_cast sparse_prefixCount_le_traces point M₁ M₂ r sparse hk u

end Sparse

section D3

variable {V : Type*} [Fintype V] [DecidableEq V]

public theorem d3_sparse_variation_pointwise (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) {K : ℕ} (u : Fin K → V) (l : List V) (hnd : l.Nodup)
    (hs : l.Pairwise fun x y => sampleKey (sparseW point M₁ M₂ r sparse) u x ≤
      sampleKey (sparseW point M₁ M₂ r sparse) u y) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    variation (sparseW point M₁ M₂ r sparse) l ≤
      (Fintype.card V : ℝ) * prefixCount (sparseW point M₁ M₂ r sparse) u k +
        (Fintype.card V : ℝ) * t + badMass (sparseW point M₁ M₂ r sparse) u t k :=
  singleScale_variation_le _ u l hnd hs k ht

public theorem d3_uavg_sparse_variation_le [Nonempty V] (point : V → ℝ × ℝ) (M₁ M₂ : Set V)
    (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : (Fin K → V) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hs : ∀ u, (ord u).Pairwise fun x y => sampleKey (sparseW point M₁ M₂ r sparse) u x ≤
      sampleKey (sparseW point M₁ M₂ r sparse) u y) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        variation (sparseW point M₁ M₂ r sparse) (ord u)) ≤
      ((Fintype.card V : ℝ) + 2) ^ 8 * ((Fintype.card V : ℝ) * (anchorConst 81 * (k + 1) ^ 4) +
        (Fintype.card V : ℝ) * tau (Fintype.card V) k) + (Fintype.card V : ℝ) ^ 3 := by
  set n := Fintype.card V
  set W := sparseW point M₁ M₂ r sparse
  have hpt : ∀ u : Fin K → V, variation W (ord u) ≤
      (n : ℝ) * prefixCount W u k + ((n : ℝ) * tau n k + badMass W u (tau n k) k) := by
    intro u
    have := d3_sparse_variation_pointwise point M₁ M₂ r sparse u (ord u) (hnd u) (hs u) k
      (tau_nonneg n k)
    linarith
  have havg := ImproveAudit.uavg_mono hpt
  rw [ImproveAudit.uavg_add, ImproveAudit.uavg_mul_left, ImproveAudit.uavg_add,
    ImproveAudit.uavg_const] at havg
  have hq := uavg_sparse_prefixCount_le point M₁ M₂ r sparse hk occ
  have hb := bad31 W Fintype.card_pos hk0 hk
  have hP : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 8 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left havg hP
  have h2 : ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * ImproveAudit.uavg fun u : Fin K → V =>
      (prefixCount W u k : ℝ)) ≤
      ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * (anchorConst 81 * (k + 1) ^ 4)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq hn0) hP
  have e3 : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n := by ring
  rw [e3]
  nlinarith [h1, h2, hb]

public theorem d3_uavg_sparse_runs_le [Nonempty V] (point : V → ℝ × ℝ) (M₁ M₂ : Set V)
    (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : (Fin K → V) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hs : ∀ u, (ord u).Pairwise fun x y => sampleKey (sparseW point M₁ M₂ r sparse) u x ≤
      sampleKey (sparseW point M₁ M₂ r sparse) u y) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        bitRuns3 (sparseSymbol point M₁ M₂ r sparse) (ord u)) ≤
      3 * (((Fintype.card V : ℝ) + 2) ^ 8 * ((Fintype.card V : ℝ) * (anchorConst 81 * (k + 1) ^ 4) +
        (Fintype.card V : ℝ) * tau (Fintype.card V) k) + (Fintype.card V : ℝ) ^ 3) +
      3 * (((Fintype.card V : ℝ) + 2) ^ 8 * Fintype.card V) := by
  have hv := d3_uavg_sparse_variation_le point M₁ M₂ r sparse hk0 hk occ ord hnd hs
  have hpt : ∀ u : Fin K → V, bitRuns3 (sparseSymbol point M₁ M₂ r sparse) (ord u) ≤
      3 * variation (sparseW point M₁ M₂ r sparse) (ord u) + 3 * (Fintype.card V : ℝ) :=
    fun u => bitRuns3_le _ (ord u)
  have havg := ImproveAudit.uavg_mono hpt
  rw [ImproveAudit.uavg_add, ImproveAudit.uavg_mul_left, ImproveAudit.uavg_const] at havg
  have hP : (0 : ℝ) ≤ ((Fintype.card V : ℝ) + 2) ^ 8 := by positivity
  have h1 := mul_le_mul_of_nonneg_left havg hP
  nlinarith [h1, hv]

public theorem d3_uavg_sparse_variation_sum_le [Nonempty V] {m : ℕ} (point : V → ℝ × ℝ)
    (M₁ M₂ : Fin m → Set V) (r : Fin m → ℤ) (sparse : V → Prop) [DecidablePred sparse]
    {K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : Fin m → (Fin K → V) → List V) (hnd : ∀ j u, (ord j u).Nodup)
    (hs : ∀ j u, (ord j u).Pairwise fun x y =>
      sampleKey (sparseW point (M₁ j) (M₂ j) (r j) sparse) u x ≤
        sampleKey (sparseW point (M₁ j) (M₂ j) (r j) sparse) u y) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        ∑ j, variation (sparseW point (M₁ j) (M₂ j) (r j) sparse) (ord j u)) ≤
      m * (((Fintype.card V : ℝ) + 2) ^ 8 * ((Fintype.card V : ℝ) * (anchorConst 81 * (k + 1) ^ 4) +
        (Fintype.card V : ℝ) * tau (Fintype.card V) k) + (Fintype.card V : ℝ) ^ 3) := by
  rw [ImproveAudit.uavg_sum, mul_sum]
  calc _ ≤ ∑ _j : Fin m, (((Fintype.card V : ℝ) + 2) ^ 8 *
          ((Fintype.card V : ℝ) * (anchorConst 81 * (k + 1) ^ 4) +
            (Fintype.card V : ℝ) * tau (Fintype.card V) k) + (Fintype.card V : ℝ) ^ 3) :=
        sum_le_sum fun j _ => d3_uavg_sparse_variation_le point (M₁ j) (M₂ j) (r j) sparse hk0 hk
          occ (ord j) (hnd j) (hs j)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end D3

public theorem d3_uavg_orderList_variation_le {n : ℕ} (hn : 0 < n) (point : Fin n → ℝ × ℝ)
    (M₁ M₂ : Set (Fin n)) (r : ℤ) (sparse : Fin n → Prop) [DecidablePred sparse] {K : ℕ}
    (hK : 0 < K)
    (occ : ∀ c : ℤ × ℤ, K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ n) :
    ((n : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        variation (sparseW point M₁ M₂ r sparse) (orderList (sparseW point M₁ M₂ r sparse) u)) ≤
      ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * (anchorConst 81 * (K + 1) ^ 4) + (n : ℝ) * tau n K) +
        (n : ℝ) ^ 3 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := d3_uavg_sparse_variation_le point M₁ M₂ r sparse hK le_rfl
    (by simpa only [Fintype.card_fin] using occ)
    (fun u => orderList (sparseW point M₁ M₂ r sparse) u)
    (fun u => orderList_nodup _ u) (fun u => orderList_sorted_key _ u)
  simpa only [Fintype.card_fin] using h

end BeyondImp036SparseVar

#print axioms BeyondImp036SparseVar.badPartK_nonneg
#print axioms BeyondImp036SparseVar.colDist_le_single
#print axioms BeyondImp036SparseVar.singleScale_variation_le
#print axioms BeyondImp036SparseVar.singleScale_variation_le'
#print axioms BeyondImp036SparseVar.decide_mem_signedTypedBall
#print axioms BeyondImp036SparseVar.pairBits_sparseSymbol
#print axioms BeyondImp036SparseVar.image_castLE_eq_prefixRows
#print axioms BeyondImp036SparseVar.sparse_prefixCount_le_traces
#print axioms BeyondImp036SparseVar.occ_sparseEligible
#print axioms BeyondImp036SparseVar.uavg_sparse_prefixCount_le
#print axioms BeyondImp036SparseVar.d3_sparse_variation_pointwise
#print axioms BeyondImp036SparseVar.d3_uavg_sparse_variation_le
#print axioms BeyondImp036SparseVar.d3_uavg_sparse_runs_le
#print axioms BeyondImp036SparseVar.d3_uavg_sparse_variation_sum_le
#print axioms BeyondImp036SparseVar.d3_uavg_orderList_variation_le
