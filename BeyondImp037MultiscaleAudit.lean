module

public import BeyondImp036DenseVarAudit
public import BeyondImp036SparseVarAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037Multiscale

open Finset BaselineAudit BeyondAudit BeyondImp033D BeyondImp033S4 BeyondImp033Order
  BeyondImp033Expect BeyondImp036Dense BeyondImp036Sample BeyondImp036Anchor BeyondImp036DenseVar
  BeyondImp036SparseVar

section Generic

variable {R X α : Type*} [Fintype R] [Fintype X] [DecidableEq X] [LinearOrder α]

public theorem diffPart_le_diffPart_add (W : R → X → α) {K : ℕ} (v : Fin K → R) (k k' : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) (x y : X) :
    diffPart W v k' x y ≤ diffPart W v k x y + τ * chg W v k' x y + bigPart W v k τ x y := by
  have hd : (0 : ℝ) ≤ colDist W x y := Nat.cast_nonneg _
  have h0 : 0 ≤ diffPart W v k x y := by unfold diffPart; split_ifs <;> linarith
  have h1 : 0 ≤ bigPart W v k τ x y := by unfold bigPart; split_ifs <;> linarith
  by_cases h' : prefixWord W v k' x = prefixWord W v k' y
  · have e1 : diffPart W v k' x y = 0 := by
      unfold diffPart; rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
    have e2 : chg W v k' x y = 0 := by
      unfold chg; rw [ite_eq_left_of_eq_true _ _ (eq_true h')]
    rw [e1, e2]
    linarith
  · have e1 : diffPart W v k' x y = colDist W x y := by
      unfold diffPart; rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
    have e2 : chg W v k' x y = 1 := by
      unfold chg; rw [ite_eq_right_of_eq_false _ _ (eq_false h')]
    rw [e1, e2]
    by_cases h : prefixWord W v k x = prefixWord W v k y
    · by_cases ht : τ < colDist W x y
      · have e3 : bigPart W v k τ x y = colDist W x y := by
          unfold bigPart; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h, ht⟩)]
        rw [e3]
        linarith
      · linarith [not_lt.1 ht]
    · have e3 : diffPart W v k x y = colDist W x y := by
        unfold diffPart; rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      rw [e3]
      linarith

public theorem adjSum_diffPart_step (W : R → X → α) {K : ℕ} (v : Fin K → R) (k k' : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) (C : Finset X) (l : List X) (hl : l.Nodup) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord W v k')).Pairwise (· ≤ ·)) :
    adjSum (diffPart W v k') l ≤
      adjSum (diffPart W v k) l + τ * ((C.image (prefixWord W v k')).card : ℝ) +
        badMass W v τ k := by
  have h1 := adjSum_mono (diffPart_le_diffPart_add W v k k' hτ) l
  simp only [adjSum_add, adjSum_mul_left] at h1
  have h2 := adjSum_chg_le W v k' C l hC hs
  have h3 := adjSum_bigPart_le W v k τ l hl
  have h4 := mul_le_mul_of_nonneg_left h2 hτ
  linarith

public theorem prefixWord_eq_take (W : R → X → α) {K : ℕ} (v : Fin K → R) {k k' : ℕ}
    (hk : k ≤ k') (x : X) :
    prefixWord W v k x = (prefixWord W v k' x).take k := by
  simp only [prefixWord, List.take_take, min_eq_left hk]

public theorem pairwise_prefixWord_of_le (W : R → X → α) {K : ℕ} (v : Fin K → R) {k k' : ℕ}
    (hk : k ≤ k') {l : List X} (hs : (l.map (prefixWord W v k')).Pairwise (· ≤ ·)) :
    (l.map (prefixWord W v k)).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map] at hs ⊢
  refine hs.imp fun {x y} h => ?_
  rw [prefixWord_eq_take W v hk x, prefixWord_eq_take W v hk y]
  exact take_le_take_of_le h k

public theorem adjSum_diffPart_dyadic (W : R → X → α) {K : ℕ} (v : Fin K → R) (τ : ℕ → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (C : Finset X) (l : List X) (hl : l.Nodup) (hC : ∀ x ∈ l, x ∈ C)
    (L : ℕ) (hs : (l.map (prefixWord W v (2 ^ L))).Pairwise (· ≤ ·)) :
    adjSum (diffPart W v (2 ^ L)) l ≤
      (Fintype.card R : ℝ) * ((C.image (prefixWord W v 1)).card : ℝ) +
        ∑ i ∈ range L, (τ i * ((C.image (prefixWord W v (2 ^ (i + 1)))).card : ℝ) +
          badMass W v (τ i) (2 ^ i)) := by
  induction L with
  | zero =>
    simp only [pow_zero, range_zero, sum_empty, add_zero] at hs ⊢
    exact adjSum_diffPart_le' W v 1 C l hC hs
  | succ L ih =>
    have hs' := pairwise_prefixWord_of_le W v (Nat.pow_le_pow_right two_pos (Nat.le_succ L)) hs
    have h1 := ih hs'
    have h2 := adjSum_diffPart_step W v (2 ^ L) (2 ^ (L + 1)) (hτ L) C l hl hC hs
    rw [sum_range_succ]
    linarith

public theorem adjSum_smallPart_le_card (W : R → X → α) {K : ℕ} (v : Fin K → R) (k : ℕ)
    {τ : ℝ} (hτ : 0 ≤ τ) (l : List X) (hl : l.Nodup) :
    adjSum (smallPart W v k τ) l ≤ (Fintype.card X : ℝ) * τ := by
  have h1 : adjSum (smallPart W v k τ) l ≤ adjSum (fun _ _ => τ * 1) l := by
    refine adjSum_mono (fun x y => ?_) l
    unfold smallPart
    split_ifs with h
    · linarith [h.2]
    · linarith
  rw [adjSum_mul_left] at h1
  have h2 : adjSum (fun _ _ => (1 : ℝ)) l ≤ Fintype.card X :=
    (adjSum_one_le l).trans (by exact_mod_cast hl.length_le_card)
  have h3 := mul_le_mul_of_nonneg_left h2 hτ
  linarith

public theorem multiscale_variation_le (W : R → X → α) {K : ℕ} (v : Fin K → R) (τ : ℕ → ℝ)
    (hτ : ∀ i, 0 ≤ τ i) (l : List X) (hl : l.Nodup) (L : ℕ)
    (hs : (l.map (prefixWord W v (2 ^ L))).Pairwise (· ≤ ·)) :
    variation W l ≤
      (Fintype.card R : ℝ) * prefixCount W v 1 +
        ∑ i ∈ range L, (τ i * prefixCount W v (2 ^ (i + 1)) + badMass W v (τ i) (2 ^ i)) +
        (Fintype.card X : ℝ) * τ L + badMass W v (τ L) (2 ^ L) := by
  rw [variation_eq_split W v (2 ^ L) (τ L) l]
  have h1 := adjSum_diffPart_dyadic W v τ hτ univ l hl (fun x _ => mem_univ x) L hs
  have h2 := adjSum_smallPart_le_card W v (2 ^ L) (hτ L) l hl
  have h3 := adjSum_bigPart_le W v (2 ^ L) (τ L) l hl
  simp only [prefixCount]
  linarith

end Generic

public theorem geom_sum_mul_le (x : ℝ) (L : ℕ) :
    (∑ i ∈ range L, x ^ i) * (x - 1) ≤ x ^ L := by
  rw [geom_sum_mul]
  linarith

public theorem tauMod_mul_pow_le (m Lp i : ℕ) :
    tauMod m Lp (2 ^ i) * (25 * ((2 : ℝ) ^ (i + 1) + 1) ^ 8) ≤
      2624400 * m * Real.log ((Lp : ℝ) + 2) * 128 ^ i := by
  have hx1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℝ) < 2 ^ i := by linarith
  have hlam : 0 ≤ Real.log ((Lp : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Lp : (0 : ℝ) ≤ Lp)])
  have hc : (0 : ℝ) ≤ 16 * m * Real.log ((Lp : ℝ) + 2) := by positivity
  have e1 : tauMod m Lp (2 ^ i) = 16 * m * Real.log ((Lp : ℝ) + 2) / 2 ^ i := by
    unfold tauMod; push_cast; ring
  have e2 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have e3 : ((2 : ℝ) ^ i) ^ 7 = 128 ^ i := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e1, e2, ← e3, div_mul_eq_mul_div, div_le_iff₀ hx0]
  have h3 : (2 * 2 ^ i + 1 : ℝ) ^ 8 ≤ (3 * 2 ^ i) ^ 8 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 8
  calc 16 * m * Real.log ((Lp : ℝ) + 2) * (25 * (2 * 2 ^ i + 1) ^ 8)
      ≤ 16 * m * Real.log ((Lp : ℝ) + 2) * (25 * (3 * 2 ^ i) ^ 8) := by gcongr
    _ = 2624400 * m * Real.log ((Lp : ℝ) + 2) * ((2 : ℝ) ^ i) ^ 7 * 2 ^ i := by ring

public theorem sum_tauMod_pow_le (m Lp L : ℕ) :
    ∑ i ∈ range L, tauMod m Lp (2 ^ i) * (25 * ((2 : ℝ) ^ (i + 1) + 1) ^ 8) ≤
      20665 * m * Real.log ((Lp : ℝ) + 2) * 2 ^ (7 * L) := by
  have hlam : 0 ≤ Real.log ((Lp : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Lp : (0 : ℝ) ≤ Lp)])
  have hc : (0 : ℝ) ≤ m * Real.log ((Lp : ℝ) + 2) := by positivity
  have h1 := sum_le_sum fun i (_ : i ∈ range L) => tauMod_mul_pow_le m Lp i
  rw [← mul_sum] at h1
  have hg := geom_sum_mul_le (128 : ℝ) L
  have e : (2 : ℝ) ^ (7 * L) = 128 ^ L := by rw [pow_mul]; norm_num
  rw [e]
  have hS : 0 ≤ ∑ i ∈ range L, (128 : ℝ) ^ i := sum_nonneg fun i _ => by positivity
  have h2 : (2624400 : ℝ) * (∑ i ∈ range L, (128 : ℝ) ^ i) ≤ 20665 * 128 ^ L := by
    norm_num at hg
    linarith
  calc _ ≤ 2624400 * m * Real.log ((Lp : ℝ) + 2) * ∑ i ∈ range L, (128 : ℝ) ^ i := h1
    _ = (m * Real.log ((Lp : ℝ) + 2)) * (2624400 * ∑ i ∈ range L, (128 : ℝ) ^ i) := by ring
    _ ≤ (m * Real.log ((Lp : ℝ) + 2)) * (20665 * 128 ^ L) := mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by ring

public theorem tau_mul_pow_le (n i : ℕ) :
    tau n (2 ^ i) * ((2 : ℝ) ^ (i + 1) + 1) ^ 4 ≤ 648 * n * Real.log ((n : ℝ) + 2) * 8 ^ i := by
  have hx1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hx0 : (0 : ℝ) < 2 ^ i := by linarith
  have hlam : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : (0 : ℝ) ≤ 8 * n * Real.log ((n : ℝ) + 2) := by positivity
  have e1 : tau n (2 ^ i) = 8 * n * Real.log ((n : ℝ) + 2) / 2 ^ i := by
    unfold tau; push_cast; ring
  have e2 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have e3 : ((2 : ℝ) ^ i) ^ 3 = 8 ^ i := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e1, e2, ← e3, div_mul_eq_mul_div, div_le_iff₀ hx0]
  have h3 : (2 * 2 ^ i + 1 : ℝ) ^ 4 ≤ (3 * 2 ^ i) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  calc 8 * n * Real.log ((n : ℝ) + 2) * (2 * 2 ^ i + 1) ^ 4
      ≤ 8 * n * Real.log ((n : ℝ) + 2) * (3 * 2 ^ i) ^ 4 := by gcongr
    _ = 648 * n * Real.log ((n : ℝ) + 2) * ((2 : ℝ) ^ i) ^ 3 * 2 ^ i := by ring

public theorem sum_tau_pow_le (n L : ℕ) :
    ∑ i ∈ range L, tau n (2 ^ i) * ((2 : ℝ) ^ (i + 1) + 1) ^ 4 ≤
      93 * n * Real.log ((n : ℝ) + 2) * 2 ^ (3 * L) := by
  have hlam : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : (0 : ℝ) ≤ n * Real.log ((n : ℝ) + 2) := by positivity
  have h1 := sum_le_sum fun i (_ : i ∈ range L) => tau_mul_pow_le n i
  rw [← mul_sum] at h1
  have hg := geom_sum_mul_le (8 : ℝ) L
  have e : (2 : ℝ) ^ (3 * L) = 8 ^ L := by rw [pow_mul]; norm_num
  rw [e]
  have h2 : (648 : ℝ) * (∑ i ∈ range L, (8 : ℝ) ^ i) ≤ 93 * 8 ^ L := by
    have hS : 0 ≤ ∑ i ∈ range L, (8 : ℝ) ^ i := sum_nonneg fun i _ => by positivity
    norm_num at hg
    linarith
  calc _ ≤ 648 * n * Real.log ((n : ℝ) + 2) * ∑ i ∈ range L, (8 : ℝ) ^ i := h1
    _ = (n * Real.log ((n : ℝ) + 2)) * (648 * ∑ i ∈ range L, (8 : ℝ) ^ i) := by ring
    _ ≤ (n * Real.log ((n : ℝ) + 2)) * (93 * 8 ^ L) := mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by ring

section Dense

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in

public theorem dense_variation_multiscale_pointwise (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    (a : V) {m : ℕ} (mem : Fin m → V) (hS : GroupHyp G M₁ M₂ a mem) {K L : ℕ} (hL : 2 ^ L ≤ K)
    (v : Fin K → Fin m) (C : Finset V) (l : List V) (hl : l.Nodup) (hC : ∀ x ∈ l, x ∈ C)
    (hs : (l.map (prefixWord (memberMatrix G M₁ M₂ r mem) v (2 ^ L))).Pairwise (· ≤ ·))
    (τ : ℕ → ℝ) (hτ : ∀ i, 0 ≤ τ i) :
    variation (memberMatrix G M₁ M₂ r mem) l ≤
      m * ((C.image (prefixWord (memberMatrix G M₁ M₂ r mem) v 1)).card : ℝ) +
        ∑ i ∈ range L, (τ i *
            ((C.image (prefixWord (memberMatrix G M₁ M₂ r mem) v (2 ^ (i + 1)))).card : ℝ) +
          badMass (memberMatrix G M₁ M₂ r mem) v (τ i) (2 ^ i)) +
        2 * ((C.filter fun x => x ∈ activeShell G a r).card : ℝ) * τ L +
        badMass (memberMatrix G M₁ M₂ r mem) v (τ L) (2 ^ L) := by
  rw [variation_eq_split _ v (2 ^ L) (τ L) l]
  have h1 := adjSum_diffPart_dyadic (memberMatrix G M₁ M₂ r mem) v τ hτ C l hl hC L hs
  rw [Fintype.card_fin] at h1
  have h2 := adjSum_smallPart_le G M₁ M₂ r a mem hS (pow_pos two_pos L) hL v C l hl hC (hτ L)
  have h3 := adjSum_bigPart_le (memberMatrix G M₁ M₂ r mem) v (2 ^ L) (τ L) l hl
  linarith

open Classical in

public theorem dense_uavg_variation_multiscale {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ) (a : V) (mem : Fin m → V)
    (hS : GroupHyp (thresholdGraph point 1) M₁ M₂ a mem) {K L : ℕ} (hL : 2 ^ L ≤ K)
    (C : Finset V) (ord : (Fin K → Fin N) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hC : ∀ u, ∀ x ∈ ord u, x ∈ C)
    (hs : ∀ u, ((ord u).map (prefixWord (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem)
      (fun i => modMap hm (u i)) (2 ^ L))).Pairwise (· ≤ ·))
    (Lp : ℕ) :
    ((Lp : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) (ord u)) ≤
      ((Lp : ℝ) + 2) ^ 8 * (6400 * m + 20665 * m * Real.log ((Lp : ℝ) + 2) * 2 ^ (7 * L) +
        2 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
          tauMod m Lp (2 ^ L)) +
        ((L : ℝ) + 1) * ((Fintype.card V : ℝ) ^ 2 * m) := by
  set G := thresholdGraph point 1 with hG
  set W := memberMatrix G M₁ M₂ r mem with hW
  set act : ℝ := ((C.filter fun x => x ∈ activeShell G a r).card : ℝ) with hact
  set τ : ℕ → ℝ := fun i => tauMod m Lp (2 ^ i) with hτdef
  have hτ : ∀ i, 0 ≤ τ i := fun i => tauMod_nonneg m Lp (2 ^ i)
  set A : ℝ := 6400 * m + 20665 * m * Real.log ((Lp : ℝ) + 2) * 2 ^ (7 * L) + 2 * act * τ L
    with hA
  set Bd : ℕ → (Fin K → Fin N) → ℝ := fun i u =>
    badMass W (fun j => modMap hm (u j)) (τ i) (2 ^ i) with hBd
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpt : ∀ u : Fin K → Fin N, variation W (ord u) ≤
      A + (∑ i ∈ range L, Bd i u + Bd L u) := by
    intro u
    have h := dense_variation_multiscale_pointwise G M₁ M₂ r a mem hS hL
      (fun i => modMap hm (u i)) C (ord u) (hnd u) (hC u) (hs u) τ hτ
    rw [sum_add_distrib] at h
    have hq1 : ((C.image (prefixWord W (fun i => modMap hm (u i)) 1)).card : ℝ) ≤ 6400 := by
      have h := (card_image_le_prefixCount W (fun i => modMap hm (u i)) 1 C).trans
        (memberMatrix_prefixCount_le point M₁ M₂ r mem (fun i => modMap hm (u i))
          ((Nat.one_le_two_pow).trans hL))
      have h' : (C.image (prefixWord W (fun i => modMap hm (u i)) 1)).card ≤ 6400 := by
        simpa using h
      exact_mod_cast h'
    have hqi : ∀ i ∈ range L, τ i *
        ((C.image (prefixWord W (fun j => modMap hm (u j)) (2 ^ (i + 1)))).card : ℝ) ≤
        tauMod m Lp (2 ^ i) * (25 * ((2 : ℝ) ^ (i + 1) + 1) ^ 8) := by
      intro i hi
      have hiL : 2 ^ (i + 1) ≤ K :=
        (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt (mem_range.1 hi))).trans hL
      have h := (card_image_le_prefixCount W (fun j => modMap hm (u j)) (2 ^ (i + 1)) C).trans
        (memberMatrix_prefixCount_le point M₁ M₂ r mem (fun j => modMap hm (u j)) hiL)
      have h' : ((C.image (prefixWord W (fun j => modMap hm (u j)) (2 ^ (i + 1)))).card : ℝ) ≤
          25 * ((2 : ℝ) ^ (i + 1) + 1) ^ 8 := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left h' (hτ i)
    have hsum := sum_le_sum hqi
    have hgeo := sum_tauMod_pow_le m Lp L
    have hm1 := mul_le_mul_of_nonneg_left hq1 hmR
    simp only [hA, hBd]
    linarith
  have : Nonempty (Fin K → Fin N) := ⟨fun _ => ⟨0, by omega⟩⟩
  have havg := ImproveAudit.uavg_mono hpt
  rw [ImproveAudit.uavg_add, ImproveAudit.uavg_const, ImproveAudit.uavg_add,
    ImproveAudit.uavg_sum] at havg
  have hP : (0 : ℝ) ≤ ((Lp : ℝ) + 2) ^ 8 := by positivity
  have hb : ∀ i ∈ range (L + 1), ((Lp : ℝ) + 2) ^ 8 * ImproveAudit.uavg (Bd i) ≤
      (Fintype.card V : ℝ) ^ 2 * m := by
    intro i hi
    have hiL : 2 ^ i ≤ K :=
      (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans hL
    exact bad_mod hm hmN W Lp (pow_pos two_pos i) hiL
  have hbs := sum_le_sum hb
  rw [sum_range_succ, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hbs
  push_cast at hbs
  have h2 := mul_le_mul_of_nonneg_left havg hP
  rw [mul_add, mul_add] at h2
  linarith

public theorem tauMod_pow_le_two_mul {m Lp K L : ℕ} (hL : 2 ^ L ≤ K) (hK : K < 2 ^ (L + 1)) :
    tauMod m Lp (2 ^ L) ≤ 2 * tauMod m Lp K := by
  have hlam : 0 ≤ Real.log ((Lp : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Lp : (0 : ℝ) ≤ Lp)])
  have hc : (0 : ℝ) ≤ 16 * m * Real.log ((Lp : ℝ) + 2) := by positivity
  have hx : (0 : ℝ) < 2 ^ L := by positivity
  have hK0 : (0 : ℝ) < K := by
    have : 0 < K := lt_of_lt_of_le (pow_pos two_pos L) hL
    exact_mod_cast this
  have hK2 : (K : ℝ) ≤ 2 * 2 ^ L := by
    have : K ≤ 2 * 2 ^ L := by rw [pow_succ] at hK; omega
    exact_mod_cast this
  unfold tauMod
  push_cast
  rw [mul_div_assoc', div_le_div_iff₀ hx hK0]
  nlinarith

open Classical in

public theorem dense_uavg_variation_multiscale_log {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ) (a : V) (mem : Fin m → V)
    (hS : GroupHyp (thresholdGraph point 1) M₁ M₂ a mem) {K : ℕ} (hK : 0 < K)
    (C : Finset V) (ord : (Fin K → Fin N) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hC : ∀ u, ∀ x ∈ ord u, x ∈ C)
    (hs : ∀ u, ((ord u).map (prefixWord (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem)
      (fun i => modMap hm (u i)) (2 ^ Nat.log 2 K))).Pairwise (· ≤ ·))
    (Lp : ℕ) :
    ((Lp : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ r mem) (ord u)) ≤
      ((Lp : ℝ) + 2) ^ 8 * (6400 * m + 20665 * m * Real.log ((Lp : ℝ) + 2) * (K : ℝ) ^ 7 +
        4 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
          tauMod m Lp K) +
        ((Nat.log 2 K : ℝ) + 1) * ((Fintype.card V : ℝ) ^ 2 * m) := by
  set L := Nat.log 2 K with hLdef
  have hL : 2 ^ L ≤ K := Nat.pow_log_le_self 2 hK.ne'
  have hK2 : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h := dense_uavg_variation_multiscale hm hmN point M₁ M₂ r a mem hS hL C ord hnd hC hs Lp
  have hP : (0 : ℝ) ≤ ((Lp : ℝ) + 2) ^ 8 := by positivity
  have hlam : 0 ≤ Real.log ((Lp : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Lp : (0 : ℝ) ≤ Lp)])
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h7 : (2 : ℝ) ^ (7 * L) ≤ (K : ℝ) ^ 7 := by
    rw [mul_comm, pow_mul]
    have : (2 : ℝ) ^ L ≤ K := by exact_mod_cast hL
    exact pow_le_pow_left₀ (by positivity) this 7
  have hτ := tauMod_pow_le_two_mul (m := m) (Lp := Lp) hL hK2
  have hact : (0 : ℝ) ≤ ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) :=
    Nat.cast_nonneg _
  have e1 : 20665 * m * Real.log ((Lp : ℝ) + 2) * 2 ^ (7 * L) ≤
      20665 * m * Real.log ((Lp : ℝ) + 2) * (K : ℝ) ^ 7 :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have e2 : 2 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
      tauMod m Lp (2 ^ L) ≤
      4 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
      tauMod m Lp K := by nlinarith
  have e3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (6400 * (m : ℝ))) e1) e2) hP
  linarith

end Dense

section SparseMS

variable {V : Type*} [Fintype V] [DecidableEq V]

public theorem sparse_uavg_variation_multiscale [Nonempty V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K L : ℕ}
    (hL : 2 ^ L ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : (Fin K → V) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hs : ∀ u, ((ord u).map (prefixWord (sparseW point M₁ M₂ r sparse) u (2 ^ L))).Pairwise
      (· ≤ ·)) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        variation (sparseW point M₁ M₂ r sparse) (ord u)) ≤
      ((Fintype.card V : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * Fintype.card V +
        93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
          2 ^ (3 * L) +
        (Fintype.card V : ℝ) * tau (Fintype.card V) (2 ^ L)) +
        ((L : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3 := by
  set n := Fintype.card V with hn
  set W := sparseW point M₁ M₂ r sparse with hW
  set τ : ℕ → ℝ := fun i => tau n (2 ^ i) with hτdef
  have hτ : ∀ i, 0 ≤ τ i := fun i => tau_nonneg n (2 ^ i)
  set q : ℕ → (Fin K → V) → ℝ := fun k u => (prefixCount W u k : ℝ) with hq
  set Bd : ℕ → (Fin K → V) → ℝ := fun i u => badMass W u (τ i) (2 ^ i) with hBd
  have hpt : ∀ u : Fin K → V, variation W (ord u) ≤
      (n : ℝ) * q 1 u + ((∑ i ∈ range L, τ i * q (2 ^ (i + 1)) u) +
        ((∑ i ∈ range L, Bd i u + Bd L u) + (n : ℝ) * τ L)) := by
    intro u
    have h := multiscale_variation_le W u τ hτ (ord u) (hnd u) L (hs u)
    rw [sum_add_distrib] at h
    simp only [hq, hBd]
    linarith
  have havg := ImproveAudit.uavg_mono hpt
  simp only [ImproveAudit.uavg_add, ImproveAudit.uavg_mul_left, ImproveAudit.uavg_sum,
    ImproveAudit.uavg_const] at havg
  have hA0 : (0 : ℝ) ≤ (anchorConst 81 : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hq1 : ImproveAudit.uavg (q 1) ≤ (anchorConst 81 : ℝ) * 16 := by
    have h := uavg_sparse_prefixCount_le point M₁ M₂ r sparse
      ((Nat.one_le_two_pow).trans hL) occ
    norm_num at h
    exact h
  have hqi : ∀ i ∈ range L, τ i * ImproveAudit.uavg (q (2 ^ (i + 1))) ≤
      (anchorConst 81 : ℝ) * (tau n (2 ^ i) * ((2 : ℝ) ^ (i + 1) + 1) ^ 4) := by
    intro i hi
    have hiL : 2 ^ (i + 1) ≤ K :=
      (Nat.pow_le_pow_right two_pos (Nat.succ_le_of_lt (mem_range.1 hi))).trans hL
    have h := uavg_sparse_prefixCount_le point M₁ M₂ r sparse hiL occ
    push_cast at h
    have := mul_le_mul_of_nonneg_left h (hτ i)
    simp only [hτdef] at this ⊢
    linarith
  have hqs := sum_le_sum hqi
  rw [← mul_sum] at hqs
  have hgeo := sum_tau_pow_le n L
  have hgeo' := mul_le_mul_of_nonneg_left hgeo hA0
  have hb : ∀ i ∈ range (L + 1), ((n : ℝ) + 2) ^ 8 * ImproveAudit.uavg (Bd i) ≤ (n : ℝ) ^ 3 := by
    intro i hi
    have hiL : 2 ^ i ≤ K :=
      (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans hL
    have h := bad31 W Fintype.card_pos (pow_pos two_pos i) hiL
    have e : (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n := by ring
    rw [e]
    exact h
  have hbs := sum_le_sum hb
  rw [sum_range_succ, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hbs
  push_cast at hbs
  have hP : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 8 := by positivity
  have h1 := mul_le_mul_of_nonneg_left havg hP
  have hq1' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq1 hn0) hP
  have hqs' := mul_le_mul_of_nonneg_left (hqs.trans hgeo') hP
  rw [mul_add, mul_add, mul_add, mul_add] at h1
  have e : ((n : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * n +
      93 * (anchorConst 81 : ℝ) * n * Real.log ((n : ℝ) + 2) * 2 ^ (3 * L) + (n : ℝ) * τ L) =
      ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * ((anchorConst 81 : ℝ) * 16)) +
      ((n : ℝ) + 2) ^ 8 * ((anchorConst 81 : ℝ) *
        (93 * n * Real.log ((n : ℝ) + 2) * 2 ^ (3 * L))) +
      ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * τ L) := by ring
  simp only [hτdef] at e
  rw [e]
  linarith

public theorem sparse_uavg_variation_multiscale_sum [Nonempty V] {m : ℕ} (point : V → ℝ × ℝ)
    (M₁ M₂ : Fin m → Set V) (r : Fin m → ℤ) (sparse : V → Prop) [DecidablePred sparse]
    {K L : ℕ} (hL : 2 ^ L ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : Fin m → (Fin K → V) → List V) (hnd : ∀ j u, (ord j u).Nodup)
    (hs : ∀ j u, ((ord j u).map (prefixWord (sparseW point (M₁ j) (M₂ j) (r j) sparse) u
      (2 ^ L))).Pairwise (· ≤ ·)) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        ∑ j, variation (sparseW point (M₁ j) (M₂ j) (r j) sparse) (ord j u)) ≤
      m * (((Fintype.card V : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * Fintype.card V +
        93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
          2 ^ (3 * L) +
        (Fintype.card V : ℝ) * tau (Fintype.card V) (2 ^ L)) +
        ((L : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3) := by
  rw [ImproveAudit.uavg_sum, mul_sum]
  calc _ ≤ ∑ _j : Fin m, (((Fintype.card V : ℝ) + 2) ^ 8 *
          (16 * (anchorConst 81 : ℝ) * Fintype.card V +
            93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
              2 ^ (3 * L) +
            (Fintype.card V : ℝ) * tau (Fintype.card V) (2 ^ L)) +
          ((L : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3) :=
        sum_le_sum fun j _ => sparse_uavg_variation_multiscale point (M₁ j) (M₂ j) (r j) sparse
          hL occ (ord j) (hnd j) (hs j)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

public theorem sparse_sorted_prefix_of_key (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (sparse : V → Prop) {K : ℕ} (u : Fin K → V) {l : List V}
    (hs : l.Pairwise fun x y => sampleKey (sparseW point M₁ M₂ r sparse) u x ≤
      sampleKey (sparseW point M₁ M₂ r sparse) u y) (L : ℕ) :
    (l.map (prefixWord (sparseW point M₁ M₂ r sparse) u (2 ^ L))).Pairwise (· ≤ ·) :=
  pairwise_prefixWord _ u hs _

public theorem tau_pow_le_two_mul {n K L : ℕ} (hL : 2 ^ L ≤ K) (hK : K < 2 ^ (L + 1)) :
    tau n (2 ^ L) ≤ 2 * tau n K := by
  have hlam : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hc : (0 : ℝ) ≤ 8 * n * Real.log ((n : ℝ) + 2) := by positivity
  have hx : (0 : ℝ) < 2 ^ L := by positivity
  have hK0 : (0 : ℝ) < K := by
    have : 0 < K := lt_of_lt_of_le (pow_pos two_pos L) hL
    exact_mod_cast this
  have hK2 : (K : ℝ) ≤ 2 * 2 ^ L := by
    have : K ≤ 2 * 2 ^ L := by rw [pow_succ] at hK; omega
    exact_mod_cast this
  unfold tau
  push_cast
  rw [mul_div_assoc', div_le_div_iff₀ hx hK0]
  nlinarith

public theorem sparse_uavg_variation_multiscale_log [Nonempty V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K : ℕ} (hK : 0 < K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : (Fin K → V) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hs : ∀ u, ((ord u).map (prefixWord (sparseW point M₁ M₂ r sparse) u
      (2 ^ Nat.log 2 K))).Pairwise (· ≤ ·)) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        variation (sparseW point M₁ M₂ r sparse) (ord u)) ≤
      ((Fintype.card V : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * Fintype.card V +
        93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
          (K : ℝ) ^ 3 +
        2 * (Fintype.card V : ℝ) * tau (Fintype.card V) K) +
        ((Nat.log 2 K : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3 := by
  set L := Nat.log 2 K with hLdef
  have hL : 2 ^ L ≤ K := Nat.pow_log_le_self 2 hK.ne'
  have hK2 : K < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
  have h := sparse_uavg_variation_multiscale point M₁ M₂ r sparse hL occ ord hnd hs
  have hP : (0 : ℝ) ≤ ((Fintype.card V : ℝ) + 2) ^ 8 := by positivity
  have hlam : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ Fintype.card V)])
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ (anchorConst 81 : ℝ) := Nat.cast_nonneg _
  have h3 : (2 : ℝ) ^ (3 * L) ≤ (K : ℝ) ^ 3 := by
    rw [mul_comm, pow_mul]
    have : (2 : ℝ) ^ L ≤ K := by exact_mod_cast hL
    exact pow_le_pow_left₀ (by positivity) this 3
  have hτ := tau_pow_le_two_mul (n := Fintype.card V) hL hK2
  have e1 : 93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
      2 ^ (3 * L) ≤
      93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
      (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have e2 : (Fintype.card V : ℝ) * tau (Fintype.card V) (2 ^ L) ≤
      2 * (Fintype.card V : ℝ) * tau (Fintype.card V) K := by nlinarith
  have e3 := mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (le_refl (16 * (anchorConst 81 : ℝ) * (Fintype.card V : ℝ))) e1) e2) hP
  linarith

end SparseMS

end BeyondImp037Multiscale

#print axioms BeyondImp037Multiscale.diffPart_le_diffPart_add
#print axioms BeyondImp037Multiscale.adjSum_diffPart_step
#print axioms BeyondImp037Multiscale.prefixWord_eq_take
#print axioms BeyondImp037Multiscale.pairwise_prefixWord_of_le
#print axioms BeyondImp037Multiscale.adjSum_diffPart_dyadic
#print axioms BeyondImp037Multiscale.adjSum_smallPart_le_card
#print axioms BeyondImp037Multiscale.multiscale_variation_le
#print axioms BeyondImp037Multiscale.geom_sum_mul_le
#print axioms BeyondImp037Multiscale.tauMod_mul_pow_le
#print axioms BeyondImp037Multiscale.sum_tauMod_pow_le
#print axioms BeyondImp037Multiscale.tau_mul_pow_le
#print axioms BeyondImp037Multiscale.sum_tau_pow_le
#print axioms BeyondImp037Multiscale.dense_variation_multiscale_pointwise
#print axioms BeyondImp037Multiscale.dense_uavg_variation_multiscale
#print axioms BeyondImp037Multiscale.tauMod_pow_le_two_mul
#print axioms BeyondImp037Multiscale.dense_uavg_variation_multiscale_log
#print axioms BeyondImp037Multiscale.sparse_uavg_variation_multiscale
#print axioms BeyondImp037Multiscale.sparse_uavg_variation_multiscale_sum
#print axioms BeyondImp037Multiscale.sparse_sorted_prefix_of_key
#print axioms BeyondImp037Multiscale.tau_pow_le_two_mul
#print axioms BeyondImp037Multiscale.sparse_uavg_variation_multiscale_log
