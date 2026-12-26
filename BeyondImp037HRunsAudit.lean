module

public import BeyondImp036RunsAudit
public import BeyondImp037MultiscaleAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037HRuns

open Finset BaselineAudit ImproveAudit BeyondImp033Route BeyondImp033Bridge BeyondImp033Spec
  BeyondImp033Expect BeyondImp033Order BeyondImp033Charge BeyondImp033Layout BeyondImp033D
  BeyondImp033S4 BeyondImp036Partition BeyondImp036SparseVar BeyondImp036Dense
  BeyondImp036DenseVar BeyondImp036Sample BeyondImp036Anchor BeyondImp036Runs
  BeyondImp037Multiscale

section Dense

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in

public theorem dense_batch_uavg_multiscale (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (a : V) (r : ℤ)
    {N K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K) (C : Finset V)
    (B : DenseBatch (thresholdGraph point 1) M₁ M₂ a r N K k C) (Lp : ℕ) :
    ((Lp : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ r B.mem) (B.ord u)) ≤
      ((Lp : ℝ) + 2) ^ 8 * (6400 * B.m + 20665 * B.m * Real.log ((Lp : ℝ) + 2) * (k : ℝ) ^ 7 +
        4 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
          tauMod B.m Lp k) +
        ((Nat.log 2 k : ℝ) + 1) * ((Fintype.card V : ℝ) ^ 2 * B.m) := by
  set L := Nat.log 2 k with hLdef
  have hLk : 2 ^ L ≤ k := Nat.pow_log_le_self 2 hk0.ne'
  have hk2 : k < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hs : ∀ u : Fin K → Fin N, ((B.ord u).map (prefixWord
      (memberMatrix (thresholdGraph point 1) M₁ M₂ r B.mem)
      (fun i => modMap B.pos (u i)) (2 ^ L))).Pairwise (· ≤ ·) :=
    fun u => pairwise_prefixWord_of_le _ _ hLk (B.sorted u)
  have h := dense_uavg_variation_multiscale B.pos B.le point M₁ M₂ r a B.mem B.hyp
    (hLk.trans hk) C B.ord B.nodup B.sub hs Lp
  have hP : (0 : ℝ) ≤ ((Lp : ℝ) + 2) ^ 8 := by positivity
  have hlam : 0 ≤ Real.log ((Lp : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg Lp : (0 : ℝ) ≤ Lp)])
  have hmR : (0 : ℝ) ≤ B.m := Nat.cast_nonneg _
  have h7 : (2 : ℝ) ^ (7 * L) ≤ (k : ℝ) ^ 7 := by
    rw [mul_comm, pow_mul]
    have : (2 : ℝ) ^ L ≤ k := by exact_mod_cast hLk
    exact pow_le_pow_left₀ (by positivity) this 7
  have hτ := tauMod_pow_le_two_mul (m := B.m) (Lp := Lp) hLk hk2
  have hact : (0 : ℝ) ≤
      ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) :=
    Nat.cast_nonneg _
  have e1 : 20665 * (B.m : ℝ) * Real.log ((Lp : ℝ) + 2) * 2 ^ (7 * L) ≤
      20665 * B.m * Real.log ((Lp : ℝ) + 2) * (k : ℝ) ^ 7 :=
    mul_le_mul_of_nonneg_left h7 (by positivity)
  have e2 : 2 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
      tauMod B.m Lp (2 ^ L) ≤
      4 * ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) a r).card : ℝ) *
      tauMod B.m Lp k := by nlinarith
  have e3 := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (le_refl (6400 * (B.m : ℝ))) e1) e2) hP
  linarith

open Classical in

public theorem dense_total_uavg_multiscale {β ι : Type*} [DecidableEq ι]
    (point : V → ℝ × ℝ) (M₁ M₂ : Set V) {N K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K)
    (C : Finset V) (Lp : ℕ) (groups : Finset ι) (anchor : ι → V) (w : ι → ℕ) (ρ : ℕ)
    (batches : Finset β) (grp : β → ι) (rad : β → ℤ)
    (B : (b : β) → DenseBatch (thresholdGraph point 1) M₁ M₂ (anchor (grp b)) (rad b) N K k C)
    (hgrp : ∀ b ∈ batches, grp b ∈ groups)
    (hinj : ∀ b ∈ batches, ∀ b' ∈ batches, grp b = grp b' → rad b = rad b' → b = b')
    (hw : ∀ b ∈ batches, (B b).m ≤ w (grp b))
    (hρ : ∀ g ∈ groups, (batches.filter fun b => grp b = g).card ≤ ρ) :
    ((Lp : ℝ) + 2) ^ 8 * ∑ b ∈ batches, ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ (rad b) (B b).mem)
          ((B b).ord u)) ≤
      ((Lp : ℝ) + 2) ^ 8 * ((ρ * (6400 + 20665 * Real.log ((Lp : ℝ) + 2) * (k : ℝ) ^ 7) +
          256 * C.card * Real.log ((Lp : ℝ) + 2) / k) * ∑ g ∈ groups, (w g : ℝ)) +
        ρ * ((Nat.log 2 k : ℝ) + 1) * (Fintype.card V : ℝ) ^ 2 * ∑ g ∈ groups, (w g : ℝ) := by
  set P : ℝ := ((Lp : ℝ) + 2) ^ 8 with hPdef
  set lam : ℝ := Real.log ((Lp : ℝ) + 2) with hlam
  set V2 : ℝ := ((Nat.log 2 k : ℝ) + 1) * (Fintype.card V : ℝ) ^ 2 with hV2
  set Q : ℝ := 6400 + 20665 * lam * (k : ℝ) ^ 7 with hQ
  set c : ℝ := 64 * lam / k with hc
  set act : β → ℝ := fun b =>
    ((C.filter fun x => x ∈ activeShell (thresholdGraph point 1) (anchor (grp b)) (rad b)).card : ℝ) with hact
  set sw : ℝ := ∑ g ∈ groups, (w g : ℝ) with hsw
  have hlam0 : 0 ≤ lam := Real.log_nonneg (by linarith [(Nat.cast_nonneg Lp : (0 : ℝ) ≤ Lp)])
  have hP : 0 ≤ P := by positivity
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hc0 : 0 ≤ c := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hV20 : 0 ≤ V2 := by positivity
  have hb : ∀ b ∈ batches, P * ImproveAudit.uavg (fun u : Fin K → Fin N =>
      variation (memberMatrix (thresholdGraph point 1) M₁ M₂ (rad b) (B b).mem) ((B b).ord u)) ≤
      P * Q * (w (grp b) : ℝ) + P * c * ((w (grp b) : ℝ) * act b) + V2 * (w (grp b) : ℝ) := by
    intro b hbm
    have h := dense_batch_uavg_multiscale point M₁ M₂ (anchor (grp b)) (rad b) hk0 hk C (B b) Lp
    have hmw : ((B b).m : ℝ) ≤ w (grp b) := by exact_mod_cast hw b hbm
    have hact0 : 0 ≤ act b := Nat.cast_nonneg _
    have ht : 4 * act b * tauMod (B b).m Lp k = c * ((B b).m * act b) := by
      rw [hc]
      unfold tauMod
      field_simp
      ring
    have hq : 6400 * ((B b).m : ℝ) + 20665 * (B b).m * lam * (k : ℝ) ^ 7 = (B b).m * Q := by
      rw [hQ]; ring
    have h1 : ((B b).m : ℝ) * Q ≤ w (grp b) * Q := mul_le_mul_of_nonneg_right hmw hQ0
    have h2 : c * ((B b).m * act b) ≤ c * ((w (grp b) : ℝ) * act b) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmw hact0) hc0
    have h3 : V2 * (B b).m ≤ V2 * w (grp b) := mul_le_mul_of_nonneg_left hmw hV20
    have h' : P * ImproveAudit.uavg (fun u : Fin K → Fin N =>
        variation (memberMatrix (thresholdGraph point 1) M₁ M₂ (rad b) (B b).mem) ((B b).ord u)) ≤
        P * ((B b).m * Q + c * ((B b).m * act b)) + V2 * (B b).m := by
      have e : V2 * (B b).m = ((Nat.log 2 k : ℝ) + 1) * ((Fintype.card V : ℝ) ^ 2 * (B b).m) := by
        rw [hV2]; ring
      rw [← ht, ← hq, e]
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
    exact mul_le_mul_of_nonneg_left (fiber_active_le (thresholdGraph point 1) batches grp rad anchor hinj C g)
      (Nat.cast_nonneg _)
  have hPQ : 0 ≤ P * Q := mul_nonneg hP hQ0
  have hPc : 0 ≤ P * c := mul_nonneg hP hc0
  have k1 := mul_le_mul_of_nonneg_left hS1 hPQ
  have k2 := mul_le_mul_of_nonneg_left hS2 hPc
  have k3 := mul_le_mul_of_nonneg_left hS1 hV20
  have eq : P * ((ρ * Q + 256 * C.card * lam / k) * sw) + ρ * ((Nat.log 2 k : ℝ) + 1) *
      (Fintype.card V : ℝ) ^ 2 * sw =
      P * Q * (ρ * sw) + P * c * (4 * C.card * sw) + V2 * (ρ * sw) := by
    rw [hc, hV2]
    ring
  rw [eq]
  linarith

end Dense

section Sparse

variable {V : Type*} [Fintype V] [DecidableEq V]

public theorem sparse_uavg_variation_multiscale_key [Nonempty V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K : ℕ} (hK : 0 < K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : (Fin K → V) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hs : ∀ u, (ord u).Pairwise fun x y => sampleKey (sparseW point M₁ M₂ r sparse) u x ≤
      sampleKey (sparseW point M₁ M₂ r sparse) u y) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        variation (sparseW point M₁ M₂ r sparse) (ord u)) ≤
      ((Fintype.card V : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * Fintype.card V +
        93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
          (K : ℝ) ^ 3 +
        2 * (Fintype.card V : ℝ) * tau (Fintype.card V) K) +
        ((Nat.log 2 K : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3 :=
  sparse_uavg_variation_multiscale_log point M₁ M₂ r sparse hK occ ord hnd
    (fun u => sparse_sorted_prefix_of_key point M₁ M₂ r sparse u (hs u) _)

public theorem sparse_uavg_runs_multiscale [Nonempty V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (r : ℤ) (sparse : V → Prop) [DecidablePred sparse] {K : ℕ} (hK : 0 < K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : (Fin K → V) → List V) (hnd : ∀ u, (ord u).Nodup)
    (hs : ∀ u, (ord u).Pairwise fun x y => sampleKey (sparseW point M₁ M₂ r sparse) u x ≤
      sampleKey (sparseW point M₁ M₂ r sparse) u y) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        bitRuns3 (sparseSymbol point M₁ M₂ r sparse) (ord u)) ≤
      3 * (((Fintype.card V : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * Fintype.card V +
        93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
          (K : ℝ) ^ 3 +
        2 * (Fintype.card V : ℝ) * tau (Fintype.card V) K) +
        ((Nat.log 2 K : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3) +
      3 * (((Fintype.card V : ℝ) + 2) ^ 8 * Fintype.card V) := by
  have hv := sparse_uavg_variation_multiscale_key point M₁ M₂ r sparse hK occ ord hnd hs
  have hpt : ∀ u : Fin K → V, bitRuns3 (sparseSymbol point M₁ M₂ r sparse) (ord u) ≤
      3 * variation (sparseW point M₁ M₂ r sparse) (ord u) + 3 * (Fintype.card V : ℝ) :=
    fun u => bitRuns3_le _ (ord u)
  have havg := ImproveAudit.uavg_mono hpt
  rw [ImproveAudit.uavg_add, ImproveAudit.uavg_mul_left, ImproveAudit.uavg_const] at havg
  have hP : (0 : ℝ) ≤ ((Fintype.card V : ℝ) + 2) ^ 8 := by positivity
  have h1 := mul_le_mul_of_nonneg_left havg hP
  nlinarith [h1, hv]

public theorem sparse_uavg_variation_multiscale_key_sum [Nonempty V] {m : ℕ}
    (point : V → ℝ × ℝ) (M₁ M₂ : Fin m → Set V) (r : Fin m → ℤ) (sparse : V → Prop)
    [DecidablePred sparse] {K : ℕ} (hK : 0 < K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ sparse v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (ord : Fin m → (Fin K → V) → List V) (hnd : ∀ j u, (ord j u).Nodup)
    (hs : ∀ j u, (ord j u).Pairwise fun x y =>
      sampleKey (sparseW point (M₁ j) (M₂ j) (r j) sparse) u x ≤
        sampleKey (sparseW point (M₁ j) (M₂ j) (r j) sparse) u y) :
    ((Fintype.card V : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → V =>
        ∑ j, variation (sparseW point (M₁ j) (M₂ j) (r j) sparse) (ord j u)) ≤
      m * (((Fintype.card V : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * Fintype.card V +
        93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
          (K : ℝ) ^ 3 +
        2 * (Fintype.card V : ℝ) * tau (Fintype.card V) K) +
        ((Nat.log 2 K : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3) := by
  rw [ImproveAudit.uavg_sum, mul_sum]
  calc _ ≤ ∑ _j : Fin m, (((Fintype.card V : ℝ) + 2) ^ 8 *
          (16 * (anchorConst 81 : ℝ) * Fintype.card V +
            93 * (anchorConst 81 : ℝ) * Fintype.card V * Real.log ((Fintype.card V : ℝ) + 2) *
              (K : ℝ) ^ 3 +
            2 * (Fintype.card V : ℝ) * tau (Fintype.card V) K) +
          ((Nat.log 2 K : ℝ) + 1) * (Fintype.card V : ℝ) ^ 3) :=
        sum_le_sum fun j _ => sparse_uavg_variation_multiscale_key point (M₁ j) (M₂ j) (r j)
          sparse hK occ (ord j) (hnd j) (hs j)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Sparse

section Expect

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

public theorem hRuns37_uavg_le (hn : 0 < n) (hD : 0 < D) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ D ^ 2)
    (hval : L.Valid ctx.point ctx.Δ) (t : Fin ctx.σ) (Js : Finset ℕ)
    (Ps : ℕ → Finset (Fin L.count))
    (π : ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ j ∈ Js, ∀ u : Fin (D ^ 2) → Fin n, (ordList (π j none u)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y)
    (hde : ∀ j ∈ Js, ∀ g : Fin L.G, ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty)
      (u : Fin (D ^ 2) → Fin n),
      ((ordList (π j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) k)).Pairwise (· ≤ ·)) :
    ((n : ℝ) + 2) ^ 8 * uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ)) ≤
      Js.card * (3 * (((n : ℝ) + 2) ^ 8 * (16 * (anchorConst 81 : ℝ) * n +
          93 * (anchorConst 81 : ℝ) * n * Real.log ((n : ℝ) + 2) * (((D ^ 2 : ℕ) : ℝ)) ^ 3 +
          2 * (n : ℝ) * tau n (D ^ 2)) +
          ((Nat.log 2 (D ^ 2) : ℝ) + 1) * (n : ℝ) ^ 3) + 3 * (((n : ℝ) + 2) ^ 8 * n)) +
        3 * (((n : ℝ) + 2) ^ 8 * ((Js.card * (6400 + 20665 * Real.log ((n : ℝ) + 2) *
            (k : ℝ) ^ 7) + 256 * n * Real.log ((n : ℝ) + 2) / k) * n) +
          Js.card * ((Nat.log 2 k : ℝ) + 1) * (n : ℝ) ^ 2 * n) +
        3 * (((n : ℝ) + 2) ^ 8 * (Js.card * n)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  choose anchor hanchor using hval.grp_surj
  set P : ℝ := ((n : ℝ) + 2) ^ 8 with hP
  have hP0 : 0 ≤ P := by positivity
  set dbat := denseBatches ctx L D Js t Ps with hdbat
  have hmem : ∀ b ∈ dbat, (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2).Nonempty :=
    fun b hb => (mem_filter.1 hb).2
  have hJ : ∀ b ∈ dbat, b.1 ∈ Js := fun b hb => (mem_product.1 (mem_filter.1 hb).1).1
  set Spar : ℕ → (Fin (D ^ 2) → Fin n) → ℝ := fun j u =>
    bitRuns3 (sparseSymbol ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
      (ordList (π j none u)) with hSpar
  set mb : ℕ × Fin L.G → ℕ := fun b => (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2).card
    with hmb
  set Var : ℕ × Fin L.G → (Fin (D ^ 2) → Fin n) → ℝ := fun b u =>
    variation (memberMatrix (thresholdGraph ctx.point 1) (auxM₁ ctx t) (auxM₂ ctx t)
      (ctx.radius b.1) (denseMem L (denseSet ctx L D b.1 (t.val + 1) (Ps b.1) b.2)))
      (ordList (π b.1 (some b.2) u)) with hVar

  have hpt : ∀ u : Fin (D ^ 2) → Fin n,
      ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ) ≤
        ∑ j ∈ Js, Spar j u + ∑ b ∈ dbat.attach, (3 * Var b.1 u + 3 * (mb b.1 : ℝ)) := by
    intro u
    have h1 : ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ) ≤
        ∑ j ∈ Js, (Spar j u + ∑ g : Fin L.G, bitRuns3
          (densePair ctx L j t (denseSet ctx L D j (t.val + 1) (Ps j) g))
          (ordList (π j (some g) u))) :=
      sum_le_sum fun j _ => hRunsRound_le_bitRuns3 ctx L D j t (Ps j) (fun b => π j b u)
    rw [sum_add_distrib, sum_dense_eq ctx L D Js t Ps _
      (fun j g h => bitRuns3_densePair_empty ctx L j t h _),
      ← sum_attach dbat] at h1
    refine h1.trans (add_le_add le_rfl (sum_le_sum fun b _ => ?_))
    have := bitRuns3_le (densePair ctx L b.1.1 t
      (denseSet ctx L D b.1.1 (t.val + 1) (Ps b.1.1) b.1.2)) (ordList (π b.1.1 (some b.1.2) u))
    rw [Fintype.card_fin] at this
    exact this
  have havg := uavg_mono hpt
  have e : uavg (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j ∈ Js, Spar j u + ∑ b ∈ dbat.attach, (3 * Var b.1 u + 3 * (mb b.1 : ℝ))) =
      ∑ j ∈ Js, uavg (Spar j) + (3 * ∑ b ∈ dbat.attach, uavg (Var b.1) +
        3 * ∑ b ∈ dbat.attach, (mb b.1 : ℝ)) := by
    rw [uavg_add, uavg_sum, uavg_sum]
    simp only [uavg_add, uavg_mul_left, uavg_const]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [e] at havg

  have hS : P * ∑ j ∈ Js, uavg (Spar j) ≤
      Js.card * (3 * (P * (16 * (anchorConst 81 : ℝ) * n +
          93 * (anchorConst 81 : ℝ) * n * Real.log ((n : ℝ) + 2) * (((D ^ 2 : ℕ) : ℝ)) ^ 3 +
          2 * (n : ℝ) * tau n (D ^ 2)) +
          ((Nat.log 2 (D ^ 2) : ℝ) + 1) * (n : ℝ) ^ 3) + 3 * (P * n)) := by
    rw [mul_sum]
    have : ∀ j ∈ Js, P * uavg (Spar j) ≤
        3 * (P * (16 * (anchorConst 81 : ℝ) * n +
          93 * (anchorConst 81 : ℝ) * n * Real.log ((n : ℝ) + 2) * (((D ^ 2 : ℕ) : ℝ)) ^ 3 +
          2 * (n : ℝ) * tau n (D ^ 2)) +
          ((Nat.log 2 (D ^ 2) : ℝ) + 1) * (n : ℝ) ^ 3) + 3 * (P * n) := by
      intro j hj
      have h := sparse_uavg_runs_multiscale ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (SparseCentre L D) (K := D ^ 2) (by positivity)
        (occ_sparseCentre' hval D) (fun u => ordList (π j none u)) (fun u => ordList_nodup _)
        (hsp j hj)
      simp only [Fintype.card_fin] at h
      exact h
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]

  let B : (b : {b // b ∈ dbat}) → DenseBatch (thresholdGraph ctx.point 1) (auxM₁ ctx t)
      (auxM₂ ctx t) (anchor b.1.2) (ctx.radius b.1.1) n (D ^ 2) k univ := fun b =>
    { m := mb b.1
      pos := card_pos.2 (hmem b.1 b.2)
      le := (card_le_univ _).trans (by simp)
      mem := denseMem L (denseSet ctx L D b.1.1 (t.val + 1) (Ps b.1.1) b.1.2)
      hyp := denseSet_groupHyp ctx L D hval anchor hanchor b.1.1 t (Ps b.1.1) b.1.2
      ord := fun u => ordList (π b.1.1 (some b.1.2) u)
      nodup := fun u => ordList_nodup _
      sub := fun _ _ _ => mem_univ _
      sorted := hde b.1.1 (hJ b.1 b.2) b.1.2 (hmem b.1 b.2) }
  have hD5 := dense_total_uavg_multiscale ctx.point (auxM₁ ctx t) (auxM₂ ctx t) hk0 hk
    (univ : Finset (Fin n)) n (denseGroups L D) anchor (fun g => L.groupSize g) Js.card
    dbat.attach (fun b => b.1.2) (fun b => ctx.radius b.1.1) B
    (fun b _ => by
      obtain ⟨v, hv⟩ := hmem b.1 b.2
      simp only [denseGroups, mem_filter, mem_univ, true_and]
      exact (batchOf_eq_some_iff.1 (mem_filter.1 hv).2).1)
    (fun b _ b' _ hg hr => by
      have hr' : ((b.1.1 : ℕ) : ℤ) = b'.1.1 := by
        simp only [Section74Context.radius] at hr
        linarith
      exact Subtype.ext (Prod.ext (by exact_mod_cast hr') hg))
    (fun b _ => card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and]
      exact (batchOf_eq_some_iff.1 (mem_filter.1 hv).2).2)
    (fun g _ => card_le_card_of_injOn (fun b => b.1.1)
      (fun b _ => hJ b.1 b.2)
      (fun b hb b' hb' h => by
        have hg := (mem_filter.1 hb).2
        have hg' := (mem_filter.1 hb').2
        exact Subtype.ext (Prod.ext h (hg.trans hg'.symm))))
  simp only [card_univ, Fintype.card_fin] at hD5
  have hW : ∑ g ∈ denseGroups L D, ((L.groupSize g : ℕ) : ℝ) ≤ n := by
    exact_mod_cast sum_groupSize_le L (denseGroups L D)
  have hlam : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hcoef : 0 ≤ (Js.card : ℝ) * (6400 + 20665 * Real.log ((n : ℝ) + 2) * (k : ℝ) ^ 7) +
      256 * n * Real.log ((n : ℝ) + 2) / k := by positivity
  have hDv : P * ∑ b ∈ dbat.attach, uavg (Var b.1) ≤
      P * ((Js.card * (6400 + 20665 * Real.log ((n : ℝ) + 2) * (k : ℝ) ^ 7) +
        256 * n * Real.log ((n : ℝ) + 2) / k) * n) +
        Js.card * ((Nat.log 2 k : ℝ) + 1) * (n : ℝ) ^ 2 * n := by
    refine le_trans hD5 ?_
    have a1 := mul_le_mul_of_nonneg_left hW hcoef
    have a2 := mul_le_mul_of_nonneg_left a1 hP0
    have a3 := mul_le_mul_of_nonneg_left hW
      (by positivity : (0 : ℝ) ≤ (Js.card : ℝ) * ((Nat.log 2 k : ℝ) + 1) * (n : ℝ) ^ 2)
    linarith

  have hM : ∑ b ∈ dbat.attach, (mb b.1 : ℝ) ≤ Js.card * n := by
    rw [sum_attach dbat (fun b => (mb b : ℝ)),
      ← sum_dense_eq ctx L D Js t Ps
        (fun j g => ((denseSet ctx L D j (t.val + 1) (Ps j) g).card : ℝ))
        (fun j g h => by simp [h])]
    have : ∀ j ∈ Js, ∑ g : Fin L.G, ((denseSet ctx L D j (t.val + 1) (Ps j) g).card : ℝ) ≤ n :=
      fun j _ => by exact_mod_cast sum_card_denseSet_le ctx L D j (t.val + 1) (Ps j)
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul]
  have hM' := mul_le_mul_of_nonneg_left hM hP0
  have havg' := mul_le_mul_of_nonneg_left havg hP0
  have e2 : P * (∑ j ∈ Js, uavg (Spar j) + (3 * ∑ b ∈ dbat.attach, uavg (Var b.1) +
      3 * ∑ b ∈ dbat.attach, (mb b.1 : ℝ))) =
      P * ∑ j ∈ Js, uavg (Spar j) + 3 * (P * ∑ b ∈ dbat.attach, uavg (Var b.1)) +
        3 * (P * ∑ b ∈ dbat.attach, (mb b.1 : ℝ)) := by ring
  rw [e2] at havg'
  linarith [havg', hS, hDv, hM']

public theorem half_le_log_add_two (n : ℕ) : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + 2) := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := Real.one_sub_inv_le_log_of_pos (x := (n : ℝ) + 2) (by linarith)
  have h2 : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

public theorem hRuns37_arith (P N d ρ lam C E Ls Ld : ℝ) (hP0 : 0 < P) (hN1 : 1 ≤ N)
    (hd1 : 1 ≤ d) (hρ : ρ ≤ 6 * d) (hlam2 : 1 / 2 ≤ lam) (hC : 0 ≤ C)
    (hLs : Ls + 1 ≤ d ^ 2) (hLd : Ld + 1 ≤ d) (hLs0 : 0 ≤ Ls) (hLd0 : 0 ≤ Ld) (hN3 : N ^ 3 ≤ P)
    (hE : E = (d + 1) ^ 8) :
    P * (48 * C * N * ρ + 279 * C * N * lam * ρ * d ^ 6 + 48 * N ^ 2 * lam * ρ / d ^ 2 +
        19206 * ρ * N + 61995 * lam * d ^ 7 * ρ * N + 768 * N ^ 2 * lam / d) +
      (3 * ρ * (Ls + 1) * N ^ 3 + 3 * ρ * (Ld + 1) * N ^ 3) ≤
      P * ((2250 * C + 602514) * N * E * lam + 1056 * N ^ 2 * lam / d) := by
  have hN0 : 0 ≤ N := by linarith
  have hd0 : 0 < d := by linarith
  have hlam0 : 0 ≤ lam := by linarith
  have hpow : ∀ i ≤ 8, d ^ i ≤ E := by
    intro i hi
    rw [hE]
    calc d ^ i ≤ d ^ 8 := pow_le_pow_right₀ hd1 hi
      _ ≤ (d + 1) ^ 8 := pow_le_pow_left₀ hd0.le (by linarith) 8
  have hE1 := hpow 1 (by norm_num)
  have hE3 := hpow 3 (by norm_num)
  have hE7 := hpow 7 (by norm_num)
  have hE8 := hpow 8 (by norm_num)
  rw [pow_one] at hE1
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hd2 : d ≤ d ^ 2 := le_self_pow₀ hd1 (by norm_num)
  have hd3 : d ^ 2 ≤ d ^ 3 := pow_le_pow_right₀ hd1 (by norm_num)
  have hd60 : 0 ≤ d ^ 6 := by positivity
  have hd70 : 0 ≤ d ^ 7 := by positivity
  have hd20 : 0 < d ^ 2 := by positivity
  clear hE
  have hρE : ρ ≤ 12 * E * lam := by
    have : 6 * E ≤ 12 * E * lam := by nlinarith
    linarith
  have t1 : 48 * C * N * ρ ≤ 576 * C * N * E * lam := by
    have b := mul_le_mul_of_nonneg_left hρE (by positivity : (0 : ℝ) ≤ 48 * C * N)
    linarith
  have t2 : 279 * C * N * lam * ρ * d ^ 6 ≤ 1674 * C * N * lam * E := by
    have a : ρ * d ^ 6 ≤ 6 * E := by
      have := mul_le_mul_of_nonneg_right hρ hd60
      have e : 6 * d * d ^ 6 = 6 * d ^ 7 := by ring
      linarith
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 279 * C * N * lam)
    linarith
  have t3 : 48 * N ^ 2 * lam * ρ / d ^ 2 ≤ 288 * N ^ 2 * lam / d := by
    rw [div_le_div_iff₀ hd20 hd0]
    have hx : 0 ≤ 48 * N ^ 2 * lam := by positivity
    have := mul_le_mul_of_nonneg_left hρ hx
    have e : 288 * N ^ 2 * lam * d ^ 2 = (48 * N ^ 2 * lam * (6 * d)) * d := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this hd0.le
  have t4 : 19206 * ρ * N ≤ 230472 * N * E * lam := by
    have b := mul_le_mul_of_nonneg_left hρE (by positivity : (0 : ℝ) ≤ 19206 * N)
    linarith
  have t5 : 61995 * lam * d ^ 7 * ρ * N ≤ 371970 * N * E * lam := by
    have a : d ^ 7 * ρ ≤ 6 * E := by
      have := mul_le_mul_of_nonneg_left hρ hd70
      have e : d ^ 7 * (6 * d) = 6 * d ^ 8 := by ring
      linarith
    have b := mul_le_mul_of_nonneg_left a (by positivity : (0 : ℝ) ≤ 61995 * lam * N)
    linarith
  have r1 : 3 * ρ * (Ls + 1) * N ^ 3 + 3 * ρ * (Ld + 1) * N ^ 3 ≤ P * (72 * N * E * lam) := by
    have a : 3 * ρ * (Ls + 1) + 3 * ρ * (Ld + 1) ≤ 36 * d ^ 3 := by
      have h1 := mul_le_mul hρ hLs (by positivity) (by positivity)
      have h2 := mul_le_mul hρ hLd (by positivity) (by positivity)
      have e1 : 6 * d * d ^ 2 = d ^ 3 * 6 := by ring
      have e2 : 6 * d * d = 6 * d ^ 2 := by ring
      linarith
    have b : 36 * d ^ 3 ≤ 72 * N * E * lam := by
      have b1 : d ^ 3 ≤ N * E := by nlinarith
      have b2 : 36 * (N * E) ≤ 72 * N * E * lam := by
        have : 0 ≤ N * E := by positivity
        nlinarith
      linarith
    have c : (3 * ρ * (Ls + 1) + 3 * ρ * (Ld + 1)) * N ^ 3 ≤ (72 * N * E * lam) * P :=
      mul_le_mul (a.trans b) hN3 (by positivity) (by positivity)
    linarith
  have i1 : 48 * C * N * ρ + 279 * C * N * lam * ρ * d ^ 6 + 48 * N ^ 2 * lam * ρ / d ^ 2 +
      19206 * ρ * N + 61995 * lam * d ^ 7 * ρ * N + 768 * N ^ 2 * lam / d ≤
      (2250 * C + 602514) * N * E * lam + 1056 * N ^ 2 * lam / d - 72 * N * E * lam := by
    have e : 1056 * N ^ 2 * lam / d = 288 * N ^ 2 * lam / d + 768 * N ^ 2 * lam / d := by ring
    rw [e]
    linarith
  have i2 := mul_le_mul_of_nonneg_left i1 hP0.le
  have e3 : P * ((2250 * C + 602514) * N * E * lam + 1056 * N ^ 2 * lam / d -
      72 * N * E * lam) = P * ((2250 * C + 602514) * N * E * lam + 1056 * N ^ 2 * lam / d) -
      P * (72 * N * E * lam) := by ring
  linarith

public theorem hRuns37_uavg_le_D (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    (t : Fin ctx.σ) (Js : Finset ℕ) (hJs : Js.card ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ j ∈ Js, ∀ u : Fin (D ^ 2) → Fin n, (ordList (π j none u)).Pairwise fun x y =>
      sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j) (SparseCentre L D))
          u y)
    (hde : ∀ j ∈ Js, ∀ g : Fin L.G, ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty)
      (u : Fin (D ^ 2) → Fin n),
      ((ordList (π j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j ∈ Js, (hRunsRound ctx L D j t (Ps j) (fun b => π j b u) : ℝ)) ≤
      (2250 * (anchorConst 81 : ℝ) + 602514) * n * ((D : ℝ) + 1) ^ 8 *
          Real.log ((n : ℝ) + 2) +
        1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D := by
  have h := hRuns37_uavg_le ctx L D hn hD hD (Nat.le_self_pow two_ne_zero D) hval t Js Ps π hsp hde
  have hP0 : (0 : ℝ) < ((n : ℝ) + 2) ^ 8 := by positivity
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hρ : (Js.card : ℝ) ≤ 6 * D := by
    have : (Js.card : ℝ) ≤ 5 * D + 1 := by exact_mod_cast hJs
    linarith
  have hLs : ((Nat.log 2 (D ^ 2) : ℕ) : ℝ) + 1 ≤ (D : ℝ) ^ 2 := by
    have h1 : Nat.log 2 (D ^ 2) + 1 ≤ D ^ 2 := Nat.log_lt_self 2 (x := D ^ 2) (by positivity)
    exact_mod_cast h1
  have hLd : ((Nat.log 2 D : ℕ) : ℝ) + 1 ≤ (D : ℝ) := by
    have h1 : Nat.log 2 D + 1 ≤ D := Nat.log_lt_self 2 (x := D) hD.ne'
    exact_mod_cast h1
  have hN3 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 2) ^ 8 := by
    have := cube_le_add_two_pow_eight (x := (n : ℝ)) (Nat.cast_nonneg n)
    nlinarith
  have hcast : (((D ^ 2 : ℕ) : ℕ) : ℝ) = (D : ℝ) ^ 2 := by push_cast; ring
  have htau : tau n (D ^ 2) = 8 * (n : ℝ) * Real.log ((n : ℝ) + 2) / (D : ℝ) ^ 2 := by
    unfold tau
    rw [hcast]
  rw [hcast, htau] at h
  have ar := hRuns37_arith (((n : ℝ) + 2) ^ 8) n D Js.card (Real.log ((n : ℝ) + 2))
    (anchorConst 81 : ℝ) (((D : ℝ) + 1) ^ 8) (Nat.log 2 (D ^ 2) : ℕ) (Nat.log 2 D : ℕ) hP0 hN1
    hd1 hρ (half_le_log_add_two n) (Nat.cast_nonneg _) hLs hLd
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN3 rfl
  have key := h.trans (le_of_eq (by ring) |>.trans ar)
  exact le_of_mul_le_mul_left key hP0

end Expect

section Combined

variable {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (D : ℕ)

@[expose] public noncomputable def hRunsBound37 (σ n D : ℕ) : ℝ :=
  σ * ((2250 * (anchorConst 81 : ℝ) + 602514) * n * ((D : ℝ) + 1) ^ 8 *
      Real.log ((n : ℝ) + 2) +
    1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D)

@[expose] public noncomputable def runsBound37 (σ n D : ℕ) : ℝ :=
  ordinaryBound36 σ n D + hRunsBound37 σ n D

public theorem uavg_hRuns37_le (hn : 0 < n) (hD : 0 < D) (hval : L.Valid ctx.point ctx.Δ)
    {m : ℕ} (hm : m ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j : Fin m, ∑ t : Fin ctx.σ, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) ≤
      hRunsBound37 ctx.σ n D := by
  have e : (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j : Fin m, ∑ t : Fin ctx.σ, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) =
      fun u => ∑ t : Fin ctx.σ, ∑ j ∈ range m,
        (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ) := by
    funext u
    rw [sum_comm]
    exact sum_congr rfl fun t _ => Fin.sum_univ_eq_sum_range
      (fun j => (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ)) m
  rw [e, uavg_sum]
  unfold hRunsBound37
  calc _ ≤ ∑ _t : Fin ctx.σ, ((2250 * (anchorConst 81 : ℝ) + 602514) * n *
          ((D : ℝ) + 1) ^ 8 * Real.log ((n : ℝ) + 2) +
        1056 * (n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / D) :=
        sum_le_sum fun t _ => hRuns37_uavg_le_D ctx L D hn hD hval t (range m)
          (by rw [card_range]; exact hm) Ps (π t) (hsp t) (hde t)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

public theorem uavg_runs37_le (hn : 0 < n) (hD : 1 ≤ D) (hval : L.Valid ctx.point ctx.Δ)
    {m : ℕ} (hm : m ≤ 5 * D + 1) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → (Fin (D ^ 2) → Fin n) → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ u : Fin (D ^ 2) → Fin n,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L D)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ range m, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L D j (t.val + 1) (Ps j) g).Nonempty) (u : Fin (D ^ 2) → Fin n),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L D j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) D)).Pairwise (· ≤ ·)) :
    uavg (fun u : Fin (D ^ 2) → Fin n =>
        ∑ j : Fin m, (runs36 ctx L D j (Ps j) (fun t b => π t j b u) u : ℝ)) ≤
      runsBound37 ctx.σ n D := by
  have e : (fun u : Fin (D ^ 2) → Fin n =>
      ∑ j : Fin m, (runs36 ctx L D j (Ps j) (fun t b => π t j b u) u : ℝ)) =
      fun u => ∑ j : Fin m, (ordinaryRuns36 ctx j u : ℝ) +
        ∑ j : Fin m, ∑ t : Fin ctx.σ, (hRunsRound ctx L D j t (Ps j) (fun b => π t j b u) : ℝ) := by
    funext u
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold runs36
    push_cast
    rfl
  rw [e, uavg_add]
  unfold runsBound37
  exact add_le_add (uavg_ordinaryRuns36_le ctx hn hD hm)
    (uavg_hRuns37_le ctx L D hn (by omega) hval hm Ps π hsp hde)

public theorem uavg_activeRuns37_le (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hval : L.Valid ctx.point ctx.Δ) (Ps : ℕ → Finset (Fin L.count))
    (π : Fin ctx.σ → ℕ → Option (Fin L.G) → Draws33 ctx → Fin n ≃ Fin n)
    (hsp : ∀ t : Fin ctx.σ, ∀ j ∈ range ctx.activeRounds, ∀ u : Draws33 ctx,
      (ordList (π t j none u)).Pairwise fun x y =>
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L ctx.Δ)) u x ≤
        sampleKey (sparseW ctx.point (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
          (SparseCentre L ctx.Δ)) u y)
    (hde : ∀ t : Fin ctx.σ, ∀ j ∈ range ctx.activeRounds, ∀ g : Fin L.G,
      ∀ (h : (denseSet ctx L ctx.Δ j (t.val + 1) (Ps j) g).Nonempty) (u : Draws33 ctx),
      ((ordList (π t j (some g) u)).map (prefixWord (memberMatrix (thresholdGraph ctx.point 1)
        (auxM₁ ctx t) (auxM₂ ctx t) (ctx.radius j)
        (denseMem L (denseSet ctx L ctx.Δ j (t.val + 1) (Ps j) g)))
        (fun i => modMap (card_pos.2 h) (u i)) ctx.Δ)).Pairwise (· ≤ ·)) :
    uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (Ps j) (fun t b => π t j b u) u else 0) : ℕ) : ℝ)) ≤
      runsBound37 ctx.σ n ctx.Δ := by
  have hmono : uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then
          runs36 ctx L ctx.Δ j (Ps j) (fun t b => π t j b u) u else 0) : ℕ) : ℝ)) ≤
      uavg (fun u : Fin (ctx.Δ ^ 2) → Fin n ↦ ∑ j : Fin ctx.activeRounds,
        (runs36 ctx L ctx.Δ j (Ps j) (fun t b => π t j b u) u : ℝ)) := by
    refine uavg_mono fun u ↦ ?_
    have h := as31_sum_ite_le_range ctx.rounds ctx.activeRounds
      (fun i ↦ runs36 ctx L ctx.Δ i (Ps i) (fun t b => π t i b u) u)
    beta_reduce at h
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact_mod_cast h
  exact hmono.trans (uavg_runs37_le ctx L ctx.Δ hn hΔ hval
    (by have := ctx.rounds_spec.2.2.2.1; omega) Ps π hsp hde)

end Combined

public theorem hRunsBound37_le_shape (σ n D : ℕ) (hD : 1 ≤ D) :
    hRunsBound37 σ n D ≤
      (2250 * (anchorConst 81 : ℝ) + 602514) * σ * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 / D) := by
  unfold hRunsBound37
  set c : ℝ := 2250 * (anchorConst 81 : ℝ) + 602514 with hc
  set lam := Real.log ((n : ℝ) + 2)
  have hC : (0 : ℝ) ≤ (anchorConst 81 : ℝ) := Nat.cast_nonneg _
  have hc1 : (1056 : ℝ) ≤ c := by rw [hc]; linarith
  have hlam : 0 ≤ lam := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hx : 0 ≤ (σ : ℝ) * ((n : ℝ) ^ 2 * lam / D) := by positivity
  have h1 : (1056 : ℝ) * ((σ : ℝ) * ((n : ℝ) ^ 2 * lam / D)) ≤
      c * ((σ : ℝ) * ((n : ℝ) ^ 2 * lam / D)) := mul_le_mul_of_nonneg_right hc1 hx
  have e1 : (σ : ℝ) * (c * n * ((D : ℝ) + 1) ^ 8 * lam + 1056 * (n : ℝ) ^ 2 * lam / D) =
      c * σ * lam * ((n : ℝ) * ((D : ℝ) + 1) ^ 8) +
        1056 * ((σ : ℝ) * ((n : ℝ) ^ 2 * lam / D)) := by ring
  have e2 : c * σ * lam * ((n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 / D) =
      c * σ * lam * ((n : ℝ) * ((D : ℝ) + 1) ^ 8) +
        c * ((σ : ℝ) * ((n : ℝ) ^ 2 * lam / D)) := by ring
  rw [e1, e2]
  linarith

public theorem hRunsBound37_le_pow8 (σ n D : ℕ) (hD : 1 ≤ D) :
    hRunsBound37 σ n D ≤
      256 * (2250 * (anchorConst 81 : ℝ) + 602514) * σ * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * (D : ℝ) ^ 8 + (n : ℝ) ^ 2 / D) := by
  refine (hRunsBound37_le_shape σ n D hD).trans ?_
  set c : ℝ := 2250 * (anchorConst 81 : ℝ) + 602514 with hc
  have hC : (0 : ℝ) ≤ (anchorConst 81 : ℝ) := Nat.cast_nonneg _
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hlam : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hq : ((D : ℝ) + 1) ^ 8 ≤ 256 * (D : ℝ) ^ 8 := by
    calc ((D : ℝ) + 1) ^ 8 ≤ (2 * (D : ℝ)) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
      _ = 256 * (D : ℝ) ^ 8 := by ring
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hy : 0 ≤ (n : ℝ) ^ 2 / D := by positivity
  have h1 : (n : ℝ) * ((D : ℝ) + 1) ^ 8 + (n : ℝ) ^ 2 / D ≤
      256 * ((n : ℝ) * (D : ℝ) ^ 8 + (n : ℝ) ^ 2 / D) := by
    have := mul_le_mul_of_nonneg_left hq hN
    nlinarith
  have hk : 0 ≤ c * σ * Real.log ((n : ℝ) + 2) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hk
  linarith

end BeyondImp037HRuns

#print axioms BeyondImp037HRuns.dense_batch_uavg_multiscale
#print axioms BeyondImp037HRuns.dense_total_uavg_multiscale
#print axioms BeyondImp037HRuns.sparse_uavg_variation_multiscale_key
#print axioms BeyondImp037HRuns.sparse_uavg_runs_multiscale
#print axioms BeyondImp037HRuns.sparse_uavg_variation_multiscale_key_sum
#print axioms BeyondImp037HRuns.hRuns37_uavg_le
#print axioms BeyondImp037HRuns.half_le_log_add_two
#print axioms BeyondImp037HRuns.hRuns37_arith
#print axioms BeyondImp037HRuns.hRuns37_uavg_le_D
#print axioms BeyondImp037HRuns.uavg_hRuns37_le
#print axioms BeyondImp037HRuns.uavg_runs37_le
#print axioms BeyondImp037HRuns.uavg_activeRuns37_le
#print axioms BeyondImp037HRuns.hRunsBound37_le_shape
#print axioms BeyondImp037HRuns.hRunsBound37_le_pow8
