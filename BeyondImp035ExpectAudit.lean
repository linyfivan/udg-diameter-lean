module

public import BeyondImp035S4Audit
public import BeyondImp033ExpectAudit

set_option linter.unusedSectionVars false

namespace BeyondImp035Expect

open Finset BeyondImp033 BeyondImp033D BeyondImp033S4 BeyondImp035S4 BeyondImp033Order
  BeyondImp033Expect BaselineAudit

public theorem sum_prefix_words_le_full {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) {K k m : ℕ} (u : Fin K → V) (hk : k ≤ K) (ρ : Fin m → ℤ)
    (hρ : Function.Injective ρ) (columns : Finset V) (D : ℕ) :
    (D + 1) * ∑ j, (columns.image
        (auxWord (thresholdGraph point 1) M₁ M₂ (ρ j) (Fin.take k hk u))).card ≤
      7 * 6 ^ 6 * (m * (D + 1)) * (k + 1) ^ 6 +
        6 ^ 7 * 1244160 * m * (k + 1) ^ 5 * (D + 1) ^ 3 +
        6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * columns.card := by
  calc _ ≤ (D + 1) * m * (7 * 6 ^ 6 * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * (k + 1) ^ 5 * (D + 1) ^ 2 +
        6 ^ 8 * 4976640 * (k + 1) ^ 4 * (D + 1) ^ 4) + 2 * k * columns.card :=
        sum_udg_words_le_full point M₁ M₂ (Fin.take k hk u) ρ hρ columns D
    _ = _ := by ring

public theorem trace35_ctx {n : ℕ} (ctx : Section74Context n) (M₁ M₂ : Set (Fin n)) {K k m : ℕ}
    (u : Fin K → Fin n) (hk : k ≤ K) (D : ℕ) :
    (D + 1) * ∑ j : Fin m, (univ.image
        (auxWord ctx.graph M₁ M₂ (ctx.radius j) (Fin.take k hk u))).card ≤
      7 * 6 ^ 6 * (m * (D + 1)) * (k + 1) ^ 6 +
        6 ^ 7 * 1244160 * m * (k + 1) ^ 5 * (D + 1) ^ 3 +
        6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * n := by
  have hρ : Function.Injective fun j : Fin m => ctx.radius j := by
    intro i j h
    simp only [Section74Context.radius] at h
    exact Fin.ext (by omega)
  have := sum_prefix_words_le_full ctx.point M₁ M₂ u hk (fun j : Fin m => ctx.radius j) hρ univ D
  simpa [Section74Context.graph] using this

public theorem trace35_prefixCount_ctx {n : ℕ} (ctx : Section74Context n) (M₁ M₂ : Set (Fin n))
    {K k m : ℕ} (u : Fin K → Fin n) (hk : k ≤ K) (D : ℕ) :
    (D + 1) * ∑ j : Fin m,
        prefixCount (fun s x => sym4 (pairSymbol ctx.graph M₁ M₂ (ctx.radius j) s x)) u k ≤
      7 * 6 ^ 6 * (m * (D + 1)) * (k + 1) ^ 6 +
        6 ^ 7 * 1244160 * m * (k + 1) ^ 5 * (D + 1) ^ 3 +
        6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * n := by
  have e : ∀ j : Fin m,
      prefixCount (fun s x => sym4 (pairSymbol ctx.graph M₁ M₂ (ctx.radius j) s x)) u k =
        (univ.image (auxWord ctx.graph M₁ M₂ (ctx.radius j) (Fin.take k hk u))).card := by
    intro j
    rw [prefixCount_encode _ sym4 sym4_injective u hk]
    rfl
  rw [sum_congr rfl fun j _ => e j]
  exact trace35_ctx ctx M₁ M₂ u hk D

@[expose] public def trace35Rhs (n m D k : ℕ) : ℕ :=
  7 * 6 ^ 6 * (m * (D + 1)) * (k + 1) ^ 6 + 6 ^ 7 * 1244160 * m * (k + 1) ^ 5 * (D + 1) ^ 3 +
    6 ^ 8 * 4976640 * m * (k + 1) ^ 4 * (D + 1) ^ 5 + 2 * k * n

public theorem aux35_explicit {n : ℕ} (ctx : Section74Context n) (t : Fin ctx.σ) {K m : ℕ}
    (hn : 0 < n) {L : ℕ} (hL : 2 ^ L ≤ K) (D : ℕ) :
    ((n : ℝ) + 2) ^ 8 * (((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.auxiliary t))
          (orderList33 ctx j (.auxiliary t) u))) ≤
      ((n : ℝ) + 2) ^ 8 * ((n : ℝ) * trace35Rhs n m D 1 +
        ∑ i ∈ range L, tau n (2 ^ i) * trace35Rhs n m D (2 ^ (i + 1)) +
        ((D : ℝ) + 1) * m * ((n : ℝ) * tau n (2 ^ L))) +
      ((D : ℝ) + 1) * m * (L + 1) * ((n : ℝ) ^ 2 * n) := by
  have h := joint_uavg_variation_le (R := Fin n) (X := Fin n)
    (fun j : Fin m => symbol33 ctx j (.auxiliary t))
    (fun u j => orderList33 ctx j (.auxiliary t) u)
    (fun u j => orderList_nodup _ u) (fun u j => orderList_sorted_key _ u)
    (by simpa using hn) hL (c := (D : ℝ) + 1) (by positivity)
    (fun k => (trace35Rhs n m D k : ℝ)) ?_
  · simpa using h
  · intro u k _ hk
    have := trace35_prefixCount_ctx ctx {v | ctx.kind v < t.val + 1 - 1}
      {v | ctx.kind v + 1 = t.val + 1} (m := m) u hk D
    have e : ∀ j : Fin m, prefixCount (symbol33 ctx j (.auxiliary t)) u k =
        prefixCount (fun s x => sym4 (pairSymbol ctx.graph {v | ctx.kind v < t.val + 1 - 1}
          {v | ctx.kind v + 1 = t.val + 1} (ctx.radius j) s x)) u k := fun j => rfl
    simp only [e]
    unfold trace35Rhs
    exact_mod_cast this

public theorem tau_trace35_le (n m D i : ℕ) (hm : (m : ℝ) ≤ 5 * ((D : ℝ) + 1)) :
    tau n (2 ^ i) * trace35Rhs n m D (2 ^ (i + 1)) ≤
      8 * n * Real.log ((n : ℝ) + 2) *
        (5 * 4 ^ 6 * (7 * 6 ^ 6) * ((D : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ i) ^ 5 +
          5 * 4 ^ 5 * (6 ^ 7 * 1244160) * ((D : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ i) ^ 4 +
          5 * 4 ^ 4 * (6 ^ 8 * 4976640) * ((D : ℝ) + 1) ^ 6 * ((2 : ℝ) ^ i) ^ 3 + 4 * n) := by
  set p : ℝ := (2 : ℝ) ^ i
  set E : ℝ := (D : ℝ) + 1
  have hp : (1 : ℝ) ≤ p := one_le_pow₀ (by norm_num)
  have hE : (0 : ℝ) ≤ E := by positivity
  have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hℓ : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hq : (2 : ℝ) * p + 1 ≤ 4 * p := by linarith
  have hq0 : (0 : ℝ) ≤ 2 * p + 1 := by linarith
  have hA : (trace35Rhs n m D (2 ^ (i + 1)) : ℝ) ≤
      p * (5 * 4 ^ 6 * (7 * 6 ^ 6) * E ^ 2 * p ^ 5 +
        5 * 4 ^ 5 * (6 ^ 7 * 1244160) * E ^ 4 * p ^ 4 +
        5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * p ^ 3 + 4 * n) := by
    have e : (trace35Rhs n m D (2 ^ (i + 1)) : ℝ) = 7 * 6 ^ 6 * (m * E) * (2 * p + 1) ^ 6 +
        6 ^ 7 * 1244160 * m * (2 * p + 1) ^ 5 * E ^ 3 +
        6 ^ 8 * 4976640 * m * (2 * p + 1) ^ 4 * E ^ 5 + 2 * (2 * p) * n := by
      simp only [trace35Rhs, E, p]
      push_cast
      ring
    rw [e]
    calc _ ≤ 7 * 6 ^ 6 * ((5 * E) * E) * (4 * p) ^ 6 +
          6 ^ 7 * 1244160 * (5 * E) * (4 * p) ^ 5 * E ^ 3 +
          6 ^ 8 * 4976640 * (5 * E) * (4 * p) ^ 4 * E ^ 5 + 2 * (2 * p) * n := by gcongr
      _ = _ := by ring
  have hpos : (0 : ℝ) < p := by linarith
  unfold tau
  push_cast
  calc 8 * (n : ℝ) * Real.log (n + 2) / 2 ^ i * (trace35Rhs n m D (2 ^ (i + 1)) : ℝ)
      ≤ 8 * (n : ℝ) * Real.log (n + 2) / p *
        (p * (5 * 4 ^ 6 * (7 * 6 ^ 6) * E ^ 2 * p ^ 5 +
          5 * 4 ^ 5 * (6 ^ 7 * 1244160) * E ^ 4 * p ^ 4 +
          5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * p ^ 3 + 4 * n)) := by
        apply mul_le_mul_of_nonneg_left hA
        positivity
    _ = _ := by field_simp

public theorem aux35 {n : ℕ} (ctx : Section74Context n) (t : Fin ctx.σ) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.auxiliary t))
          (orderList33 ctx j (.auxiliary t) u)) ≤
      2 * 10 ^ 17 * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * ((D : ℝ) + 1) ^ 12 + (n : ℝ) ^ 2 * (L + 1)) := by
  have h := aux35_explicit ctx t (m := m) hn hL D

  have hN1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hmr : (m : ℝ) ≤ 5 * (D : ℝ) + 1 := by exact_mod_cast hm
  have hPK : (2 : ℝ) ^ L ≤ (D : ℝ) ^ 2 := by
    have : ((2 ^ L : ℕ) : ℝ) ≤ ((D ^ 2 : ℕ) : ℝ) := by exact_mod_cast (hK ▸ hL)
    simpa using this
  have hKP : (D : ℝ) ^ 2 < 2 * (2 : ℝ) ^ L := by
    have : ((D ^ 2 : ℕ) : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast (hK ▸ hL')
    simp only [Nat.cast_pow, Nat.cast_ofNat] at this
    have e : (2 : ℝ) ^ (L + 1) = 2 * 2 ^ L := by ring
    rw [e] at this
    linarith
  have hL1 : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    have : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    simpa using this
  have hℓ : 1 ≤ Real.log ((n : ℝ) + 2) := one_le_log_add_two hn
  have hE2 : ((D : ℝ) + 1) ^ 2 ≤ 4 * (D : ℝ) ^ 2 := succ_sq_le_four_sq hD1
  have hN3 : (n : ℝ) ^ 2 * n ≤ ((n : ℝ) + 2) ^ 8 := cube_le_add_two_pow_eight (by linarith)
  have eA1 : (trace35Rhs n m D 1 : ℝ) = 7 * 6 ^ 6 * (m * ((D : ℝ) + 1)) * 2 ^ 6 +
      6 ^ 7 * 1244160 * (m * ((D : ℝ) + 1) ^ 3) * 2 ^ 5 +
      6 ^ 8 * 4976640 * (m * ((D : ℝ) + 1) ^ 5) * 2 ^ 4 + 2 * (n : ℝ) := by
    simp only [trace35Rhs]
    push_cast
    ring
  have eT : ((D : ℝ) + 1) * m * ((n : ℝ) * tau n (2 ^ L)) =
      ((D : ℝ) + 1) * m / (2 : ℝ) ^ L * (8 * (Real.log ((n : ℝ) + 2) * (n : ℝ) ^ 2)) := by
    simp only [tau]
    push_cast
    field_simp
  set U := ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, variation (symbol33 ctx j (.auxiliary t))
          (orderList33 ctx j (.auxiliary t) u))
  set N : ℝ := (n : ℝ)
  set E : ℝ := (D : ℝ) + 1
  set ℓ := Real.log (N + 2)
  set P : ℝ := (2 : ℝ) ^ L
  have hE1 : (2 : ℝ) ≤ E := by linarith
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hLn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hmE : (m : ℝ) ≤ 5 * E := by linarith
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have hDE : (D : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hPE : P ≤ E ^ 2 := hPK.trans hDE
  have hEm2 : E * m ≤ 5 * E ^ 2 := by
    have := mul_le_mul_of_nonneg_left hmE hE0
    linarith
  have hE12 : (0 : ℝ) ≤ N * E ^ 12 := by positivity
  have e2 : E ^ 2 ≤ E ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e4 : E ^ 4 ≤ E ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have e6 : E ^ 6 ≤ E ^ 12 := pow_le_pow_right₀ (by linarith) (by norm_num)

  have hP8 : (0 : ℝ) < (N + 2) ^ 8 := by positivity
  set C0 : ℝ := N * trace35Rhs n m D 1 +
    ∑ i ∈ range L, tau n (2 ^ i) * trace35Rhs n m D (2 ^ (i + 1)) + E * m * (N * tau n (2 ^ L))
  have hEm : (0 : ℝ) ≤ E * m * (L + 1) := by positivity
  have hstepA : E * U ≤ C0 + E * m * (L + 1) := by
    have hb := mul_le_mul_of_nonneg_left hN3 hEm
    have h' : (N + 2) ^ 8 * (E * U) ≤ (N + 2) ^ 8 * (C0 + E * m * (L + 1)) := by
      rw [mul_add]
      linarith
    exact le_of_mul_le_mul_left h' hP8

  have hA1 : N * (trace35Rhs n m D 1 : ℝ) ≤
      (320 * (7 * 6 ^ 6) + 160 * (6 ^ 7 * 1244160) + 80 * (6 ^ 8 * 4976640)) * (N * E ^ 12) +
        2 * N ^ 2 := by
    rw [eA1]
    have b1 : (m : ℝ) * E ≤ 5 * E ^ 12 := by linarith
    have b3 : (m : ℝ) * E ^ 3 ≤ 5 * E ^ 12 := by
      have : (m : ℝ) * E ^ 3 ≤ 5 * E * E ^ 3 := mul_le_mul_of_nonneg_right hmE (by positivity)
      have e' : 5 * E * E ^ 3 = 5 * E ^ 4 := by ring
      linarith
    have b5 : (m : ℝ) * E ^ 5 ≤ 5 * E ^ 12 := by
      have : (m : ℝ) * E ^ 5 ≤ 5 * E * E ^ 5 := mul_le_mul_of_nonneg_right hmE (by positivity)
      have e' : 5 * E * E ^ 5 = 5 * E ^ 6 := by ring
      linarith
    have c1 := mul_le_mul_of_nonneg_left b1 hN0
    have c3 := mul_le_mul_of_nonneg_left b3 hN0
    have c5 := mul_le_mul_of_nonneg_left b5 hN0
    linarith
  have hsum : ∑ i ∈ range L, tau n (2 ^ i) * (trace35Rhs n m D (2 ^ (i + 1)) : ℝ) ≤
      ℓ * ((40 * 4 ^ 6 * (7 * 6 ^ 6) + 40 * 4 ^ 5 * (6 ^ 7 * 1244160) +
        40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (N * E ^ 12) + 32 * (N ^ 2 * L)) := by
    calc _ ≤ ∑ i ∈ range L, 8 * N * ℓ *
          (5 * 4 ^ 6 * (7 * 6 ^ 6) * E ^ 2 * ((2 : ℝ) ^ i) ^ 5 +
            5 * 4 ^ 5 * (6 ^ 7 * 1244160) * E ^ 4 * ((2 : ℝ) ^ i) ^ 4 +
            5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * ((2 : ℝ) ^ i) ^ 3 + 4 * N) :=
          sum_le_sum fun i _ => tau_trace35_le n m D i hmE
      _ = 8 * N * ℓ * (5 * 4 ^ 6 * (7 * 6 ^ 6) * E ^ 2 * ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ 5 +
            5 * 4 ^ 5 * (6 ^ 7 * 1244160) * E ^ 4 * ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ 4 +
            5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * ∑ i ∈ range L, ((2 : ℝ) ^ i) ^ 3 +
            4 * N * L) := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
            ← mul_sum, ← mul_sum]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
      _ ≤ 8 * N * ℓ * (5 * 4 ^ 6 * (7 * 6 ^ 6) * E ^ 2 * E ^ 10 +
            5 * 4 ^ 5 * (6 ^ 7 * 1244160) * E ^ 4 * E ^ 8 +
            5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6 * E ^ 6 + 4 * N * L) := by
          have g5 := sum_two_pow_pow_le 5 (by norm_num) L
          have g4 := sum_two_pow_pow_le 4 (by norm_num) L
          have g3 := sum_two_pow_pow_le 3 (by norm_num) L
          have p5 : P ^ 5 ≤ E ^ 10 := by
            calc P ^ 5 ≤ (E ^ 2) ^ 5 := pow_le_pow_left₀ (by linarith) hPE 5
              _ = E ^ 10 := by ring
          have p4 : P ^ 4 ≤ E ^ 8 := by
            calc P ^ 4 ≤ (E ^ 2) ^ 4 := pow_le_pow_left₀ (by linarith) hPE 4
              _ = E ^ 8 := by ring
          have p3 : P ^ 3 ≤ E ^ 6 := by
            calc P ^ 3 ≤ (E ^ 2) ^ 3 := pow_le_pow_left₀ (by linarith) hPE 3
              _ = E ^ 6 := by ring
          have hc : 0 ≤ 8 * N * ℓ := by positivity
          apply mul_le_mul_of_nonneg_left _ hc
          have q5 := mul_le_mul_of_nonneg_left (g5.trans p5)
            (by positivity : (0 : ℝ) ≤ 5 * 4 ^ 6 * (7 * 6 ^ 6) * E ^ 2)
          have q4 := mul_le_mul_of_nonneg_left (g4.trans p4)
            (by positivity : (0 : ℝ) ≤ 5 * 4 ^ 5 * (6 ^ 7 * 1244160) * E ^ 4)
          have q3 := mul_le_mul_of_nonneg_left (g3.trans p3)
            (by positivity : (0 : ℝ) ≤ 5 * 4 ^ 4 * (6 ^ 8 * 4976640) * E ^ 6)
          linarith
      _ = _ := by ring
  have hlast : E * m * (N * tau n (2 ^ L)) ≤ 320 * (ℓ * N ^ 2) := by
    have hEm5 : E * m ≤ 40 * P := by linarith
    have hP0 : (0 : ℝ) < P := by linarith
    rw [eT]
    have : E * m / P ≤ 40 := by rw [div_le_iff₀ hP0]; linarith
    have h8 : 0 ≤ 8 * (ℓ * N ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_right this h8
    linarith
  have hbad : E * m * (L + 1) ≤ 5 * (N * E ^ 12) := by
    have h2 : (L : ℝ) + 1 ≤ E ^ 2 := hL1.trans hPE
    have h3 : E * m * (L + 1) ≤ 5 * E ^ 2 * E ^ 2 :=
      mul_le_mul hEm2 h2 (by linarith) (by positivity)
    have h4 : 1 * E ^ 12 ≤ N * E ^ 12 := mul_le_mul_of_nonneg_right hN1 (by positivity)
    have e' : 5 * E ^ 2 * E ^ 2 = 5 * E ^ 4 := by ring
    linarith
  have k1 : 1 * (N * E ^ 12) ≤ ℓ * (N * E ^ 12) := mul_le_mul_of_nonneg_right hℓ hE12
  have k2 : 1 * N ^ 2 ≤ ℓ * N ^ 2 := mul_le_mul_of_nonneg_right hℓ (by positivity)
  have k6 : 0 ≤ ℓ * (N ^ 2 * L) := by positivity
  have k7 : 0 ≤ ℓ * (N * E ^ 12) := by positivity
  have k8 : 0 ≤ ℓ * N ^ 2 := by positivity
  have hfin : C0 + E * m * (L + 1) ≤ 2 * 10 ^ 17 * ℓ * (N * E ^ 12 + N ^ 2 * (L + 1)) := by
    have hC0 : C0 ≤ (320 * (7 * 6 ^ 6) + 160 * (6 ^ 7 * 1244160) + 80 * (6 ^ 8 * 4976640)) *
          (N * E ^ 12) + 2 * N ^ 2 +
        ℓ * ((40 * 4 ^ 6 * (7 * 6 ^ 6) + 40 * 4 ^ 5 * (6 ^ 7 * 1244160) +
          40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (N * E ^ 12) + 32 * (N ^ 2 * L)) +
        320 * (ℓ * N ^ 2) := by
      simp only [C0]
      linarith
    have r : 2 * 10 ^ 17 * ℓ * (N * E ^ 12 + N ^ 2 * (L + 1)) =
        2 * 10 ^ 17 * (ℓ * (N * E ^ 12)) + 2 * 10 ^ 17 * (ℓ * (N ^ 2 * L)) +
          2 * 10 ^ 17 * (ℓ * N ^ 2) := by
      ring
    rw [r]
    have r2 : ℓ * ((40 * 4 ^ 6 * (7 * 6 ^ 6) + 40 * 4 ^ 5 * (6 ^ 7 * 1244160) +
          40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (N * E ^ 12) + 32 * (N ^ 2 * L)) =
        (40 * 4 ^ 6 * (7 * 6 ^ 6) + 40 * 4 ^ 5 * (6 ^ 7 * 1244160) +
          40 * 4 ^ 4 * (6 ^ 8 * 4976640)) * (ℓ * (N * E ^ 12)) + 32 * (ℓ * (N ^ 2 * L)) := by
      ring
    rw [r2] at hC0
    norm_num at hC0 ⊢
    linarith
  linarith

public theorem runs35full {n : ℕ} (ctx : Section74Context n) {K m D L : ℕ}
    (hn : 0 < n) (hD : 1 ≤ D) (hm : m ≤ 5 * D + 1) (hK : K = D ^ 2) (hL : 2 ^ L ≤ K)
    (hL' : K < 2 ^ (L + 1)) :
    ((D : ℝ) + 1) * ImproveAudit.uavg (fun u : Fin K → Fin n =>
        ∑ j : Fin m, roundRuns33 ctx j u) ≤
      4 * 10 ^ 18 * (ctx.σ + 1) * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * ((D : ℝ) + 1) ^ 12 + (n : ℝ) ^ 2 * (L + 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set E : ℝ := (D : ℝ) + 1
  set B : ℝ := 2 * 10 ^ 17 * Real.log ((n : ℝ) + 2) *
    ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1))
  let V : View33 ctx.σ → (Fin K → Fin n) → ℝ := fun v u =>
    ∑ j : Fin m, variation (symbol33 ctx j v) (orderList33 ctx j v u)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hE1 : (1 : ℝ) ≤ E := by linarith
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ := one_le_log_add_two hn
  have h812 : E ^ 8 ≤ E ^ 12 := pow_le_pow_right₀ hE1 (by norm_num)

  have hq : ∀ (v : View33 ctx.σ), (∀ (j : ℕ) {K k : ℕ} (u : Fin K → Fin n), k ≤ K →
      prefixCount (symbol33 ctx j v) u k ≤ 5 * (2 * k + 1) ^ 4) →
      E * ImproveAudit.uavg (V v) ≤ B := by
    intro v hv
    have h := quartic33 ctx v hv (m := m) hn hD hm hK hL hL'
    have : (n : ℝ) * E ^ 8 ≤ (n : ℝ) * E ^ 12 :=
      mul_le_mul_of_nonneg_left h812 (by positivity)
    have hl0 : 0 ≤ Real.log ((n : ℝ) + 2) := by linarith
    have : 200000 * Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) ≤ B := by
      simp only [B]
      have hL0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (L + 1) := by positivity
      have hx : 0 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) := by
        positivity
      have hy : Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 8 + (n : ℝ) ^ 2 * (L + 1)) ≤
          Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hl0
      nlinarith
    exact h.trans this
  have hI := hq .initial fun j _ _ u hk => initial_prefixCount_le ctx j u hk
  have hS := fun t => hq (.search t) fun j _ _ u hk => search_prefixCount_le ctx j t u hk
  have hC := fun t => hq (.cumulative t) fun j _ _ u hk => cumulative_prefixCount_le ctx j t u hk
  have hH : ∀ t : Fin ctx.σ, E * ImproveAudit.uavg (V (.auxiliary t)) ≤ B :=
    fun t => aux35 ctx t (m := m) hn hD hm hK hL hL'

  have hpt : ∀ u : Fin K → Fin n, ∑ j : Fin m, roundRuns33 ctx j u ≤
      3 * V .initial u + ∑ t : Fin ctx.σ, (3 * V (.search t) u + 3 * V (.cumulative t) u +
        3 * V (.auxiliary t) u) + m * ((3 + 9 * ctx.σ) * n) := by
    intro u
    have hj : ∀ j : Fin m, roundRuns33 ctx j u ≤
        3 * variation (symbol33 ctx j .initial) (orderList33 ctx j .initial u) +
          ∑ t : Fin ctx.σ,
            (3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) +
          (3 + 9 * ctx.σ) * n := by
      intro j
      unfold roundRuns33
      have h0 := bitRuns3_pair33_le ctx j .initial u
      have hs : ∑ t : Fin ctx.σ,
          (bitRuns3 (pair33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            bitRuns3 (pair33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            bitRuns3 (pair33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) ≤
          ∑ t : Fin ctx.σ,
            (3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) +
            ctx.σ * (9 * n) := by
        calc _ ≤ ∑ t : Fin ctx.σ,
            ((3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) +
            3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) +
            3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) +
            9 * n) := by
              refine sum_le_sum fun t _ => ?_
              have a := bitRuns3_pair33_le ctx j (.search t) u
              have b := bitRuns3_pair33_le ctx j (.cumulative t) u
              have c := bitRuns3_pair33_le ctx j (.auxiliary t) u
              linarith
          _ = _ := by rw [sum_add_distrib]; simp
      linarith
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) => hj j
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [V, mul_sum, sum_add_distrib]
    have c1 : (∑ j : Fin m, ∑ t : Fin ctx.σ,
        3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u)) =
        ∑ t : Fin ctx.σ, ∑ j : Fin m,
          3 * variation (symbol33 ctx j (.search t)) (orderList33 ctx j (.search t) u) := sum_comm
    have c2 : (∑ j : Fin m, ∑ t : Fin ctx.σ,
        3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u)) =
        ∑ t : Fin ctx.σ, ∑ j : Fin m,
          3 * variation (symbol33 ctx j (.cumulative t)) (orderList33 ctx j (.cumulative t) u) :=
      sum_comm
    have c3 : (∑ j : Fin m, ∑ t : Fin ctx.σ,
        3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u)) =
        ∑ t : Fin ctx.σ, ∑ j : Fin m,
          3 * variation (symbol33 ctx j (.auxiliary t)) (orderList33 ctx j (.auxiliary t) u) :=
      sum_comm
    rw [c1, c2, c3] at this
    linarith
  have havg := ImproveAudit.uavg_mono hpt
  have hR : ImproveAudit.uavg (fun u : Fin K → Fin n => 3 * V .initial u +
      ∑ t : Fin ctx.σ, (3 * V (.search t) u + 3 * V (.cumulative t) u + 3 * V (.auxiliary t) u) +
        m * ((3 + 9 * ctx.σ) * n)) =
      3 * ImproveAudit.uavg (V .initial) + ∑ t : Fin ctx.σ,
        (3 * ImproveAudit.uavg (V (.search t)) + 3 * ImproveAudit.uavg (V (.cumulative t)) +
          3 * ImproveAudit.uavg (V (.auxiliary t))) + m * ((3 + 9 * ctx.σ) * n) := by
    rw [ImproveAudit.uavg_add, ImproveAudit.uavg_add, ImproveAudit.uavg_const,
      ImproveAudit.uavg_mul_left (f := V .initial),
      ImproveAudit.uavg_sum (s := (univ : Finset (Fin ctx.σ)))]
    congr 2
    refine sum_congr rfl fun t _ => ?_
    rw [ImproveAudit.uavg_add, ImproveAudit.uavg_add, ImproveAudit.uavg_mul_left,
      ImproveAudit.uavg_mul_left, ImproveAudit.uavg_mul_left]
  rw [hR] at havg
  have hE0 : (0 : ℝ) ≤ E := by linarith
  have hEavg := mul_le_mul_of_nonneg_left havg hE0
  have hsumt : E * ∑ t : Fin ctx.σ, (3 * ImproveAudit.uavg (V (.search t)) +
      3 * ImproveAudit.uavg (V (.cumulative t)) + 3 * ImproveAudit.uavg (V (.auxiliary t))) ≤
      ctx.σ * (9 * B) := by
    rw [mul_sum]
    calc _ ≤ ∑ _t : Fin ctx.σ, 9 * B := by
          refine sum_le_sum fun t _ => ?_
          have := hS t; have := hC t; have := hH t
          linarith
      _ = _ := by simp
  have hm' : (m : ℝ) ≤ 5 * E := by
    have : (m : ℝ) ≤ 5 * D + 1 := by exact_mod_cast hm
    linarith
  have hσ0 : (0 : ℝ) ≤ ctx.σ := Nat.cast_nonneg _
  have hconst : E * (m * ((3 + 9 * ctx.σ) * n)) ≤ (3 + 9 * ctx.σ) * B := by
    have h1 : E * m ≤ 5 * E ^ 2 := by
      have := mul_le_mul_of_nonneg_left hm' hE0
      linarith
    have h2 : E ^ 2 ≤ E ^ 12 := pow_le_pow_right₀ hE1 (by norm_num)
    have h3 : (n : ℝ) * (E * m) ≤ 5 * ((n : ℝ) * E ^ 12) := by
      have := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 5 * E ^ 2 ≤ 5 * E ^ 12))
        (by positivity : (0 : ℝ) ≤ n)
      linarith
    have h4 : (n : ℝ) * E ^ 12 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 12) := by
      have := mul_le_mul_of_nonneg_right hℓ (by positivity : (0 : ℝ) ≤ (n : ℝ) * E ^ 12)
      linarith
    have h5 : 0 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) ^ 2 * (L + 1)) := by
      have : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
      positivity
    have hB : 5 * ((n : ℝ) * E ^ 12) ≤ B := by
      simp only [B]
      nlinarith
    have h6 : 0 ≤ 3 + 9 * (ctx.σ : ℝ) := by positivity
    calc E * (m * ((3 + 9 * ctx.σ) * n)) = (3 + 9 * ctx.σ) * ((n : ℝ) * (E * m)) := by ring
      _ ≤ (3 + 9 * ctx.σ) * (5 * ((n : ℝ) * E ^ 12)) := mul_le_mul_of_nonneg_left h3 h6
      _ ≤ (3 + 9 * ctx.σ) * B := mul_le_mul_of_nonneg_left hB h6
  have hB0 : 0 ≤ B := by
    have : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
    positivity
  have hfin : E * ImproveAudit.uavg (fun u : Fin K → Fin n => ∑ j : Fin m, roundRuns33 ctx j u) ≤
      (6 + 18 * ctx.σ) * B := by
    have e : E * (3 * ImproveAudit.uavg (V .initial) + ∑ t : Fin ctx.σ,
        (3 * ImproveAudit.uavg (V (.search t)) + 3 * ImproveAudit.uavg (V (.cumulative t)) +
          3 * ImproveAudit.uavg (V (.auxiliary t))) + m * ((3 + 9 * ctx.σ) * n)) =
        3 * (E * ImproveAudit.uavg (V .initial)) + E * ∑ t : Fin ctx.σ,
        (3 * ImproveAudit.uavg (V (.search t)) + 3 * ImproveAudit.uavg (V (.cumulative t)) +
          3 * ImproveAudit.uavg (V (.auxiliary t))) + E * (m * ((3 + 9 * ctx.σ) * n)) := by ring
    rw [e] at hEavg
    linarith
  have : (6 + 18 * (ctx.σ : ℝ)) * B ≤ 4 * 10 ^ 18 * (ctx.σ + 1) * Real.log ((n : ℝ) + 2) *
      ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1)) := by
    simp only [B]
    have hX : 0 ≤ Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1)) := by
      have : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by linarith
      positivity
    have r1 : (6 + 18 * (ctx.σ : ℝ)) * (2 * 10 ^ 17 * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1))) =
        (6 + 18 * (ctx.σ : ℝ)) * (2 * 10 ^ 17) *
          (Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1))) := by ring
    have r2 : 4 * 10 ^ 18 * ((ctx.σ : ℝ) + 1) * Real.log ((n : ℝ) + 2) *
        ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1)) =
        4 * 10 ^ 18 * ((ctx.σ : ℝ) + 1) *
          (Real.log ((n : ℝ) + 2) * ((n : ℝ) * E ^ 12 + (n : ℝ) ^ 2 * (L + 1))) := by ring
    rw [r1, r2]
    apply mul_le_mul_of_nonneg_right _ hX
    nlinarith
  linarith

end BeyondImp035Expect

#print axioms BeyondImp035Expect.sum_prefix_words_le_full
#print axioms BeyondImp035Expect.trace35_ctx
#print axioms BeyondImp035Expect.trace35_prefixCount_ctx
#print axioms BeyondImp035Expect.aux35_explicit
#print axioms BeyondImp035Expect.tau_trace35_le
#print axioms BeyondImp035Expect.aux35
#print axioms BeyondImp035Expect.runs35full
