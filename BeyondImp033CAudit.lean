module

public import Mathlib

namespace BeyondImp033C

open Finset

@[expose] public def coveredSubsets {k : ℕ} (H : Finset (Finset (Fin k))) (h q : ℕ) :
    Finset (Finset (Fin k)) :=
  (Finset.univ.powersetCard q).filter (fun T => ∃ A ∈ H, A.card ≤ h ∧ T ⊆ A)

public theorem sum_weight_window {k : ℕ} (a : ℕ) (S X : Finset (Fin k)) (hSX : Disjoint S X) :
    ∑ R : Finset (Fin k), (if S ⊆ R ∧ Disjoint R X then a ^ Rᶜ.card else 0) =
      a ^ X.card * (a + 1) ^ (S ∪ X)ᶜ.card := by
  have key := Finset.prod_add (fun i => if i ∉ X then 1 else 0)
    (fun i => if i ∉ S then a else 0) (univ : Finset (Fin k))
  rw [powerset_univ] at key
  have lhs : ∀ R : Finset (Fin k),
      (∏ i ∈ R, (if i ∉ X then 1 else 0)) * ∏ i ∈ univ \ R, (if i ∉ S then a else 0) =
        (if S ⊆ R ∧ Disjoint R X then a ^ Rᶜ.card else 0) := by
    intro R
    rw [prod_ite_zero, prod_ite_zero, prod_const_one, prod_const, ← compl_eq_univ_sdiff]
    have c1 : (∀ i ∈ R, i ∉ X) ↔ Disjoint R X := disjoint_left.symm
    have c2 : (∀ i ∈ Rᶜ, i ∉ S) ↔ S ⊆ R := by
      constructor
      · intro hc i hi
        by_contra hR
        exact hc i (mem_compl.2 hR) hi
      · intro hsub i hi hS
        exact (mem_compl.1 hi) (hsub hS)
    simp only [c1, c2]
    by_cases h1 : Disjoint R X <;> by_cases h2 : S ⊆ R <;> simp [h1, h2]
  have rhs : ∀ i : Fin k, ((if i ∉ X then 1 else 0) + (if i ∉ S then a else 0)) =
      (if i ∈ X then a else 1) * (if i ∈ S ∪ X then 1 else a + 1) := by
    intro i
    by_cases hX : i ∈ X
    · have hS : i ∉ S := fun hS => disjoint_left.1 hSX hS hX
      simp [hX, hS]
    · by_cases hS : i ∈ S <;> simp [hX, hS, add_comm]
  simp_rw [lhs, rhs] at key
  rw [← key, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_ite, prod_const_one,
    one_mul, prod_const]
  have hf : (univ.filter fun x => x ∉ S ∪ X) = (S ∪ X)ᶜ := by
    ext
    simp
  rw [hf]

public theorem sum_weight_choose {k : ℕ} (a i : ℕ) :
    ∑ R : Finset (Fin k), a ^ Rᶜ.card * R.card.choose i = k.choose i * (a + 1) ^ (k - i) := by
  have h1 : ∀ R : Finset (Fin k),
      R.card.choose i = ∑ S ∈ univ.powersetCard i, (if S ⊆ R then 1 else 0) := by
    intro R
    rw [← card_powersetCard, ← card_filter]
    congr 1
    ext S
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    tauto
  simp_rw [h1, mul_sum]
  rw [sum_comm]
  have h2 : ∀ S ∈ (univ : Finset (Fin k)).powersetCard i,
      ∑ R : Finset (Fin k), a ^ Rᶜ.card * (if S ⊆ R then 1 else 0) = (a + 1) ^ (k - i) := by
    intro S hS
    have hw := sum_weight_window a S ∅ (disjoint_empty_right _)
    simp only [disjoint_empty_right, and_true, card_empty, pow_zero, one_mul, union_empty] at hw
    have hc : Sᶜ.card = k - i := by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hS).2]
    rw [hc] at hw
    rw [← hw]
    refine sum_congr rfl fun R _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

private theorem bernoulli_int (a : ℤ) (ha : 0 ≤ a) :
    ∀ m : ℕ, (a + 1) ^ m * (a + 1 - m) ≤ (a + 1) * a ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_int a ha m
    have p1 : 0 ≤ (a + 1) ^ m := pow_nonneg (by linarith) m
    have p2 : 0 ≤ a ^ m := pow_nonneg ha m
    push_cast
    rw [pow_succ, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left ih ha, mul_nonneg p1 (Nat.cast_nonneg (α := ℤ) m)]

public theorem succ_pow_le_two_mul_pow {h m : ℕ} (hm : m ≤ h) :
    (2 * h + 2) ^ m ≤ 2 * (2 * h + 1) ^ m := by
  have hb := bernoulli_int (2 * h + 1 : ℕ) (by positivity) m
  have hz : ((2 * h + 2 : ℕ) : ℤ) ^ m ≤ 2 * ((2 * h + 1 : ℕ) : ℤ) ^ m := by
    push_cast at hb ⊢
    have p1 : 0 ≤ ((2 : ℤ) * h + 2) ^ m := by positivity
    have hm' : (m : ℤ) ≤ h := by exact_mod_cast hm
    have e : (2 * (h : ℤ) + 1 + 1) = 2 * h + 2 := by ring
    rw [e] at hb
    nlinarith [mul_le_mul_of_nonneg_left (show (h : ℤ) + 1 ≤ 2 * h + 2 - m by linarith) p1]
  exact_mod_cast hz

public theorem two_mul_add_one_pow_four_le (j : ℕ) : (2 * j + 1) ^ 4 ≤ 384 * (j + 4).choose 4 := by
  have hd := Nat.descFactorial_eq_factorial_mul_choose (j + 4) 4
  have he : (j + 4).descFactorial 4 = (j + 4) * (j + 3) * (j + 2) * (j + 1) := by
    simp [Nat.descFactorial_succ]
    ring
  rw [he] at hd
  have hf : (4 : ℕ).factorial = 24 := by decide
  rw [hf] at hd
  have : (2 * j + 1) ^ 4 ≤ 16 * ((j + 4) * (j + 3) * (j + 2) * (j + 1)) := by
    nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2), Nat.zero_le j, Nat.zero_le (j ^ 4)]
  omega

private theorem antidiagonal_four (x y : ℕ) :
    ∑ p ∈ antidiagonal 4, (4 : ℕ).choose p.2 * (x ^ p.1 * y ^ p.2) = (x + y) ^ 4 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, Nat.choose]
  ring

public theorem card_coveredSubsets_le_aux {k : ℕ} (H : Finset (Finset (Fin k))) (h q : ℕ)
    (hq : 4 ≤ q)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4) :
    (coveredSubsets H h q).card ≤ 3840 * (2 * h + 2) ^ (q - 4) * (k + 2 * h + 2) ^ 4 := by
  classical
  set C := coveredSubsets H h q with hCdef
  set a := 2 * h + 1 with ha
  have hw : ∀ T ∈ C, ∃ A ∈ H, A.card ≤ h ∧ T ⊆ A := fun T hT => (mem_filter.1 hT).2
  have hcard : ∀ T ∈ C, T.card = q := fun T hT => (mem_powersetCard.1 (mem_filter.1 hT).1).2
  choose! wit hwH hwh hwT using hw

  have step1 : ∑ R : Finset (Fin k), a ^ Rᶜ.card * (C.filter (fun T => wit T ∩ R = T)).card ≤
      ∑ R : Finset (Fin k), a ^ Rᶜ.card * (5 * (2 * R.card + 1) ^ 4) := by
    refine sum_le_sum fun R _ => Nat.mul_le_mul_left _ ?_
    refine (card_le_card ?_).trans (trace R)
    intro T hT
    obtain ⟨hTC, hTR⟩ := mem_filter.1 hT
    exact mem_image.2 ⟨wit T, hwH T hTC, hTR⟩

  have step2 : ∑ R : Finset (Fin k), a ^ Rᶜ.card * (C.filter (fun T => wit T ∩ R = T)).card =
      ∑ T ∈ C, a ^ (wit T \ T).card * (a + 1) ^ (wit T)ᶜ.card := by
    simp_rw [card_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun T hT => ?_
    have hsub := hwT T hT
    have e := sum_weight_window a T (wit T \ T) disjoint_sdiff
    rw [union_sdiff_of_subset hsub] at e
    rw [← e]
    refine sum_congr rfl fun R _ => ?_
    have iff : wit T ∩ R = T ↔ T ⊆ R ∧ Disjoint R (wit T \ T) := by
      constructor
      · intro e
        refine ⟨e ▸ inter_subset_right, disjoint_left.2 fun i hiR hi => ?_⟩
        have hiT : i ∈ wit T ∩ R := mem_inter.2 ⟨(mem_sdiff.1 hi).1, hiR⟩
        rw [e] at hiT
        exact (mem_sdiff.1 hi).2 hiT
      · rintro ⟨hTR, hdis⟩
        ext i
        constructor
        · intro hi
          obtain ⟨hiA, hiR⟩ := mem_inter.1 hi
          by_contra hiT
          exact disjoint_left.1 hdis hiR (mem_sdiff.2 ⟨hiA, hiT⟩)
        · intro hiT
          exact mem_inter.2 ⟨hsub hiT, hTR hiT⟩
    by_cases hc : wit T ∩ R = T
    · simp [hc, iff.1 hc]
    · simp [hc, (not_congr iff).1 hc]

  have step3 : ∀ T ∈ C,
      (a + 1) ^ k ≤ 2 * (a + 1) ^ q * (a ^ (wit T \ T).card * (a + 1) ^ (wit T)ᶜ.card) := by
    intro T hT
    have hsub := hwT T hT
    have hA : (wit T).card ≤ k := by
      simpa using card_le_univ (wit T)
    have hm : (wit T \ T).card ≤ h := by
      rw [card_sdiff_of_subset hsub]
      have := hwh T hT
      omega
    have hk : k = (wit T)ᶜ.card + (wit T \ T).card + q := by
      rw [card_compl, Fintype.card_fin, card_sdiff_of_subset hsub, hcard T hT]
      have := card_le_card hsub
      rw [hcard T hT] at this
      omega
    have hb := succ_pow_le_two_mul_pow hm
    rw [← ha, show 2 * h + 2 = a + 1 by omega] at hb
    calc (a + 1) ^ k
        = (a + 1) ^ (wit T)ᶜ.card * (a + 1) ^ (wit T \ T).card * (a + 1) ^ q := by
          rw [← pow_add, ← pow_add, ← hk]
      _ ≤ (a + 1) ^ (wit T)ᶜ.card * (2 * a ^ (wit T \ T).card) * (a + 1) ^ q := by
          gcongr
      _ = 2 * (a + 1) ^ q * (a ^ (wit T \ T).card * (a + 1) ^ (wit T)ᶜ.card) := by ring

  have step4 : ∑ R : Finset (Fin k), a ^ Rᶜ.card * (5 * (2 * R.card + 1) ^ 4) ≤
      1920 * ∑ p ∈ antidiagonal 4, (4 : ℕ).choose p.2 * (k.choose p.1 * (a + 1) ^ (k - p.1)) := by
    calc ∑ R : Finset (Fin k), a ^ Rᶜ.card * (5 * (2 * R.card + 1) ^ 4)
        ≤ ∑ R : Finset (Fin k), a ^ Rᶜ.card * (5 * (384 * (R.card + 4).choose 4)) := by
          refine sum_le_sum fun R _ => ?_
          have := two_mul_add_one_pow_four_le R.card
          gcongr
      _ = 1920 * ∑ R : Finset (Fin k), a ^ Rᶜ.card * (R.card + 4).choose 4 := by
          rw [mul_sum]
          refine sum_congr rfl fun R _ => ?_
          ring
      _ = 1920 * ∑ p ∈ antidiagonal 4,
            (4 : ℕ).choose p.2 * (k.choose p.1 * (a + 1) ^ (k - p.1)) := by
          congr 1
          simp_rw [Nat.add_choose_eq, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun p _ => ?_
          rw [← sum_weight_choose a p.1, mul_sum]
          refine sum_congr rfl fun R _ => ?_
          ring

  have step5 : (a + 1) ^ q *
      ∑ p ∈ antidiagonal 4, (4 : ℕ).choose p.2 * (k.choose p.1 * (a + 1) ^ (k - p.1)) ≤
      (a + 1) ^ k * ((a + 1) ^ (q - 4) * (k + (a + 1)) ^ 4) := by
    rw [← antidiagonal_four, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp4 : p.1 + p.2 = 4 := mem_antidiagonal.1 hp
    by_cases hpk : p.1 ≤ k
    · have hexp : q + (k - p.1) = k + ((q - 4) + p.2) := by omega
      have hc := Nat.choose_le_pow k p.1
      calc (a + 1) ^ q * ((4 : ℕ).choose p.2 * (k.choose p.1 * (a + 1) ^ (k - p.1)))
          = (4 : ℕ).choose p.2 * k.choose p.1 * (a + 1) ^ (q + (k - p.1)) := by
            rw [pow_add]; ring
        _ ≤ (4 : ℕ).choose p.2 * k ^ p.1 * (a + 1) ^ (q + (k - p.1)) := by gcongr
        _ = (a + 1) ^ k * ((a + 1) ^ (q - 4) * ((4 : ℕ).choose p.2 * (k ^ p.1 * (a + 1) ^ p.2))) := by
            rw [hexp, pow_add, pow_add]; ring
    · rw [Nat.choose_eq_zero_of_lt (show k < p.1 by omega)]
      simp

  have total : C.card * (a + 1) ^ k ≤
      (3840 * (a + 1) ^ (q - 4) * (k + (a + 1)) ^ 4) * (a + 1) ^ k := by
    calc C.card * (a + 1) ^ k = ∑ T ∈ C, (a + 1) ^ k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ T ∈ C, 2 * (a + 1) ^ q * (a ^ (wit T \ T).card * (a + 1) ^ (wit T)ᶜ.card) :=
          sum_le_sum step3
      _ = 2 * (a + 1) ^ q *
            ∑ R : Finset (Fin k), a ^ Rᶜ.card * (C.filter (fun T => wit T ∩ R = T)).card := by
          rw [step2, mul_sum]
      _ ≤ 2 * (a + 1) ^ q * (1920 *
            ∑ p ∈ antidiagonal 4, (4 : ℕ).choose p.2 * (k.choose p.1 * (a + 1) ^ (k - p.1))) := by
          gcongr
          exact step1.trans step4
      _ = 3840 * ((a + 1) ^ q *
            ∑ p ∈ antidiagonal 4, (4 : ℕ).choose p.2 * (k.choose p.1 * (a + 1) ^ (k - p.1))) := by
          ring
      _ ≤ 3840 * ((a + 1) ^ k * ((a + 1) ^ (q - 4) * (k + (a + 1)) ^ 4)) := by gcongr
      _ = (3840 * (a + 1) ^ (q - 4) * (k + (a + 1)) ^ 4) * (a + 1) ^ k := by ring
  have hpos : 0 < (a + 1) ^ k := by positivity
  have := Nat.le_of_mul_le_mul_right total hpos
  have e1 : a + 1 = 2 * h + 2 := by omega
  have e2 : k + (a + 1) = k + 2 * h + 2 := by omega
  rw [e1, e2] at this
  exact this

public theorem coveredSubsets_min {k : ℕ} (H : Finset (Finset (Fin k))) (h q : ℕ) :
    coveredSubsets H h q = coveredSubsets H (min h k) q := by
  ext T
  simp only [coveredSubsets, mem_filter]
  refine and_congr_right fun _ => exists_congr fun A => and_congr_right fun _ => ?_
  have : A.card ≤ k := by simpa using card_le_univ A
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨le_min h1 this, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans (min_le_left _ _), h2⟩

public theorem card_coveredSubsets_le {k : ℕ} (H : Finset (Finset (Fin k))) (h q : ℕ)
    (hq : 4 ≤ q)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4) :
    (coveredSubsets H h q).card ≤ 311040 * 2 ^ (q - 4) * (k + 1) ^ 4 * (h + 1) ^ (q - 4) := by
  rw [coveredSubsets_min]
  have base := card_coveredSubsets_le_aux H (min h k) q hq trace
  have m1 : min h k ≤ h := min_le_left _ _
  have m2 : min h k ≤ k := min_le_right _ _
  have e1 : (2 * min h k + 2) ^ (q - 4) ≤ 2 ^ (q - 4) * (h + 1) ^ (q - 4) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have e2 : (k + 2 * min h k + 2) ^ 4 ≤ 81 * (k + 1) ^ 4 := by
    have : k + 2 * min h k + 2 ≤ 3 * (k + 1) := by omega
    calc (k + 2 * min h k + 2) ^ 4 ≤ (3 * (k + 1)) ^ 4 := Nat.pow_le_pow_left this _
      _ = 81 * (k + 1) ^ 4 := by ring
  calc (coveredSubsets H (min h k) q).card
      ≤ 3840 * (2 * min h k + 2) ^ (q - 4) * (k + 2 * min h k + 2) ^ 4 := base
    _ ≤ 3840 * (2 ^ (q - 4) * (h + 1) ^ (q - 4)) * (81 * (k + 1) ^ 4) := by gcongr
    _ = 311040 * 2 ^ (q - 4) * (k + 1) ^ 4 * (h + 1) ^ (q - 4) := by ring

public theorem card_coveredSubsets_eight_le {k : ℕ} (H : Finset (Finset (Fin k))) (h : ℕ)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4) :
    (coveredSubsets H h 8).card ≤ 4976640 * (k + 1) ^ 4 * (h + 1) ^ 4 := by
  have := card_coveredSubsets_le H h 8 (by norm_num) trace
  norm_num at this
  linarith

public theorem card_coveredSubsets_six_le {k : ℕ} (H : Finset (Finset (Fin k))) (h : ℕ)
    (trace : ∀ J : Finset (Fin k), (H.image (· ∩ J)).card ≤ 5 * (2 * J.card + 1) ^ 4) :
    (coveredSubsets H h 6).card ≤ 1244160 * (k + 1) ^ 4 * (h + 1) ^ 2 := by
  have := card_coveredSubsets_le H h 6 (by norm_num) trace
  norm_num at this
  linarith

end BeyondImp033C

#print axioms BeyondImp033C.sum_weight_window
#print axioms BeyondImp033C.card_coveredSubsets_le
#print axioms BeyondImp033C.card_coveredSubsets_eight_le
#print axioms BeyondImp033C.card_coveredSubsets_six_le
