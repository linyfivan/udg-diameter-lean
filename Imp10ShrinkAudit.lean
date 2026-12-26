module

public import Imp10SampleAudit
public import Section74ShatterAudit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ImproveAudit

open Finset BaselineAudit

@[expose] public def shrinkB (c d : ℕ) : ℕ := 2 * c * 4 ^ d

@[expose] public def shrinkU (c d K : ℕ) : ℕ := Nat.findGreatest (fun u => 2 * c * u ^ d ≤ K) K

@[expose] public def shrinkS (c d K : ℕ) : ℕ := shrinkU c d K - 1

public theorem shrinkB_25_8 : shrinkB 25 8 = 3276800 := by
  unfold shrinkB; norm_num

section

variable {c d K : ℕ}

public theorem four_le_K (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) : 4 ≤ K := by
  unfold shrinkB at hK
  have : 4 ≤ 4 ^ d := Nat.le_self_pow (by omega : d ≠ 0) 4
  nlinarith

public theorem four_le_shrinkU (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) : 4 ≤ shrinkU c d K :=
  Nat.le_findGreatest (four_le_K hK hc hd) (by unfold shrinkB at hK; omega)

public theorem shrinkU_spec (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    2 * c * shrinkU c d K ^ d ≤ K :=
  Nat.findGreatest_spec (m := 4) (P := fun u => 2 * c * u ^ d ≤ K) (four_le_K hK hc hd)
    (by unfold shrinkB at hK; omega)

public theorem lt_shrinkU_succ (hc : 1 ≤ c) (hd : 1 ≤ d) :
    K < 2 * c * (shrinkU c d K + 1) ^ d := by
  by_contra hle
  rw [not_lt] at hle
  by_cases hk : shrinkU c d K + 1 ≤ K
  · exact Nat.findGreatest_is_greatest (P := fun u => 2 * c * u ^ d ≤ K)
      (Nat.lt_succ_self _) hk hle
  · have h1 : shrinkU c d K + 1 ≤ (shrinkU c d K + 1) ^ d :=
      Nat.le_self_pow (by omega) _
    have h2 : (shrinkU c d K + 1) ^ d ≤ 2 * c * (shrinkU c d K + 1) ^ d :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega

public theorem three_le_shrinkS (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) : 3 ≤ shrinkS c d K := by
  have := four_le_shrinkU hK hc hd
  unfold shrinkS; omega

public theorem shrinkS_pow_le (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    2 * c * shrinkS c d K ^ d ≤ K :=
  le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _)) (shrinkU_spec hK hc hd)

public theorem two_mul_classBound_le (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    2 * (c * (shrinkS c d K + 1) ^ d) ≤ K := by
  have h := four_le_shrinkU hK hc hd
  have e : shrinkS c d K + 1 = shrinkU c d K := by unfold shrinkS; omega
  rw [e, ← mul_assoc]
  exact shrinkU_spec hK hc hd

public theorem lt_two_mul_shrinkS_pow (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    K < 2 * c * (2 * shrinkS c d K) ^ d := by
  have h := four_le_shrinkU hK hc hd
  refine lt_of_lt_of_le (lt_shrinkU_succ hc hd) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  unfold shrinkS; omega

public theorem shrinkS_mono {K K' : ℕ} (h : K ≤ K') : shrinkS c d K ≤ shrinkS c d K' := by
  unfold shrinkS shrinkU
  exact Nat.sub_le_sub_right (Nat.findGreatest_mono (fun u (hu : 2 * c * u ^ d ≤ K) => hu.trans h) h) _

public theorem shrinkS_le_rpow (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    (shrinkS c d K : ℝ) ≤ ((K : ℝ) / (2 * c)) ^ ((1 : ℝ) / d) := by
  have hcr : (0 : ℝ) < 2 * c := by positivity
  have hpow : ((shrinkS c d K : ℝ)) ^ d ≤ (K : ℝ) / (2 * c) := by
    rw [le_div_iff₀ hcr]
    have := shrinkS_pow_le hK hc hd
    have : ((2 * c * shrinkS c d K ^ d : ℕ) : ℝ) ≤ K := by exact_mod_cast this
    push_cast at this
    linarith
  have hd0 : (d : ℕ) ≠ 0 := by omega
  calc (shrinkS c d K : ℝ) = ((shrinkS c d K : ℝ) ^ d) ^ ((d : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hd0).symm
    _ ≤ ((K : ℝ) / (2 * c)) ^ ((d : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = _ := by rw [one_div]

public theorem rpow_le_two_mul_shrinkS (hK : shrinkB c d < K) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    ((K : ℝ) / (2 * c)) ^ ((1 : ℝ) / d) ≤ 2 * shrinkS c d K := by
  have hcr : (0 : ℝ) < 2 * c := by positivity
  have hpow : (K : ℝ) / (2 * c) ≤ (2 * (shrinkS c d K : ℝ)) ^ d := by
    rw [div_le_iff₀ hcr]
    have := (lt_two_mul_shrinkS_pow hK hc hd).le
    have : (K : ℝ) ≤ ((2 * c * (2 * shrinkS c d K) ^ d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hd0 : (d : ℕ) ≠ 0 := by omega
  calc ((K : ℝ) / (2 * c)) ^ ((1 : ℝ) / d) = ((K : ℝ) / (2 * c)) ^ ((d : ℝ)⁻¹) := by rw [one_div]
    _ ≤ ((2 * (shrinkS c d K : ℝ)) ^ d) ^ ((d : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hpow (by positivity)
    _ = 2 * shrinkS c d K := Real.pow_rpow_inv_natCast (by positivity) hd0

end

public theorem card_dualTraces_sample_le {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    {Y : Finset X} {c d : ℕ} (hT : DualTraceBound Y membership c d) [DecidableEq ι]
    (σ : ι → Fin M) (J : Finset ι) :
    (dualTraces Y (J.image σ) membership).card ≤ c * (J.card + 1) ^ d :=
  (hT _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
    have := card_image_le (s := J) (f := σ); omega) _))

public theorem two_mul_card_classes_le {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    {Y : Finset X} {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (hT : DualTraceBound Y membership c d) [DecidableEq ι]
    (σ : ι → Fin M) (J : Finset ι) (hJ : J.card = shrinkS c d Y.card)
    (hK : shrinkB c d < Y.card) :
    2 * (dualTraces Y (J.image σ) membership).card ≤ Y.card := by
  have h1 := card_dualTraces_sample_le membership hT σ J
  rw [hJ] at h1
  have h2 := two_mul_classBound_le hK hc hd
  omega

#print axioms shrinkB_25_8
#print axioms shrinkS_pow_le
#print axioms lt_two_mul_shrinkS_pow
#print axioms two_mul_classBound_le
#print axioms shrinkS_le_rpow
#print axioms rpow_le_two_mul_shrinkS
#print axioms shrinkS_mono
#print axioms two_mul_card_classes_le

end ImproveAudit
