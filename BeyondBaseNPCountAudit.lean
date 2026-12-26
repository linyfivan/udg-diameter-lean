module

public import BaseNPTarget15

set_option autoImplicit false

namespace UDG.Ram.BaseNPCount

open UDG.Ram BaseNPTarget Set

public theorem ncard_image2_le {α β γ : Type*} (f : α → β → γ) {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) : (Set.image2 f s t).ncard ≤ s.ncard * t.ncard := by
  rw [← Set.image_uncurry_prod, ← Set.ncard_prod]
  exact Set.ncard_image_le (hs.prod ht)

public theorem adm_ncard_succ_le {L : Set ℝ} (fin : L.Finite) (d : ℕ) :
    (Adm L (d + 1)).ncard ≤ 4 * (Adm L d).ncard ^ 2 + 3 * (Adm L d).ncard := by
  have h := adm_finite fin d
  set A := Adm L d with hA
  have h2 : ∀ f : ℝ → ℝ → ℝ, (Set.image2 f A A).ncard ≤ A.ncard ^ 2 := fun f ↦
    (ncard_image2_le f h h).trans_eq (sq _).symm
  have h1 : ∀ f : ℝ → ℝ, (f '' A).ncard ≤ A.ncard := fun f ↦ Set.ncard_image_le h
  have e : Adm L (d + 1) = A ∪ Set.image2 (· + ·) A A ∪ Set.image2 (· - ·) A A ∪
      Set.image2 (· * ·) A A ∪ Set.image2 (· / ·) A A ∪ (fun x : ℝ ↦ ((⌊x⌋ : ℤ) : ℝ)) '' A ∪
      Real.sqrt '' A := by
    rw [hA]; rfl
  rw [e]
  refine (Set.ncard_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Set.ncard_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Set.ncard_union_le _ _) _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _) _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Set.ncard_union_le _ _) _) _) _) _) _).trans ?_
  have := h2 (· + ·); have := h2 (· - ·); have := h2 (· * ·); have := h2 (· / ·)
  have := h1 (fun x : ℝ ↦ ((⌊x⌋ : ℤ) : ℝ)); have := h1 Real.sqrt
  omega

private theorem four_sq_add_le (a : ℕ) : 4 * a ^ 2 + 3 * a ≤ 7 * a ^ 2 := by
  have : a ≤ a ^ 2 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    · nlinarith
  omega

public theorem adm_ncard_le {L : Set ℝ} (fin : L.Finite) {M : ℕ} (hM : L.ncard ≤ M) (d : ℕ) :
    (Adm L d).ncard ≤ 7 ^ (2 ^ d - 1) * M ^ (2 ^ d) := by
  induction d with
  | zero => simpa [Adm] using hM
  | succ d ih =>
    have hexp : 2 ^ (d + 1) - 1 = 2 * (2 ^ d - 1) + 1 := by
      have := Nat.one_le_two_pow (n := d)
      rw [pow_succ]; omega
    calc (Adm L (d + 1)).ncard ≤ 4 * (Adm L d).ncard ^ 2 + 3 * (Adm L d).ncard :=
          adm_ncard_succ_le fin d
      _ ≤ 7 * (Adm L d).ncard ^ 2 := four_sq_add_le _
      _ ≤ 7 * (7 ^ (2 ^ d - 1) * M ^ (2 ^ d)) ^ 2 := by gcongr
      _ = 7 ^ (2 ^ (d + 1) - 1) * M ^ (2 ^ (d + 1)) := by
          rw [hexp, mul_pow, ← pow_mul, ← pow_mul, pow_succ, pow_succ]
          ring

public theorem adm_ncard_le' {L : Set ℝ} (fin : L.Finite) {M : ℕ} (hM : L.ncard ≤ M)
    (_hM1 : 1 ≤ M) (d : ℕ) : (Adm L d).ncard ≤ 7 ^ (2 ^ d - 1) * M ^ (2 ^ d) :=
  adm_ncard_le fin hM d

public theorem realLeaves_ncard_le {n : ℕ} {C : Set ℚ} (hC : C.Finite) (w : ℕ)
    (point : UDG.Spec.Input n) :
    (realLeaves C w point).ncard ≤ 2 * n + C.ncard + 2 ^ w := by
  have hco : {x : ℝ | ∃ v, x = (point v).1 ∨ x = (point v).2} ⊆
      ((Finset.univ.image (fun v ↦ (point v).1) ∪ Finset.univ.image (fun v ↦ (point v).2) :
        Finset ℝ) : Set ℝ) := by
    rintro x ⟨v, h | h⟩ <;> simp [h]
  have hco' : ((Finset.univ.image (fun v ↦ (point v).1) ∪
      Finset.univ.image (fun v ↦ (point v).2) : Finset ℝ) : Set ℝ).ncard ≤ 2 * n := by
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun v ↦ (point v).1)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun v ↦ (point v).2)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hq : {x : ℝ | ∃ q ∈ C, x = (q : ℝ)} = (fun q : ℚ ↦ (q : ℝ)) '' C := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  have hk : {x : ℝ | ∃ k : ℕ, k < 2 ^ w ∧ x = (k : ℝ)} ⊆
      (((Finset.range (2 ^ w)).image (fun k : ℕ ↦ (k : ℝ)) : Finset ℝ) : Set ℝ) := by
    rintro x ⟨k, hk, rfl⟩; simp [hk]
  have hk' : (((Finset.range (2 ^ w)).image (fun k : ℕ ↦ (k : ℝ)) : Finset ℝ) : Set ℝ).ncard ≤
      2 ^ w := by
    rw [Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (Finset.card_range _).le
  unfold realLeaves
  refine (Set.ncard_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Set.ncard_union_le _ _) _).trans ?_
  have a := (Set.ncard_le_ncard hco (Finset.finite_toSet _)).trans hco'
  have b : {x : ℝ | ∃ q ∈ C, x = (q : ℝ)}.ncard ≤ C.ncard := by
    rw [hq]; exact Set.ncard_image_le hC
  have c := (Set.ncard_le_ncard hk (Finset.finite_toSet _)).trans hk'
  omega

public theorem constants15_8_ncard : constants15_8.ncard = 10 := by
  have e : constants15_8 = ((({-2, -1, 0, 1/4, 1/2, 1, 2, 3, 4, 6} : Finset ℚ)) : Set ℚ) := by
    ext q; simp [constants15_8]
  rw [e, Set.ncard_coe_finset]
  decide +kernel

public theorem constants15_8_finite : constants15_8.Finite :=
  Set.finite_of_ncard_pos (by rw [constants15_8_ncard]; norm_num)

public theorem baseNP_adm_ncard_le {n : ℕ} (point : UDG.Spec.Input n) (D : ℕ) :
    (Adm (realLeaves constants15_8 (wordWidth 96 n) point) D).ncard ≤
      7 ^ (2 ^ D - 1) * (2 * n + 10 + 2 ^ wordWidth 96 n) ^ (2 ^ D) := by
  refine adm_ncard_le (realLeaves_finite constants15_8_finite _ point) ?_ D
  simpa [constants15_8_ncard] using
    realLeaves_ncard_le constants15_8_finite (wordWidth 96 n) point

public theorem two_pow_clog_bounds (n : ℕ) :
    n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) ∧ 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 1) := by
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have hpos := Nat.clog_pos (b := 2) (n := n + 2) (by norm_num) (by omega)
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (x := n + 2) (by norm_num) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (n + 2) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  rw [hk] at hlt ⊢
  simp only [Nat.pred_eq_sub_one, Nat.add_sub_cancel] at hlt
  rw [pow_succ]; omega

public theorem wordWidth96_pow_bounds (n : ℕ) :
    (n + 2) ^ 96 ≤ 2 ^ wordWidth 96 n ∧ 2 ^ wordWidth 96 n ≤ (2 * (n + 1)) ^ 96 := by
  rw [BaselineAudit.wordWidth96_eq, mul_comm, pow_mul]
  obtain ⟨h1, h2⟩ := two_pow_clog_bounds n
  exact ⟨Nat.pow_le_pow_left h1 _, Nat.pow_le_pow_left h2 _⟩

public theorem baseNP_adm_ncard_le_poly {n : ℕ} (point : UDG.Spec.Input n) (D : ℕ) :
    (Adm (realLeaves constants15_8 (wordWidth 96 n) point) D).ncard ≤
      7 ^ (2 ^ D - 1) * (2 * n + 10 + (2 * (n + 1)) ^ 96) ^ (2 ^ D) := by
  refine (baseNP_adm_ncard_le point D).trans ?_
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_left (wordWidth96_pow_bounds n).2 _) _)

end UDG.Ram.BaseNPCount

#print axioms UDG.Ram.BaseNPCount.adm_ncard_succ_le
#print axioms UDG.Ram.BaseNPCount.adm_ncard_le
#print axioms UDG.Ram.BaseNPCount.realLeaves_ncard_le
#print axioms UDG.Ram.BaseNPCount.constants15_8_ncard
#print axioms UDG.Ram.BaseNPCount.baseNP_adm_ncard_le
#print axioms UDG.Ram.BaseNPCount.wordWidth96_pow_bounds
#print axioms UDG.Ram.BaseNPCount.baseNP_adm_ncard_le_poly
