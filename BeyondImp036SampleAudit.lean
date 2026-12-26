module

public import BeyondImp033ExpectAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp036Sample

open Finset BeyondImp033Order BeyondImp033Expect

public theorem le_two_mul_div {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : n ≤ 2 * m * (n / m) := by
  have hq : 1 ≤ n / m := (Nat.one_le_div_iff hm).2 hmn
  have h1 := Nat.div_add_mod n m
  have h2 := Nat.mod_lt n hm
  have h3 : m ≤ m * (n / m) := Nat.le_mul_of_pos_right m hq
  have h4 : 2 * m * (n / m) = m * (n / m) + m * (n / m) := by ring
  omega

public theorem card_mul_div_le_mod_count {m n : ℕ} (hm : 1 ≤ m) {J : Finset ℕ}
    (hJ : J ⊆ Finset.range m) :
    J.card * (n / m) ≤ ((Finset.range n).filter (fun i ↦ i % m ∈ J)).card := by
  have key := Finset.card_le_card_of_injOn (s := J ×ˢ Finset.range (n / m))
    (t := (Finset.range n).filter (fun i ↦ i % m ∈ J)) (fun p : ℕ × ℕ ↦ p.2 * m + p.1) ?_ ?_
  · rwa [Finset.card_product, Finset.card_range] at key
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp
    have hj : p.1 < m := Finset.mem_range.1 (hJ hp.1)
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · show p.2 * m + p.1 < n
      have h1 : (p.2 + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m hp.2
      have h2 := Nat.div_mul_le_self n m
      have h3 : (p.2 + 1) * m = p.2 * m + m := by ring
      omega
    · show (p.2 * m + p.1) % m ∈ J
      rw [Nat.mul_add_mod_of_lt hj]
      exact hp.1
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have hpj : p.1 < m := Finset.mem_range.1 (hJ hp.1)
    have hqj : q.1 < m := Finset.mem_range.1 (hJ hq.1)
    have e : p.2 * m + p.1 = q.2 * m + q.1 := hpq
    have e1 : p.1 = q.1 := by
      have := congrArg (· % m) e
      simpa [Nat.mul_add_mod_of_lt hpj, Nat.mul_add_mod_of_lt hqj] using this
    have e2 : p.2 * m = q.2 * m := by omega
    have e3 : p.2 = q.2 := Nat.eq_of_mul_eq_mul_right (by omega) e2
    exact Prod.ext e1 e3

public theorem mod_count_ge {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {J : Finset ℕ}
    (hJ : J ⊆ Finset.range m) :
    n * J.card ≤ 2 * m * ((Finset.range n).filter (fun i ↦ i % m ∈ J)).card := by
  calc n * J.card ≤ 2 * m * (n / m) * J.card := Nat.mul_le_mul_right _ (le_two_mul_div hm hmn)
    _ = 2 * m * (J.card * (n / m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (card_mul_div_le_mod_count hm hJ)

public theorem mod_count_ge_needs_le :
    ¬ (1 * ({1} : Finset ℕ).card ≤
      2 * 2 * ((Finset.range 1).filter (fun i ↦ i % 2 ∈ ({1} : Finset ℕ))).card) := by
  decide

section Composed

variable {Ω R X α : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [LinearOrder α]

@[expose] public def FibreBound (f : Ω → R) (c : ℕ) : Prop :=
  ∀ S : Finset R,
    Fintype.card Ω * S.card ≤ c * Fintype.card R * (univ.filter fun i ↦ f i ∈ S).card

public theorem fibreBound_id : FibreBound (id : R → R) 1 := by
  intro S
  rw [show (univ.filter fun i : R ↦ id i ∈ S) = S by ext; simp]
  rw [one_mul]

@[expose] public def pullW (W : R → X → α) (f : Ω → R) : Ω → X → α := fun i x ↦ W (f i) x

public theorem prefixWord_comp (W : R → X → α) (f : Ω → R) {K : ℕ} (u : Fin K → Ω) (k : ℕ)
    (x : X) : prefixWord W (fun i ↦ f (u i)) k x = prefixWord (pullW W f) u k x := rfl

public theorem colDist_pullW (W : R → X → α) (f : Ω → R) (x y : X) :
    colDist (pullW W f) x y =
      (univ.filter fun i ↦ f i ∈ univ.filter fun s ↦ W s x ≠ W s y).card := by
  unfold colDist pullW
  congr 1
  ext i
  simp

public theorem card_mul_colDist_le {f : Ω → R} {c : ℕ} (hf : FibreBound f c) (W : R → X → α)
    (x y : X) :
    Fintype.card Ω * colDist W x y ≤ c * Fintype.card R * colDist (pullW W f) x y := by
  rw [colDist_pullW]
  exact hf _

public theorem uprob_agree_comp_le (W : R → X → α) {f : Ω → R} {c : ℕ} (hf : FibreBound f c)
    (hN : 0 < Fintype.card Ω) {K k : ℕ} (hk : k ≤ K) (x y : X) :
    ImproveAudit.uprob (fun u : Fin K → Ω ↦
        prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y) ≤
      Real.exp (-(k * colDist W x y / (c * Fintype.card R))) := by
  unfold ImproveAudit.uprob
  rw [show (univ.filter fun u : Fin K → Ω ↦
        prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y) =
      univ.filter (fun u : Fin K → Ω ↦
        prefixWord (pullW W f) u k x = prefixWord (pullW W f) u k y) from rfl,
    card_prefixAgree (pullW W f) hk x y, Fintype.card_fun, Fintype.card_fin]
  set N := Fintype.card Ω with hNdef
  set d' := colDist (pullW W f) x y with hd'def
  set d := colDist W x y with hddef
  have hd' : d' ≤ N := colDist_le _ _ _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN

  have hexact : (((N - d') ^ k * N ^ (K - k) : ℕ) : ℝ) / ((N ^ K : ℕ) : ℝ) =
      (((N : ℝ) - d') / N) ^ k := by
    push_cast [Nat.cast_sub hd']
    rw [div_pow, ← Nat.sub_add_cancel hk, pow_add, Nat.add_sub_cancel]
    have : (0 : ℝ) < (N : ℝ) ^ (K - k) := by positivity
    field_simp
  rw [hexact]
  refine (agree_pow_le_exp hNr (by exact_mod_cast hd') k).trans (Real.exp_le_exp.2 ?_)

  have hrat : (d : ℝ) / (c * Fintype.card R) ≤ (d' : ℝ) / N := by
    rcases Nat.eq_zero_or_pos (c * Fintype.card R) with h0 | h0
    · have : ((c : ℝ) * Fintype.card R) = 0 := by exact_mod_cast h0
      rw [this, div_zero]
      positivity
    · have h0r : (0 : ℝ) < c * Fintype.card R := by exact_mod_cast h0
      rw [div_le_div_iff₀ h0r hNr]
      have := card_mul_colDist_le hf W x y
      have h' : ((N * d : ℕ) : ℝ) ≤ ((c * Fintype.card R * d' : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have := mul_le_mul_of_nonneg_left hrat hk0
  rw [mul_div_assoc, mul_div_assoc]
  linarith

public theorem uavg_badMass_comp_le (W : R → X → α) {f : Ω → R} {c : ℕ} (hf : FibreBound f c)
    (hN : 0 < Fintype.card Ω) {K k : ℕ} (hk : k ≤ K) (t : ℝ) :
    ImproveAudit.uavg (fun u : Fin K → Ω ↦ badMass W (fun i ↦ f (u i)) t k) ≤
      (Fintype.card X : ℝ) ^ 2 * Fintype.card R *
        Real.exp (-(k * t / (c * Fintype.card R))) := by
  set B : ℝ := (Fintype.card R : ℝ) * Real.exp (-(k * t / (c * Fintype.card R))) with hB
  have hcR : (0 : ℝ) ≤ c * Fintype.card R := by positivity
  have term : ∀ x y : X, ImproveAudit.uavg (fun u : Fin K → Ω ↦
      if prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y ∧
        t < colDist W x y then (colDist W x y : ℝ) else 0) ≤ B := by
    intro x y
    by_cases ht : t < colDist W x y
    · have e : (fun u : Fin K → Ω ↦
          if prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y ∧
            t < colDist W x y then (colDist W x y : ℝ) else 0) =
          fun u ↦ (colDist W x y : ℝ) *
            (if prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y
              then 1 else 0) := by
        funext u
        split_ifs with h1 h2 h2 <;> simp_all
      rw [e, ImproveAudit.uavg_mul_left, ImproveAudit.uavg_indicator]
      have hp := uprob_agree_comp_le W hf hN hk x y
      have hdR : (colDist W x y : ℝ) ≤ Fintype.card R := by exact_mod_cast colDist_le W x y
      have hd0 : (0 : ℝ) ≤ colDist W x y := Nat.cast_nonneg _
      have h2 : Real.exp (-(k * (colDist W x y : ℝ) / (c * Fintype.card R))) ≤
          Real.exp (-(k * t / (c * Fintype.card R))) := by
        apply Real.exp_le_exp.2
        have : (k : ℝ) * t ≤ k * colDist W x y :=
          mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _)
        have := div_le_div_of_nonneg_right this hcR
        linarith
      calc (colDist W x y : ℝ) * ImproveAudit.uprob _
          ≤ (colDist W x y : ℝ) * Real.exp (-(k * t / (c * Fintype.card R))) :=
            mul_le_mul_of_nonneg_left (hp.trans h2) hd0
        _ ≤ B := mul_le_mul_of_nonneg_right hdR (Real.exp_pos _).le
    · have e : (fun u : Fin K → Ω ↦
          if prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y ∧
            t < colDist W x y then (colDist W x y : ℝ) else 0) = fun _ ↦ 0 := by
        funext u
        simp [ht]
      rw [e]
      unfold ImproveAudit.uavg
      simp only [sum_const_zero, zero_div]
      positivity
  unfold badMass
  rw [ImproveAudit.uavg_sum]
  calc ∑ x, ImproveAudit.uavg (fun u : Fin K → Ω ↦ ∑ y,
        if prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y ∧
          t < colDist W x y then (colDist W x y : ℝ) else 0)
      = ∑ x : X, ∑ y : X, ImproveAudit.uavg (fun u : Fin K → Ω ↦
        if prefixWord W (fun i ↦ f (u i)) k x = prefixWord W (fun i ↦ f (u i)) k y ∧
          t < colDist W x y then (colDist W x y : ℝ) else 0) :=
        sum_congr rfl fun x _ ↦ ImproveAudit.uavg_sum _ _
    _ ≤ ∑ _x : X, ∑ _y : X, B := sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ term x y
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, hB]; ring

public theorem uavg_badMass_id_le (W : R → X → α) (hN : 0 < Fintype.card R) {K k : ℕ}
    (hk : k ≤ K) (t : ℝ) :
    ImproveAudit.uavg (fun u : Fin K → R ↦ badMass W u t k) ≤
      (Fintype.card X : ℝ) ^ 2 * Fintype.card R * Real.exp (-(k * t / Fintype.card R)) := by
  have h := uavg_badMass_comp_le W (f := (id : R → R)) fibreBound_id hN hk t
  simpa using h

end Composed

@[expose] public def modMap {N m : ℕ} (hm : 0 < m) (i : Fin N) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ hm⟩

public theorem fibreBound_modMap {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    FibreBound (modMap (N := N) hm) 2 := by
  intro S
  set J : Finset ℕ := S.map Fin.valEmbedding with hJdef
  have hJ : J ⊆ Finset.range m := by
    intro j hj
    rw [hJdef, Finset.mem_map] at hj
    obtain ⟨s, -, rfl⟩ := hj
    exact Finset.mem_range.2 s.isLt
  have hcard : J.card = S.card := Finset.card_map _
  have hfib : (univ.filter fun i : Fin N ↦ modMap hm i ∈ S).card =
      ((Finset.range N).filter (fun i ↦ i % m ∈ J)).card := by
    rw [← Finset.card_map Fin.valEmbedding]
    congr 1
    ext a
    rw [Finset.mem_map, Finset.mem_filter, Finset.mem_range, hJdef, Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi' : modMap hm i ∈ S := (Finset.mem_filter.1 hi).2
      exact ⟨i.isLt, modMap hm i, hi', rfl⟩
    · rintro ⟨ha, s, hs, hsa⟩
      refine ⟨⟨a, ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have : modMap (N := N) hm ⟨a, ha⟩ = s := Fin.ext hsa.symm
      rw [this]
      exact hs
  rw [Fintype.card_fin, Fintype.card_fin, hfib, ← hcard]
  exact mod_count_ge hm hmN hJ

section Mod

variable {X α : Type*} [Fintype X] [DecidableEq X] [LinearOrder α]

public theorem uavg_badMass_mod_le {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) (W : Fin m → X → α)
    {K k : ℕ} (hk : k ≤ K) (t : ℝ) :
    ImproveAudit.uavg (fun u : Fin K → Fin N ↦ badMass W (fun i ↦ modMap hm (u i)) t k) ≤
      (Fintype.card X : ℝ) ^ 2 * m * Real.exp (-(k * t / (2 * m))) := by
  have h := uavg_badMass_comp_le W (fibreBound_modMap (N := N) hm hmN)
    (by rw [Fintype.card_fin]; omega) hk t
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using h

@[expose] public noncomputable def tauMod (m L k : ℕ) : ℝ := 16 * m * Real.log (L + 2) / k

public theorem exp_tauMod_mul {m L k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    Real.exp (-(k * tauMod m L k / (2 * m))) * ((L : ℝ) + 2) ^ 8 = 1 := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have e : -(k * tauMod m L k / (2 * m)) = -((8 : ℕ) * Real.log ((L : ℝ) + 2)) := by
    unfold tauMod; field_simp; push_cast; ring
  rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have : (0 : ℝ) < ((L : ℝ) + 2) ^ 8 := by positivity
  field_simp

public theorem bad_mod {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) (W : Fin m → X → α) (L : ℕ)
    {K k : ℕ} (hk0 : 0 < k) (hk : k ≤ K) :
    ((L : ℝ) + 2) ^ 8 * ImproveAudit.uavg (fun u : Fin K → Fin N ↦
        badMass W (fun i ↦ modMap hm (u i)) (tauMod m L k) k) ≤
      (Fintype.card X : ℝ) ^ 2 * m := by
  have h := uavg_badMass_mod_le hm hmN W hk (tauMod m L k)
  have hpos : (0 : ℝ) ≤ ((L : ℝ) + 2) ^ 8 := by positivity
  have e := exp_tauMod_mul (L := L) hm hk0
  calc _ ≤ ((L : ℝ) + 2) ^ 8 * ((Fintype.card X : ℝ) ^ 2 * m *
        Real.exp (-(k * tauMod m L k / (2 * m)))) := mul_le_mul_of_nonneg_left h hpos
    _ = (Fintype.card X : ℝ) ^ 2 * m *
        (Real.exp (-(k * tauMod m L k / (2 * m))) * ((L : ℝ) + 2) ^ 8) := by ring
    _ = _ := by rw [e, mul_one]

end Mod

end BeyondImp036Sample

#print axioms BeyondImp036Sample.le_two_mul_div
#print axioms BeyondImp036Sample.card_mul_div_le_mod_count
#print axioms BeyondImp036Sample.mod_count_ge
#print axioms BeyondImp036Sample.mod_count_ge_needs_le
#print axioms BeyondImp036Sample.fibreBound_id
#print axioms BeyondImp036Sample.prefixWord_comp
#print axioms BeyondImp036Sample.colDist_pullW
#print axioms BeyondImp036Sample.card_mul_colDist_le
#print axioms BeyondImp036Sample.uprob_agree_comp_le
#print axioms BeyondImp036Sample.uavg_badMass_comp_le
#print axioms BeyondImp036Sample.uavg_badMass_id_le
#print axioms BeyondImp036Sample.fibreBound_modMap
#print axioms BeyondImp036Sample.uavg_badMass_mod_le
#print axioms BeyondImp036Sample.exp_tauMod_mul
#print axioms BeyondImp036Sample.bad_mod
