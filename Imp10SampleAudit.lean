module

public import Imp10CrossingAudit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

namespace ImproveAudit

open Finset BaselineAudit

@[expose] public noncomputable def uavg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

@[expose] public noncomputable def uprob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    ℝ :=
  ((univ.filter E).card : ℝ) / Fintype.card Ω

public theorem uavg_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    uavg f ≤ uavg g := by
  unfold uavg
  gcongr with ω
  exact h ω

public theorem uavg_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (a : ℝ) : uavg (fun _ : Ω => a) = a := by
  unfold uavg
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

public theorem uavg_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    uavg (fun ω => f ω + g ω) = uavg f + uavg g := by
  unfold uavg
  rw [sum_add_distrib, add_div]

public theorem uavg_mul_left {Ω : Type*} [Fintype Ω] (a : ℝ) (f : Ω → ℝ) :
    uavg (fun ω => a * f ω) = a * uavg f := by
  unfold uavg
  rw [← mul_sum, mul_div_assoc]

public theorem uavg_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    uavg (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, uavg (f i) := by
  unfold uavg
  rw [sum_comm, sum_div]

public theorem uavg_indicator {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uavg (fun ω => if E ω then (1 : ℝ) else 0) = uprob E := by
  unfold uavg uprob
  rw [sum_boole]

public theorem uavg_prod {H Ω : Type*} [Fintype H] [Fintype Ω] (f : H × Ω → ℝ) :
    uavg f = uavg (fun h => uavg (fun ω => f (h, ω))) := by
  unfold uavg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← sum_div, div_div, Nat.cast_mul, mul_comm]

public theorem uavg_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (f : Ω' → ℝ) :
    uavg (fun ω => f (e ω)) = uavg f := by
  unfold uavg
  rw [Fintype.card_congr e, Fintype.sum_equiv e (fun ω => f (e ω)) f (fun _ => rfl)]

public theorem uprob_le_one {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E ≤ 1 := by
  unfold uprob
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_le_univ _)

public theorem uprob_nonneg {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    0 ≤ uprob E := by
  unfold uprob
  positivity

@[expose] public def AgreeOn {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    (σ : ι → Fin M) (J : Finset ι) (x y : X) : Prop :=
  ∀ j ∈ J, membership (σ j) x = membership (σ j) y

public instance {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool) (σ : ι → Fin M)
    (J : Finset ι) (x y : X) : Decidable (AgreeOn membership σ J x y) := by
  unfold AgreeOn; infer_instance

@[expose] public def sampleW {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    (σ : ι → Fin M) (J : Finset ι) (Y : Finset X) : ℕ :=
  ((Y ×ˢ Y).filter (fun p => AgreeOn membership σ J p.1 p.2)).sup
    (fun p => crossDist univ membership p.1 p.2)

public theorem crossDist_le_sampleW {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    (σ : ι → Fin M) (J : Finset ι) (Y : Finset X) {x y : X} (hx : x ∈ Y) (hy : y ∈ Y)
    (h : AgreeOn membership σ J x y) : crossDist univ membership x y ≤ sampleW membership σ J Y := by
  have hm : (x, y) ∈ (Y ×ˢ Y).filter (fun p => AgreeOn membership σ J p.1 p.2) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, h⟩
  have := le_sup (f := fun p : X × X => crossDist univ membership p.1 p.2) hm
  exact this

public theorem sampleW_le {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    (σ : ι → Fin M) (J : Finset ι) (Y : Finset X) : sampleW membership σ J Y ≤ M := by
  unfold sampleW
  refine Finset.sup_le fun p _ => ?_
  simpa using crossDist_le_card (univ : Finset (Fin M)) membership p.1 p.2

private theorem card_agreeRows {X : Type*} {M : ℕ} (membership : Fin M → X → Bool) (x y : X) :
    (univ.filter (fun i : Fin M => membership i x = membership i y)).card =
      M - crossDist univ membership x y := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
    (fun i => membership i x = membership i y)
  simp only [card_univ, Fintype.card_fin, ← ne_eq] at h
  unfold crossDist separatingRows
  omega

public theorem card_agree {ι X : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ}
    (membership : Fin M → X → Bool) (J : Finset ι) (x y : X) :
    (univ.filter (fun σ : ι → Fin M => AgreeOn membership σ J x y)).card =
      (M - crossDist univ membership x y) ^ J.card * M ^ (Fintype.card ι - J.card) := by
  set G := univ.filter (fun i : Fin M => membership i x = membership i y)
  have hset : univ.filter (fun σ : ι → Fin M => AgreeOn membership σ J x y) =
      Fintype.piFinset (fun j => if j ∈ J then G else univ) := by
    ext σ
    rw [mem_filter, Fintype.mem_piFinset]
    simp only [mem_univ, true_and]
    unfold AgreeOn
    constructor
    · intro h j
      split_ifs with hj
      · exact mem_filter.mpr ⟨mem_univ _, h j hj⟩
      · exact mem_univ _
    · intro h j hj
      have := h j
      rw [if_pos hj] at this
      exact (mem_filter.mp this).2
  rw [hset, Fintype.card_piFinset]
  rw [show (∏ j : ι, (if j ∈ J then G else univ).card) =
      ∏ j : ι, (if j ∈ J then G.card else M) from
    prod_congr rfl fun j _ => by split_ifs <;> simp]
  rw [prod_ite, prod_const, prod_const, card_agreeRows]
  congr 2
  · rw [filter_mem_eq_inter, univ_inter]
  · rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _), card_univ]

public theorem prob_agree_eq {ι X : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (hM : 0 < M)
    (membership : Fin M → X → Bool) (J : Finset ι) (x y : X) :
    uprob (fun σ : ι → Fin M => AgreeOn membership σ J x y) =
      (((M : ℝ) - crossDist univ membership x y) / M) ^ J.card := by
  unfold uprob
  have hh : crossDist univ membership x y ≤ M := by
    simpa using crossDist_le_card (univ : Finset (Fin M)) membership x y
  have hJ : J.card ≤ Fintype.card ι := card_le_univ J
  rw [card_agree, Fintype.card_fun, Fintype.card_fin]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  push_cast [Nat.cast_sub hh]
  rw [div_pow, ← Nat.sub_add_cancel hJ, pow_add, Nat.add_sub_cancel]
  field_simp

public theorem prob_agree_le_exp {ι X : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} (hM : 0 < M)
    (membership : Fin M → X → Bool) (J : Finset ι) (x y : X) :
    uprob (fun σ : ι → Fin M => AgreeOn membership σ J x y) ≤
      Real.exp (-(J.card * (crossDist univ membership x y : ℝ) / M)) := by
  rw [prob_agree_eq hM]
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (crossDist univ membership x y : ℝ) ≤ M := by
    exact_mod_cast (by simpa using crossDist_le_card (univ : Finset (Fin M)) membership x y)
  set h := (crossDist univ membership x y : ℝ)
  have base : ((M : ℝ) - h) / M = -(h / M) + 1 := by field_simp; ring
  have e : -(J.card * h / M) = J.card * (-(h / M)) := by ring
  rw [base, e, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by rw [← base]; exact div_nonneg (by linarith) hMr.le)
    (Real.add_one_le_exp _) _

public theorem exists_pair_of_le_sampleW {ι X : Type*} {M : ℕ} (membership : Fin M → X → Bool)
    (σ : ι → Fin M) (J : Finset ι) (Y : Finset X) {t : ℕ} (ht : 1 ≤ t)
    (h : t ≤ sampleW membership σ J Y) :
    ∃ p ∈ (Y ×ˢ Y).filter (fun p => t ≤ crossDist univ membership p.1 p.2),
      AgreeOn membership σ J p.1 p.2 := by
  unfold sampleW at h
  obtain ⟨p, hp, hle⟩ := (Finset.le_sup_iff (show ⊥ < t by simp; omega)).mp h
  obtain ⟨hpY, hpa⟩ := mem_filter.mp hp
  exact ⟨p, mem_filter.mpr ⟨hpY, hle⟩, hpa⟩

public theorem prob_sampleW_ge_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    {M : ℕ} (hM : 0 < M) (membership : Fin M → X → Bool) (J : Finset ι) (Y : Finset X)
    {t : ℕ} (ht : 1 ≤ t) :
    uprob (fun σ : ι → Fin M => t ≤ sampleW membership σ J Y) ≤
      (Y.card : ℝ) ^ 2 * Real.exp (-(J.card * (t : ℝ) / M)) := by
  set P := (Y ×ˢ Y).filter (fun p => t ≤ crossDist univ membership p.1 p.2)
  have hsub : univ.filter (fun σ : ι → Fin M => t ≤ sampleW membership σ J Y) ⊆
      P.biUnion (fun p => univ.filter (fun σ : ι → Fin M => AgreeOn membership σ J p.1 p.2)) := by
    intro σ hσ
    obtain ⟨p, hp, ha⟩ := exists_pair_of_le_sampleW membership σ J Y ht (mem_filter.mp hσ).2
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcard : (0 : ℝ) < Fintype.card (ι → Fin M) := by
    rw [Fintype.card_fun, Fintype.card_fin]; positivity
  have each : ∀ p ∈ P, uprob (fun σ : ι → Fin M => AgreeOn membership σ J p.1 p.2) ≤
      Real.exp (-(J.card * (t : ℝ) / M)) := by
    intro p hp
    refine (prob_agree_le_exp hM membership J p.1 p.2).trans (Real.exp_le_exp.mpr ?_)
    have : (t : ℝ) ≤ crossDist univ membership p.1 p.2 := by exact_mod_cast (mem_filter.mp hp).2
    have hJ : (0 : ℝ) ≤ J.card := by positivity
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this hJ) hMr.le
  calc uprob (fun σ : ι → Fin M => t ≤ sampleW membership σ J Y)
      ≤ ∑ p ∈ P, uprob (fun σ : ι → Fin M => AgreeOn membership σ J p.1 p.2) := by
        unfold uprob
        rw [← sum_div]
        gcongr
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _p ∈ P, Real.exp (-(J.card * (t : ℝ) / M)) := sum_le_sum each
    _ = P.card * Real.exp (-(J.card * (t : ℝ) / M)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Y.card : ℝ) ^ 2 * Real.exp (-(J.card * (t : ℝ) / M)) := by
        gcongr
        have : P.card ≤ Y.card ^ 2 := by
          rw [sq, ← card_product]; exact card_le_card (filter_subset _ _)
        exact_mod_cast this

private noncomputable def tailPhi (y : ℝ) : ℝ := if y ≤ 0 then 1 - y else Real.exp (-y)

private theorem tailPhi_nonneg (y : ℝ) : 0 ≤ tailPhi y := by
  unfold tailPhi
  split_ifs with h
  · linarith
  · exact (Real.exp_pos _).le

private theorem tail_step (u l : ℝ) (hl : 0 < l) :
    l * min 1 (Real.exp (-(u + l))) ≤ tailPhi u - tailPhi (u + l) := by
  unfold tailPhi
  have e1 := Real.add_one_le_exp l
  have e2 := Real.add_one_le_exp (u + l)
  have hprod : Real.exp (u + l) * Real.exp (-(u + l)) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-(u + l))
  by_cases hv : u + l ≤ 0
  · have hu : u ≤ 0 := by linarith
    rw [if_pos hu, if_pos hv]
    have := min_le_left 1 (Real.exp (-(u + l)))
    nlinarith
  · rw [if_neg hv]
    have hm := min_le_right 1 (Real.exp (-(u + l)))
    by_cases hu : u ≤ 0
    · rw [if_pos hu]

      have h1 : (1 + (u + l)) * Real.exp (-(u + l)) ≤ 1 := by nlinarith
      have h2 : Real.exp (-(u + l)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      nlinarith
    · rw [if_neg hu]
      have hsplit : Real.exp (-u) = Real.exp l * Real.exp (-(u + l)) := by
        rw [← Real.exp_add]; ring_nf
      nlinarith

public theorem sum_min_exp_le (N : ℕ) {A l : ℝ} (hA : 1 ≤ A) (hl : 0 < l) :
    ∑ t ∈ range N, min 1 (A * Real.exp (-(l * (t + 1)))) ≤ (Real.log A + 1) / l := by
  set a := Real.log A
  have ha : 0 ≤ a := Real.log_nonneg hA
  have hA0 : 0 < A := by linarith
  have term : ∀ t : ℕ, l * min 1 (A * Real.exp (-(l * (t + 1)))) ≤
      tailPhi (l * t - a) - tailPhi (l * (t + 1 : ℕ) - a) := by
    intro t
    have e : A * Real.exp (-(l * (t + 1))) = Real.exp (-((l * t - a) + l)) := by
      rw [show A = Real.exp a from (Real.exp_log hA0).symm, ← Real.exp_add]
      ring_nf
    have := tail_step (l * t - a) l hl
    rw [e]
    push_cast
    convert this using 2
    ring_nf
  have tele : ∑ t ∈ range N, l * min 1 (A * Real.exp (-(l * (t + 1)))) ≤
      tailPhi (l * (0 : ℕ) - a) - tailPhi (l * N - a) := by
    calc _ ≤ ∑ t ∈ range N, (tailPhi (l * t - a) - tailPhi (l * (t + 1 : ℕ) - a)) :=
          sum_le_sum fun t _ => term t
      _ = _ := by
          rw [sum_range_sub' (fun t : ℕ => tailPhi (l * t - a)) N]
  have h0 : tailPhi (l * (0 : ℕ) - a) = 1 + a := by
    unfold tailPhi; rw [if_pos (by simp; linarith)]; simp
  rw [← mul_sum, h0] at tele
  have := tailPhi_nonneg (l * N - a)
  rw [le_div_iff₀ hl]
  linarith

private theorem natCast_eq_sum_indicator (w N : ℕ) (hw : w ≤ N) :
    (w : ℝ) = ∑ t ∈ range N, if t + 1 ≤ w then (1 : ℝ) else 0 := by
  rw [sum_boole]
  congr 1
  have : (range N).filter (fun t => t + 1 ≤ w) = range w := by
    ext t; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

public theorem uavg_sampleW_le {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    {M : ℕ} (hM : 0 < M) (membership : Fin M → X → Bool) (J : Finset ι) (hJ : 0 < J.card)
    (Y : Finset X) :
    uavg (fun σ : ι → Fin M => (sampleW membership σ J Y : ℝ)) ≤
      (M / J.card) * (2 * Real.log Y.card + 1) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hJr : (0 : ℝ) < J.card := by exact_mod_cast hJ
  rcases Nat.eq_zero_or_pos Y.card with hY | hY
  · have : ∀ σ : ι → Fin M, sampleW membership σ J Y = 0 := by
      intro σ; rw [card_eq_zero.mp hY]; simp [sampleW]
    simp only [this, hY, CharP.cast_eq_zero, Real.log_zero, mul_zero, zero_add,
      mul_one]
    unfold uavg
    simp only [sum_const_zero, zero_div]
    positivity
  have layer : uavg (fun σ : ι → Fin M => (sampleW membership σ J Y : ℝ)) =
      ∑ t ∈ range M, uprob (fun σ : ι → Fin M => t + 1 ≤ sampleW membership σ J Y) := by
    rw [show (fun σ : ι → Fin M => (sampleW membership σ J Y : ℝ)) =
        fun σ => ∑ t ∈ range M, if t + 1 ≤ sampleW membership σ J Y then (1 : ℝ) else 0 from
      funext fun σ => natCast_eq_sum_indicator _ _ (sampleW_le membership σ J Y)]
    rw [uavg_sum]
    exact sum_congr rfl fun t _ => uavg_indicator _
  have hA : (1 : ℝ) ≤ (Y.card : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Y.card := by exact_mod_cast hY
    nlinarith
  have hl : 0 < (J.card : ℝ) / M := div_pos hJr hMr
  rw [layer]
  calc ∑ t ∈ range M, uprob (fun σ : ι → Fin M => t + 1 ≤ sampleW membership σ J Y)
      ≤ ∑ t ∈ range M, min 1 ((Y.card : ℝ) ^ 2 *
          Real.exp (-((J.card : ℝ) / M * (t + 1)))) := by
        refine sum_le_sum fun t _ => le_min (uprob_le_one _) ?_
        have := prob_sampleW_ge_le hM membership J Y (t := t + 1) (by omega)
        convert this using 3
        push_cast
        ring
    _ ≤ (Real.log ((Y.card : ℝ) ^ 2) + 1) / ((J.card : ℝ) / M) := sum_min_exp_le M hA hl
    _ = (M / J.card) * (2 * Real.log Y.card + 1) := by
        rw [Real.log_pow]
        field_simp
        push_cast
        ring

public theorem uavg_sampleW_cond_le {H ι X : Type*} [Fintype H] [Fintype ι] [DecidableEq ι]
    [DecidableEq X] {M : ℕ} (hM : 0 < M) (membership : Fin M → X → Bool) (J : Finset ι)
    (hJ : 0 < J.card) (Y : H → Finset X) :
    uavg (fun hσ : H × (ι → Fin M) => (sampleW membership hσ.2 J (Y hσ.1) : ℝ)) ≤
      uavg (fun h => (M / J.card) * (2 * Real.log (Y h).card + 1)) := by
  rw [uavg_prod]
  exact uavg_mono fun h => uavg_sampleW_le hM membership J hJ (Y h)

#print axioms prob_agree_eq
#print axioms prob_agree_le_exp
#print axioms prob_sampleW_ge_le
#print axioms sum_min_exp_le
#print axioms uavg_sampleW_le
#print axioms uavg_sampleW_cond_le

end ImproveAudit
