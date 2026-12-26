module

public import TapeAudit
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace UDG.Spec

open UDG.Ram MeasureTheory Filter Topology
open scoped ENNReal

@[expose] public def bernStep (m s : ℕ) : ℕ := if m ≤ 2 * s then 2 * s - m else 2 * s

@[expose] public def bernRem (m r i : ℕ) : ℕ := (bernStep m)^[i] r

@[expose] public def bernDigit (m r i : ℕ) : Bool := decide (m ≤ 2 * bernRem m r i)

public theorem bernStep_le {m s : ℕ} (h : s ≤ m) : bernStep m s ≤ m := by
  unfold bernStep
  split <;> omega

public theorem bernRem_zero (m r : ℕ) : bernRem m r 0 = r := rfl

public theorem bernRem_succ' (m r i : ℕ) : bernRem m r (i + 1) = bernStep m (bernRem m r i) :=
  Function.iterate_succ_apply' _ _ _

public theorem bernRem_succ (m r i : ℕ) : bernRem m r (i + 1) = bernRem m (bernStep m r) i :=
  Function.iterate_succ_apply _ _ _

public theorem bernDigit_succ (m r i : ℕ) : bernDigit m r (i + 1) = bernDigit m (bernStep m r) i := by
  simp only [bernDigit, bernRem_succ]

public theorem bernDigit_zero (m r : ℕ) : bernDigit m r 0 = decide (m ≤ 2 * r) := rfl

public theorem bernRem_le {m r : ℕ} (h : r ≤ m) (i : ℕ) : bernRem m r i ≤ m := by
  induction i with
  | zero => exact h
  | succ i ih => rw [bernRem_succ']; exact bernStep_le ih

@[expose] public noncomputable def bernTerm (m r i : ℕ) : ℝ := if bernDigit m r i then (1 / 2 : ℝ) ^ (i + 1) else 0

private theorem bernTerm_nonneg (m r i : ℕ) : 0 ≤ bernTerm m r i := by
  unfold bernTerm
  split <;> positivity

private theorem bernPartial {m r : ℕ} (pos : 0 < m) (k : ℕ) :
    ∑ i ∈ Finset.range k, bernTerm m r i = (r : ℝ) / m - (bernRem m r k : ℝ) / (m * 2 ^ k) := by
  have hm : (m : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp [bernRem_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, bernRem_succ']
    by_cases h : m ≤ 2 * bernRem m r k
    · have digit : bernDigit m r k = true := by simp [bernDigit, h]
      simp only [bernTerm, digit, ite_true, bernStep, h, one_div, inv_pow]
      rw [Nat.cast_sub h]
      push_cast
      field_simp
      ring
    · have digit : bernDigit m r k = false := by simp [bernDigit, h]
      simp only [bernTerm, digit, Bool.false_eq_true, ite_false, bernStep, h, one_div, inv_pow]
      push_cast
      field_simp
      ring

public theorem bernTerm_hasSum {m r : ℕ} (pos : 0 < m) (le : r ≤ m) :
    HasSum (bernTerm m r) ((r : ℝ) / m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (bernTerm_nonneg m r)]
  simp_rw [bernPartial pos]
  have small : Tendsto (fun k ↦ (bernRem m r k : ℝ) / (m * 2 ^ k)) atTop (𝓝 0) := by
    apply squeeze_zero (fun k ↦ by positivity) (fun k ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    rw [div_le_iff₀ (by positivity)]
    have bound : (bernRem m r k : ℝ) ≤ m := by exact_mod_cast bernRem_le le k
    calc (bernRem m r k : ℝ) ≤ m := bound
      _ = (1 / 2) ^ k * (m * 2 ^ k) := by
        rw [one_div, inv_pow]
        field_simp
  simpa using (tendsto_const_nhds (x := (r : ℝ) / m)).sub small

private theorem ofReal_half_pow (i : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ i) = ((2 : ℝ≥0∞)⁻¹) ^ i := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

public theorem bernDigits_tsum {m r : ℕ} (pos : 0 < m) (le : r ≤ m) :
    ∑' i, (if bernDigit m r i then ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) else 0) = ENNReal.ofReal ((r : ℝ) / m) := by
  have sum := bernTerm_hasSum pos le
  rw [← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (bernTerm_nonneg m r) sum.summable]
  congr 1
  funext i
  unfold bernTerm
  split
  · exact (ofReal_half_pow (i + 1)).symm
  · simp

public theorem bernCost_tsum :
    ∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) * ((10 * i + 12 : ℕ) : ℝ≥0∞) = 22 := by
  let f : ℕ → ℝ := fun i ↦ (1 / 2 : ℝ) ^ (i + 1) * (10 * i + 12)
  have half : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have sum : HasSum f 22 := by
    have h := ((hasSum_coe_mul_geometric_of_norm_lt_one half).mul_left 5).add
      (hasSum_geometric_two.mul_left 6)
    convert h using 1
    · funext i
      simp only [f, pow_succ]
      ring
    · norm_num
  have nonneg (i : ℕ) : 0 ≤ f i := by positivity
  rw [← ENNReal.ofReal_ofNat 22, ← sum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg nonneg sum.summable]
  congr 1
  funext i
  simp only [f]
  rw [ENNReal.ofReal_mul (by positivity), ofReal_half_pow]
  congr 1
  rw [show (10 * (i : ℝ) + 12) = ((10 * i + 12 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]

@[expose] public def bernStopSet (m r i : ℕ) : Set BitTape :=
  {tape | (∀ j < i, tape j = bernDigit m r j) ∧ tape i = !bernDigit m r i}

public theorem bernStopSet_eq_cylinder (m r i : ℕ) :
    bernStopSet m r i =
      prefixCylinder (fun j ↦ if j < i then bernDigit m r j else !bernDigit m r i) (i + 1) := by
  ext tape
  simp only [bernStopSet, prefixCylinder, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨before, here⟩ j hj
    by_cases lt : j < i
    · simp [lt, before j lt]
    · have eq : j = i := by omega
      subst eq
      simp [here]
  · intro all
    refine ⟨fun j hj ↦ by simpa [hj] using all j (by omega), by simpa using all i (by omega)⟩

public theorem fairTape_bernStopSet (m r i : ℕ) :
    fairTape (bernStopSet m r i) = ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) := by
  rw [bernStopSet_eq_cylinder, fairTape_prefixCylinder]

public theorem measurableSet_bernStopSet (m r i : ℕ) : MeasurableSet (bernStopSet m r i) := by
  rw [bernStopSet_eq_cylinder]
  have : prefixCylinder (fun j ↦ if j < i then bernDigit m r j else !bernDigit m r i) (i + 1) =
      ⋂ j ∈ Finset.range (i + 1), {tape : BitTape | tape j =
        (if j < i then bernDigit m r j else !bernDigit m r i)} := by
    ext tape
    simp [prefixCylinder]
  rw [this]
  exact Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_eq_fun (measurable_pi_apply j)
    measurable_const

public theorem bernStopSet_disjoint (m r : ℕ) : Pairwise (Function.onFun Disjoint (bernStopSet m r)) := by
  intro i i' ne
  refine Set.disjoint_left.mpr fun tape hi hi' ↦ ?_
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have a := hi'.1 i lt
    rw [hi.2] at a
    cases bernDigit m r i <;> simp at a
  · have a := hi.1 i' gt
    rw [hi'.2] at a
    cases bernDigit m r i' <;> simp at a

public theorem ae_exists_bernStop (m r : ℕ) :
    ∀ᵐ tape ∂fairTape, ∃ i, tape ∈ bernStopSet m r i := by
  rw [ae_iff]
  let digits : BitTape := fun j ↦ bernDigit m r j
  have sub : {tape : BitTape | ¬ ∃ i, tape ∈ bernStopSet m r i} ⊆ {digits} := by
    intro tape never
    simp only [Set.mem_ofPred_eq, not_exists] at never
    have all : ∀ j, tape j = bernDigit m r j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_contra differ
        apply never j
        refine ⟨ih, ?_⟩
        cases h : bernDigit m r j <;> cases t : tape j <;> simp_all
    exact funext all
  have point (t : ℕ) : fairTape {digits} ≤ ((2 : ℝ≥0∞)⁻¹) ^ t := by
    rw [← fairTape_prefixCylinder digits t]
    exact measure_mono fun tape h ↦ by simp only [Set.mem_singleton_iff] at h; subst h; intro _ _; rfl
  have limit : Tendsto (fun t : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ t) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr (by norm_num)
  exact le_antisymm ((measure_mono sub).trans (ge_of_tendsto' limit point)) (by simp)

#print axioms bernTerm_hasSum
#print axioms bernDigits_tsum
#print axioms bernCost_tsum
#print axioms fairTape_bernStopSet
#print axioms bernStopSet_disjoint
#print axioms ae_exists_bernStop

end UDG.Spec
