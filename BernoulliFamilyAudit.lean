module

public import BernoulliSamplerAudit
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import RandomCostRules

namespace UDG.Spec

open UDG.Ram MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

public theorem measurable_shiftTape (t : ℕ) : Measurable (shiftTape t) :=
  (measurePreserving_shiftTape t).measurable

public theorem shiftTape_shiftTape (a c : ℕ) (tape : BitTape) :
    shiftTape a (shiftTape c tape) = shiftTape (c + a) tape := by
  funext j
  simp only [shiftTape, Nat.add_assoc]

public theorem shiftTape_zero (tape : BitTape) : shiftTape 0 tape = tape := by
  funext j
  simp [shiftTape]

public theorem prefixCylinder_eq_preimage (reference : BitTape) (t : ℕ) :
    prefixCylinder reference t = tapePrefix t ⁻¹' {fun j : Fin t ↦ reference j} := by
  ext tape
  simp only [prefixCylinder, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, tapePrefix,
    funext_iff, Fin.forall_iff]

public theorem fairTape_univ : fairTape (Set.univ : Set BitTape) = 1 := by
  have h := fairTape_prefixCylinder (fun _ ↦ false) 0
  have univ : prefixCylinder (fun _ ↦ false) 0 = Set.univ := by
    ext tape
    simp [prefixCylinder]
  rw [univ] at h
  simpa using h

public theorem fairTape_prefix_inter_shift (t : ℕ) {A : Set (Fin t → Bool)} (hA : MeasurableSet A)
    {B : Set BitTape} (hB : MeasurableSet B) :
    fairTape (tapePrefix t ⁻¹' A ∩ shiftTape t ⁻¹' B) = fairTape (tapePrefix t ⁻¹' A) * fairTape B := by
  rw [(indepFun_tapePrefix_shiftTape t).measure_inter_preimage_eq_mul _ _ hA hB,
    (measurePreserving_shiftTape t).measure_preimage hB.nullMeasurableSet]

public theorem bernStopSet_eq_preimage (m r i : ℕ) :
    bernStopSet m r i = tapePrefix (i + 1) ⁻¹'
      {fun j : Fin (i + 1) ↦ if (j : ℕ) < i then bernDigit m r j else !bernDigit m r i} := by
  rw [bernStopSet_eq_cylinder, prefixCylinder_eq_preimage]

public theorem fairTape_bernStop_inter_shift (m r i : ℕ) {B : Set BitTape} (hB : MeasurableSet B) :
    fairTape (bernStopSet m r i ∩ shiftTape (i + 1) ⁻¹' B) = ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) * fairTape B := by
  rw [← fairTape_bernStopSet m r i, bernStopSet_eq_preimage]
  exact fairTape_prefix_inter_shift (i + 1) (measurableSet_singleton _) hB

public theorem tsum_half_pow_succ : ∑' i : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) = 1 := by
  simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
    inv_inv]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

@[expose] public noncomputable def bernProb (m r : ℕ) (b : Bool) : ℝ≥0∞ :=
  ∑' i, if bernDigit m r i = b then ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) else 0

public theorem bernProb_true {m r : ℕ} (pos : 0 < m) (le : r ≤ m) :
    bernProb m r true = ENNReal.ofReal ((r : ℝ) / m) := by
  rw [← bernDigits_tsum pos le]
  simp [bernProb]

public theorem bernProb_add (m r : ℕ) : bernProb m r true + bernProb m r false = 1 := by
  rw [bernProb, bernProb, ← ENNReal.tsum_add, ← tsum_half_pow_succ]
  congr 1
  funext i
  cases bernDigit m r i <;> simp

public theorem bernProb_false {m r : ℕ} (pos : 0 < m) (le : r ≤ m) :
    bernProb m r false = ENNReal.ofReal (1 - (r : ℝ) / m) := by
  have sum := bernProb_add m r
  have fin : bernProb m r true ≠ ⊤ := by rw [bernProb_true pos le]; exact ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← bernProb_true pos le, ← sum,
    ENNReal.add_sub_cancel_left fin]

@[expose] public def bernEvent (m r : ℕ) : List Bool → Set BitTape
  | [] => Set.univ
  | b :: bs => ⋃ i, (bernStopSet m r i ∩ {_tape | bernDigit m r i = b}) ∩
      shiftTape (i + 1) ⁻¹' bernEvent m r bs

public theorem measurableSet_bernEvent (m r : ℕ) : ∀ bs, MeasurableSet (bernEvent m r bs)
  | [] => MeasurableSet.univ
  | _ :: bs => MeasurableSet.iUnion fun i ↦
      ((measurableSet_bernStopSet m r i).inter (MeasurableSet.const _)).inter
        (measurable_shiftTape (i + 1) (measurableSet_bernEvent m r bs))

public theorem fairTape_bernEvent (m r : ℕ) :
    ∀ bs : List Bool, fairTape (bernEvent m r bs) = (bs.map (bernProb m r)).prod
  | [] => by simpa [bernEvent] using fairTape_univ
  | b :: bs => by
    have pieceMeas (i : ℕ) : MeasurableSet ((bernStopSet m r i ∩ {_tape : BitTape | bernDigit m r i = b}) ∩
        shiftTape (i + 1) ⁻¹' bernEvent m r bs) :=
      ((measurableSet_bernStopSet m r i).inter (MeasurableSet.const _)).inter
        (measurable_shiftTape (i + 1) (measurableSet_bernEvent m r bs))
    have disjoint : Pairwise (Function.onFun Disjoint fun i ↦
        (bernStopSet m r i ∩ {_tape : BitTape | bernDigit m r i = b}) ∩
          shiftTape (i + 1) ⁻¹' bernEvent m r bs) := by
      intro i j ne
      exact ((bernStopSet_disjoint m r ne).mono Set.inter_subset_left Set.inter_subset_left).mono
        Set.inter_subset_left Set.inter_subset_left
    rw [bernEvent, measure_iUnion disjoint pieceMeas, List.map_cons, List.prod_cons,
      ← fairTape_bernEvent m r bs, bernProb, ← ENNReal.tsum_mul_right]
    congr 1
    funext i
    by_cases d : bernDigit m r i = b
    · have eq : bernStopSet m r i ∩ {_tape : BitTape | bernDigit m r i = b} = bernStopSet m r i := by
        ext tape
        simp [d]
      rw [eq, fairTape_bernStop_inter_shift m r i (measurableSet_bernEvent m r bs)]
      simp [d]
    · simp [d]

public theorem ae_exists_bernEvent (m r : ℕ) :
    ∀ n, ∀ᵐ tape ∂fairTape, ∃ bs : List Bool, bs.length = n ∧ tape ∈ bernEvent m r bs
  | 0 => Eventually.of_forall fun _ ↦ ⟨[], rfl, Set.mem_univ _⟩
  | n + 1 => by
    have shifted (i : ℕ) : ∀ᵐ tape ∂fairTape, ∃ bs : List Bool, bs.length = n ∧
        shiftTape (i + 1) tape ∈ bernEvent m r bs := by
      have hs := measurePreserving_shiftTape (i + 1)
      apply ae_of_ae_map (μ := fairTape)
        (p := fun tape ↦ ∃ bs : List Bool, bs.length = n ∧ tape ∈ bernEvent m r bs)
        hs.measurable.aemeasurable
      rw [hs.map_eq]
      exact ae_exists_bernEvent m r n
    filter_upwards [ae_exists_bernStop m r, ae_all_iff.mpr shifted] with tape ⟨i, hi⟩ all
    obtain ⟨bs, len, mem⟩ := all i
    exact ⟨bernDigit m r i :: bs, by simp [len], Set.mem_iUnion.mpr ⟨i, ⟨hi, rfl⟩, mem⟩⟩

@[expose] public noncomputable def bernFamilyCost (m r extra last : ℕ) : ℕ → BitTape → ℝ≥0∞
  | 0, _ => last
  | n + 1, tape => ∑' i, (bernStopSet m r i).indicator
      (fun t ↦ ((10 * i + 12 + extra : ℕ) : ℝ≥0∞) + bernFamilyCost m r extra last n (shiftTape (i + 1) t)) tape

public theorem measurable_bernFamilyCost (m r extra last : ℕ) :
    ∀ n, Measurable (bernFamilyCost m r extra last n)
  | 0 => measurable_const
  | n + 1 => Measurable.tsum fun i ↦
      (measurable_const.add ((measurable_bernFamilyCost m r extra last n).comp
        (measurable_shiftTape (i + 1)))).indicator (measurableSet_bernStopSet m r i)

public theorem bernFamilyCost_succ_of_mem {m r extra last n i : ℕ} {tape : BitTape}
    (hi : tape ∈ bernStopSet m r i) :
    bernFamilyCost m r extra last (n + 1) tape =
      ((10 * i + 12 + extra : ℕ) : ℝ≥0∞) + bernFamilyCost m r extra last n (shiftTape (i + 1) tape) := by
  rw [bernFamilyCost, tsum_eq_single i, Set.indicator_of_mem hi]
  intro j ne
  apply Set.indicator_of_notMem
  intro hj
  exact Set.disjoint_left.mp (bernStopSet_disjoint m r ne) hj hi

public theorem lintegral_bernFamilyCost (m r extra last : ℕ) :
    ∀ n, ∫⁻ tape, bernFamilyCost m r extra last n tape ∂fairTape = (22 + extra) * n + last
  | 0 => by simp [bernFamilyCost, fairTape_univ]
  | n + 1 => by
    have ih := lintegral_bernFamilyCost m r extra last n
    have hg := measurable_bernFamilyCost m r extra last n
    have piece (i : ℕ) :
        ∫⁻ tape, (bernStopSet m r i).indicator (fun t ↦ ((10 * i + 12 + extra : ℕ) : ℝ≥0∞) +
          bernFamilyCost m r extra last n (shiftTape (i + 1) t)) tape ∂fairTape =
        ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) * ((10 * i + 12 : ℕ) : ℝ≥0∞) +
          ((2 : ℝ≥0∞)⁻¹) ^ (i + 1) * (extra + ∫⁻ tape, bernFamilyCost m r extra last n tape ∂fairTape) := by
      rw [lintegral_indicator (measurableSet_bernStopSet m r i),
        lintegral_add_left measurable_const, setLIntegral_const]
      have shiftInt := lintegral_shiftTape_on_prefix (i + 1)
        (measurableSet_singleton (fun j : Fin (i + 1) ↦
          if (j : ℕ) < i then bernDigit m r j else !bernDigit m r i)) hg
      rw [← bernStopSet_eq_preimage] at shiftInt
      rw [shiftInt, fairTape_bernStopSet, Nat.cast_add]
      ring
    simp only [bernFamilyCost]
    rw [lintegral_tsum fun i ↦ ((show Measurable (fun t ↦ ((10 * i + 12 + extra : ℕ) : ℝ≥0∞) +
        bernFamilyCost m r extra last n (shiftTape (i + 1) t)) from
        measurable_const.add (hg.comp (measurable_shiftTape (i + 1)))).indicator
        (measurableSet_bernStopSet m r i)).aemeasurable]
    simp_rw [piece]
    rw [ENNReal.tsum_add, bernCost_tsum, ENNReal.tsum_mul_right, tsum_half_pow_succ, one_mul, ih]
    push_cast
    ring

#print axioms fairTape_prefix_inter_shift
#print axioms bernProb_true
#print axioms bernProb_false
#print axioms fairTape_bernEvent
#print axioms ae_exists_bernEvent
#print axioms bernFamilyCost_succ_of_mem
#print axioms lintegral_bernFamilyCost

end UDG.Spec
