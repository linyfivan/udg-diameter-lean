module

public import TapeAudit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace ImproveAudit

open UDG.Spec UDG.Ram MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable def bitsEquiv (b : ℕ) : (Fin b → Bool) ≃ Fin (2 ^ b) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

@[expose] public noncomputable def blockVal (b : ℕ) (tape : BitTape) : ℕ :=
  (bitsEquiv b (tapePrefix b tape)).val

public theorem blockVal_lt (b : ℕ) (tape : BitTape) : blockVal b tape < 2 ^ b :=
  (bitsEquiv b (tapePrefix b tape)).isLt

@[expose] public def rejSet (M b : ℕ) : ℕ → Set BitTape
  | 0 => Set.univ
  | k + 1 => {tape | M ≤ blockVal b tape} ∩ shiftTape b ⁻¹' rejSet M b k

@[expose] public def hitSet (M b v : ℕ) : ℕ → Set BitTape
  | 0 => {tape | blockVal b tape = v}
  | k + 1 => {tape | M ≤ blockVal b tape} ∩ shiftTape b ⁻¹' hitSet M b v k

private theorem shiftTape_shiftTape (s t : ℕ) (tape : BitTape) :
    shiftTape s (shiftTape t tape) = shiftTape (t + s) tape := by
  funext i; simp [shiftTape, Nat.add_assoc]

private theorem shiftTape_zero (tape : BitTape) : shiftTape 0 tape = tape := by
  funext i; simp [shiftTape]

public theorem mem_rejSet_iff (M b : ℕ) :
    ∀ (k : ℕ) (tape : BitTape),
      tape ∈ rejSet M b k ↔ ∀ i < k, M ≤ blockVal b (shiftTape (i * b) tape)
  | 0, tape => by simp [rejSet]
  | k + 1, tape => by
    simp only [rejSet, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
      mem_rejSet_iff M b k]
    constructor
    · rintro ⟨h0, hs⟩ i hi
      rcases i with _ | i
      · simpa [shiftTape_zero] using h0
      · have := hs i (by omega)
        rwa [shiftTape_shiftTape, show b + i * b = (i + 1) * b by ring] at this
    · intro h
      refine ⟨by simpa [shiftTape_zero] using h 0 (by omega), fun i hi => ?_⟩
      have := h (i + 1) (by omega)
      rwa [shiftTape_shiftTape, show b + i * b = (i + 1) * b by ring]

public theorem mem_hitSet_iff (M b v : ℕ) :
    ∀ (k : ℕ) (tape : BitTape),
      tape ∈ hitSet M b v k ↔
        (∀ i < k, M ≤ blockVal b (shiftTape (i * b) tape)) ∧ blockVal b (shiftTape (k * b) tape) = v
  | 0, tape => by simp [hitSet, shiftTape_zero]
  | k + 1, tape => by
    simp only [hitSet, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage,
      mem_hitSet_iff M b v k, shiftTape_shiftTape, show b + k * b = (k + 1) * b by ring]
    constructor
    · rintro ⟨h0, hs, hv⟩
      refine ⟨fun i hi => ?_, hv⟩
      rcases i with _ | i
      · simpa [shiftTape_zero] using h0
      · have := hs i (by omega)
        rwa [show b + i * b = (i + 1) * b by ring] at this
    · rintro ⟨h, hv⟩
      refine ⟨by simpa [shiftTape_zero] using h 0 (by omega), fun i hi => ?_, hv⟩
      have := h (i + 1) (by omega)
      rwa [show b + i * b = (i + 1) * b by ring]

public instance isProbabilityMeasure_fairTape' : IsProbabilityMeasure fairTape := by
  constructor
  have h := fairTape_prefixCylinder (fun _ => false) 0
  have e : prefixCylinder (fun _ => false) 0 = Set.univ := by ext tape; simp [prefixCylinder]
  rw [e] at h
  simpa using h

private theorem measurable_tapePrefix (b : ℕ) : Measurable (tapePrefix b) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply _

private theorem measurable_shiftTape (t : ℕ) : Measurable (shiftTape t) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply _

private theorem measurableSet_prefix (b : ℕ) (T : Set (Fin b → Bool)) :
    MeasurableSet (tapePrefix b ⁻¹' T) :=
  measurable_tapePrefix b (Set.toFinite T).measurableSet

private theorem acceptSet_eq (M b : ℕ) :
    {tape : BitTape | M ≤ blockVal b tape} =
      tapePrefix b ⁻¹' {w | M ≤ (bitsEquiv b w).val} := rfl

public theorem measurableSet_rejSet (M b : ℕ) : ∀ k, MeasurableSet (rejSet M b k)
  | 0 => MeasurableSet.univ
  | k + 1 => by
    rw [rejSet, acceptSet_eq]
    exact (measurableSet_prefix b _).inter (measurable_shiftTape b (measurableSet_rejSet M b k))

public theorem measurableSet_hitSet (M b v : ℕ) : ∀ k, MeasurableSet (hitSet M b v k)
  | 0 => measurableSet_prefix b {w | (bitsEquiv b w).val = v}
  | k + 1 => by
    rw [hitSet, acceptSet_eq]
    exact (measurableSet_prefix b _).inter (measurable_shiftTape b (measurableSet_hitSet M b v k))

private theorem fairTape_prefix_eq (b : ℕ) (w : Fin b → Bool) :
    fairTape (tapePrefix b ⁻¹' {w}) = ((2 : ℝ≥0∞)⁻¹) ^ b := by
  have : tapePrefix b ⁻¹' {w} = prefixCylinder (fun j => if h : j < b then w ⟨j, h⟩ else false) b := by
    ext tape
    simp only [Set.mem_preimage, Set.mem_singleton_iff, prefixCylinder, Set.mem_setOf_eq]
    constructor
    · rintro rfl i hi; simp [tapePrefix, hi]
    · intro h; funext i; have := h i i.isLt; simpa [tapePrefix, i.isLt] using this
  rw [this, fairTape_prefixCylinder]

private theorem fairTape_prefix_finset (b : ℕ) (T : Finset (Fin b → Bool)) :
    fairTape (tapePrefix b ⁻¹' ↑T) = T.card * ((2 : ℝ≥0∞)⁻¹) ^ b := by
  have e : tapePrefix b ⁻¹' ↑T = ⋃ w ∈ T, tapePrefix b ⁻¹' {w} := by
    ext tape; simp
  rw [e, measure_biUnion_finset]
  · simp [fairTape_prefix_eq]
  · intro w _ w' _ hne
    exact Disjoint.preimage _ (Set.disjoint_singleton.mpr hne)
  · intro w _; exact measurableSet_prefix b _

private theorem card_filter_le_val (N M : ℕ) :
    (Finset.univ.filter (fun x : Fin N => M ≤ x.val)).card = N - M := by
  have e : (Finset.univ.filter (fun x : Fin N => M ≤ x.val)).map Fin.valEmbedding = Finset.Ico M N := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨n, h2⟩, h1, rfl⟩
  rw [← Finset.card_map, e, Nat.card_Ico]

public theorem fairTape_accept_compl (M b : ℕ) :
    fairTape {tape : BitTape | M ≤ blockVal b tape} = ((2 ^ b - M : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ b := by
  rw [acceptSet_eq]
  have : {w : Fin b → Bool | M ≤ (bitsEquiv b w).val} =
      ↑(Finset.univ.filter (fun w : Fin b → Bool => M ≤ (bitsEquiv b w).val)) := by
    ext w; simp
  rw [this, fairTape_prefix_finset]
  congr 2
  rw [← card_filter_le_val (2 ^ b) M, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((bitsEquiv b).subtypeEquiv fun w => Iff.rfl)

public theorem fairTape_blockVal_eq (b v : ℕ) (hv : v < 2 ^ b) :
    fairTape {tape : BitTape | blockVal b tape = v} = ((2 : ℝ≥0∞)⁻¹) ^ b := by
  have : {tape : BitTape | blockVal b tape = v} = tapePrefix b ⁻¹' {(bitsEquiv b).symm ⟨v, hv⟩} := by
    ext tape
    simp only [blockVal, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
      Equiv.eq_symm_apply]
    constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  rw [this, fairTape_prefix_eq]

private theorem fairTape_accept_inter (M b : ℕ) {S : Set BitTape} (hS : MeasurableSet S) :
    fairTape ({tape | M ≤ blockVal b tape} ∩ shiftTape b ⁻¹' S) =
      fairTape {tape : BitTape | M ≤ blockVal b tape} * fairTape S := by
  rw [acceptSet_eq, (indepFun_tapePrefix_shiftTape b).measure_inter_preimage_eq_mul _ _
    (Set.toFinite _).measurableSet hS,
    (measurePreserving_shiftTape b).measure_preimage hS.nullMeasurableSet]

@[expose] public noncomputable def rejProb (M b : ℕ) : ℝ≥0∞ :=
  ((2 ^ b - M : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ b

public theorem fairTape_rejSet (M b : ℕ) : ∀ k, fairTape (rejSet M b k) = rejProb M b ^ k
  | 0 => by simp [rejSet]
  | k + 1 => by
    rw [rejSet, fairTape_accept_inter M b (measurableSet_rejSet M b k), fairTape_rejSet M b k,
      fairTape_accept_compl, pow_succ, rejProb, mul_comm]

public theorem fairTape_hitSet (M b v : ℕ) (hv : v < 2 ^ b) :
    ∀ k, fairTape (hitSet M b v k) = rejProb M b ^ k * ((2 : ℝ≥0∞)⁻¹) ^ b
  | 0 => by simp [hitSet, fairTape_blockVal_eq b v hv]
  | k + 1 => by
    rw [hitSet, fairTape_accept_inter M b (measurableSet_hitSet M b v k), fairTape_hitSet M b v hv k,
      fairTape_accept_compl, pow_succ, rejProb]
    ring

private theorem one_sub_rejProb (M b : ℕ) (hM : M ≤ 2 ^ b) :
    1 - rejProb M b = (M : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ b := by
  unfold rejProb
  have h2 : ((2 : ℝ≥0∞)⁻¹) ^ b * (2 ^ b : ℕ) = 1 := by
    push_cast
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hfin : ((2 : ℝ≥0∞)⁻¹) ^ b ≠ ⊤ := by simp
  rw [ENNReal.sub_eq_of_eq_add]
  · exact ENNReal.mul_ne_top (by simp) hfin
  · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hM, mul_comm]; exact h2.symm

private theorem rejProb_lt_one (M b : ℕ) (hM0 : 0 < M) (hM : M ≤ 2 ^ b) : rejProb M b < 1 := by
  have h := one_sub_rejProb M b hM
  have hpos : 0 < (M : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ b := by
    apply ENNReal.mul_pos (by exact_mod_cast hM0.ne') (by simp)
  rw [← h] at hpos
  exact tsub_pos_iff_lt.mp hpos

public theorem tsum_fairTape_hitSet (M b v : ℕ) (hv : v < M) (hM : M ≤ 2 ^ b) :
    ∑' k, fairTape (hitSet M b v k) = (M : ℝ≥0∞)⁻¹ := by
  simp_rw [fairTape_hitSet M b v (hv.trans_le hM)]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_sub_rejProb M b hM,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

public theorem fairTape_iInter_rejSet (M b : ℕ) (hM0 : 0 < M) (hM : M ≤ 2 ^ b) :
    fairTape (⋂ k, rejSet M b k) = 0 := by
  have hq := rejProb_lt_one M b hM0 hM
  have hlim : Filter.Tendsto (fun k => rejProb M b ^ k) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_iff.mpr hq
  refine le_antisymm (ge_of_tendsto' hlim fun k => ?_) bot_le
  rw [← fairTape_rejSet M b k]
  exact measure_mono (Set.iInter_subset _ k)

@[expose] public noncomputable def trials (M b : ℕ) (tape : BitTape) : ℝ≥0∞ :=
  1 + ∑' k, (rejSet M b (k + 1)).indicator 1 tape

public theorem trials_eq_of_mem_hitSet {M b v K : ℕ} (hv : v < M) {tape : BitTape}
    (h : tape ∈ hitSet M b v K) : trials M b tape = K + 1 := by
  rw [mem_hitSet_iff] at h
  have hk : ∀ k, tape ∈ rejSet M b (k + 1) ↔ k < K := by
    intro k
    rw [mem_rejSet_iff]
    constructor
    · intro hr
      by_contra hK
      have := hr K (by omega)
      rw [h.2] at this
      omega
    · intro hkK i hi; exact h.1 i (by omega)
  unfold trials
  rw [tsum_eq_sum (s := Finset.range K)]
  · rw [Finset.sum_congr rfl fun k hk' => by
      rw [Set.indicator_of_mem ((hk k).mpr (Finset.mem_range.mp hk'))]]
    simp [add_comm]
  · intro k hk'
    rw [Set.indicator_of_notMem fun hm => hk' (Finset.mem_range.mpr ((hk k).mp hm))]

public theorem lintegral_trials_eq (M b : ℕ) (hM : M ≤ 2 ^ b) :
    ∫⁻ tape, trials M b tape ∂fairTape = (2 : ℝ≥0∞) ^ b / M := by
  unfold trials
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum fun k => (measurable_one.indicator (measurableSet_rejSet M b (k + 1))).aemeasurable]
  rw [tsum_congr fun k => lintegral_indicator_one (measurableSet_rejSet M b (k + 1))]
  simp_rw [fairTape_rejSet]
  have hgeom : 1 + ∑' k, rejProb M b ^ (k + 1) = ∑' k, rejProb M b ^ k := by
    conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable, pow_zero]
  rw [hgeom, ENNReal.tsum_geometric, one_sub_rejProb M b hM,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), ← ENNReal.inv_pow, inv_inv, div_eq_mul_inv,
    mul_comm]

public theorem lintegral_trials_le_two (M : ℕ) (hM0 : 0 < M) :
    ∫⁻ tape, trials M (Nat.clog 2 M) tape ∂fairTape ≤ 2 := by
  have hle : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by norm_num) M
  rw [lintegral_trials_eq M _ hle]
  have h2M : 2 ^ Nat.clog 2 M ≤ 2 * M := by
    rcases Nat.lt_or_ge 1 M with h1 | h1
    · have := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
      have hc : 0 < Nat.clog 2 M := Nat.clog_pos (by norm_num) h1
      calc 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M).pred := by
            rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
        _ ≤ 2 * M := by omega
    · have : M = 1 := by omega
      subst this; simp
  rw [ENNReal.div_le_iff (by exact_mod_cast hM0.ne') (by simp)]
  exact_mod_cast h2M

#print axioms tsum_fairTape_hitSet
#print axioms fairTape_iInter_rejSet
#print axioms trials_eq_of_mem_hitSet
#print axioms lintegral_trials_eq
#print axioms lintegral_trials_le_two

end ImproveAudit
