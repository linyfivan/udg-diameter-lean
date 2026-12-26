module

public import Imp10UniformSampleAudit
public import Imp10SampleAudit

namespace ImproveAudit

open UDG.Spec UDG.Ram MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable def blockAt (b j : ℕ) (tape : BitTape) : ℕ :=
  blockVal b (shiftTape (j * b) tape)

open scoped Classical in

@[expose] public noncomputable def drawUniform (M b : ℕ) (tape : BitTape) : Option (Fin M × ℕ) :=
  if h : ∃ j, blockAt b j tape < M then
    some (⟨blockAt b (Nat.find h) tape, Nat.find_spec h⟩, (Nat.find h + 1) * b)
  else none

private theorem shiftTape_shiftTape' (s t : ℕ) (tape : BitTape) :
    shiftTape s (shiftTape t tape) = shiftTape (t + s) tape := by
  funext i; simp [shiftTape, Nat.add_assoc]

private theorem shiftTape_zero' (tape : BitTape) : shiftTape 0 tape = tape := by
  funext i; simp [shiftTape]

public theorem drawUniform_eq_some_iff {M b : ℕ} (v : Fin M) (k : ℕ) (tape : BitTape) :
    drawUniform M b tape = some (v, k) ↔ ∃ j, tape ∈ hitSet M b v j ∧ (j + 1) * b = k := by
  unfold drawUniform
  split_ifs with h
  · simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨hv, hk⟩
      refine ⟨Nat.find h, (mem_hitSet_iff M b v _ tape).mpr ⟨fun i hi => ?_, ?_⟩, hk⟩
      · exact not_lt.mp (Nat.find_min h hi)
      · rw [← hv]; rfl
    · rintro ⟨j, hj, hk⟩
      rw [mem_hitSet_iff] at hj
      have hfind : Nat.find h = j := by
        rw [Nat.find_eq_iff]
        refine ⟨?_, fun i hi => not_lt.mpr (hj.1 i hi)⟩
        change blockVal b (shiftTape (j * b) tape) < M
        rw [hj.2]; exact v.isLt
      subst hfind
      exact ⟨Fin.ext hj.2, hk⟩
  · simp only [false_iff, not_exists, not_and]
    intro j hj _
    rw [mem_hitSet_iff] at hj
    exact h ⟨j, by change blockVal b _ < M; rw [hj.2]; exact v.isLt⟩

public theorem drawUniform_eq_none_iff {M b : ℕ} (tape : BitTape) :
    drawUniform M b tape = none ↔ ∀ j, M ≤ blockAt b j tape := by
  unfold drawUniform
  split_ifs with h
  · simp only [false_iff, not_forall, not_le]
    exact h
  · simp only [true_iff]
    intro j
    exact not_lt.mp fun hj => h ⟨j, hj⟩

public theorem drawUniform_preimage_none (M b : ℕ) :
    drawUniform M b ⁻¹' {none} = ⋂ j, rejSet M b j := by
  ext tape
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, drawUniform_eq_none_iff,
    mem_rejSet_iff]
  constructor
  · intro h j i _; exact h i
  · intro h j; exact h (j + 1) j (Nat.lt_succ_self j)

public theorem measurableSet_drawUniform_preimage (M b : ℕ) (S : Set (Option (Fin M × ℕ))) :
    MeasurableSet (drawUniform M b ⁻¹' S) := by
  have hpt : ∀ p, MeasurableSet (drawUniform M b ⁻¹' {p}) := by
    rintro (_ | ⟨v, k⟩)
    · rw [drawUniform_preimage_none]
      exact MeasurableSet.iInter fun j => measurableSet_rejSet M b j
    · have : drawUniform M b ⁻¹' {some (v, k)} = ⋃ j, hitSet M b v j ∩ {_t | (j + 1) * b = k} := by
        ext tape
        simp only [Set.mem_preimage, Set.mem_singleton_iff, drawUniform_eq_some_iff, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_setOf_eq]
      rw [this]
      exact MeasurableSet.iUnion fun j => (measurableSet_hitSet M b v j).inter (MeasurableSet.const _)
  rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable S) fun p _ => hpt p

public theorem ae_drawUniform_isSome {M b : ℕ} (hM : 0 < M) (hMb : M ≤ 2 ^ b) :
    ∀ᵐ tape ∂fairTape, (drawUniform M b tape).isSome := by
  rw [ae_iff]
  have : {tape | ¬ (drawUniform M b tape).isSome = true} = drawUniform M b ⁻¹' {none} := by
    ext tape; simp
  rw [this, drawUniform_preimage_none]
  exact fairTape_iInter_rejSet M b hM hMb

@[expose] public noncomputable def drawEval (M b : ℕ) (G : Fin M → BitTape → ℝ≥0∞) (tape : BitTape) :
    ℝ≥0∞ :=
  (drawUniform M b tape).elim 0 fun p => G p.1 (shiftTape p.2 tape)

private noncomputable def drawTerm {M : ℕ} (b : ℕ) (G : Fin M → BitTape → ℝ≥0∞) (j : ℕ)
    (tape : BitTape) : ℝ≥0∞ :=
  if h : blockAt b j tape < M then G ⟨_, h⟩ (shiftTape ((j + 1) * b) tape) else 0

private theorem drawTerm_succ {M : ℕ} (b : ℕ) (G : Fin M → BitTape → ℝ≥0∞) (j : ℕ) (tape : BitTape) :
    drawTerm b G (j + 1) tape = drawTerm b G j (shiftTape b tape) := by
  have e1 : shiftTape (j * b) (shiftTape b tape) = shiftTape ((j + 1) * b) tape := by
    rw [shiftTape_shiftTape']; congr 1; ring
  have e2 : shiftTape ((j + 1) * b) (shiftTape b tape) = shiftTape ((j + 1 + 1) * b) tape := by
    rw [shiftTape_shiftTape']; congr 1; ring
  unfold drawTerm blockAt
  rw [e1, e2]

private theorem drawEval_eq_tsum {M : ℕ} (b : ℕ) (G : Fin M → BitTape → ℝ≥0∞) (tape : BitTape) :
    drawEval M b G tape = ∑' j, (rejSet M b j).indicator (drawTerm b G j) tape := by
  unfold drawEval
  cases hd : drawUniform M b tape with
  | none =>
    rw [drawUniform_eq_none_iff] at hd
    symm
    refine ENNReal.tsum_eq_zero.mpr fun j => ?_
    by_cases hj : tape ∈ rejSet M b j
    · rw [Set.indicator_of_mem hj]
      unfold drawTerm
      rw [dif_neg (not_lt.mpr (hd j))]
    · exact Set.indicator_of_notMem hj _
  | some p =>
    obtain ⟨v, k⟩ := p
    obtain ⟨j, hj, hk⟩ := (drawUniform_eq_some_iff v k tape).mp hd
    rw [mem_hitSet_iff] at hj
    have hjv : blockAt b j tape < M := by
      change blockVal b _ < M; rw [hj.2]; exact v.isLt
    rw [tsum_eq_single j]
    · have hmem : tape ∈ rejSet M b j := (mem_rejSet_iff M b j tape).mpr hj.1
      rw [Set.indicator_of_mem hmem]
      unfold drawTerm
      rw [dif_pos hjv, hk]
      simp only [Option.elim]
      congr 1
      exact Fin.ext hj.2.symm
    · intro i hi
      rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
      · by_cases hm : tape ∈ rejSet M b i
        · rw [Set.indicator_of_mem hm]
          unfold drawTerm
          rw [dif_neg (show ¬ blockAt b i tape < M from not_lt.mpr (hj.1 i hlt))]
        · exact Set.indicator_of_notMem hm _
      · have hm : tape ∉ rejSet M b i := by
          rw [mem_rejSet_iff]
          intro hall
          have := hall j hgt
          exact absurd hjv (not_lt.mpr this)
        exact Set.indicator_of_notMem hm _

private theorem measurable_tapePrefix' (n : ℕ) : Measurable (tapePrefix n) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private theorem measurable_shiftTape' (t : ℕ) : Measurable (shiftTape t) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

private theorem measurableSet_blockVal_eq (b v : ℕ) :
    MeasurableSet {tape : BitTape | blockVal b tape = v} :=
  measurable_tapePrefix' b (Set.toFinite {w : Fin b → Bool | (bitsEquiv b w).val = v}).measurableSet

private theorem drawTerm_zero_eq_sum {M : ℕ} (b : ℕ) (G : Fin M → BitTape → ℝ≥0∞) (tape : BitTape) :
    drawTerm b G 0 tape =
      ∑ v : Fin M, {t : BitTape | blockVal b t = v}.indicator 1 tape * G v (shiftTape b tape) := by
  unfold drawTerm blockAt
  simp only [zero_mul, shiftTape_zero', zero_add, one_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨blockVal b tape, h⟩]
    · rw [Set.indicator_of_mem (by simp), Pi.one_apply, one_mul]
    · intro v _ hv
      rw [Set.indicator_of_notMem, zero_mul]
      intro hm
      exact hv (Fin.ext hm.symm)
    · intro hn; exact absurd (Finset.mem_univ _) hn
  · symm
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [Set.indicator_of_notMem, zero_mul]
    intro hm
    exact h (by rw [show blockVal b tape = v from hm]; exact v.isLt)

private theorem measurable_drawTerm {M : ℕ} (b : ℕ) {G : Fin M → BitTape → ℝ≥0∞}
    (hG : ∀ v, Measurable (G v)) : ∀ j, Measurable (drawTerm b G j)
  | 0 => by
    have : drawTerm b G 0 = fun tape =>
        ∑ v : Fin M, {t : BitTape | blockVal b t = v}.indicator 1 tape * G v (shiftTape b tape) :=
      funext (drawTerm_zero_eq_sum b G)
    rw [this]
    exact Finset.measurable_sum _ fun v _ =>
      (measurable_one.indicator (measurableSet_blockVal_eq b v)).mul
        ((hG v).comp (measurable_shiftTape' b))
  | j + 1 => by
    have : drawTerm b G (j + 1) = drawTerm b G j ∘ shiftTape b := funext (drawTerm_succ b G j)
    rw [this]
    exact (measurable_drawTerm b hG j).comp (measurable_shiftTape' b)

public theorem measurable_drawEval {M : ℕ} (b : ℕ) {G : Fin M → BitTape → ℝ≥0∞}
    (hG : ∀ v, Measurable (G v)) : Measurable (drawEval M b G) := by
  have : drawEval M b G = fun tape => ∑' j, (rejSet M b j).indicator (drawTerm b G j) tape :=
    funext (drawEval_eq_tsum b G)
  rw [this]
  exact Measurable.ennreal_tsum fun j => (measurable_drawTerm b hG j).indicator (measurableSet_rejSet M b j)

private theorem lintegral_prefix_mul_shift (n : ℕ) (A : Set (Fin n → Bool)) {g : BitTape → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ t, (tapePrefix n ⁻¹' A).indicator 1 t * g (shiftTape n t) ∂fairTape =
      fairTape (tapePrefix n ⁻¹' A) * ∫⁻ t, g t ∂fairTape := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hf : Measurable (A.indicator (1 : (Fin n → Bool) → ℝ≥0∞) ∘ tapePrefix n) :=
    (measurable_one.indicator hA).comp (measurable_tapePrefix' n)
  have hind : IndepFun (A.indicator (1 : (Fin n → Bool) → ℝ≥0∞) ∘ tapePrefix n) (g ∘ shiftTape n)
      fairTape :=
    (indepFun_tapePrefix_shiftTape n).comp (measurable_one.indicator hA) hg
  have e : ∀ t, (tapePrefix n ⁻¹' A).indicator 1 t * g (shiftTape n t) =
      ((A.indicator (1 : (Fin n → Bool) → ℝ≥0∞) ∘ tapePrefix n) * (g ∘ shiftTape n)) t := by
    intro t
    by_cases h : tapePrefix n t ∈ A
    · simp [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ tapePrefix n ⁻¹' A from h)]
    · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (show t ∉ tapePrefix n ⁻¹' A from h)]
  simp_rw [e]
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf (hg.comp (measurable_shiftTape' n)) hind]
  congr 1
  swap
  · exact (measurePreserving_shiftTape n).lintegral_comp hg
  rw [← lintegral_indicator_one (measurable_tapePrefix' n hA)]
  refine lintegral_congr fun t => ?_
  by_cases h : tapePrefix n t ∈ A
  · simp [Set.indicator_of_mem h, Set.indicator_of_mem (show t ∈ tapePrefix n ⁻¹' A from h)]
  · simp [Set.indicator_of_notMem h, Set.indicator_of_notMem (show t ∉ tapePrefix n ⁻¹' A from h)]

private theorem lintegral_drawTerm_zero {M b : ℕ} (hMb : M ≤ 2 ^ b) {G : Fin M → BitTape → ℝ≥0∞}
    (hG : ∀ v, Measurable (G v)) :
    ∫⁻ t, drawTerm b G 0 t ∂fairTape = ((2 : ℝ≥0∞)⁻¹) ^ b * ∑ v, ∫⁻ t, G v t ∂fairTape := by
  simp_rw [drawTerm_zero_eq_sum b G]
  have hmeas : ∀ v ∈ (Finset.univ : Finset (Fin M)), Measurable (fun t : BitTape =>
      {t : BitTape | blockVal b t = v}.indicator 1 t * G v (shiftTape b t)) := fun v _ =>
    (measurable_one.indicator (measurableSet_blockVal_eq b v)).mul ((hG v).comp (measurable_shiftTape' b))
  rw [lintegral_finsetSum Finset.univ hmeas, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hset : {t : BitTape | blockVal b t = v} =
      tapePrefix b ⁻¹' {w : Fin b → Bool | (bitsEquiv b w).val = v} := rfl
  rw [hset, lintegral_prefix_mul_shift b _ (hG v), ← hset,
    fairTape_blockVal_eq b v (v.isLt.trans_le hMb)]

private theorem lintegral_rejSet_drawTerm {M b : ℕ} (hMb : M ≤ 2 ^ b) {G : Fin M → BitTape → ℝ≥0∞}
    (hG : ∀ v, Measurable (G v)) : ∀ j,
    ∫⁻ t, (rejSet M b j).indicator (drawTerm b G j) t ∂fairTape =
      rejProb M b ^ j * (((2 : ℝ≥0∞)⁻¹) ^ b * ∑ v, ∫⁻ t, G v t ∂fairTape)
  | 0 => by
    simp only [rejSet, Set.indicator_univ, pow_zero, one_mul]
    exact lintegral_drawTerm_zero hMb hG
  | j + 1 => by
    have hset : {t : BitTape | M ≤ blockVal b t} =
        tapePrefix b ⁻¹' {w : Fin b → Bool | M ≤ (bitsEquiv b w).val} := rfl
    have e : ∀ t, (rejSet M b (j + 1)).indicator (drawTerm b G (j + 1)) t =
        (tapePrefix b ⁻¹' {w : Fin b → Bool | M ≤ (bitsEquiv b w).val}).indicator 1 t *
          (rejSet M b j).indicator (drawTerm b G j) (shiftTape b t) := by
      intro t
      rw [← hset]
      by_cases h1 : M ≤ blockVal b t
      · rw [Set.indicator_of_mem (show t ∈ {t : BitTape | M ≤ blockVal b t} from h1), Pi.one_apply,
          one_mul]
        by_cases h2 : shiftTape b t ∈ rejSet M b j
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show t ∈ rejSet M b (j + 1) from ⟨h1, h2⟩)]
          exact drawTerm_succ b G j t
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem
            (show t ∉ rejSet M b (j + 1) from fun h => h2 h.2)]
      · rw [Set.indicator_of_notMem (show t ∉ {t : BitTape | M ≤ blockVal b t} from h1), zero_mul,
          Set.indicator_of_notMem (show t ∉ rejSet M b (j + 1) from fun h => h1 h.1)]
    simp_rw [e]
    rw [lintegral_prefix_mul_shift b _
        ((measurable_drawTerm b hG j).indicator (measurableSet_rejSet M b j)),
      ← hset, fairTape_accept_compl, lintegral_rejSet_drawTerm hMb hG j, pow_succ, rejProb]
    ring

private theorem one_sub_rejProb' (M b : ℕ) (hM : M ≤ 2 ^ b) :
    1 - rejProb M b = (M : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ b := by
  unfold rejProb
  have h2 : ((2 : ℝ≥0∞)⁻¹) ^ b * (2 ^ b : ℕ) = 1 := by
    push_cast
    rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
  have hfin : ((2 : ℝ≥0∞)⁻¹) ^ b ≠ ⊤ := by simp
  rw [ENNReal.sub_eq_of_eq_add]
  · exact ENNReal.mul_ne_top (by simp) hfin
  · rw [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' hM, mul_comm]; exact h2.symm

public theorem lintegral_drawEval {M b : ℕ} (hMb : M ≤ 2 ^ b)
    {G : Fin M → BitTape → ℝ≥0∞} (hG : ∀ v, Measurable (G v)) :
    ∫⁻ t, drawEval M b G t ∂fairTape = (M : ℝ≥0∞)⁻¹ * ∑ v, ∫⁻ t, G v t ∂fairTape := by
  simp_rw [drawEval_eq_tsum b G]
  rw [lintegral_tsum fun j =>
    ((measurable_drawTerm b hG j).indicator (measurableSet_rejSet M b j)).aemeasurable]
  simp_rw [lintegral_rejSet_drawTerm hMb hG]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, one_sub_rejProb' M b hMb, ← mul_assoc,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp)), mul_assoc ((M : ℝ≥0∞)⁻¹),
    ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

@[expose] public noncomputable def drawBits (M b : ℕ) (tape : BitTape) : ℝ≥0∞ :=
  (drawUniform M b tape).elim 0 fun p => (p.2 : ℝ≥0∞)

public theorem lintegral_drawBits {M b : ℕ} (hM : 0 < M) (hMb : M ≤ 2 ^ b) :
    ∫⁻ t, drawBits M b t ∂fairTape = b * ((2 : ℝ≥0∞) ^ b / M) := by
  rw [← lintegral_trials_eq M b hMb, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_drawUniform_isSome hM hMb] with tape hs
  obtain ⟨⟨v, k⟩, hd⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨j, hj, hk⟩ := (drawUniform_eq_some_iff v k tape).mp hd
  rw [drawBits, hd, trials_eq_of_mem_hitSet v.isLt hj, ← hk]
  simp only [Option.elim]
  push_cast
  ring

public theorem measurable_drawBits (M b : ℕ) : Measurable (drawBits M b) :=
  fun U _ => measurableSet_drawUniform_preimage M b
    ((fun o : Option (Fin M × ℕ) => o.elim 0 fun p => (p.2 : ℝ≥0∞)) ⁻¹' U)

#print axioms drawUniform_eq_some_iff
#print axioms measurableSet_drawUniform_preimage
#print axioms ae_drawUniform_isSome
#print axioms measurable_drawEval
#print axioms lintegral_drawEval
#print axioms lintegral_drawBits

@[expose] public noncomputable def driver (M b : ℕ) (next : List (Fin M) → Bool) :
    ℕ → List (Fin M) → BitTape → Option (List (Fin M) × ℕ)
  | 0, h, _ => some (h, 0)
  | n + 1, h, tape =>
    if next h then
      (drawUniform M b tape).bind fun p =>
        (driver M b next n (h ++ [p.1]) (shiftTape p.2 tape)).map fun q => (q.1, p.2 + q.2)
    else some (h, 0)

@[expose] public def truncSeq {M : ℕ} (next : List (Fin M) → Bool) :
    (n : ℕ) → List (Fin M) → (Fin n → Fin M) → List (Fin M)
  | 0, h, _ => h
  | n + 1, h, ω => if next h then truncSeq next n (h ++ [ω 0]) (Fin.tail ω) else h

@[expose] public def truncCount {M : ℕ} (next : List (Fin M) → Bool) :
    (n : ℕ) → List (Fin M) → (Fin n → Fin M) → ℕ
  | 0, _, _ => 0
  | n + 1, h, ω => if next h then truncCount next n (h ++ [ω 0]) (Fin.tail ω) + 1 else 0

public theorem length_truncSeq {M : ℕ} (next : List (Fin M) → Bool) :
    ∀ (n : ℕ) (h : List (Fin M)) (ω : Fin n → Fin M),
      (truncSeq next n h ω).length = h.length + truncCount next n h ω
  | 0, h, ω => by simp [truncSeq, truncCount]
  | n + 1, h, ω => by
    by_cases hn : next h = true
    · simp only [truncSeq, truncCount, hn, ite_true]
      rw [length_truncSeq next n]
      simp only [List.length_append, List.length_singleton]
      omega
    · simp [truncSeq, truncCount, hn]

public theorem truncCount_le {M : ℕ} (next : List (Fin M) → Bool) :
    ∀ (n : ℕ) (h : List (Fin M)) (ω : Fin n → Fin M), truncCount next n h ω ≤ n
  | 0, h, ω => by simp [truncCount]
  | n + 1, h, ω => by
    by_cases hn : next h = true
    · simp only [truncCount, hn, ite_true]
      have := truncCount_le next n (h ++ [ω 0]) (Fin.tail ω)
      omega
    · simp [truncCount, hn]

@[expose] public noncomputable def driverEval (M b : ℕ) (next : List (Fin M) → Bool)
    (H : List (Fin M) → BitTape → ℝ≥0∞) (n : ℕ) (h : List (Fin M)) (tape : BitTape) : ℝ≥0∞ :=
  (driver M b next n h tape).elim 0 fun p => H p.1 (shiftTape p.2 tape)

section Driver

variable {M b : ℕ} {next : List (Fin M) → Bool} {H : List (Fin M) → BitTape → ℝ≥0∞}

private theorem driverEval_zero (h : List (Fin M)) (tape : BitTape) :
    driverEval M b next H 0 h tape = H h tape := by
  simp [driverEval, driver, shiftTape_zero']

private theorem driverEval_succ_false {n : ℕ} {h : List (Fin M)} (hn : next h = false)
    (tape : BitTape) : driverEval M b next H (n + 1) h tape = H h tape := by
  simp [driverEval, driver, hn, shiftTape_zero']

private theorem driverEval_succ_true {n : ℕ} {h : List (Fin M)} (hn : next h = true)
    (tape : BitTape) :
    driverEval M b next H (n + 1) h tape =
      drawEval M b (fun v t => driverEval M b next H n (h ++ [v]) t) tape := by
  unfold driverEval drawEval
  simp only [driver, hn, ite_true]
  cases hd : drawUniform M b tape with
  | none => rfl
  | some p =>
    cases hr : driver M b next n (h ++ [p.1]) (shiftTape p.2 tape) with
    | none => simp [hr]
    | some q => simp [hr, shiftTape_shiftTape']

public theorem measurable_driverEval (hH : ∀ l, Measurable (H l)) :
    ∀ (n : ℕ) (h : List (Fin M)), Measurable (driverEval M b next H n h)
  | 0, h => by
    rw [show driverEval M b next H 0 h = H h from funext (driverEval_zero h)]
    exact hH h
  | n + 1, h => by
    cases hn : next h
    · rw [show driverEval M b next H (n + 1) h = H h from funext (driverEval_succ_false hn)]
      exact hH h
    · rw [show driverEval M b next H (n + 1) h = _ from funext (driverEval_succ_true hn)]
      exact measurable_drawEval b fun v => measurable_driverEval hH n (h ++ [v])

private theorem sum_fin_succ_fun {n : ℕ} (f : Fin M → (Fin n → Fin M) → ℝ≥0∞) :
    ∑ ω : Fin (n + 1) → Fin M, f (ω 0) (Fin.tail ω) = ∑ v, ∑ ω', f v ω' := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin M).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]

private theorem card_fun_fin (n : ℕ) :
    (Fintype.card (Fin n → Fin M) : ℝ≥0∞) = (M : ℝ≥0∞) ^ n := by
  simp

private theorem pow_inv_mul_pow (hM : 0 < M) (n : ℕ) (x : ℝ≥0∞) :
    ((M : ℝ≥0∞) ^ n)⁻¹ * ((M : ℝ≥0∞) ^ n * x) = x := by
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [hM.ne']) (by simp), one_mul]

public theorem lintegral_driverEval (hM : 0 < M) (hMb : M ≤ 2 ^ b) (hH : ∀ l, Measurable (H l)) :
    ∀ (n : ℕ) (h : List (Fin M)),
      ∫⁻ t, driverEval M b next H n h t ∂fairTape =
        ((M : ℝ≥0∞) ^ n)⁻¹ * ∑ ω : Fin n → Fin M, ∫⁻ t, H (truncSeq next n h ω) t ∂fairTape
  | 0, h => by
    simp_rw [driverEval_zero]
    rw [Fintype.sum_unique]
    simp [truncSeq]
  | n + 1, h => by
    cases hn : next h
    · simp_rw [driverEval_succ_false hn]
      have hs : ∀ ω : Fin (n + 1) → Fin M, truncSeq next (n + 1) h ω = h := fun ω => by
        simp [truncSeq, hn]
      simp_rw [hs]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin, pow_inv_mul_pow hM]
    · simp_rw [driverEval_succ_true hn]
      rw [lintegral_drawEval hMb fun v => measurable_driverEval hH n (h ++ [v])]
      simp_rw [lintegral_driverEval hM hMb hH n]
      have hs : ∀ ω : Fin (n + 1) → Fin M,
          truncSeq next (n + 1) h ω = truncSeq next n (h ++ [ω 0]) (Fin.tail ω) := fun ω => by
        simp [truncSeq, hn]
      simp_rw [hs]
      rw [sum_fin_succ_fun (fun v ω' => ∫⁻ t, H (truncSeq next n (h ++ [v]) ω') t ∂fairTape),
        ← Finset.mul_sum, pow_succ, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp [hM.ne']))]
      ring

public theorem measurableSet_driver_preimage :
    ∀ (n : ℕ) (h : List (Fin M)) (S : Set (Option (List (Fin M) × ℕ))),
      MeasurableSet (driver M b next n h ⁻¹' S)
  | 0, h, S => MeasurableSet.const (some (h, 0) ∈ S)
  | n + 1, h, S => by
    cases hn : next h
    · have : driver M b next (n + 1) h ⁻¹' S = {_t | some (h, 0) ∈ S} := by
        ext t; simp [driver, hn]
      rw [this]; exact MeasurableSet.const _
    · have : driver M b next (n + 1) h ⁻¹' S =
          (drawUniform M b ⁻¹' {none} ∩ {_t | none ∈ S}) ∪
            ⋃ (v : Fin M) (k : ℕ), drawUniform M b ⁻¹' {some (v, k)} ∩
              shiftTape k ⁻¹' (driver M b next n (h ++ [v]) ⁻¹'
                ((fun o : Option (List (Fin M) × ℕ) => o.map fun q => (q.1, k + q.2)) ⁻¹' S)) := by
        ext t
        cases hd : drawUniform M b t with
        | none => simp [driver, hn, hd]
        | some p =>
          obtain ⟨v, k⟩ := p
          simp [driver, hn, hd]
      rw [this]
      exact ((measurableSet_drawUniform_preimage M b _).inter (MeasurableSet.const _)).union
        (MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun k =>
          (measurableSet_drawUniform_preimage M b _).inter
            (measurable_shiftTape' k (measurableSet_driver_preimage n (h ++ [v]) _)))

public theorem measurable_comp_driver {β : Type*} [MeasurableSpace β]
    (φ : Option (List (Fin M) × ℕ) → β) (n : ℕ) (h : List (Fin M)) :
    Measurable fun t => φ (driver M b next n h t) :=
  fun U _ => measurableSet_driver_preimage n h (φ ⁻¹' U)

public theorem ae_driver_isSome (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ) (h : List (Fin M)) :
    ∀ᵐ t ∂fairTape, (driver M b next n h t).isSome := by
  set f := driverEval M b next (fun _ _ => 1) n h with hf
  have hle : ∀ t, f t ≤ 1 := by
    intro t
    rw [hf]; unfold driverEval
    cases driver M b next n h t <;> simp
  have hint : ∫⁻ t, f t ∂fairTape = 1 := by
    rw [hf, lintegral_driverEval hM hMb (fun _ => measurable_const)]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin, mul_one,
      ENNReal.inv_mul_cancel (by simp [hM.ne']) (by simp)]
  have hae : f =ᵐ[fairTape] 1 :=
    ae_eq_of_ae_le_of_lintegral_le (Filter.Eventually.of_forall hle) (by rw [hint]; simp)
      aemeasurable_const (by rw [hint]; simp)
  filter_upwards [hae] with t ht
  rw [hf] at ht; unfold driverEval at ht
  cases hd : driver M b next n h t with
  | none => simp [hd] at ht
  | some p => simp

public theorem fairTape_driver_prod (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ) (h l : List (Fin M))
    {B : Set BitTape} (hB : MeasurableSet B) :
    fairTape {t | ∃ k, driver M b next n h t = some (l, k) ∧ shiftTape k t ∈ B} =
      ((Finset.univ.filter fun ω : Fin n → Fin M => truncSeq next n h ω = l).card : ℝ≥0∞) /
        (M : ℝ≥0∞) ^ n * fairTape B := by
  classical
  set G : List (Fin M) → BitTape → ℝ≥0∞ := fun l' t => if l' = l then B.indicator 1 t else 0 with hG
  have hGm : ∀ l', Measurable (G l') := fun l' => by
    by_cases e : l' = l
    · simp only [hG, e, ite_true]; exact measurable_one.indicator hB
    · simp only [hG, e, ite_false]; exact measurable_const
  set S := {t | ∃ k, driver M b next n h t = some (l, k) ∧ shiftTape k t ∈ B} with hS
  have hSm : MeasurableSet S := by
    have : S = ⋃ k, driver M b next n h ⁻¹' {some (l, k)} ∩ shiftTape k ⁻¹' B := by
      ext t; simp [hS]
    rw [this]
    exact MeasurableSet.iUnion fun k =>
      (measurableSet_driver_preimage n h _).inter (measurable_shiftTape' k hB)
  have hind : ∀ t, S.indicator 1 t = driverEval M b next G n h t := by
    intro t
    unfold driverEval
    cases hd : driver M b next n h t with
    | none =>
      rw [Set.indicator_of_notMem]
      · rfl
      · rintro ⟨k, hk, _⟩; simp [hd] at hk
    | some p =>
      obtain ⟨l', k⟩ := p
      simp only [Option.elim, hG]
      by_cases e : l' = l
      · subst e
        by_cases hb : shiftTape k t ∈ B
        · rw [Set.indicator_of_mem (show t ∈ S from ⟨k, hd, hb⟩), if_pos rfl,
            Set.indicator_of_mem hb]
          rfl
        · rw [Set.indicator_of_notMem, if_pos rfl, Set.indicator_of_notMem hb]
          rintro ⟨k', hk', hb'⟩
          rw [hd] at hk'
          cases hk'
          exact hb hb'
      · rw [Set.indicator_of_notMem, if_neg e]
        rintro ⟨k', hk', _⟩
        rw [hd] at hk'
        cases hk'
        exact e rfl
  rw [← lintegral_indicator_one hSm]
  simp_rw [hind]
  rw [lintegral_driverEval hM hMb hGm]
  have hterm : ∀ ω : Fin n → Fin M, ∫⁻ t, G (truncSeq next n h ω) t ∂fairTape =
      if truncSeq next n h ω = l then fairTape B else 0 := by
    intro ω
    by_cases e : truncSeq next n h ω = l
    · simp only [hG, e, ite_true]; exact lintegral_indicator_one hB
    · simp [hG, e]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  ring

public theorem lintegral_ofReal_driver_eq_uavg (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ)
    (h : List (Fin M)) {F : List (Fin M) → ℝ} (hF : ∀ l, 0 ≤ F l) :
    ∫⁻ t, (driver M b next n h t).elim 0 (fun p => ENNReal.ofReal (F p.1)) ∂fairTape =
      ENNReal.ofReal (uavg fun ω : Fin n → Fin M => F (truncSeq next n h ω)) := by
  have e := lintegral_driverEval (b := b) (next := next) (H := fun l _ => ENNReal.ofReal (F l))
    hM hMb (fun _ => measurable_const) n h
  simp only [lintegral_const, measure_univ, mul_one] at e
  change ∫⁻ t, driverEval M b next (fun l _ => ENNReal.ofReal (F l)) n h t ∂fairTape = _
  rw [e, uavg, ENNReal.ofReal_div_of_pos (by
      have : 0 < Fintype.card (Fin n → Fin M) := Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, hM⟩⟩
      exact_mod_cast this),
    ENNReal.ofReal_sum_of_nonneg (fun ω _ => hF _), ENNReal.ofReal_natCast, card_fun_fin,
    div_eq_mul_inv, mul_comm]

public theorem lintegral_ofReal_driver_eq_uavg' (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ)
    (h : List (Fin M)) {F : List (Fin M) → ℝ} (hF : ∀ l, 0 ≤ F l) {G : (Fin n → Fin M) → ℝ}
    (hGF : ∀ ω, G ω = F (truncSeq next n h ω)) :
    ∫⁻ t, (driver M b next n h t).elim 0 (fun p => ENNReal.ofReal (F p.1)) ∂fairTape =
      ENNReal.ofReal (uavg G) := by
  rw [lintegral_ofReal_driver_eq_uavg hM hMb n h hF]
  congr 2
  funext ω
  exact (hGF ω).symm

@[expose] public noncomputable def driverBits (M b : ℕ) (next : List (Fin M) → Bool) (n : ℕ)
    (h : List (Fin M)) (tape : BitTape) : ℝ≥0∞ :=
  (driver M b next n h tape).elim 0 fun p => (p.2 : ℝ≥0∞)

@[expose] public noncomputable def driverCount (M b : ℕ) (next : List (Fin M) → Bool) (n : ℕ)
    (h : List (Fin M)) (tape : BitTape) : ℝ≥0∞ :=
  (driver M b next n h tape).elim 0 fun p => ((p.1.length - h.length : ℕ) : ℝ≥0∞)

public theorem measurable_driverBits (n : ℕ) (h : List (Fin M)) :
    Measurable (driverBits M b next n h) :=
  measurable_comp_driver (fun o => o.elim 0 fun p => (p.2 : ℝ≥0∞)) n h

public theorem lintegral_driverCount (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ) (h : List (Fin M)) :
    ∫⁻ t, driverCount M b next n h t ∂fairTape =
      ((M : ℝ≥0∞) ^ n)⁻¹ * ∑ ω : Fin n → Fin M, (truncCount next n h ω : ℝ≥0∞) := by
  have e := lintegral_driverEval (b := b) (next := next)
    (H := fun l _ => ((l.length - h.length : ℕ) : ℝ≥0∞)) hM hMb (fun _ => measurable_const) n h
  simp only [lintegral_const, measure_univ, mul_one, length_truncSeq, Nat.add_sub_cancel_left] at e
  exact e

private theorem lintegral_driverBits_aux (hM : 0 < M) (hMb : M ≤ 2 ^ b) :
    ∀ (n : ℕ) (h : List (Fin M)),
      ∫⁻ t, driverBits M b next n h t ∂fairTape =
        (b * ((2 : ℝ≥0∞) ^ b / M)) *
          (((M : ℝ≥0∞) ^ n)⁻¹ * ∑ ω : Fin n → Fin M, (truncCount next n h ω : ℝ≥0∞))
  | 0, h => by simp [driverBits, driver, truncCount]
  | n + 1, h => by
    cases hn : next h
    · simp [driverBits, driver, truncCount, hn]
    · have hall : ∀ᵐ t ∂fairTape, ∀ v : Fin M, ∀ k : ℕ,
          (driver M b next n (h ++ [v]) (shiftTape k t)).isSome := by
        rw [ae_all_iff]; intro v
        rw [ae_all_iff]; intro k
        exact (measurePreserving_shiftTape k).quasiMeasurePreserving.ae
          (ae_driver_isSome hM hMb n (h ++ [v]))
      have hae : ∀ᵐ t ∂fairTape, driverBits M b next (n + 1) h t =
          drawBits M b t + drawEval M b (fun v t' => driverBits M b next n (h ++ [v]) t') t := by
        filter_upwards [hall] with t ht
        unfold driverBits drawBits drawEval
        simp only [driver, hn, ite_true]
        cases hd : drawUniform M b t with
        | none => simp
        | some p =>
          obtain ⟨v, k⟩ := p
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp (ht v k)
          simp [hq]
      rw [lintegral_congr_ae hae, lintegral_add_left (measurable_drawBits M b),
        lintegral_drawBits hM hMb,
        lintegral_drawEval hMb fun v => measurable_driverBits n (h ++ [v])]
      simp_rw [lintegral_driverBits_aux hM hMb n]
      have hs : ∀ ω : Fin (n + 1) → Fin M, (truncCount next (n + 1) h ω : ℝ≥0∞) =
          (truncCount next n (h ++ [ω 0]) (Fin.tail ω) : ℝ≥0∞) + 1 := fun ω => by
        simp [truncCount, hn]
      simp_rw [hs]
      rw [sum_fin_succ_fun (fun v ω' => (truncCount next n (h ++ [v]) ω' : ℝ≥0∞) + 1)]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin,
        mul_one]
      rw [Fintype.card_fin, pow_succ, ENNReal.mul_inv (Or.inr (by simp)) (Or.inr (by simp [hM.ne']))]
      have key : ((M : ℝ≥0∞) ^ n)⁻¹ * (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) * (M : ℝ≥0∞) ^ n) = 1 := by
        calc ((M : ℝ≥0∞) ^ n)⁻¹ * (M : ℝ≥0∞)⁻¹ * ((M : ℝ≥0∞) * (M : ℝ≥0∞) ^ n)
            = (((M : ℝ≥0∞) ^ n)⁻¹ * (M : ℝ≥0∞) ^ n) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)) := by ring
          _ = 1 := by
            rw [ENNReal.inv_mul_cancel (by simp [hM.ne']) (by simp),
              ENNReal.inv_mul_cancel (by simp [hM.ne']) (by simp), one_mul]
      rw [mul_add (((M : ℝ≥0∞) ^ n)⁻¹ * (M : ℝ≥0∞)⁻¹), key, mul_add, mul_one]
      ring_nf
      rw [← Finset.mul_sum]
      ring

public theorem lintegral_driverBits_eq (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ) (h : List (Fin M)) :
    ∫⁻ t, driverBits M b next n h t ∂fairTape =
      (b * ((2 : ℝ≥0∞) ^ b / M)) * ∫⁻ t, driverCount M b next n h t ∂fairTape := by
  rw [lintegral_driverBits_aux hM hMb, lintegral_driverCount hM hMb]

public theorem lintegral_driverBits_le (hM : 0 < M) (hMb : M ≤ 2 ^ b) (n : ℕ) (h : List (Fin M)) :
    ∫⁻ t, driverBits M b next n h t ∂fairTape ≤ n * (b * ((2 : ℝ≥0∞) ^ b / M)) := by
  rw [lintegral_driverBits_aux hM hMb, mul_comm (n : ℝ≥0∞)]
  gcongr
  calc ((M : ℝ≥0∞) ^ n)⁻¹ * ∑ ω : Fin n → Fin M, (truncCount next n h ω : ℝ≥0∞)
      ≤ ((M : ℝ≥0∞) ^ n)⁻¹ * ∑ _ω : Fin n → Fin M, (n : ℝ≥0∞) := by
        gcongr with ω
        exact_mod_cast truncCount_le next n h ω
    _ = n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin, pow_inv_mul_pow hM]

public theorem truncSeq_fixed (N : ℕ) :
    ∀ (n : ℕ) (h : List (Fin M)) (ω : Fin n → Fin M), h.length + n = N →
      truncSeq (fun l => decide (l.length < N)) n h ω = h ++ List.ofFn ω
  | 0, h, ω, _ => by simp [truncSeq]
  | n + 1, h, ω, hl => by
    have hlt : decide (h.length < N) = true := by simp; omega
    simp only [truncSeq, hlt, ite_true]
    rw [truncSeq_fixed N n (h ++ [ω 0]) (Fin.tail ω) (by simp; omega)]
    simp only [List.ofFn_succ, List.append_assoc, List.singleton_append]
    rfl

public theorem lintegral_driverEval_fixed (hM : 0 < M) (hMb : M ≤ 2 ^ b)
    (hH : ∀ l, Measurable (H l)) (N : ℕ) :
    ∫⁻ t, driverEval M b (fun l => decide (l.length < N)) H N [] t ∂fairTape =
      ((M : ℝ≥0∞) ^ N)⁻¹ * ∑ ω : Fin N → Fin M, ∫⁻ t, H (List.ofFn ω) t ∂fairTape := by
  rw [lintegral_driverEval hM hMb hH]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [truncSeq_fixed N N [] ω (by simp), List.nil_append]

@[expose] public def decodeTape (D S : ℕ) (z : Fin M) (l : List (Fin M)) : Fin D → Fin S → Fin M :=
  fun i j => (l[(finProdFinEquiv (i, j) : ℕ)]?).getD z

private def flatEquiv (D S : ℕ) : (Fin (D * S) → Fin M) ≃ (Fin D → Fin S → Fin M) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.curry _ _ _)

private theorem decodeTape_ofFn (D S : ℕ) (z : Fin M) (ω : Fin (D * S) → Fin M) :
    decodeTape D S z (List.ofFn ω) = flatEquiv D S ω := by
  funext i j
  simp only [decodeTape, flatEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.curry_apply,
    Equiv.symm_symm, Equiv.refl_apply, Function.comp_apply, Function.curry_apply]
  rw [List.getElem?_ofFn, dif_pos (finProdFinEquiv (i, j)).isLt]
  rfl

public theorem lintegral_ofReal_fullTape_eq_uavg (hM : 0 < M) (hMb : M ≤ 2 ^ b) (D S : ℕ)
    (z : Fin M) {G : (Fin D → Fin S → Fin M) → ℝ} (hG : ∀ t, 0 ≤ G t) :
    ∫⁻ t, (driver M b (fun l => decide (l.length < D * S)) (D * S) [] t).elim 0
        (fun p => ENNReal.ofReal (G (decodeTape D S z p.1))) ∂fairTape =
      ENNReal.ofReal (uavg G) := by
  rw [lintegral_ofReal_driver_eq_uavg hM hMb (D * S) [] (F := fun l => G (decodeTape D S z l))
    (fun l => hG _)]
  congr 1
  rw [← uavg_equiv (flatEquiv D S) G]
  congr 1
  funext ω
  rw [truncSeq_fixed (D * S) (D * S) [] ω (by simp), List.nil_append, decodeTape_ofFn]

public theorem lintegral_fullTape_bits_le (hM : 0 < M) (hMb : M ≤ 2 ^ b) (D S : ℕ) :
    ∫⁻ t, driverBits M b (fun l => decide (l.length < D * S)) (D * S) [] t ∂fairTape ≤
      ((D * S : ℕ) : ℝ≥0∞) * (b * ((2 : ℝ≥0∞) ^ b / M)) :=
  lintegral_driverBits_le hM hMb (D * S) []

end Driver

#print axioms measurable_driverEval
#print axioms lintegral_driverEval
#print axioms measurableSet_driver_preimage
#print axioms ae_driver_isSome
#print axioms measurable_comp_driver
#print axioms fairTape_driver_prod
#print axioms lintegral_ofReal_driver_eq_uavg
#print axioms lintegral_ofReal_driver_eq_uavg'
#print axioms lintegral_driverCount
#print axioms lintegral_driverBits_eq
#print axioms lintegral_driverBits_le
#print axioms truncSeq_fixed
#print axioms lintegral_driverEval_fixed
#print axioms length_truncSeq
#print axioms truncCount_le
#print axioms lintegral_ofReal_fullTape_eq_uavg
#print axioms lintegral_fullTape_bits_le

end ImproveAudit
