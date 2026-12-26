module

public import Imp10TopLevelAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public noncomputable def drawBudget (c d : ℕ) (x : ℝ) : ℝ :=
  (x / (2 * c)) ^ (1 / (d : ℝ)) / (1 - (2 : ℝ) ^ (-(1 / (d : ℝ))))

section Real

variable {c d : ℕ}

private theorem ratio_lt_one (hd : 1 ≤ d) : (2 : ℝ) ^ (-(1 / (d : ℝ))) < 1 := by
  have : (0 : ℝ) < 1 / (d : ℝ) := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

public theorem drawBudget_nonneg (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ drawBudget c d x := by
  unfold drawBudget
  have := ratio_lt_one hd
  apply div_nonneg (Real.rpow_nonneg (by positivity) _)
  linarith

public theorem drawBudget_mono (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    drawBudget c d x ≤ drawBudget c d y := by
  unfold drawBudget
  have := ratio_lt_one hd
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)

public theorem drawBudget_half (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    drawBudget c d (x / 2) = (2 : ℝ) ^ (-(1 / (d : ℝ))) * drawBudget c d x := by
  unfold drawBudget
  rw [show x / 2 / (2 * c) = (x / (2 * c)) / 2 by ring,
    Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num)]
  ring

public theorem drawBudget_step (hd : 1 ≤ d) {x s : ℝ}
    (hs : s ≤ (x / (2 * c)) ^ (1 / (d : ℝ))) :
    s + (2 : ℝ) ^ (-(1 / (d : ℝ))) * drawBudget c d x ≤ drawBudget c d x := by
  unfold drawBudget
  have hr := ratio_lt_one hd
  set r := (2 : ℝ) ^ (-(1 / (d : ℝ)))
  set a := (x / (2 * c)) ^ (1 / (d : ℝ))
  have h1 : 0 < 1 - r := by linarith
  have e : a / (1 - r) = a + r * (a / (1 - r)) := by field_simp; ring
  linarith [e]

public theorem drawFactor_le_of_classes (hc : 1 ≤ c) (hd : 1 ≤ d) {Q Z : ℕ}
    (hQ : Q ≤ c * (Z + 1) ^ d) :
    drawBudget c d Q ≤
      (2 : ℝ) ^ (-(1 / (d : ℝ))) * (Z + 1) / (1 - (2 : ℝ) ^ (-(1 / (d : ℝ)))) := by
  unfold drawBudget
  have hr := ratio_lt_one hd
  apply div_le_div_of_nonneg_right _ (by linarith)
  have hcr : (0 : ℝ) < 2 * c := by have : (1 : ℝ) ≤ c := (by exact_mod_cast hc); linarith
  have hd0 : d ≠ 0 := by omega
  have hQr : (Q : ℝ) / (2 * c) ≤ (Z + 1 : ℝ) ^ d / 2 := by
    rw [div_le_iff₀ hcr]
    have : (Q : ℝ) ≤ c * (Z + 1 : ℝ) ^ d := by exact_mod_cast hQ
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ Z + 1) d]
  calc ((Q : ℝ) / (2 * c)) ^ (1 / (d : ℝ)) ≤ ((Z + 1 : ℝ) ^ d / 2) ^ (1 / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hQr (by positivity)
    _ = ((Z + 1 : ℝ) ^ d) ^ (1 / (d : ℝ)) * (2 : ℝ) ^ (-(1 / (d : ℝ))) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num)]
        ring
    _ = (2 : ℝ) ^ (-(1 / (d : ℝ))) * (Z + 1) := by
        rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hd0]
        ring

public theorem drawCoeff_eight_bounds :
    (1104 / 100 : ℝ) < (2 : ℝ) ^ (-(1 / (8 : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / (8 : ℝ)))) ∧
      (2 : ℝ) ^ (-(1 / (8 : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / (8 : ℝ)))) < 1106 / 100 := by
  set y := (2 : ℝ) ^ (1 / (8 : ℝ))
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by norm_num) _
  have hy8 : y ^ 8 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hinv : (2 : ℝ) ^ (-(1 / (8 : ℝ))) = y⁻¹ := Real.rpow_neg (by norm_num) _

  have hlo : (1206 / 1106 : ℝ) < y := by
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ hy0.le h 8
    rw [hy8] at this
    norm_num at this
  have hhi : y < 1204 / 1104 := by
    by_contra h
    push_neg at h
    have := pow_le_pow_left₀ (by norm_num) h 8
    rw [hy8] at this
    norm_num at this
  have hy1 : 1 < y := by linarith
  have e : (2 : ℝ) ^ (-(1 / (8 : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / (8 : ℝ)))) = 1 / (y - 1) := by
    rw [hinv]; field_simp
  rw [e]
  constructor
  · rw [lt_div_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

end Real

section Recursion

variable {X : Type*} [DecidableEq X] {M S : ℕ}

@[expose] public def recDraws (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)
    (ω : ℕ → Fin S → Fin M) (Y : Finset X) : ℕ :=
  if Y.card ≤ shrinkB c d then 0
  else if hR : (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y).card < Y.card then
    shrinkS c d Y.card + recDraws ch membership c d (fun i => ω (i + 1))
      (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y)
  else 0
termination_by Y.card

@[expose] public def levelOps (T0 d K s : ℕ) : ℕ :=
  s * T0 + K * s * (Nat.clog 2 K + 2) + 3 * K + (s + 3) * (d + 2)

@[expose] public def recOps (T0 : ℕ) (ch : OrderChoices X) (membership : Fin M → X → Bool)
    (c d : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X) : ℕ :=
  if Y.card ≤ shrinkB c d then Y.card
  else if hR : (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y).card < Y.card then
    levelOps T0 d Y.card (shrinkS c d Y.card) + recOps T0 ch membership c d (fun i => ω (i + 1))
      (repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y)
  else Y.card
termination_by Y.card

variable (ch : OrderChoices X) (membership : Fin M → X → Bool) (c d : ℕ)

private theorem level_facts {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (σ : Fin S → Fin M) (Y : Finset X) (hY : Y ⊆ X0)
    (hS : shrinkS c d Y.card ≤ S) (hB : shrinkB c d < Y.card) :
    let R := repsOf ch membership σ (levelJ S (shrinkS c d Y.card)) Y
    R ⊆ X0 ∧ shrinkS c d R.card ≤ S ∧ (R.card : ℝ) ≤ (Y.card : ℝ) / 2 ∧
      (shrinkS c d Y.card : ℝ) ≤ ((Y.card : ℝ) / (2 * c)) ^ (1 / (d : ℝ)) := by
  intro R
  have h2 := recOrder_reps_two_mul_le ch membership c d hc hd hT σ Y hY hS hB
  refine ⟨(repsOf_subset ch membership σ _ Y).trans hY,
    (shrinkS_mono (card_le_card (repsOf_subset ch membership σ _ Y))).trans hS, ?_,
    shrinkS_le_rpow hB hc hd⟩
  rw [le_div_iff₀ (by norm_num)]
  have : ((2 * R.card : ℕ) : ℝ) ≤ Y.card := by exact_mod_cast h2
  push_cast at this
  linarith

public theorem recDraws_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) :
    ∀ (n : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X), Y.card = n → Y ⊆ X0 →
      shrinkS c d Y.card ≤ S → (recDraws ch membership c d ω Y : ℝ) ≤ drawBudget c d Y.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ω Y hn hY hS
    rw [recDraws]
    split_ifs with hB hR
    · exact_mod_cast drawBudget_nonneg hd (Nat.cast_nonneg _)
    · rw [not_le] at hB
      obtain ⟨hRX, hRS, hRhalf, hs⟩ := level_facts ch membership c d hc hd hT (ω 0) Y hY hS hB
      have ihR := ih _ (hn ▸ hR) (fun i => ω (i + 1)) _ rfl hRX hRS
      push_cast
      calc (shrinkS c d Y.card : ℝ) + _ ≤ (shrinkS c d Y.card : ℝ) + drawBudget c d ((Y.card : ℝ) / 2) :=
            by gcongr; exact ihR.trans (drawBudget_mono hd (Nat.cast_nonneg _) hRhalf)
        _ = (shrinkS c d Y.card : ℝ) + (2 : ℝ) ^ (-(1 / (d : ℝ))) * drawBudget c d Y.card := by
            rw [drawBudget_half hd (Nat.cast_nonneg _)]
        _ ≤ _ := drawBudget_step hd hs
    · exact_mod_cast drawBudget_nonneg hd (Nat.cast_nonneg _)

public theorem recOps_le {X0 : Finset X} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hT : DualTraceBound X0 membership c d) (T0 nmax : ℕ) :
    ∀ (n : ℕ) (ω : ℕ → Fin S → Fin M) (Y : Finset X), Y.card = n → Y ⊆ X0 →
      shrinkS c d Y.card ≤ S → Y.card ≤ nmax →
      (recOps T0 ch membership c d ω Y : ℝ) ≤
        ((T0 + nmax * (Nat.clog 2 nmax + 2) + 2 * (d + 2) : ℕ) : ℝ) * drawBudget c d Y.card +
          6 * Y.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ω Y hn hY hS hN
    set Γ : ℕ := T0 + nmax * (Nat.clog 2 nmax + 2) + 2 * (d + 2)
    have hG0 : 0 ≤ (Γ : ℝ) * drawBudget c d Y.card :=
      mul_nonneg (Nat.cast_nonneg _) (drawBudget_nonneg hd (Nat.cast_nonneg _))
    rw [recOps]
    split_ifs with hB hR
    · have : (Y.card : ℝ) ≤ 6 * Y.card := by have := (Nat.cast_nonneg (α := ℝ) Y.card); linarith
      linarith
    · rw [not_le] at hB
      obtain ⟨hRX, hRS, hRhalf, hs⟩ := level_facts ch membership c d hc hd hT (ω 0) Y hY hS hB
      set R := repsOf ch membership (ω 0) (levelJ S (shrinkS c d Y.card)) Y
      have hRN : R.card ≤ nmax := (card_le_card (repsOf_subset ch membership (ω 0) _ Y)).trans hN
      have ihR := ih _ (hn ▸ hR) (fun i => ω (i + 1)) R rfl hRX hRS hRN
      set s := shrinkS c d Y.card
      have hs3 : 3 ≤ s := three_le_shrinkS hB hc hd

      have hlevel : levelOps T0 d Y.card s ≤ s * Γ + 3 * Y.card := by
        unfold levelOps
        have hlog : Nat.clog 2 Y.card ≤ Nat.clog 2 nmax := Nat.clog_mono_right 2 hN
        have h1 : Y.card * s * (Nat.clog 2 Y.card + 2) ≤ s * (nmax * (Nat.clog 2 nmax + 2)) := by
          calc Y.card * s * (Nat.clog 2 Y.card + 2) = s * (Y.card * (Nat.clog 2 Y.card + 2)) := by ring
            _ ≤ s * (nmax * (Nat.clog 2 nmax + 2)) := by gcongr
        have h2 : (s + 3) * (d + 2) ≤ s * (2 * (d + 2)) := by nlinarith
        simp only [Γ]
        nlinarith
      have hlevelR : (levelOps T0 d Y.card s : ℝ) ≤ s * Γ + 3 * Y.card := by exact_mod_cast hlevel
      have hRle : (6 : ℝ) * R.card ≤ 3 * Y.card := by linarith
      have hGR : (Γ : ℝ) * drawBudget c d R.card ≤ Γ * ((2 : ℝ) ^ (-(1 / (d : ℝ))) * drawBudget c d Y.card) := by
        rw [← drawBudget_half hd (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (drawBudget_mono hd (Nat.cast_nonneg _) hRhalf) (Nat.cast_nonneg _)
      have hstep := drawBudget_step hd hs
      have hΓ : (0 : ℝ) ≤ Γ := Nat.cast_nonneg _
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hstep hΓ]
    · have : (Y.card : ℝ) ≤ 6 * Y.card := by have := (Nat.cast_nonneg (α := ℝ) Y.card); linarith
      linarith

end Recursion

public theorem lintegral_drawFactor_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c d : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) (Q Z : Ω → ℕ)
    (hQ : ∀ ω, Q ω ≤ c * (Z ω + 1) ^ d) (hZ : Measurable Z) (μbar : ℝ≥0∞)
    (mean : ∫⁻ ω, (Z ω : ℝ≥0∞) ∂P ≤ μbar) :
    ∫⁻ ω, ENNReal.ofReal (drawBudget c d (Q ω)) ∂P ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-(1 / (d : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / (d : ℝ))))) * (μbar + 1) := by
  set κ := (2 : ℝ) ^ (-(1 / (d : ℝ))) / (1 - (2 : ℝ) ^ (-(1 / (d : ℝ))))
  have hκ : 0 ≤ κ := by
    have := ratio_lt_one hd
    apply div_nonneg (by positivity); linarith
  have pointwise : ∀ ω, ENNReal.ofReal (drawBudget c d (Q ω)) ≤
      ENNReal.ofReal κ * ((Z ω : ℝ≥0∞) + 1) := by
    intro ω
    have h := drawFactor_le_of_classes hc hd (hQ ω)
    have e : (2 : ℝ) ^ (-(1 / (d : ℝ))) * ((Z ω : ℝ) + 1) / (1 - (2 : ℝ) ^ (-(1 / (d : ℝ)))) =
        κ * ((Z ω : ℝ) + 1) := by simp only [κ]; ring
    rw [e] at h
    calc ENNReal.ofReal (drawBudget c d (Q ω)) ≤ ENNReal.ofReal (κ * ((Z ω : ℝ) + 1)) :=
          ENNReal.ofReal_le_ofReal h
      _ = _ := by
          rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_add (by positivity) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have measZ : Measurable fun ω => (Z ω : ℝ≥0∞) + 1 := (measurable_from_nat.comp hZ).add_const 1
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal κ * ((Z ω : ℝ≥0∞) + 1) ∂P := lintegral_mono pointwise
    _ = ENNReal.ofReal κ * (∫⁻ ω, (Z ω : ℝ≥0∞) ∂P + 1) := by
        rw [lintegral_const_mul _ measZ, lintegral_add_right _ measurable_const, lintegral_const,
          measure_univ, mul_one]
    _ ≤ _ := by gcongr

#print axioms drawBudget_step
#print axioms drawFactor_le_of_classes
#print axioms drawCoeff_eight_bounds
#print axioms recDraws_le
#print axioms recOps_le
#print axioms lintegral_drawFactor_le

end ImproveAudit
