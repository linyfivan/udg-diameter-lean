module

public import Round74ValidSlicesAudit
public import Sampler74PrologueAudit
public import Section74PaperContextAudit

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public noncomputable def tableExp (m r N : ℕ) (f : (Fin N → Bool) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * f t

section tableExp
variable {m r N : ℕ}

public theorem tableExp_eq_lintegral (m r N : ℕ) (f : (Fin N → Bool) → ℝ≥0∞) :
    tableExp m r N f = ∫⁻ tape, f (bernOutcomeVec m r N tape) ∂fairTape :=
  (lintegral_comp_bernOutcomeVec m r N f).symm

public theorem tableExp_const (m r N : ℕ) (c : ℝ≥0∞) : tableExp m r N (fun _ ↦ c) = c := by
  have := isProbabilityMeasure_fairTape
  rw [tableExp_eq_lintegral]
  simp

public theorem tableExp_mass (m r N : ℕ) :
    ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) = 1 := by
  have h := tableExp_const m r N 1
  simpa [tableExp] using h

public theorem tableExp_affine (a b c : ℝ≥0∞) (f g : (Fin N → Bool) → ℝ≥0∞) :
    tableExp m r N (fun t ↦ a * f t + b * g t + c) =
      a * tableExp m r N f + b * tableExp m r N g + c := by
  unfold tableExp
  calc ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * (a * f t + b * g t + c)
      = a * ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * f t +
          b * ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * g t +
          c * ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ = _ := by rw [tableExp_mass, mul_one]

public theorem tableExp_sum {ι : Type*} (s : Finset ι) (f : ι → (Fin N → Bool) → ℝ≥0∞) :
    tableExp m r N (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, tableExp m r N (f i) := by
  unfold tableExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

public theorem tableExp_mono {f g : (Fin N → Bool) → ℝ≥0∞} (h : ∀ t, f t ≤ g t) :
    tableExp m r N f ≤ tableExp m r N g :=
  Finset.sum_le_sum fun t _ ↦ mul_le_mul' le_rfl (h t)

public theorem tableExp_hit (m r N : ℕ) (k : Fin N) :
    tableExp m r N (fun t ↦ if t k = true then 1 else 0) = bernProb m r true := by
  rw [tableExp_eq_lintegral, ← fairTape_bernOutcome m r k true,
    ← lintegral_indicator_one (measurable_bernOutcome m r k (measurableSet_singleton true))]
  refine lintegral_congr fun tape ↦ ?_
  by_cases h : bernOutcome m r k tape = true <;> simp [bernOutcomeVec, h]

public theorem tableExp_card_slice (m r N M : ℕ) (idx : Fin M → Fin N) :
    tableExp m r N (fun t ↦ ((Finset.univ.filter fun i ↦ t (idx i) = true).card : ℝ≥0∞)) =
      (M : ℝ≥0∞) * bernProb m r true := by
  have e : (fun t : Fin N → Bool ↦
      ((Finset.univ.filter fun i ↦ t (idx i) = true).card : ℝ≥0∞)) =
      fun t ↦ ∑ i : Fin M, (if t (idx i) = true then (1 : ℝ≥0∞) else 0) := by
    funext t
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [e, tableExp_sum]
  simp_rw [tableExp_hit]
  simp [Finset.sum_const, nsmul_eq_mul]

end tableExp

section bounds
variable {n : ℕ}

@[expose] public def roundLegCoeff74 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n) : ℕ :=
  (roundFactors74 K ctx.σ n).conv + (roundFactors74 K ctx.σ n).geom +
    cg * convLegFactor (wordWidth 96 n)

@[expose] public def roundRowCoeff74 (K : RoundConsts74) (ctx : Section74Context n) : ℕ :=
  (roundFactors74 K ctx.σ n).row + (roundFactors74 K ctx.σ n).conv * (n + 1)

@[expose] public noncomputable def roundFixed74 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) : ℕ :=
  ((roundFactors74 K ctx.σ n).conv + cg * (ctx.σ + 1)) * (n + 1) *
    ((largePieces74 ctx L).card + 1)

@[expose] public noncomputable def roundTotalBound74 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : ℕ) (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) : ℕ :=
  ((roundFactors74 K ctx.σ n).conv + (roundFactors74 K ctx.σ n).geom +
      cg * convLegFactor (wordWidth 96 n)) *
      (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ + (ctx.σ + 1) * (n + 1)) +
    ((roundFactors74 K ctx.σ n).row + (roundFactors74 K ctx.σ n).conv * (n + 1)) *
      (Finset.univ.filter fun i ↦ draw i = true).card +
    ((roundFactors74 K ctx.σ n).conv + cg * (ctx.σ + 1)) * (n + 1) *
      ((largePieces74 ctx L).card + 1) +
    (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j

@[expose] public noncomputable def roundsCost74 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) : ℕ :=
  ∑ j : Fin ctx.rounds, if (j : ℕ) < ctx.activeRounds then
    roundTotalBound74 K cg ctx L j (view74Draw ctx j t) else 0

@[expose] public noncomputable def legBound74 (n Δ : ℕ) : ℝ :=
  (10 * 36 + 4) *
    (75 * n * (3 * (Δ : ℝ) ^ 2 + 8) ^ 8 +
      2 * (n * ((n / (Δ : ℝ) ^ 2) * (2 * Real.log n + 1) + 1)))

@[expose] public noncomputable def roundConst74 (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) : ℕ :=
  roundLegCoeff74 K cg ctx * ((ctx.σ + 1) * (n + 1)) +
    roundRowCoeff74 K ctx * ((2 * ctx.σ + 1) * ctx.Δ ^ 2) + roundFixed74 K cg ctx L

@[expose] public noncomputable def roundsBound74 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) : ℝ :=
  (ctx.activeRounds : ℝ) *
      ((roundLegCoeff74 K cg ctx : ℝ) * legBound74 n ctx.Δ + (roundConst74 K cg ctx L : ℝ)) +
    (((roundFactors74 K ctx.σ n).conv * (L.B * n) : ℕ) : ℝ)

public theorem legBound74_nonneg (n Δ : ℕ) : 0 ≤ legBound74 n Δ := by
  unfold legBound74
  have hl := Real.log_natCast_nonneg n
  have h0 : 0 ≤ (n : ℝ) / (Δ : ℝ) ^ 2 * (2 * Real.log n + 1) :=
    mul_nonneg (by positivity) (by linarith)
  have h2 : 0 ≤ 75 * (n : ℝ) * (3 * (Δ : ℝ) ^ 2 + 8) ^ 8 := by positivity
  have h3 : 0 ≤ (n : ℝ) * ((n : ℝ) / (Δ : ℝ) ^ 2 * (2 * Real.log n + 1) + 1) :=
    mul_nonneg (by positivity) (by linarith)
  exact mul_nonneg (by norm_num) (add_nonneg h2 (mul_nonneg (by norm_num) h3))

public theorem roundTotal_le_roundTotalBound74 {ctx : Section74Context n} {L : StaticData74 n}
    {j : ℕ} {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} {K : RoundConsts74}
    {r : RoundRun74 ctx L j draw} (hs : r.ValidSlices K) (cg : ℕ) :
    roundWork74 r + roundGlue74 cg r ≤ roundTotalBound74 K cg ctx L j draw :=
  roundTotal74_le_factors_slices hs cg

public theorem roundsLoop_le_roundsCost74 {ctx : Section74Context n} {L : StaticData74 n}
    (K : RoundConsts74) (cg : ℕ) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (rs : (j : Fin ctx.rounds) → RoundRun74 ctx L j (view74Draw ctx j raw))
    (valid : ∀ j : Fin ctx.rounds, (j : ℕ) < ctx.activeRounds → (rs j).ValidSlices K) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        roundWork74 (rs j) + roundGlue74 cg (rs j) else 0) ≤ roundsCost74 K cg ctx L raw := by
  unfold roundsCost74
  refine Finset.sum_le_sum fun j _ ↦ ?_
  split_ifs with h
  · exact roundTotal_le_roundTotalBound74 (valid j h) cg
  · exact le_rfl

public theorem roundTotalBound74_cast (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : ℕ) (draw : Fin ((2 * ctx.σ + 1) * n) → Bool) :
    (roundTotalBound74 K cg ctx L j draw : ℝ≥0∞) =
      (roundLegCoeff74 K cg ctx : ℝ≥0∞) *
          (roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ : ℝ≥0∞) +
        (roundRowCoeff74 K ctx : ℝ≥0∞) *
          ((Finset.univ.filter fun i ↦ draw i = true).card : ℝ≥0∞) +
        ((roundLegCoeff74 K cg ctx * ((ctx.σ + 1) * (n + 1)) + roundFixed74 K cg ctx L +
          (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j : ℕ) : ℝ≥0∞) := by
  have h : roundTotalBound74 K cg ctx L j draw =
      roundLegCoeff74 K cg ctx * roundLegBudgetSum ctx.tag draw (ctx.rowMatrix j) ctx.σ +
        roundRowCoeff74 K ctx * (Finset.univ.filter fun i ↦ draw i = true).card +
        (roundLegCoeff74 K cg ctx * ((ctx.σ + 1) * (n + 1)) + roundFixed74 K cg ctx L +
          (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j) := by
    simp only [roundTotalBound74, roundLegCoeff74, roundRowCoeff74, roundFixed74]
    ring
  rw [h]
  push_cast
  ring

end bounds

section expectations
variable {n : ℕ}

public theorem tableExp_roundDrawCount (ctx : Section74Context n) (j : Fin ctx.rounds)
    (pos : 0 < n) (le : ctx.Δ ^ 2 ≤ n) :
    tableExp n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ ((Finset.univ.filter fun i ↦ view74Draw ctx j t i = true).card : ℝ≥0∞)) =
      (((2 * ctx.σ + 1) * ctx.Δ ^ 2 : ℕ) : ℝ≥0∞) := by
  have h := tableExp_card_slice n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n))
    ((2 * ctx.σ + 1) * n)
    (roundTableIndex j)
  refine h.trans ?_
  rw [bernProb_true pos le]
  have npos : (0 : ℝ) < n := by exact_mod_cast pos
  rw [← ENNReal.ofReal_natCast ((2 * ctx.σ + 1) * n),
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_natCast]
  congr 1
  push_cast
  have nne : (n : ℝ) ≠ 0 := ne_of_gt npos
  field_simp

public theorem tableExp_roundLegBudget_le {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (hΔ : 0 < ctx.Δ)
    (le : ctx.Δ ^ 2 ≤ n) (j : Fin ctx.rounds) :
    tableExp n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ (roundLegBudgetSum ctx.tag (view74Draw ctx j t) (ctx.rowMatrix j) ctx.σ :
          ℝ≥0∞)) ≤
      ENNReal.ofReal (legBound74 n ctx.Δ) := by
  obtain ⟨point, E, Δ, rfl⟩ : ∃ point E Δ, ctx = Section74Context.ofPoints point E Δ :=
    ⟨_, _, _, paper⟩
  rw [show (Section74Context.ofPoints point E Δ).Δ = Δ from rfl] at hΔ le ⊢
  have := isProbabilityMeasure_fairTape
  have npos : 0 < n := lt_of_lt_of_le (pow_pos hΔ 2) le
  have hρpos : (0 : ℝ) < ((Δ ^ 2 : ℕ) : ℝ) := by exact_mod_cast pow_pos hΔ 2
  have hρle : ((Δ ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast le
  have key := Section74Context.ofPoints_lintegral_roundTableLegBudget_le point E Δ
    (μ := fairTape) (iIndepFun_bernOutcome n (Δ ^ 2) ((5 * Δ + 1) * ((2 * 36 + 1) * n)))
    (fun k ↦ measurable_bernOutcome _ _ _) ((Δ ^ 2 : ℕ) : ℝ) hρpos hρle
    (fun k ↦ fairTape_bernOutcome_false (r := Δ ^ 2) npos le k) j
  rw [tableExp_eq_lintegral]
  refine (le_of_eq ?_).trans (key.trans (le_of_eq ?_))
  · rfl
  · unfold legBound74
    congr 1
    push_cast
    ring

end expectations

section main
variable {n : ℕ}

private theorem et_count_le (R a : ℕ) (G : ℝ≥0∞) :
    ∑ j : Fin R, (if (j : ℕ) < a then G else 0) ≤ (a : ℝ≥0∞) * G := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have card : (Finset.univ.filter fun j : Fin R ↦ (j : ℕ) < a).card ≤ a := by
    calc _ ≤ (Finset.range a).card :=
          Finset.card_le_card_of_injOn (fun j : Fin R ↦ (j : ℕ))
            (by intro j hj; simpa using hj) (fun x _ y _ h ↦ Fin.ext h)
      _ = a := Finset.card_range a
  exact_mod_cast card

private theorem et_ofReal (a b c d : ℕ) (l : ℝ) (hl : 0 ≤ l) :
    (a : ℝ≥0∞) * ((b : ℝ≥0∞) * ENNReal.ofReal l + (c : ℝ≥0∞)) + (d : ℝ≥0∞) =
      ENNReal.ofReal ((a : ℝ) * ((b : ℝ) * l + (c : ℝ)) + (d : ℝ)) := by
  have h1 : 0 ≤ (b : ℝ) * l + (c : ℝ) := add_nonneg (mul_nonneg (Nat.cast_nonneg _) hl)
    (Nat.cast_nonneg _)
  rw [ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) h1) (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg _) hl) (Nat.cast_nonneg _),
    ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  simp only [ENNReal.ofReal_natCast]

public theorem tableExp_roundTotalBound74_le {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (hΔ : 0 < ctx.Δ)
    (le : ctx.Δ ^ 2 ≤ n) (K : RoundConsts74) (cg : ℕ) (L : StaticData74 n)
    (j : Fin ctx.rounds) :
    tableExp n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ (roundTotalBound74 K cg ctx L j (view74Draw ctx j t) : ℝ≥0∞)) ≤
      (roundLegCoeff74 K cg ctx : ℝ≥0∞) * ENNReal.ofReal (legBound74 n ctx.Δ) +
        (roundConst74 K cg ctx L : ℝ≥0∞) +
        (((roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j : ℕ) : ℝ≥0∞) := by
  have pos : 0 < n := lt_of_lt_of_le (pow_pos hΔ 2) le
  rw [show (fun t ↦ (roundTotalBound74 K cg ctx L j (view74Draw ctx j t) : ℝ≥0∞)) = _ from
    funext fun t ↦ roundTotalBound74_cast K cg ctx L j (view74Draw ctx j t), tableExp_affine,
    tableExp_roundDrawCount ctx j pos le]
  have hX := tableExp_roundLegBudget_le paper hΔ le j
  calc _ ≤ (roundLegCoeff74 K cg ctx : ℝ≥0∞) * ENNReal.ofReal (legBound74 n ctx.Δ) +
        (roundRowCoeff74 K ctx : ℝ≥0∞) * (((2 * ctx.σ + 1) * ctx.Δ ^ 2 : ℕ) : ℝ≥0∞) +
        ((roundLegCoeff74 K cg ctx * ((ctx.σ + 1) * (n + 1)) + roundFixed74 K cg ctx L +
          (roundFactors74 K ctx.σ n).conv * layerCountUniv ctx L j : ℕ) : ℝ≥0∞) := by
        gcongr
    _ = _ := by
        simp only [roundConst74]
        push_cast
        ring

public theorem expect74_table_le {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (hΔ : 0 < ctx.Δ)
    (le : ctx.Δ ^ 2 ≤ n) (K : RoundConsts74) (cg : ℕ) (L : StaticData74 n) :
    ∑ t : Fin (table74Len ctx) → Bool, (∏ j, bernProb n (ctx.Δ ^ 2) (t j)) *
        (roundsCost74 K cg ctx L t : ℝ≥0∞) ≤
      ENNReal.ofReal (roundsBound74 K cg ctx L) := by
  change tableExp n (ctx.Δ ^ 2) (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ (roundsCost74 K cg ctx L t : ℝ≥0∞)) ≤ _
  have e : (fun t ↦ (roundsCost74 K cg ctx L t : ℝ≥0∞)) = fun t ↦
      ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        (roundTotalBound74 K cg ctx L j (view74Draw ctx j t) : ℝ≥0∞) else 0) := by
    funext t
    rw [roundsCost74, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [e, tableExp_sum]
  set G : ℝ≥0∞ := (roundLegCoeff74 K cg ctx : ℝ≥0∞) * ENNReal.ofReal (legBound74 n ctx.Δ) +
    (roundConst74 K cg ctx L : ℝ≥0∞) with hG
  set c := (roundFactors74 K ctx.σ n).conv
  have lay : ∑ j : Fin ctx.rounds, layerCountUniv ctx L j ≤ L.B * n := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ layerCountUniv ctx L j) ctx.rounds]
    exact (layerCountUniv_sum_le ctx L _).2
  calc _ ≤ ∑ j : Fin ctx.rounds, ((if (j : ℕ) < ctx.activeRounds then G else 0) +
          ((c * layerCountUniv ctx L j : ℕ) : ℝ≥0∞)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases h : (j : ℕ) < ctx.activeRounds
        · simp only [h, ite_true]
          exact tableExp_roundTotalBound74_le paper hΔ le K cg L j
        · simp [h, tableExp]
    _ = (∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then G else 0)) +
          ((c * ∑ j : Fin ctx.rounds, layerCountUniv ctx L j : ℕ) : ℝ≥0∞) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Nat.cast_sum]
    _ ≤ (ctx.activeRounds : ℝ≥0∞) * G + ((c * (L.B * n) : ℕ) : ℝ≥0∞) := by
        refine add_le_add (et_count_le _ _ G) ?_
        exact_mod_cast Nat.mul_le_mul_left c lay
    _ = ENNReal.ofReal (roundsBound74 K cg ctx L) := by
        rw [hG, et_ofReal _ _ _ _ _ (legBound74_nonneg n ctx.Δ)]
        rfl

public theorem expect74_table_lintegral_le {ctx : Section74Context n}
    (paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ) (hΔ : 0 < ctx.Δ)
    (le : ctx.Δ ^ 2 ≤ n) (K : RoundConsts74) (cg : ℕ) (L : StaticData74 n) :
    ∫⁻ tape, (roundsCost74 K cg ctx L (bernOutcomeVec n (ctx.Δ ^ 2) (table74Len ctx) tape) :
        ℝ≥0∞) ∂fairTape ≤
      ENNReal.ofReal (roundsBound74 K cg ctx L) := by
  calc _ = tableExp n (ctx.Δ ^ 2) (table74Len ctx)
          (fun t ↦ (roundsCost74 K cg ctx L t : ℝ≥0∞)) :=
        (tableExp_eq_lintegral _ _ _ _).symm
    _ ≤ _ := expect74_table_le paper hΔ le K cg L

end main

end BaselineAudit

#print axioms BaselineAudit.tableExp_eq_lintegral
#print axioms BaselineAudit.tableExp_const
#print axioms BaselineAudit.tableExp_mass
#print axioms BaselineAudit.tableExp_affine
#print axioms BaselineAudit.tableExp_sum
#print axioms BaselineAudit.tableExp_mono
#print axioms BaselineAudit.tableExp_hit
#print axioms BaselineAudit.tableExp_card_slice
#print axioms BaselineAudit.legBound74_nonneg
#print axioms BaselineAudit.roundTotal_le_roundTotalBound74
#print axioms BaselineAudit.roundsLoop_le_roundsCost74
#print axioms BaselineAudit.roundTotalBound74_cast
#print axioms BaselineAudit.tableExp_roundDrawCount
#print axioms BaselineAudit.tableExp_roundLegBudget_le
#print axioms BaselineAudit.tableExp_roundTotalBound74_le
#print axioms BaselineAudit.expect74_table_le
#print axioms BaselineAudit.expect74_table_lintegral_le
