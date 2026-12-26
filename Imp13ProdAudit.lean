module

public import Imp13AsymptoticAudit
public import Imp12Param31Audit
public import Imp12Param31ThresholdAudit
public import Imp11ViewStepAudit
public import Imp11GlobalBudgetAudit
public import Expect74TableAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory UDG UDG.Ram UDG.Spec
open scoped ENNReal

section Counts

variable {n : ℕ}

public theorem pd31_tableExp_card_filter (m r N : ℕ) {ι : Type*} (s : Finset ι)
    (idx : ι → Fin N) :
    tableExp m r N (fun t ↦ ((s.filter fun i ↦ t (idx i) = true).card : ℝ≥0∞)) =
      (s.card : ℝ≥0∞) * bernProb m r true := by
  have e : (fun t : Fin N → Bool ↦ ((s.filter fun i ↦ t (idx i) = true).card : ℝ≥0∞)) =
      fun t ↦ ∑ i ∈ s, (if t (idx i) = true then (1 : ℝ≥0∞) else 0) := by
    funext t
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [e, tableExp_sum]
  simp_rw [tableExp_hit]
  simp [Finset.sum_const, nsmul_eq_mul]

public theorem pd31_card_mul_hit_le {s c r : ℕ} (pos : 0 < n) (le : r ≤ n) (hs : s ≤ c * n) :
    (s : ℝ≥0∞) * bernProb n r true ≤ ENNReal.ofReal ((c : ℝ) * r) := by
  rw [bernProb_true pos le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have npos : (0 : ℝ) < n := by exact_mod_cast pos
  have h : (s : ℝ) ≤ c * n := by exact_mod_cast hs
  calc (s : ℝ) * ((r : ℝ) / n) ≤ (c * n) * ((r : ℝ) / n) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = c * r := by field_simp

public theorem pd31_tableExp_famZ31_le (ctx : Section74Context n) {r : ℕ} (pos : 0 < n)
    (le : r ≤ n) (j : Fin ctx.rounds) (f : RoundRowFamily) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ (famZ31 ctx t j f : ℝ≥0∞)) ≤
      ENNReal.ofReal (r : ℝ) := by
  have h := pd31_tableExp_card_filter n r _ (famRows ctx.σ n f) (roundTableIndex j)
  unfold famZ31
  rw [h]
  have hc : (famRows ctx.σ n f).card ≤ 1 * n := by
    rw [one_mul]; exact roundTag_card_le ctx.σ n f
  simpa using pd31_card_mul_hit_le pos le hc

public theorem pd31_tableExp_gordZ31_le (ctx : Section74Context n) {r : ℕ} (pos : 0 < n)
    (le : r ≤ n) (o : GOrd ctx.rounds ctx.σ) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ (gordZ31 ctx t o : ℝ≥0∞)) ≤
      ENNReal.ofReal (3 * (r : ℝ)) := by
  have h := pd31_tableExp_card_filter n r _ (viewRows (roundTag ctx.σ n) o.view)
    (roundTableIndex (o.round (rounds31_pos ctx)))
  unfold gordZ31
  rw [h]
  have hc : (viewRows (roundTag ctx.σ n) o.view).card ≤ 3 * n :=
    viewRows_card_le (roundTag ctx.σ n) o.view n (fun f _ => roundTag_card_le ctx.σ n f)
  simpa using pd31_card_mul_hit_le pos le hc

private theorem pd31_ofReal_rep (r : ℝ) (hr : 0 ≤ r) :
    ((5 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r + ((4 : ℕ) : ℝ≥0∞)) ^ 4 =
      ENNReal.ofReal (5 * (r + 4) ^ 4) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add hr (by norm_num)]
  norm_num

public theorem pd31_tableExp_repQ31_le (ctx : Section74Context n) {r : ℕ} (pos : 0 < n)
    (rpos : 0 < r) (le : r ≤ n) (j : Fin ctx.rounds) (f : RoundRowFamily) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ (repQ31 ctx t j f : ℝ≥0∞)) ≤
      ENNReal.ofReal (5 * ((r : ℝ) + 4) ^ 4) := by
  have := isProbabilityMeasure_fairTape
  set N := ctx.rounds * ((2 * ctx.σ + 1) * n)
  have key := lintegral_card_famRep_le (μ := fairTape) (ordChoices (⟨0, pos⟩ : Fin n))
    (famRows ctx.σ n f) (roundTag_card_le ctx.σ n f)
    (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ) 5 4
    (famRows_dualTraces_le ctx.point ctx.kind (ctx.radius j) ctx.σ f)
    (raw := fun i ω ↦ bernOutcome n r (roundTableIndex j i : ℕ) ω)
    (iIndepFun_reindex (iIndepFun_bernOutcome n r N) (roundTableIndex_injective j))
    (fun i ↦ measurable_bernOutcome _ _ _) (r : ℝ) (by exact_mod_cast rpos)
    (by exact_mod_cast le) (fun i ↦ fairTape_bernOutcome_false pos le _)
  rw [tableExp_eq_lintegral]
  refine (le_of_eq (lintegral_congr fun ω ↦ ?_)).trans
    (key.trans (le_of_eq (pd31_ofReal_rep _ (Nat.cast_nonneg _))))
  simp only [repQ31, rep31, pos, ↓reduceDIte]
  rfl

end Counts

section Views

variable {n : ℕ}

public theorem pd31_measurable (m r N : ℕ) (F : (Fin N → Bool) → ℝ≥0∞) :
    Measurable fun ω ↦ F (bernOutcomeVec m r N ω) :=
  (measurable_of_countable F).comp (measurable_bernOutcomeVec m r N)

public theorem pd31_lintegral_views31Count_le (ctx : Section74Context n) {r : ℕ} (pos : 0 < n)
    (rpos : 0 < r) (le : r ≤ n) (j : Fin ctx.rounds) :
    ∫⁻ ω, (views31Count ctx (bernOutcomeVec n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) ω) j :
        ℝ≥0∞) ∂fairTape ≤ ENNReal.ofReal (as31Views ctx.σ r) := by
  have := isProbabilityMeasure_fairTape
  refine as31_lintegral_views31Count_le fairTape ctx
    (fun ω ↦ bernOutcomeVec n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) ω) j (Nat.cast_nonneg r)
    (fun o ↦ pd31_measurable n r _ (fun b ↦ (gordZ31 ctx b o : ℝ≥0∞)))
    (fun f ↦ pd31_measurable n r _ (fun b ↦ (famZ31 ctx b j f : ℝ≥0∞)))
    (fun f ↦ pd31_measurable n r _ (fun b ↦ (repQ31 ctx b j f : ℝ≥0∞))) ?_ ?_ ?_
  · intro o
    exact le_of_eq_of_le (tableExp_eq_lintegral n r _ (fun t ↦ (gordZ31 ctx t o : ℝ≥0∞))).symm
      (pd31_tableExp_gordZ31_le ctx pos le o)
  · intro f
    refine le_of_eq_of_le (tableExp_eq_lintegral n r _ (fun t ↦ (famZ31 ctx t j f : ℝ≥0∞))).symm
      ((pd31_tableExp_famZ31_le ctx pos le j f).trans (ENNReal.ofReal_le_ofReal ?_))
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith
  · intro f
    exact le_of_eq_of_le (tableExp_eq_lintegral n r _ (fun t ↦ (repQ31 ctx t j f : ℝ≥0∞))).symm
      (pd31_tableExp_repQ31_le ctx pos rpos le j f)

public theorem pd31_count_le (R a : ℕ) (G : ℝ≥0∞) :
    ∑ j : Fin R, (if (j : ℕ) < a then G else 0) ≤ (a : ℝ≥0∞) * G := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul' ?_ le_rfl
  have card : (Finset.univ.filter fun j : Fin R ↦ (j : ℕ) < a).card ≤ a := by
    calc _ ≤ (Finset.range a).card :=
          Finset.card_le_card_of_injOn (fun j : Fin R ↦ (j : ℕ))
            (by intro j hj; simpa using hj) (fun x _ y _ h ↦ Fin.ext h)
      _ = a := Finset.card_range a
  exact_mod_cast card

public theorem pd31_tableExp_views_le (ctx : Section74Context n) {r : ℕ} (pos : 0 < n)
    (rpos : 0 < r) (le : r ≤ n) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then views31Count ctx t j else 0) : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((ctx.activeRounds : ℝ) * as31Views ctx.σ r) := by
  have e : (fun t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool ↦ ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then views31Count ctx t j else 0) : ℕ) : ℝ≥0∞)) =
      fun t ↦ ∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then (views31Count ctx t j : ℝ≥0∞) else 0) := by
    funext t
    rw [Nat.cast_sum]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [e, tableExp_sum]
  calc _ ≤ ∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then ENNReal.ofReal (as31Views ctx.σ r) else 0) := by
        refine sum_le_sum fun j _ ↦ ?_
        by_cases h : (j : ℕ) < ctx.activeRounds
        · simp only [h, ↓reduceIte]
          exact le_of_eq_of_le (tableExp_eq_lintegral n r _ _)
            (pd31_lintegral_views31Count_le ctx pos rpos le j)
        · simp [h, tableExp]
    _ ≤ (ctx.activeRounds : ℝ≥0∞) * ENNReal.ofReal (as31Views ctx.σ r) := pd31_count_le _ _ _
    _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end Views

section Legs

variable {n : ℕ}

public theorem pd31_uavg_legs_eq (ctx : Section74Context n) (L : StaticData74 n) (hn : 0 < n)
    (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) :
    uavg (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        ∑ leg : RoundLeg ctx.σ, legCost31 ctx L t u j leg else 0) : ℕ) : ℝ)) =
      ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        uavg (fun x : RoundTape ctx.σ n j (fun _ ↦ S31 n) (fun _ ↦ D31 n) ↦
          ((∑ leg : RoundLeg ctx.σ, leg.cost ctx L (ordChoices (⟨0, hn⟩ : Fin n)) j
            (fun _ ↦ S31 n) (fun _ ↦ D31 n) (roundSeed31 ctx hn j) t x : ℕ) : ℝ)) else 0) := by
  have e : (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      ∑ leg : RoundLeg ctx.σ, legCost31 ctx L t u j leg else 0) : ℕ) : ℝ)) =
      fun u ↦ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        ((∑ leg : RoundLeg ctx.σ, legCost31 ctx L t u j leg : ℕ) : ℝ) else 0) := by
    funext u
    rw [Nat.cast_sum]
    exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [e, uavg_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : (j : ℕ) < ctx.activeRounds
  · simp only [h, ↓reduceIte]
    rw [← uavg_roundTape31 ctx hn j]
    congr 1
    funext u
    simp only [legCost31_eq_ledger ctx L hn]
  · simp only [h, ↓reduceIte]
    unfold uavg
    simp

public theorem pd31_tableExp_sum_ite (m r N : ℕ) {R : ℕ} (a : ℕ)
    (g : Fin R → (Fin N → Bool) → ℝ) (hg : ∀ j t, 0 ≤ g j t) :
    tableExp m r N (fun t ↦ ENNReal.ofReal (∑ j : Fin R, if (j : ℕ) < a then g j t else 0)) =
      ∑ j ∈ univ.filter (fun j : Fin R ↦ (j : ℕ) < a),
        ∫⁻ ω, ENNReal.ofReal (g j (bernOutcomeVec m r N ω)) ∂fairTape := by
  have e : (fun t ↦ ENNReal.ofReal (∑ j : Fin R, if (j : ℕ) < a then g j t else 0)) =
      fun t ↦ ∑ j ∈ univ.filter (fun j : Fin R ↦ (j : ℕ) < a), ENNReal.ofReal (g j t) := by
    funext t
    rw [← sum_filter, ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hg j t)]
  rw [e, tableExp_sum]
  exact sum_congr rfl fun j _ ↦ tableExp_eq_lintegral _ _ _ _

public theorem pd31_hD (n : ℕ) : n ≤ shrinkB 25 8 * 2 ^ D31 n := by
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have h2 : 2 ^ Nat.clog 2 n ≤ shrinkB 25 8 * 2 ^ Nat.clog 2 n :=
    Nat.le_mul_of_pos_left _ (by unfold shrinkB; norm_num)
  exact h1.trans h2

public theorem pd31_tableExp_legs_le {ε : ℝ} (hε : 0 < ε) :
    ∃ Kx : ℝ, 0 < Kx ∧ ∀ (n : ℕ) (ctx : Section74Context n) (L : StaticData74 n), 1 ≤ n →
      ctx.σ = 36 → ctx.Δ = p31Delta n → L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      tableExp n (p31Rho n) (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ENNReal.ofReal
        (uavg (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          ∑ leg : RoundLeg ctx.σ, legCost31 ctx L t u j leg else 0) : ℕ) : ℝ)))) ≤
        ENNReal.ofReal (Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)) := by
  obtain ⟨C, hC, h⟩ := p31_ledger_asymptotic (half_pos hε)
  have hrc := roundConst_nonneg 36
  refine ⟨(roundConst 36 + 1) * C, by positivity, fun n ctx L hn hσ hΔ hB ↦ ?_⟩
  have := isProbabilityMeasure_fairTape
  have pos : 0 < n := hn
  have le : p31Rho n ≤ n := p31Rho_le_self n
  have key := h n ctx L (μ := fairTape)
    (raw := fun k ω ↦ bernOutcome n (p31Rho n) (k : ℕ) ω)
    (iIndepFun_bernOutcome n (p31Rho n) (ctx.rounds * ((2 * ctx.σ + 1) * n)))
    (fun k ↦ measurable_bernOutcome _ _ _) (fun k ↦ fairTape_bernOutcome_false pos le _) hn hΔ hB
    (ordChoices (⟨0, pos⟩ : Fin n)) (fun _ _ ↦ S31 n) (fun _ _ ↦ D31 n)
    (fun j ↦ roundSeed31 ctx pos j) (fun _ _ ↦ le_rfl) (fun _ _ ↦ pd31_hD n)
  rw [show roundConst ctx.σ = roundConst 36 by rw [hσ]] at key
  simp_rw [pd31_uavg_legs_eq ctx L pos]
  rw [pd31_tableExp_sum_ite n (p31Rho n) _ ctx.activeRounds _
    (fun j t ↦ uavg_natCast_nonneg _)]
  exact key

end Legs

section Loop

variable {n : ℕ}

public theorem pd31_lintegral_eq (m r N : ℕ) (F : (Fin N → Bool) → ℝ≥0∞) :
    ∑ t : Fin N → Bool, (∏ k, bernProb m r (t k)) * F t =
      ∫⁻ ω, F (bernOutcomeVec m r N ω) ∂fairTape :=
  tableExp_eq_lintegral m r N F

public theorem pd31_tableExp_affine_le {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] (m r N : ℕ)
    (D a b : ℕ) (F : (Fin N → Bool) → Ω' → ℕ) (G : (Fin N → Bool) → ℕ) {X Y : ℝ}
    (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hX : tableExp m r N (fun t ↦ ENNReal.ofReal (uavg (fun u ↦ (F t u : ℝ)))) ≤
      ENNReal.ofReal X)
    (hY : tableExp m r N (fun t ↦ (G t : ℝ≥0∞)) ≤ ENNReal.ofReal Y) :
    tableExp m r N (fun t ↦ ENNReal.ofReal (uavg (fun u ↦ ((D + a * F t u + b * G t : ℕ) : ℝ)))) ≤
      ENNReal.ofReal ((D : ℝ) + a * X + b * Y) := by
  have pt : ∀ t, ENNReal.ofReal (uavg (fun u ↦ ((D + a * F t u + b * G t : ℕ) : ℝ))) =
      (a : ℝ≥0∞) * ENNReal.ofReal (uavg (fun u ↦ (F t u : ℝ))) + (b : ℝ≥0∞) * (G t : ℝ≥0∞) +
        (D : ℝ≥0∞) := by
    intro t
    have e : (fun u ↦ ((D + a * F t u + b * G t : ℕ) : ℝ)) =
        fun u ↦ ((D : ℝ) + b * G t) + (a : ℝ) * (F t u : ℝ) := by
      funext u; push_cast; ring
    have h0 : 0 ≤ uavg (fun u ↦ (F t u : ℝ)) := uavg_natCast_nonneg _
    rw [e, uavg_add (fun _ ↦ (D : ℝ) + b * G t) (fun u ↦ (a : ℝ) * F t u), uavg_const,
      uavg_mul_left, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp only [ENNReal.ofReal_natCast]
    ring
  simp_rw [pt]
  rw [tableExp_affine]
  calc _ ≤ (a : ℝ≥0∞) * ENNReal.ofReal X + (b : ℝ≥0∞) * ENNReal.ofReal Y + (D : ℝ≥0∞) := by
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
        simp only [ENNReal.ofReal_natCast]
        ring

public theorem pd31_expected_loop_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (m r : ℕ) {X Y : ℝ} (X0 : 0 ≤ X) (Y0 : 0 ≤ Y)
    (hX : tableExp m r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ENNReal.ofReal
      (uavg (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        ∑ leg : RoundLeg ctx.σ, legCost31 ctx L t u j leg else 0) : ℕ) : ℝ)))) ≤ ENNReal.ofReal X)
    (hY : tableExp m r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then views31Count ctx t j else 0) : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal Y) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb m r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round31Charge K cg ctx L t u j else 0) : ℕ) : ℝ))) ≤
      ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          round31Det K cg ctx L j else 0) : ℕ) : ℝ) +
        (round31Coef K cg n : ℝ) * X + (viewsUnit31 K.T cg n : ℝ) * Y) := by
  have : Nonempty (Draws31 ctx) := ⟨fun _ _ ↦ ⟨0, by omega⟩⟩
  show tableExp m r _ _ ≤ _
  simp_rw [as31_loopCharge_eq K cg ctx L]
  exact pd31_tableExp_affine_le m r _ _ _ _ _ _ X0 Y0 hX hY

end Loop

section Main

public theorem pd31_mainPath {ε : ℝ} (hε : 0 < ε) :
    ∃ Kx : ℝ, 0 < Kx ∧ ∀ (n : ℕ), p31tN0 ≤ n → ∀ (ctx : Section74Context n)
      (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p31Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) → ∀ (K : RoundConsts74) (cg : ℕ),
      ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
          (∏ k, bernProb n (p31Delta n ^ 2) (t k)) *
          ENNReal.ofReal (uavg (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then round31Charge K cg ctx L t u j else 0) : ℕ) :
              ℝ))) ≤
        ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            round31Det K cg ctx L j else 0) : ℕ) : ℝ) +
          (round31Coef K cg n : ℝ) * (Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)) +
          (viewsUnit31 K.T cg n : ℝ) * ((ctx.activeRounds : ℝ) * as31Views 36 (p31Rho n))) := by
  obtain ⟨Kx, Kx0, hX⟩ := pd31_tableExp_legs_le hε
  refine ⟨Kx, Kx0, fun n hn ctx L hσ hΔ hB K cg ↦ ?_⟩
  have flag := p31t_smallFlag_of_threshold hn
  have pos : 0 < n := p31t_main_pos flag
  have rpos : 0 < p31Rho n := p31t_main_rho_pos flag
  have le : p31Rho n ≤ n := p31Rho_le_self n
  rw [← p31t_main_rho_eq flag]
  have hV : as31Views ctx.σ (p31Rho n) = as31Views 36 (p31Rho n) := by rw [hσ]
  have Y0 : 0 ≤ (ctx.activeRounds : ℝ) * as31Views 36 (p31Rho n) := by
    unfold as31Views; positivity
  refine pd31_expected_loop_le K cg ctx L pos n (p31Rho n) (by positivity) Y0
    (hX n ctx L pos hσ hΔ hB) ?_
  rw [← hV]
  exact pd31_tableExp_views_le ctx pos rpos le

public theorem pd31_total {ε : ℝ} (hε : 0 < ε) (cB cU cg : ℕ) {C C1 : ℝ} (hC : 0 ≤ C)
    (hC1 : 0 ≤ C1) {Ke : ℝ} (hKe : 0 ≤ Ke) :
    ∃ Cst : ℝ, 0 < Cst ∧ ∀ ε' : ℝ, 0 ≤ ε' → ε' ≤ ε / 4 → ∀ n : ℕ, p31tN0 ≤ n →
      ∀ (ctx : Section74Context n) (L : StaticData74 n), ctx.σ = 36 → ctx.Δ = p31Delta n →
      L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) →
      ∀ E : ℝ, 0 ≤ E → E ≤ Ke * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2) →
        ENNReal.ofReal ((prefixSteps31X n : ℝ) + ((33 * table74Len ctx + 1 : ℕ) : ℝ) +
            ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + E) +
          ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
            (∏ k, bernProb n (p31Delta n ^ 2) (t k)) *
            ENNReal.ofReal (uavg (fun u : Draws31 ctx ↦ ((∑ j : Fin ctx.rounds,
              (if (j : ℕ) < ctx.activeRounds then
                round31Charge (queryConsts74 (bfsSteps74 cB) C C1 ε' n cU) cg ctx L t u j
                else 0) : ℕ) : ℝ))) ≤
        ENNReal.ofReal (Cst * (n : ℝ) ^ ((31 : ℝ) / 16 + ε)) := by
  obtain ⟨Kx, Kx0, hP⟩ := pd31_mainPath hε
  obtain ⟨Cst, Cst0, hT⟩ := as31_total hε cB cU cg hC hC1 Kx0.le hKe
  refine ⟨Cst, Cst0, fun ε' h0 h1 n hn ctx L hσ hΔ hB E E0 hE ↦ ?_⟩
  have n1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  set K := queryConsts74 (bfsSteps74 cB) C C1 ε' n cU
  have hKT : K.T = bfsSteps74 cB := rfl
  have bound := hP n hn ctx L hσ hΔ hB K cg
  rw [hKT] at bound
  set X := Kx * (n : ℝ) ^ ((31 : ℝ) / 16 + ε / 2)
  set Y := (ctx.activeRounds : ℝ) * as31Views 36 (p31Rho n)
  have tot := hT ε' h0 h1 n n1 ctx L hσ hΔ hB X Y E le_rfl le_rfl hE
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by unfold Y as31Views; positivity
  set P := (prefixSteps31X n : ℝ) + ((33 * table74Len ctx + 1 : ℕ) : ℝ) +
    ((cg * (ctx.activeRounds + 1) : ℕ) : ℝ) + E
  set Q := ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      round31Det K cg ctx L j else 0) : ℕ) : ℝ) + (round31Coef K cg n : ℝ) * X +
    (viewsUnit31 (bfsSteps74 cB) cg n : ℝ) * Y
  have P0 : 0 ≤ P := by positivity
  have Q0 : 0 ≤ Q := by positivity
  calc ENNReal.ofReal P + _ ≤ ENNReal.ofReal P + ENNReal.ofReal Q := add_le_add le_rfl bound
    _ = ENNReal.ofReal (P + Q) := (ENNReal.ofReal_add P0 Q0).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by simp only [P, Q]; linarith)

end Main

#print axioms pd31_tableExp_card_filter
#print axioms pd31_card_mul_hit_le
#print axioms pd31_tableExp_famZ31_le
#print axioms pd31_tableExp_gordZ31_le
#print axioms pd31_tableExp_repQ31_le
#print axioms pd31_measurable
#print axioms pd31_lintegral_views31Count_le
#print axioms pd31_count_le
#print axioms pd31_tableExp_views_le
#print axioms pd31_uavg_legs_eq
#print axioms pd31_tableExp_sum_ite
#print axioms pd31_hD
#print axioms pd31_tableExp_legs_le
#print axioms pd31_lintegral_eq
#print axioms pd31_tableExp_affine_le
#print axioms pd31_expected_loop_le
#print axioms pd31_mainPath
#print axioms pd31_total

end ImproveAudit
