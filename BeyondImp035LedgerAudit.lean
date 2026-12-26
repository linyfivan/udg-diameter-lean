module

public import BeyondImp033LedgerAudit
public import BeyondImp035ChargeAudit
public import BeyondImp035BridgeAudit
public import BeyondImp035Conv31Audit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp035Ledger

open Finset BaselineAudit ImproveAudit BeyondImp033Spec BeyondImp033Charge BeyondImp033Bridge
  BeyondImp033Expect BeyondImp033Route BeyondImp033Q5 BeyondImp033Conv BeyondImp033Layout
  BeyondImp033Ord MeasureTheory UDG UDG.Ram UDG.Spec ProbabilityTheory
  BeyondImp033Ledger BeyondImp035Partition BeyondImp035Spec BeyondImp035Charge BeyondImp035Bridge
  BeyondImp035Conv31
open scoped ENNReal

section Round

variable {n : ℕ}

@[expose] public noncomputable def excFam35 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) : ℕ :=
  ∑ P ∈ selected35 ctx L, ∑ v ∈ L.piece P, excCount33 ctx L raw j P f v

@[expose] public noncomputable def roundTab35 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds) : ℕ :=
  round33Coef K cg n * (n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) +
      callFamSum33 ctx.σ (excFam35 ctx L raw j)) +
    viewsUnit31 K.T cg n * viewsTab33 ctx raw j

@[expose] public noncomputable def roundDet35 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (j : Fin ctx.rounds) : ℕ :=
  round35Det K cg ctx L j + round33Coef K cg n * (bdUpdates35 ctx L j +
      piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
    views33Det K.T cg ctx j

public theorem sum_calls_q_le35 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ P ∈ selected35 ctx L,
        piece33Calls ctx L u j P (fun f I _ _ ↦ I.card * repQ31 ctx raw j f) ≤
      n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by
  calc _ ≤ ∑ P ∈ selected35 ctx L,
        (L.piece P).card * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by
        refine sum_le_sum fun P _ ↦ ?_
        calc _ ≤ piece33Calls ctx L u j P
              (fun f _ _ _ ↦ (L.piece P).card * repQ31 ctx raw j f) :=
              piece33Calls_le_of_sub ctx L u j P fun f I _ _ hI ↦
                Nat.mul_le_mul_right _ (card_le_card hI)
          _ = callFamSum33 ctx.σ (fun f ↦ (L.piece P).card * repQ31 ctx raw j f) :=
              piece33Calls_fam ctx L u j P _
          _ = _ := (callFamSum33_map (AddMonoidHom.mulLeft (L.piece P).card) ctx.σ _).symm
    _ = (∑ P ∈ selected35 ctx L, (L.piece P).card) *
          callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) := by rw [sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (as31_sum_piece_card_le L _)

public theorem sum_calls_exc_le35 (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx)
    (j : Fin ctx.rounds) :
    ∑ P ∈ selected35 ctx L,
        piece33Calls ctx L u j P (fun f I _ _ ↦ ∑ v ∈ I, excCount33 ctx L raw j P f v) ≤
      callFamSum33 ctx.σ (excFam35 ctx L raw j) := by
  calc _ ≤ ∑ P ∈ selected35 ctx L,
        callFamSum33 ctx.σ (fun f ↦ ∑ v ∈ L.piece P, excCount33 ctx L raw j P f v) :=
        sum_le_sum fun P _ ↦ (piece33Calls_le_of_sub ctx L u j P fun f I _ _ hI ↦
          sum_le_sum_of_subset hI).trans_eq (piece33Calls_fam ctx L u j P _)
    _ = _ := callFamSum33_sum _ _ _

public theorem round35Charge_le_split (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (u : Draws33 ctx) (j : Fin ctx.rounds) :
    round35Charge K cg ctx L raw u j ≤
      roundDet35 K cg ctx L j + 5 * round33Coef K cg n * runs33 ctx j u +
        roundTab35 K cg ctx L raw j := by
  have h := round35Charge_le_runs33 K cg ctx L raw u j
  have hq := sum_calls_q_le35 ctx L raw u j
  have he := sum_calls_exc_le35 ctx L raw u j
  rw [views33Charge_eq] at h
  calc _ ≤ _ := h
    _ ≤ round33Coef K cg n * (5 * runs33 ctx j u + bdUpdates35 ctx L j +
            piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card +
            n * callFamSum33 ctx.σ (fun f ↦ repQ31 ctx raw j f) +
            callFamSum33 ctx.σ (excFam35 ctx L raw j)) +
          round35Det K cg ctx L j +
          (views33Det K.T cg ctx j + viewsUnit31 K.T cg n * viewsTab33 ctx raw j) := by
        gcongr
    _ = _ := by unfold roundDet35 roundTab35; ring

end Round

section TableRound

variable {n : ℕ}

public theorem tableExp_excFam35_le (ctx : Section74Context n) (L : StaticData74 n) {r : ℕ}
    (hn : 0 < n) (rpos : 0 < r) (le : r ≤ n) (j : Fin ctx.rounds) {f : RoundRowFamily}
    (hf : Sched33 ctx.σ f) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ (excFam35 ctx L t j f : ℝ≥0∞)) ≤ ENNReal.ofReal (excBudget n r) := by
  obtain ⟨s, hs⟩ := exists_slotFamily ctx.σ f hf
  have := isProbabilityMeasure_fairTape
  have key := lintegral_sum_exc_le (μ := fairTape)
    (raw := fun (k : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n))) ω ↦ bernOutcome n r (k : ℕ) ω)
    (iIndepFun_bernOutcome n r _) (fun k ↦ measurable_bernOutcome _ _ _) (r : ℝ)
    (by exact_mod_cast rpos) (by exact_mod_cast le) (fun k ↦ fairTape_bernOutcome_false hn le _)
    ctx.point ctx.kind (ctx.radius j) f (ordChoices (⟨0, hn⟩ : Fin n)) j (selected35 ctx L)
    (fun P ↦ callRows33 s (L.piece P)) (pieceGround74 ctx L) (fun P _ ↦ callRows33_sub hs _)
    (callRows33_disjoint s L _ _ fun P _ ↦ subset_rfl)
  rw [tableExp_eq_lintegral]
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) key
  simp only [excFam35, sum_excCount33_eq ctx L hn _ j _ hs, Nat.cast_sum]
  rfl

public theorem tableExp_roundTab35_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) {r : ℕ} (hn : 0 < n) (rpos : 0 < r) (le : r ≤ n) (j : Fin ctx.rounds) :
    tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n))
        (fun t ↦ (roundTab35 K cg ctx L t j : ℝ≥0∞)) ≤
      ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) := by
  set N := ctx.rounds * ((2 * ctx.σ + 1) * n)
  set C := piece33CallCount ctx.σ
  set Q : ℝ := 5 * ((r : ℝ) + 4) ^ 4
  set J := excBudget n (r : ℝ)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hQ0 : 0 ≤ Q := by positivity
  have hJ0 : 0 ≤ J := excBudget_nonneg hn (by exact_mod_cast rpos)
  have hA : tableExp n r N (fun t ↦ callFamSum33 ctx.σ (fun f ↦ (repQ31 ctx t j f : ℝ≥0∞))) ≤
      ENNReal.ofReal (C * Q) := by
    rw [tableExp_callFamSum33 ctx.σ (fun f t ↦ (repQ31 ctx t j f : ℝ≥0∞))]
    calc _ ≤ callFamSum33 ctx.σ (fun _ ↦ ENNReal.ofReal Q) :=
          callFamSum33_le _ fun f _ ↦ pd31_tableExp_repQ31_le ctx hn rpos le j f
      _ = _ := by rw [callFamSum33_const, natCast_mul_ofReal]
  have hB : tableExp n r N
      (fun t ↦ callFamSum33 ctx.σ (fun f ↦ (excFam35 ctx L t j f : ℝ≥0∞))) ≤
      ENNReal.ofReal (C * J) := by
    rw [tableExp_callFamSum33 ctx.σ (fun f t ↦ (excFam35 ctx L t j f : ℝ≥0∞))]
    calc _ ≤ callFamSum33 ctx.σ (fun _ ↦ ENNReal.ofReal J) :=
          callFamSum33_le _ fun f hf ↦ tableExp_excFam35_le ctx L hn rpos le j hf
      _ = _ := by rw [callFamSum33_const, natCast_mul_ofReal]
  have hpair : ∀ f, tableExp n r N
      (fun t ↦ ((famZ31 ctx t j f + repQ31 ctx t j f : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((r : ℝ) + Q) := by
    intro f
    simp only [Nat.cast_add]
    rw [tableExp_add', ENNReal.ofReal_add hr0 hQ0]
    exact add_le_add (pd31_tableExp_famZ31_le ctx hn le j f)
      (pd31_tableExp_repQ31_le ctx hn rpos le j f)
  have hV : tableExp n r N (fun t ↦ (viewsTab33 ctx t j : ℝ≥0∞)) ≤
      ENNReal.ofReal ((3 * ctx.σ + 2) * ((r : ℝ) + Q)) := by
    have e : (fun t ↦ (viewsTab33 ctx t j : ℝ≥0∞)) = fun t ↦
        ∑ f ∈ roundFams31 ctx, ((famZ31 ctx t j f + repQ31 ctx t j f : ℕ) : ℝ≥0∞) +
          ((famZ31 ctx t j (.cumulative ctx.σ) + repQ31 ctx t j (.cumulative ctx.σ) : ℕ) :
            ℝ≥0∞) := by
      funext t
      unfold viewsTab33
      rw [Nat.cast_add, Nat.cast_sum]
    have hc : (((roundFams31 ctx).card : ℝ≥0∞) + 1) ≤ ((3 * ctx.σ + 2 : ℕ) : ℝ≥0∞) := by
      have := as31_card_roundFams_le ctx
      exact_mod_cast (by omega : (roundFams31 ctx).card + 1 ≤ 3 * ctx.σ + 2)
    rw [e, tableExp_add', tableExp_sum]
    calc _ ≤ ∑ _f ∈ roundFams31 ctx, ENNReal.ofReal ((r : ℝ) + Q) +
          ENNReal.ofReal ((r : ℝ) + Q) := add_le_add (sum_le_sum fun f _ ↦ hpair f) (hpair _)
      _ = (((roundFams31 ctx).card : ℝ≥0∞) + 1) * ENNReal.ofReal ((r : ℝ) + Q) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ((3 * ctx.σ + 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((r : ℝ) + Q) := mul_le_mul_left hc _
      _ = _ := by rw [natCast_mul_ofReal]; push_cast; ring_nf
  have e : (fun t ↦ (roundTab35 K cg ctx L t j : ℝ≥0∞)) = fun t ↦
      (round33Coef K cg n : ℝ≥0∞) *
          ((n : ℝ≥0∞) * callFamSum33 ctx.σ (fun f ↦ (repQ31 ctx t j f : ℝ≥0∞)) +
            callFamSum33 ctx.σ (fun f ↦ (excFam35 ctx L t j f : ℝ≥0∞))) +
        (viewsUnit31 K.T cg n : ℝ≥0∞) * (viewsTab33 ctx t j : ℝ≥0∞) := by
    funext t
    unfold roundTab35
    push_cast
    rw [callFamSum33_cast, callFamSum33_cast]
  rw [e, tableExp_add', tableExp_const_mul, tableExp_const_mul, tableExp_add',
    tableExp_const_mul]
  have h1 : (0 : ℝ) ≤ (n : ℝ) * (C * Q) := by positivity
  have h2 : (0 : ℝ) ≤ C * J := mul_nonneg (Nat.cast_nonneg _) hJ0
  have h3 : (0 : ℝ) ≤ (round33Coef K cg n : ℝ) * ((n : ℝ) * (C * Q) + C * J) := by positivity
  have h4 : (0 : ℝ) ≤ (viewsUnit31 K.T cg n : ℝ) * ((3 * ctx.σ + 2) * ((r : ℝ) + Q)) := by
    positivity
  calc _ ≤ (round33Coef K cg n : ℝ≥0∞) * ((n : ℝ≥0∞) * ENNReal.ofReal (C * Q) +
          ENNReal.ofReal (C * J)) +
        (viewsUnit31 K.T cg n : ℝ≥0∞) * ENNReal.ofReal ((3 * ctx.σ + 2) * ((r : ℝ) + Q)) := by
        gcongr
    _ = _ := by
        rw [natCast_mul_ofReal n, ← ENNReal.ofReal_add h1 h2, natCast_mul_ofReal,
          natCast_mul_ofReal, ← ENNReal.ofReal_add h3 h4]
        rfl

end TableRound

section Loop

variable {n : ℕ}

public theorem ld35_expected_loop_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ) {r : ℕ} (rpos : 0 < r) (le : r ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round35Charge K cg ctx L t u j else 0) : ℕ) :
            ℝ))) ≤
      ENNReal.ofReal (((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          roundDet35 K cg ctx L j else 0) : ℕ) : ℝ) +
        5 * (round33Coef K cg n : ℝ) * runsBound35 ctx.σ n ctx.Δ +
        (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r) := by
  have : Nonempty (Draws33 ctx) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have mono : ∀ (t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws33 ctx),
      ∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round35Charge K cg ctx L t u j else 0) ≤
        ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then roundDet35 K cg ctx L j else 0) +
          5 * round33Coef K cg n * ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) +
          1 * ∑ j : Fin ctx.rounds,
            (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0) := by
    intro t u
    rw [one_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    split_ifs
    · exact round35Charge_le_split K cg ctx L t u j
    · simp
  show tableExp n r _ _ ≤ _
  refine (tableExp_mono fun t ↦ ENNReal.ofReal_le_ofReal (uavg_mono fun u ↦
    (Nat.cast_le (α := ℝ)).mpr (mono t u))).trans ?_
  have X0 := runsBound35_nonneg ctx.σ n ctx.Δ
  have Y0 : 0 ≤ (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r :=
    mul_nonneg (Nat.cast_nonneg _) (roundTabBound33_nonneg K cg ctx.σ hn (by exact_mod_cast rpos))
  have hX : tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun _ ↦ ENNReal.ofReal
      (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0) : ℕ) : ℝ)))) ≤
      ENNReal.ofReal (runsBound35 ctx.σ n ctx.Δ) := by
    rw [tableExp_const]
    exact ENNReal.ofReal_le_ofReal (uavg_activeRuns35_le ctx hn hΔ)
  have hY : tableExp n r (ctx.rounds * ((2 * ctx.σ + 1) * n)) (fun t ↦ ((∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0) : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r) := by
    have e : (fun t ↦ ((∑ j : Fin ctx.rounds,
        (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0) : ℕ) : ℝ≥0∞)) =
        fun t ↦ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          (roundTab35 K cg ctx L t j : ℝ≥0∞) else 0) := by
      funext t
      rw [Nat.cast_sum]
      exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [e, tableExp_sum]
    calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) else 0) := by
          refine sum_le_sum fun j _ ↦ ?_
          by_cases h : (j : ℕ) < ctx.activeRounds
          · simp only [h, ↓reduceIte]
            exact tableExp_roundTab35_le K cg ctx L hn rpos le j
          · simp [h, tableExp]
      _ ≤ (ctx.activeRounds : ℝ≥0∞) * ENNReal.ofReal (roundTabBound33 K cg ctx.σ n r) :=
          pd31_count_le _ _ _
      _ = _ := natCast_mul_ofReal _ _
  refine (pd31_tableExp_affine_le n r _ _ (5 * round33Coef K cg n) 1
    (fun _ u ↦ ∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then runs33 ctx j u else 0))
    (fun t ↦ ∑ j : Fin ctx.rounds,
      (if (j : ℕ) < ctx.activeRounds then roundTab35 K cg ctx L t j else 0)) X0 Y0 hX hY).trans
    (le_of_eq ?_)
  push_cast
  ring_nf

end Loop

section Asym

variable {n : ℕ}

public theorem geoFix35_le (K : RoundConsts74) (ctx : Section74Context n)
    (L : StaticData74 n) :
    geoFix35 K ctx L ≤ ctx.σ * ((25 * K.Qg + 7000 + K.cU) * n + n * K.Kg +
      (selected35 ctx L).card * K.c5) := by
  unfold geoFix35
  apply Nat.mul_le_mul_left
  have e : ∑ P ∈ selected35 ctx L, ((25 * K.Qg + 7000 + K.cU) * (L.piece P).card +
      L.pieceGrpCount P * K.Kg + K.c5) =
      (25 * K.Qg + 7000 + K.cU) * ∑ P ∈ selected35 ctx L, (L.piece P).card +
        (∑ P ∈ selected35 ctx L, L.pieceGrpCount P) * K.Kg +
        (selected35 ctx L).card * K.c5 := by
    rw [sum_add_distrib, sum_add_distrib, mul_sum, sum_mul, sum_const, smul_eq_mul]
  rw [e]
  have h1 := as31_sum_piece_card_le L (selected35 ctx L)
  have h2 : ∑ P ∈ selected35 ctx L, L.pieceGrpCount P ≤ n :=
    (sum_le_sum fun P _ => as31_pieceGrpCount_le L P).trans h1
  have h3 := Nat.mul_le_mul_left (25 * K.Qg + 7000 + K.cU) h1
  have h4 := Nat.mul_le_mul_right K.Kg h2
  omega

public theorem sum_bdUpdates35_le (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then bdUpdates35 ctx L j else 0) ≤
      n * L.bd.card := by
  calc ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then bdUpdates35 ctx L j else 0)
      = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
          layerCountUniv35 ctx L (j : ℕ) else 0) := rfl
    _ ≤ ∑ i ∈ range ctx.activeRounds, layerCountUniv35 ctx L i :=
        as31_sum_ite_le_range _ _ (fun i => layerCountUniv35 ctx L i)
    _ ≤ n * L.bd.card := (sum_layerCountUniv35_le_boundary ctx L _).2

end Asym

section Explicit

variable {n : ℕ}

@[expose] public noncomputable def detRoundNat35 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) : ℕ :=
  cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
      (selected35 ctx L).card * (piece33CallCount ctx.σ * (n + 1))) +
    ctx.σ * ((25 * K.Qg + 7000 + K.cU) * n + n * K.Kg + (selected35 ctx L).card * K.c5) +
    round33Coef K cg n *
      (piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
    ((3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) + viewsUnit31 K.T cg n * (3 * ctx.σ + 2) +
      cg * (n + 1) + cg * (ctx.σ + 1))

public theorem roundDet35_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (j : Fin ctx.rounds) :
    roundDet35 K cg ctx L j ≤
      detRoundNat35 K cg ctx L + (cg * (lg31 n + 1) + round33Coef K cg n) * bdUpdates35 ctx L j := by
  have hv : views33Det K.T cg ctx j ≤ (3 * ctx.σ + 1) * (ordCost33 K.T n (ctx.Δ ^ 2) + cg) +
      viewsUnit31 K.T cg n * (3 * ctx.σ + 2) + cg * (n + 1) + cg * (ctx.σ + 1) := by
    have hc := as31_card_roundFams_le ctx
    have ho : views33OrderCount ctx.σ j ≤ 3 * ctx.σ + 1 := by
      unfold views33OrderCount; split_ifs <;> omega
    have hc2 : (roundFams31 ctx).card + 1 ≤ 3 * ctx.σ + 2 := by omega
    unfold views33Det
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ho)
      (Nat.mul_le_mul_left _ hc2)) le_rfl) le_rfl
  have hg := geoFix35_le K ctx L
  calc roundDet35 K cg ctx L j =
        cg * (lg31 n + 1) * ((ctx.σ + 1) * (n + 1) * ((selected35 ctx L).card + 1) +
          (selected35 ctx L).card * (piece33CallCount ctx.σ * (n + 1))) + geoFix35 K ctx L +
        round33Coef K cg n *
          (piece33CallCount ctx.σ * ∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) +
        views33Det K.T cg ctx j +
        (cg * (lg31 n + 1) + round33Coef K cg n) * bdUpdates35 ctx L j := by
        unfold roundDet35 round35Det; ring
    _ ≤ _ := by unfold detRoundNat35; gcongr

public theorem sum_roundDet35_le_nat (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then roundDet35 K cg ctx L j else 0) ≤
      ctx.activeRounds * detRoundNat35 K cg ctx L +
        (cg * (lg31 n + 1) + round33Coef K cg n) * (n * L.bd.card) := by
  set m := cg * (lg31 n + 1) + round33Coef K cg n
  calc _ ≤ ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
        detRoundNat35 K cg ctx L + m * bdUpdates35 ctx L j else 0) :=
        sum_le_sum fun j _ ↦ by
          split_ifs
          · exact roundDet35_le K cg ctx L j
          · exact le_rfl
    _ = ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then detRoundNat35 K cg ctx L
          else 0) + m * ∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
            bdUpdates35 ctx L j else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    _ ≤ _ := Nat.add_le_add (as31_sum_ite_const_le _ _ _)
        (Nat.mul_le_mul_left _ (sum_bdUpdates35_le ctx L))

@[expose] public noncomputable def largeFactor35 (n : ℕ) : ℝ :=
  1 + 24 * (Nat.clog 2 (n + 2) : ℝ)

@[expose] public noncomputable def roundDetBound35
    {n : ℕ} (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) : ℝ :=
  largeFactor35 n * roundDetBound33 K cg ctx

public theorem one_le_largeFactor35 (n : ℕ) : 1 ≤ largeFactor35 n := by
  unfold largeFactor35
  have : (0 : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := Nat.cast_nonneg _
  linarith

public theorem selected35_card_le_real (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : 0 < ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ((selected35 ctx L).card : ℝ) ≤ largeFactor35 n * ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) := by
  have hΔ2 : (0 : ℝ) < (ctx.Δ : ℝ) ^ 2 := by positivity
  have h := selected35_card_mul_sq_le ctx L
  have hN : (selected35 ctx L).card * ctx.Δ ^ 2 ≤ n + 24 * n * Nat.clog 2 (n + 2) := by
    rw [mul_comm ctx.Δ L.B] at h
    omega
  have hR : ((selected35 ctx L).card : ℝ) * (ctx.Δ : ℝ) ^ 2 ≤
      (n : ℝ) + 24 * (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ) := by
    exact_mod_cast hN
  rw [← mul_div_assoc, le_div_iff₀ hΔ2]
  unfold largeFactor35
  linarith

public theorem selected35_ground_sum_le_real (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : 0 < ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    ∑ P ∈ selected35 ctx L, ((pieceGround74 ctx L P).card : ℝ) ≤
      largeFactor35 n * ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) := by
  have hΔ2 : (0 : ℝ) < (ctx.Δ : ℝ) ^ 2 := by positivity
  have h := selected35_ground_sum_mul_sq_le ctx L
  have hN : (∑ P ∈ selected35 ctx L, (pieceGround74 ctx L P).card) * ctx.Δ ^ 2 ≤
      n * (n + 24 * n * Nat.clog 2 (n + 2)) := by
    rw [mul_comm ctx.Δ L.B] at h
    exact h.trans (Nat.mul_le_mul_left _ (by omega))
  have hR : (∑ P ∈ selected35 ctx L, ((pieceGround74 ctx L P).card : ℝ)) * (ctx.Δ : ℝ) ^ 2 ≤
      (n : ℝ) * ((n : ℝ) + 24 * (n : ℝ) * (Nat.clog 2 (n + 2) : ℝ)) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hN
  rw [← mul_div_assoc, le_div_iff₀ hΔ2]
  unfold largeFactor35
  nlinarith

@[expose] public noncomputable def roundDetAffine35 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (x y : ℝ) : ℝ :=
  (cg : ℝ) * ((lg31 n : ℝ) + 1) *
      (((ctx.σ : ℝ) + 1) * ((n : ℝ) + 1) * (x + 1) +
        x * ((piece33CallCount ctx.σ : ℝ) * ((n : ℝ) + 1))) +
    (ctx.σ : ℝ) * ((25 * (K.Qg : ℝ) + 7000 + K.cU) * n + n * K.Kg + x * K.c5) +
    (round33Coef K cg n : ℝ) * ((piece33CallCount ctx.σ : ℝ) * y) +
    ((3 * (ctx.σ : ℝ) + 1) * ((ctx.Δ : ℝ) ^ 2 * (2 * (K.T n : ℝ) + 671 * ((n : ℝ) + 1) + 48) +
        90 * ((n : ℝ) + 1) + cg) +
      (viewsUnit31 K.T cg n : ℝ) * (3 * (ctx.σ : ℝ) + 2) + (cg : ℝ) * ((n : ℝ) + 1) +
      (cg : ℝ) * ((ctx.σ : ℝ) + 1))

public theorem roundDetBound33_eq_affine (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) :
    roundDetBound33 K cg ctx =
      roundDetAffine35 K cg ctx ((n : ℝ) / (ctx.Δ : ℝ) ^ 2) ((n : ℝ) ^ 2 / (ctx.Δ : ℝ) ^ 2) :=
  rfl

public theorem roundDetAffine35_mono (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    roundDetAffine35 K cg ctx x y ≤ roundDetAffine35 K cg ctx x' y' := by
  unfold roundDetAffine35
  gcongr

public theorem roundDetAffine35_scale (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    {H : ℝ} (hH : 1 ≤ H) (x y : ℝ) :
    roundDetAffine35 K cg ctx (H * x) (H * y) ≤ H * roundDetAffine35 K cg ctx x y := by
  have e : H * roundDetAffine35 K cg ctx x y - roundDetAffine35 K cg ctx (H * x) (H * y) =
      (H - 1) * roundDetAffine35 K cg ctx 0 0 := by
    unfold roundDetAffine35
    ring
  have h0 : 0 ≤ roundDetAffine35 K cg ctx 0 0 := by
    unfold roundDetAffine35
    positivity
  have := mul_nonneg (sub_nonneg.mpr hH) h0
  linarith

public theorem detRoundNat35_eq_affine (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) :
    (detRoundNat35 K cg ctx L : ℝ) = roundDetAffine35 K cg ctx ((selected35 ctx L).card : ℝ)
      (∑ P ∈ selected35 ctx L, ((pieceGround74 ctx L P).card : ℝ)) := by
  unfold detRoundNat35 roundDetAffine35
  rw [BeyondImp033Ledger.ordCost33_eq]
  push_cast
  ring

public theorem detRoundNat35_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hΔ : 0 < ctx.Δ) (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) :
    (detRoundNat35 K cg ctx L : ℝ) ≤ roundDetBound35 K cg ctx := by
  have hL := selected35_card_le_real ctx L hΔ hB
  have hS := selected35_ground_sum_le_real ctx L hΔ hB
  rw [detRoundNat35_eq_affine, roundDetBound35, roundDetBound33_eq_affine]
  exact (roundDetAffine35_mono K cg ctx hL hS).trans
    (roundDetAffine35_scale K cg ctx (one_le_largeFactor35 n) _ _)

@[expose] public noncomputable def ledgerBound35 (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (r : ℝ) : ℝ :=
  5 * (ctx.Δ : ℝ) * (roundDetBound35 K cg ctx + roundTabBound33 K cg ctx.σ n r) +
    ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
    5 * (round33Coef K cg n : ℝ) * runsBound35 ctx.σ n ctx.Δ

public theorem ledgerBound35_eq (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (r : ℝ) :
    ledgerBound35 K cg ctx L r =
      5 * (ctx.Δ : ℝ) * (largeFactor35 n * roundDetBound33 K cg ctx +
          roundTabBound33 K cg ctx.σ n r) +
        ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) +
        5 * (round33Coef K cg n : ℝ) * runsBound35 ctx.σ n ctx.Δ :=
  rfl

public theorem ld35_ledger_le (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) {r : ℕ} (rpos : 0 < r) (le : r ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool, (∏ k, bernProb n r (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round35Charge K cg ctx L t u j else 0) : ℕ) :
            ℝ))) ≤
      ENNReal.ofReal (ledgerBound35 K cg ctx L r) := by
  refine (ld35_expected_loop_le K cg ctx L hn hΔ rpos le).trans (ENNReal.ofReal_le_ofReal ?_)
  have hA : (ctx.activeRounds : ℝ) ≤ 5 * ctx.Δ := by exact_mod_cast ctx.rounds_spec.2.2.2.1
  have hD : ((∑ j : Fin ctx.rounds, (if (j : ℕ) < ctx.activeRounds then
      roundDet35 K cg ctx L j else 0) : ℕ) : ℝ) ≤
      (ctx.activeRounds : ℝ) * (detRoundNat35 K cg ctx L : ℝ) +
        ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) := by
    have := sum_roundDet35_le_nat K cg ctx L
    exact_mod_cast this
  have hc := detRoundNat35_le K cg ctx L (by omega) hB
  have hc0 : (0 : ℝ) ≤ (detRoundNat35 K cg ctx L : ℝ) := Nat.cast_nonneg _
  have ht0 := roundTabBound33_nonneg K cg ctx.σ hn (r := (r : ℝ)) (by exact_mod_cast rpos)
  have h1 : (ctx.activeRounds : ℝ) * (detRoundNat35 K cg ctx L : ℝ) ≤
      5 * ctx.Δ * roundDetBound35 K cg ctx := mul_le_mul hA hc hc0 (by positivity)
  have h2 : (ctx.activeRounds : ℝ) * roundTabBound33 K cg ctx.σ n r ≤
      5 * ctx.Δ * roundTabBound33 K cg ctx.σ n r := mul_le_mul_of_nonneg_right hA ht0
  unfold ledgerBound35
  linarith

public theorem ld35_ledger_le_rho (K : RoundConsts74) (cg : ℕ) (ctx : Section74Context n)
    (L : StaticData74 n) (hn : 0 < n) (hΔ : 1 ≤ ctx.Δ)
    (hB : L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2)) (hρ : ctx.Δ ^ 2 ≤ n) :
    ∑ t : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool,
        (∏ k, bernProb n (ctx.Δ ^ 2) (t k)) *
        ENNReal.ofReal (uavg (fun u : Draws33 ctx ↦ ((∑ j : Fin ctx.rounds,
          (if (j : ℕ) < ctx.activeRounds then round35Charge K cg ctx L t u j else 0) : ℕ) :
            ℝ))) ≤
      ENNReal.ofReal (ledgerBound35 K cg ctx L ((ctx.Δ : ℝ) ^ 2)) := by
  rw [show ((ctx.Δ : ℝ) ^ 2) = ((ctx.Δ ^ 2 : ℕ) : ℝ) by push_cast; ring]
  exact ld35_ledger_le K cg ctx L hn hΔ hB (r := ctx.Δ ^ 2) (by positivity) hρ

end Explicit

end BeyondImp035Ledger

#print axioms BeyondImp035Ledger.sum_calls_q_le35
#print axioms BeyondImp035Ledger.sum_calls_exc_le35
#print axioms BeyondImp035Ledger.round35Charge_le_split
#print axioms BeyondImp035Ledger.tableExp_excFam35_le
#print axioms BeyondImp035Ledger.tableExp_roundTab35_le
#print axioms BeyondImp035Ledger.ld35_expected_loop_le
#print axioms BeyondImp035Ledger.geoFix35_le
#print axioms BeyondImp035Ledger.sum_bdUpdates35_le
#print axioms BeyondImp035Ledger.roundDet35_le
#print axioms BeyondImp035Ledger.sum_roundDet35_le_nat
#print axioms BeyondImp035Ledger.one_le_largeFactor35
#print axioms BeyondImp035Ledger.selected35_card_le_real
#print axioms BeyondImp035Ledger.selected35_ground_sum_le_real
#print axioms BeyondImp035Ledger.roundDetBound33_eq_affine
#print axioms BeyondImp035Ledger.roundDetAffine35_mono
#print axioms BeyondImp035Ledger.roundDetAffine35_scale
#print axioms BeyondImp035Ledger.detRoundNat35_eq_affine
#print axioms BeyondImp035Ledger.detRoundNat35_le
#print axioms BeyondImp035Ledger.ledgerBound35_eq
#print axioms BeyondImp035Ledger.ld35_ledger_le
#print axioms BeyondImp035Ledger.ld35_ledger_le_rho
