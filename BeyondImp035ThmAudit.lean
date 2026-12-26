module

public import BeyondImp035StageAudit
public import BeyondImp035AsympAudit
public import ImprovedTarget

set_option autoImplicit false

namespace BeyondImp035Thm

open Finset BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec MeasureTheory
  BeyondImp035Param BeyondImp035Prefix BeyondImp033Layout BeyondImp033Spec BeyondImp033Driver
  BeyondImp035Driver BeyondImp035Driver31 BeyondImp034Stage BeyondImp035Stage BeyondImp033Ledger
  BeyondImp035Ledger BeyondImp035Bridge BeyondImp035Asymp BeyondImp033Views BeyondImp033Piece
open scoped ENNReal

public theorem final35_program_eq :
    main35Full.toProgram =
      (Stmt.seq main35Prefix (.seq (bernFamilyProgram low74Sampler)
        (.seq draws34Prologue (.seq (smpPreDrawProgram 128)
          (.seq fillPos31 (.seq (rounds31Of (round35DriverOf (round33Views bfs74) piece33))
            main74Ret)))))).toProgram :=
  rfl

public theorem ledgerBound35_nonneg {n : ℕ} (K : RoundConsts74) (cg : ℕ)
    (ctx : Section74Context n) (L : StaticData74 n) (hn : 0 < n) {r : ℝ} (rpos : 0 < r) :
    0 ≤ ledgerBound35 K cg ctx L r := by
  have h1 := roundTabBound33_nonneg K cg ctx.σ hn rpos
  have h2 := runsBound35_nonneg ctx.σ n ctx.Δ
  have h3 : 0 ≤ roundDetBound33 K cg ctx := by unfold roundDetBound33; positivity
  have h4 : 0 ≤ roundDetBound35 K cg ctx :=
    mul_nonneg (zero_le_one.trans (one_le_largeFactor35 n)) h3
  unfold ledgerBound35
  have : 0 ≤ 5 * (ctx.Δ : ℝ) * (roundDetBound35 K cg ctx + roundTabBound33 K cg ctx.σ n r) := by
    positivity
  have : 0 ≤ 5 * (round33Coef K cg n : ℝ) * runsBound35 ctx.σ n ctx.Δ := by positivity
  have : 0 ≤ ((cg * (lg31 n + 1) + round33Coef K cg n : ℕ) : ℝ) * ((n : ℝ) * L.bd.card) := by
    positivity
  linarith

public theorem succ_rpow_le_two_rpow_mul {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ((n : ℝ) + 1) ^ a ≤ (2 : ℝ) ^ a * (n : ℝ) ^ a := by
  have x1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← Real.mul_rpow (by norm_num) (by linarith)]
  exact Real.rpow_le_rpow (by linarith) (by linarith) ha

public theorem main35Full_expected_uniform23_12 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
      expectedSteps main35Full.toProgram 96 n point ≤
        ENNReal.ofReal (C * (n : ℝ) ^ ((23 : ℝ) / 12 + ε)) := by
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C, C1, hC, hC1, hcases⟩ := main35Full_cases_ledger (ε / 4) hε4
  obtain ⟨Cst, hCst, hTot⟩ :=
    as35_total hε bs74CB 1000 cgDrv35 hC.le hC1.le (Ke := 0) le_rfl
  obtain ⟨Ce, hCe, hEarly⟩ := main35_expected_early_asymptotic hε
  set a : ℝ := (23 : ℝ) / 12 + ε with ha
  have a0 : 0 ≤ a := by positivity
  refine ⟨Cst + Ce * (2 : ℝ) ^ a, by positivity, 1, fun n hn point ↦ ?_⟩
  have Z0 : 0 ≤ (n : ℝ) ^ a := by positivity
  have mono : ∀ b : ℝ, b ≤ Cst + Ce * (2 : ℝ) ^ a →
      ENNReal.ofReal (b * (n : ℝ) ^ a) ≤
        ENNReal.ofReal ((Cst + Ce * (2 : ℝ) ^ a) * (n : ℝ) ^ a) := fun b hb ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hb Z0)
  have h2a : 0 ≤ Ce * (2 : ℝ) ^ a := by positivity
  rcases hcases cgDrv35 le_rfl point with ⟨early, -, -, -, -⟩ |
      ⟨-, k0, σ0, L, M, hk0, -, -, -, ex⟩
  ·
    have hE : expectedSteps main35Full.toProgram 96 n point ≤
        ENNReal.ofReal (Ce * ((n : ℝ) + 1) ^ a) := hEarly cont35 n point early
    refine hE.trans (le_trans (ENNReal.ofReal_le_ofReal ?_) (mono (Ce * (2 : ℝ) ^ a)
      (by linarith)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (succ_rpow_le_two_rpow_mul hn a0) hCe
  ·
    set ctx := main35Ctx point L with hctx
    set K := queryConsts74 (bfsSteps74 bs74CB) C C1 (ε / 4) n 1000 with hK
    have hΔ : 1 ≤ ctx.Δ := p35Delta_pos hn
    have hΔ2 : (0 : ℝ) < (ctx.Δ : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hΔ) 2
    set X := ledgerBound35 K cgDrv35 ctx L ((ctx.Δ : ℝ) ^ 2) with hX
    have X0 : 0 ≤ X := ledgerBound35_nonneg K cgDrv35 ctx L (by omega) hΔ2
    have tot := (hTot (ε / 4) hε4.le le_rfl n hn).2 ctx L rfl rfl M.boundary k0 hk0 X 0 le_rfl
      (by simp)
    rw [add_zero] at tot
    set c : ℕ := k0 + (33 * table74Len ctx + 1) + 16 + draw33Nat n (ctx.Δ ^ 2) +
      (cgDrv35 * (ctx.activeRounds + 1) + (23 * n + 24)) with hc
    have tot' : (c : ℝ) + X ≤ Cst * (n : ℝ) ^ a := tot
    calc expectedSteps main35Full.toProgram 96 n point
        ≤ (c : ℝ≥0∞) + ENNReal.ofReal X := ex
      _ = ENNReal.ofReal ((c : ℝ) + X) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) X0, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (Cst * (n : ℝ) ^ a) := ENNReal.ofReal_le_ofReal tot'
      _ ≤ _ := mono Cst (by linarith)

end BeyondImp035Thm

namespace BeyondImp035Thm

open UDG UDG.Spec MeasureTheory
open scoped ENNReal

public theorem exactDiameterLasVegas23_12 :
    ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((23 : ℝ) / 12 + ε))) :=
  ⟨BeyondImp035Stage.main35Full.toProgram, 96, by norm_num,
    fun _ point ↦ (BeyondImp035Stage.main35Full_F125 point).1,
    fun _ point ↦ (BeyondImp035Stage.main35Full_F125 point).2.1,
    fun _ point ↦ machineRuntime_measurable _ _ point,
    fun _ point ↦ measurableSet_returns _ _ point,
    fun _ point ↦ (BeyondImp035Stage.main35Full_F125 point).2.2,
    BeyondImp035Stage.main35Full_expected_finite,
    main35Full_expected_uniform23_12⟩

public theorem lasVegas_statement_correspondence :
    let S : ℝ → Prop := fun a ↦
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ (a + ε)))
    (S ((31 : ℝ) / 16) ↔ UDG.Improvement.ExactDiameterLasVegas31_16) ∧
    (S ((29 : ℝ) / 15) ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤
            ENNReal.ofReal (C * (n : ℝ) ^ ((29 : ℝ) / 15 + ε)))) ∧
    (S ((27 : ℝ) / 14) ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤
            ENNReal.ofReal (C * (n : ℝ) ^ ((27 : ℝ) / 14 + ε)))) ∧
    (S ((23 : ℝ) / 12) ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤
            ENNReal.ofReal (C * (n : ℝ) ^ ((23 : ℝ) / 12 + ε)))) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

public theorem exactDiameterLasVegas31_16_iff_unfolded :
    UDG.Improvement.ExactDiameterLasVegas31_16 ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
          expectedSteps code K n point ≤
            ENNReal.ofReal (C * (n : ℝ) ^ ((31 : ℝ) / 16 + ε))) :=
  Iff.rfl

public theorem lasVegas23_12_implies_27_14
    (h : ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((23 : ℝ) / 12 + ε)))) :
    ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((27 : ℝ) / 14 + ε))) := by
  obtain ⟨code, K, hK, f1, f2, f3, f4, f5, f6, f7⟩ := h
  refine ⟨code, K, hK, f1, f2, f3, f4, f5, f6, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, N, hN⟩ := f7 ε hε
  refine ⟨C, hC, max N 1, fun n hn point ↦ (hN n (le_of_max_le_left hn) point).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le h1
    (by linarith [show (23 : ℝ) / 12 < 27 / 14 by norm_num])

public theorem lasVegas23_12_implies_29_15
    (h : ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((23 : ℝ) / 12 + ε)))) :
    ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((29 : ℝ) / 15 + ε))) := by
  obtain ⟨code, K, hK, f1, f2, f3, f4, f5, f6, f7⟩ := h
  refine ⟨code, K, hK, f1, f2, f3, f4, f5, f6, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, N, hN⟩ := f7 ε hε
  refine ⟨C, hC, max N 1, fun n hn point ↦ (hN n (le_of_max_le_left hn) point).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le h1
    (by linarith [show (23 : ℝ) / 12 < 29 / 15 by norm_num])

public theorem lasVegas23_12_implies_31_16
    (h : ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((23 : ℝ) / 12 + ε)))) :
    UDG.Improvement.ExactDiameterLasVegas31_16 := by
  obtain ⟨code, K, hK, f1, f2, f3, f4, f5, f6, f7⟩ := h
  refine ⟨code, K, hK, f1, f2, f3, f4, f5, f6, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC, N, hN⟩ := f7 ε hε
  refine ⟨C, hC, max N 1, fun n hn point ↦ (hN n (le_of_max_le_left hn) point).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le h1
    (by linarith [show (23 : ℝ) / 12 < 31 / 16 by norm_num])

public theorem exactDiameterLasVegas27_14_of_23_12 :
    ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((27 : ℝ) / 14 + ε))) :=
  lasVegas23_12_implies_27_14 exactDiameterLasVegas23_12

public theorem exactDiameterLasVegas29_15_of_23_12 :
    ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
      (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
      (∀ n (point : Input n) tape steps time result,
        observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
      (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
      (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
      (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
      (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
        expectedSteps code K n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((29 : ℝ) / 15 + ε))) :=
  lasVegas23_12_implies_29_15 exactDiameterLasVegas23_12

public theorem exactDiameterLasVegas31_16_of_23_12 :
    UDG.Improvement.ExactDiameterLasVegas31_16 :=
  lasVegas23_12_implies_31_16 exactDiameterLasVegas23_12

public theorem exactDiameterLasVegas_of_23_12 : UDG.Spec.ExactDiameterLasVegas :=
  UDG.Improvement.improved_implies_baseline exactDiameterLasVegas31_16_of_23_12

end BeyondImp035Thm

#print axioms BeyondImp035Thm.final35_program_eq
#print axioms BeyondImp035Thm.ledgerBound35_nonneg
#print axioms BeyondImp035Thm.succ_rpow_le_two_rpow_mul
#print axioms BeyondImp035Thm.main35Full_expected_uniform23_12
#print axioms BeyondImp035Thm.exactDiameterLasVegas23_12
#print axioms BeyondImp035Thm.lasVegas_statement_correspondence
#print axioms BeyondImp035Thm.exactDiameterLasVegas31_16_iff_unfolded
#print axioms BeyondImp035Thm.lasVegas23_12_implies_27_14
#print axioms BeyondImp035Thm.lasVegas23_12_implies_29_15
#print axioms BeyondImp035Thm.lasVegas23_12_implies_31_16
#print axioms BeyondImp035Thm.exactDiameterLasVegas27_14_of_23_12
#print axioms BeyondImp035Thm.exactDiameterLasVegas29_15_of_23_12
#print axioms BeyondImp035Thm.exactDiameterLasVegas31_16_of_23_12
#print axioms BeyondImp035Thm.exactDiameterLasVegas_of_23_12
