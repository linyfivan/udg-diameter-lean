module

public import ImprovedTarget

namespace UDG.Improvement

open UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def UniformExpectedBound29_15 (expected : ∀ n, Input n → ENNReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
    expected n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((29 : ℝ) / 15 + ε))

@[expose] public def ExactDiameterLasVegas29_15 : Prop :=
  ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
    (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
    (∀ n (point : Input n) tape steps time result,
      observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
    (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
    (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
    (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
    (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
    UniformExpectedBound29_15 (expectedSteps code K)

public theorem uniform29_15_implies_31_16 (expected : ∀ n, Input n → ENNReal)
    (h : UniformExpectedBound29_15 expected) : UniformExpectedBound31_16 expected := by
  unfold UniformExpectedBound31_16
  intro ε hε
  obtain ⟨C, hC, N, hN⟩ := h ε hε
  refine ⟨C, hC, max N 1, fun n hn point ↦ (hN n (le_of_max_le_left hn) point).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [show (29 : ℝ) / 15 < 31 / 16 by norm_num])

public theorem improved29_implies_improved31 (h : ExactDiameterLasVegas29_15) :
    ExactDiameterLasVegas31_16 := by
  obtain ⟨code, K, hK, f1, f2, f3, f4, f5, f6, f7⟩ := h
  exact ⟨code, K, hK, f1, f2, f3, f4, f5, f6, uniform29_15_implies_31_16 _ f7⟩

public theorem improved29_iff_improved31_with_exponent :
    ExactDiameterLasVegas29_15 ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        UniformExpectedBound29_15 (expectedSteps code K) := Iff.rfl

end UDG.Improvement

#print axioms UDG.Improvement.ExactDiameterLasVegas29_15
#print axioms UDG.Improvement.improved29_implies_improved31
