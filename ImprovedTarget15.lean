module

public import ImprovedTarget17

namespace UDG.Improvement

open UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def UniformExpectedBound15_8 (expected : ∀ n, Input n → ENNReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
    expected n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((15 : ℝ) / 8 + ε))

@[expose] public def ExactDiameterLasVegas15_8 : Prop :=
  ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
    (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
    (∀ n (point : Input n) tape steps time result,
      observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
    (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
    (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
    (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
    (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
    UniformExpectedBound15_8 (expectedSteps code K)

public theorem uniform15_8_implies_17_9 (expected : ∀ n, Input n → ENNReal)
    (h : UniformExpectedBound15_8 expected) : UniformExpectedBound17_9 expected := by
  unfold UniformExpectedBound17_9
  intro ε hε
  obtain ⟨C, hC, N, hN⟩ := h ε hε
  refine ⟨C, hC, max N 1, fun n hn point ↦ (hN n (le_of_max_le_left hn) point).trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [show (15 : ℝ) / 8 < 17 / 9 by norm_num])

public theorem improved15_implies_improved17 (h : ExactDiameterLasVegas15_8) :
    ExactDiameterLasVegas17_9 := by
  obtain ⟨code, K, hK, f1, f2, f3, f4, f5, f6, f7⟩ := h
  exact ⟨code, K, hK, f1, f2, f3, f4, f5, f6, uniform15_8_implies_17_9 _ f7⟩

public theorem improved15_iff_improved17_with_exponent :
    ExactDiameterLasVegas15_8 ↔
      ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
        (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
        (∀ n (point : Input n) tape steps time result,
          observe code K point tape steps = .returned result time →
            result = exactDiameter point) ∧
        (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
        (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
        (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
        (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
        UniformExpectedBound15_8 (expectedSteps code K) := Iff.rfl

end UDG.Improvement

#print axioms UDG.Improvement.ExactDiameterLasVegas15_8
#print axioms UDG.Improvement.improved15_implies_improved17
