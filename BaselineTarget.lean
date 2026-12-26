module

public import RealRam

namespace UDG.Spec

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public noncomputable def fairTape : Measure Ram.BitTape :=
  Measure.infinitePi fun _ : ℕ ↦
    bernoulliMeasure true false (⟨1 / 2, by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1)

@[expose] public noncomputable def observe (code : Ram.Program) (K : ℕ) {n : ℕ} (point : Input n)
    (tape : Ram.BitTape) (steps : ℕ) : Ram.RunPrefix (Ram.MachineState (Ram.wordWidth K n)) ℕ∞ :=
  match Ram.initialState (Ram.wordWidth K n) point with
  | none => .faulted
  | some initial => Ram.runFor (Ram.machineStep code) initial tape steps

@[expose] public noncomputable def machineRuntime (code : Ram.Program) (K : ℕ) {n : ℕ} (point : Input n)
    (tape : Ram.BitTape) : ENNReal :=
  match Ram.initialState (Ram.wordWidth K n) point with
  | none => ⊤
  | some initial => Ram.runtime (Ram.machineStep code) initial tape

@[expose] public def Returns (code : Ram.Program) (K : ℕ) {n : ℕ} (point : Input n)
    (tape : Ram.BitTape) : Prop :=
  ∃ steps time result, observe code K point tape steps = .returned result time

public noncomputable def expectedSteps (code : Ram.Program) (K : ℕ) (n : ℕ) (point : Input n) :
    ENNReal := ∫⁻ tape, machineRuntime code K point tape ∂fairTape

@[expose] public def ExactDiameterLasVegas : Prop :=
  ∃ (code : Ram.Program) (K : ℕ), 0 < K ∧
    (∀ n (point : Input n) tape steps, observe code K point tape steps ≠ .faulted) ∧
    (∀ n (point : Input n) tape steps time result,
      observe code K point tape steps = .returned result time → result = exactDiameter point) ∧
    (∀ n (point : Input n), Measurable (machineRuntime code K point)) ∧
    (∀ n (point : Input n), MeasurableSet {tape | Returns code K point tape}) ∧
    (∀ n (point : Input n), ∀ᵐ tape ∂fairTape, Returns code K point tape) ∧
    (∀ n (point : Input n), expectedSteps code K n point < ⊤) ∧
    UniformExpectedBound (expectedSteps code K)

#print axioms ExactDiameterLasVegas

end UDG.Spec
