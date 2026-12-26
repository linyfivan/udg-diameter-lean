module

public import Mathlib

namespace UDG.Spec

public abbrev Input (n : ℕ) := Fin n → ℝ × ℝ

@[expose] public def unitDiskGraph {n : ℕ} (point : Input n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((point u).1 - (point v).1) ^ 2 +
    ((point u).2 - (point v).2) ^ 2 ≤ 4
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, by nlinarith only [h.2]⟩
  loopless := by
    constructor
    intro u h
    exact h.1 rfl

public noncomputable def exactDiameter {n : ℕ} (point : Input n) : ℕ∞ :=
  (unitDiskGraph point).ediam

public def UniformExpectedBound (expected : ∀ n, Input n → ENNReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ point : Input n,
    expected n point ≤ ENNReal.ofReal (C * (n : ℝ) ^ ((35 : ℝ) / 18 + ε))

public theorem exactDiameter_empty (point : Input 0) : exactDiameter point = 0 :=
  SimpleGraph.ediam_eq_zero_of_subsingleton

public theorem exactDiameter_singleton (point : Input 1) : exactDiameter point = 0 :=
  SimpleGraph.ediam_eq_zero_of_subsingleton

public theorem exactDiameter_disconnected {n : ℕ} (positive : 0 < n) (point : Input n)
    (disconnected : ¬ (unitDiskGraph point).Connected) : exactDiameter point = ⊤ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, positive⟩⟩
  exact SimpleGraph.ediam_eq_top_of_not_connected disconnected

#print axioms exactDiameter_empty
#print axioms exactDiameter_singleton
#print axioms exactDiameter_disconnected

end UDG.Spec
