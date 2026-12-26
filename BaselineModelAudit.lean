module

public import BaselineTarget
public import GeometryAudit
public import RunMeasurability

namespace UDG.Spec

open MeasureTheory

public theorem unitDiskGraph_adj_iff_intersects {n : ℕ} (point : Input n) (u v : Fin n) :
    (unitDiskGraph point).Adj u v ↔ u ≠ v ∧ ∃ z : ℝ × ℝ,
      BaselineAudit.squaredSeparation (point u) z ≤ 1 ∧
      BaselineAudit.squaredSeparation (point v) z ≤ 1 := by
  change (u ≠ v ∧ BaselineAudit.squaredSeparation (point u) (point v) ≤ 4) ↔ _
  rw [BaselineAudit.closedUnitDisks_intersect_iff]

public theorem machineRuntime_measurable (code : Ram.Program) (K : ℕ) {n : ℕ}
    (point : Input n) : Measurable (machineRuntime code K point) := by
  change Measurable (fun tape ↦ machineRuntime code K point tape)
  cases hi : Ram.initialState (Ram.wordWidth K n) point with
  | none =>
    simp only [machineRuntime, hi]
    exact measurable_const
  | some initial =>
    simp only [machineRuntime, hi]
    exact Ram.runtime_measurable (Ram.machineStep code) initial

public theorem measurableSet_returns (code : Ram.Program) (K : ℕ) {n : ℕ} (point : Input n) :
    MeasurableSet {tape | Returns code K point tape} := by
  cases hi : Ram.initialState (Ram.wordWidth K n) point with
  | none => simp [Returns, observe, hi]
  | some initial =>
    simpa [Returns, observe, hi] using Ram.measurableSet_returning (Ram.machineStep code) initial

public theorem machineRuntime_eq_top_of_not_returns (code : Ram.Program) (K : ℕ) {n : ℕ}
    (point : Input n) (tape : Ram.BitTape) (noReturn : ¬ Returns code K point tape) :
    machineRuntime code K point tape = ⊤ := by
  cases hi : Ram.initialState (Ram.wordWidth K n) point with
  | none => simp only [machineRuntime, hi]
  | some initial =>
    simp only [machineRuntime, hi]
    apply Ram.runtime_eq_top_of_no_return
    intro steps time result h
    exact noReturn ⟨steps, time, result, by simpa only [observe, hi] using h⟩

public theorem ae_returns_of_lintegral_ne_top (code : Ram.Program) (K : ℕ) {n : ℕ}
    (point : Input n) (finite : (∫⁻ tape, machineRuntime code K point tape ∂fairTape) ≠ ⊤) :
    ∀ᵐ tape ∂fairTape, Returns code K point tape := by
  filter_upwards [ae_lt_top (machineRuntime_measurable code K point) finite] with tape ht
  by_contra noReturn
  exact ht.ne (machineRuntime_eq_top_of_not_returns code K point tape noReturn)

#print axioms unitDiskGraph_adj_iff_intersects
#print axioms machineRuntime_measurable
#print axioms measurableSet_returns
#print axioms machineRuntime_eq_top_of_not_returns
#print axioms ae_returns_of_lintegral_ne_top

end UDG.Spec
