module

public import RamExec
public import Mathlib.Probability.Independence.InfinitePi
import all BaselineTarget

namespace UDG.Spec

open UDG.Ram MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public def prefixCylinder (reference : BitTape) (t : ℕ) : Set BitTape :=
  {tape | ∀ i < t, tape i = reference i}

private noncomputable def halfParameter : Set.Icc (0 : ℝ) 1 :=
  ⟨1 / 2, by constructor <;> norm_num⟩

private theorem half_bernoulli_singleton (bit : Bool) :
    bernoulliMeasure true false halfParameter {bit} = (2 : ENNReal)⁻¹ := by
  have half_symm : unitInterval.symm halfParameter = halfParameter := by
    apply Subtype.ext
    norm_num [unitInterval.coe_symm_eq, halfParameter]
  have half_nnreal : unitInterval.toNNReal halfParameter = (2 : NNReal)⁻¹ := by
    apply NNReal.eq
    change (1 / 2 : ℝ) = ↑((2 : NNReal)⁻¹)
    norm_num
  have half_value : (unitInterval.toNNReal halfParameter : ENNReal) = (2 : ENNReal)⁻¹ := by
    rw [half_nnreal, ENNReal.coe_inv (by norm_num)]
    norm_num
  rw [bernoulliMeasure_apply _ (measurableSet_singleton bit)]
  cases bit <;> simp [half_symm, half_value]

public theorem fairTape_prefixCylinder (reference : BitTape) (t : ℕ) :
    fairTape (prefixCylinder reference t) = ((2 : ENNReal)⁻¹) ^ t := by
  have cylinder : prefixCylinder reference t =
      Set.pi (↑(Finset.range t) : Set ℕ) (fun i ↦ ({reference i} : Set Bool)) := by
    ext tape
    simp [prefixCylinder, Set.mem_pi]
  change Measure.infinitePi (fun _ : ℕ ↦ bernoulliMeasure true false halfParameter)
    (prefixCylinder reference t) = _
  rw [cylinder, Measure.infinitePi_pi _ (fun i _ ↦ measurableSet_singleton (reference i))]
  simp only [half_bernoulli_singleton, Finset.prod_const, Finset.card_range]

public theorem noFault_of_ae_returns (code : Program) (K : ℕ) {n : ℕ} (point : Input n)
    (almostSure : ∀ᵐ tape ∂fairTape, Returns code K point tape) :
    ∀ tape steps, observe code K point tape steps ≠ .faulted := by
  intro reference steps fault
  have subset : prefixCylinder reference steps ⊆ {tape | ¬ Returns code K point tape} := by
    intro tape same returned
    obtain ⟨horizon, time, result, ret⟩ := returned
    cases init : initialState (wordWidth K n) point with
    | none => simp [observe, init] at ret
    | some initial =>
      simp only [observe, init] at fault ret
      have agrees := runFor_eq_of_tape_prefix (machineStep code) initial tape reference steps same
      exact never_faulted_of_returned (machineStep code) initial tape ret steps (agrees.trans fault)
  have null := measure_mono_null subset (ae_iff.mp almostSure)
  rw [fairTape_prefixCylinder] at null
  exact (pow_ne_zero _ (by norm_num : (2 : ENNReal)⁻¹ ≠ 0)) null

#print axioms fairTape_prefixCylinder
#print axioms noFault_of_ae_returns

@[expose] public def shiftTape (t : ℕ) (tape : BitTape) : BitTape :=
  fun i ↦ tape (t + i)

@[expose] public def tapePrefix (t : ℕ) (tape : BitTape) : Fin t → Bool :=
  fun i ↦ tape i

private def suffixIndex (t : ℕ) : {i : ℕ | t ≤ i} ≃ ℕ where
  toFun i := i - t
  invFun i := ⟨t + i, Nat.le_add_right t i⟩
  left_inv i := Subtype.ext (by
    change t + (i.val - t) = i.val
    have hi : t ≤ i.val := i.property
    omega)
  right_inv i := by simp

public theorem measurePreserving_shiftTape (t : ℕ) :
    MeasurePreserving (shiftTape t) fairTape fairTape := by
  let μ := bernoulliMeasure true false halfParameter
  let S : Set ℕ := {i | t ≤ i}
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : ℕ ↦ Bool) (suffixIndex t)
  have hr : Measurable (S.domRestrict : BitTape → (S → Bool)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have hshift : shiftTape t = reindex ∘ S.domRestrict := by
    funext tape i
    simp [shiftTape, reindex, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      suffixIndex, Set.domRestrict]
  rw [hshift]
  change MeasurePreserving (reindex ∘ S.domRestrict)
    (Measure.infinitePi fun _ : ℕ ↦ μ) (Measure.infinitePi fun _ : ℕ ↦ μ)
  refine ⟨reindex.measurable.comp hr, ?_⟩
  rw [← Measure.map_map reindex.measurable hr, Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : ℕ ↦ μ) (suffixIndex t)

public theorem indepFun_tapePrefix_shiftTape (t : ℕ) :
    IndepFun (tapePrefix t) (shiftTape t) fairTape := by
  let μ := bernoulliMeasure true false halfParameter
  let S : Set ℕ := {i | i < t}
  let T : Set ℕ := {i | t ≤ i}
  have disjoint : Disjoint S T := Set.disjoint_left.mpr fun i lt ge ↦
    Nat.not_lt_of_ge ge lt
  have coords : iIndepFun (fun i (tape : BitTape) ↦ tape i) fairTape := by
    change iIndepFun (fun i (tape : BitTape) ↦ tape i) (Measure.infinitePi fun _ : ℕ ↦ μ)
    exact iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have h := coords.indepFun_set S T disjoint measurable_pi_apply
  exact h.comp
    (measurable_pi_iff.mpr fun i : Fin t ↦ measurable_pi_apply (⟨i, i.isLt⟩ : S))
    (measurable_pi_iff.mpr fun i : ℕ ↦ measurable_pi_apply ((suffixIndex t).symm i : T))

#print axioms measurePreserving_shiftTape
#print axioms indepFun_tapePrefix_shiftTape

end UDG.Spec
