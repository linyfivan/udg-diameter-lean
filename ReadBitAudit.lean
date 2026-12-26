module

public import CompiledCostAudit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import all RealRam
import all BaselineTarget

namespace UDG.Ram

@[expose] public def Store.afterReadBit {w : ℕ} (store : Store w) (dst : Register) (bit : Bool) :
    Store w :=
  ⟨fun i ↦ if i = dst then some (.word (if bit then 1 else 0)) else store.reg i, store.memory⟩

public theorem Exec.readBit {w : ℕ} (store : Store w) (dst : Register) (tape : BitTape) (c : ℕ) :
    Exec tape (.prim (.readBit dst)) store c 1 (.normal (store.afterReadBit dst (tape c)) (c + 1)) :=
  .primRead trivial rfl rfl

end UDG.Ram

namespace UDG.Spec

open UDG.Ram MeasureTheory
open scoped ENNReal

private theorem firstBit_eq_prefixPreimage (b : Bool) :
    {tape : BitTape | tape 0 = b} = tapePrefix 1 ⁻¹' {fun _ : Fin 1 ↦ b} := by
  ext tape
  change tape 0 = b ↔ tapePrefix 1 tape = fun _ ↦ b
  constructor
  · intro h
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    simpa [eq, tapePrefix] using h
  · intro h
    simpa [tapePrefix] using congrFun h 0

private theorem mass_firstBit (b : Bool) : fairTape {tape : BitTape | tape 0 = b} = (2 : ENNReal)⁻¹ := by
  rw [show {tape : BitTape | tape 0 = b} = prefixCylinder (fun _ ↦ b) 1 by
    ext tape
    change tape 0 = b ↔ ∀ i < 1, tape i = b
    simp only [Nat.lt_one_iff, forall_eq], fairTape_prefixCylinder, pow_one]

public theorem lintegral_readBit_cost (cost : Bool → BitTape → ENNReal)
    (hm : ∀ b, Measurable (cost b)) :
    (∫⁻ tape, 1 + cost (tape 0) (shiftTape 1 tape) ∂fairTape) =
      1 + ((2 : ENNReal)⁻¹ * ∫⁻ suffix, cost false suffix ∂fairTape) +
        (2 : ENNReal)⁻¹ * ∫⁻ suffix, cost true suffix ∂fairTape := by
  have prob : fairTape Set.univ = 1 := by
    simpa [prefixCylinder] using fairTape_prefixCylinder (fun _ ↦ false) 0
  rw [lintegral_add_left measurable_const, lintegral_const, prob, mul_one, add_assoc]
  congr 1
  let event (b : Bool) : Set BitTape := {tape | tape 0 = b}
  have hmeas (b : Bool) : MeasurableSet (event b) := by
    rw [show event b = tapePrefix 1 ⁻¹' {fun _ : Fin 1 ↦ b} from firstBit_eq_prefixPreimage b]
    exact (measurable_pi_iff.mpr fun i : Fin 1 ↦ measurable_pi_apply i.val)
      (measurableSet_singleton _)
  have unionEq : event false ∪ event true = Set.univ := by
    ext tape
    cases h : tape 0 <;> simp [event, h]
  have disjoint : Disjoint (event false) (event true) := by
    refine Set.disjoint_left.mpr (fun tape hf ht ↦ ?_)
    exact Bool.false_ne_true (hf.symm.trans ht)
  have branch (b : Bool) :
      (∫⁻ tape in event b, cost (tape 0) (shiftTape 1 tape) ∂fairTape) =
        (2 : ENNReal)⁻¹ * ∫⁻ suffix, cost b suffix ∂fairTape := by
    calc
      _ = ∫⁻ tape in event b, cost b (shiftTape 1 tape) ∂fairTape := by
        apply setLIntegral_congr_fun (hmeas b)
        intro tape ht
        change tape 0 = b at ht
        change cost (tape 0) (shiftTape 1 tape) = cost b (shiftTape 1 tape)
        rw [ht]
      _ = _ := by
        change (∫⁻ tape in {tape : BitTape | tape 0 = b}, cost b (shiftTape 1 tape) ∂fairTape) = _
        rw [firstBit_eq_prefixPreimage, lintegral_shiftTape_on_prefix 1 (measurableSet_singleton _) (hm b),
          ← firstBit_eq_prefixPreimage, mass_firstBit]
  conv_lhs =>
    rw [← Measure.restrict_univ (μ := fairTape), ← unionEq,
      lintegral_union (hmeas true) disjoint]
  rw [branch false, branch true]

public theorem expectedSteps_readBit_returning {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial) (dst : Register) (next : Stmt)
    (continues : ∀ b : Bool, ∀ᵐ suffix ∂fairTape, ∃ k result,
      Exec suffix next (initial.store.afterReadBit dst b) 0 k (.returned result)) :
    expectedSteps (Stmt.seq (.prim (.readBit dst)) next).toProgram K n point =
      1 + ((2 : ENNReal)⁻¹ * ∫⁻ suffix,
          runtime (machineStep next.toProgram) ((initial.store.afterReadBit dst false).at 0) suffix
            ∂fairTape) +
        (2 : ENNReal)⁻¹ * ∫⁻ suffix,
          runtime (machineStep next.toProgram) ((initial.store.afterReadBit dst true).at 0) suffix
            ∂fairTape := by
  let cost (b : Bool) := runtime (machineStep next.toProgram) ((initial.store.afterReadBit dst b).at 0)
  have hnext : ∀ b : Bool, ∀ᵐ tape ∂fairTape, ∃ k result,
      Exec (shiftTape 1 tape) next (initial.store.afterReadBit dst b) 0 k (.returned result) := by
    intro b
    have hs := measurePreserving_shiftTape 1
    apply ae_of_ae_map (μ := fairTape) (p := fun suffix ↦ ∃ k result,
      Exec suffix next (initial.store.afterReadBit dst b) 0 k (.returned result))
      hs.measurable.aemeasurable
    rw [hs.map_eq]
    exact continues b
  unfold expectedSteps
  rw [← lintegral_readBit_cost cost (fun _ ↦ runtime_measurable _ _)]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr hnext] with tape ht
  obtain ⟨k, result, rnext⟩ := ht (tape 0)
  have rfull : Exec tape (.seq (.prim (.readBit dst)) next) initial.store 0 (1 + k) (.returned result) :=
    .seqNormal (Exec.readBit initial.store dst tape 0)
      (by simpa [Outcome.shiftCursor] using rnext.shift (t := 1))
  rw [(returns_of_exec init rfull).2.2.2, Nat.cast_add, Nat.cast_one]
  exact congrArg (fun x : ENNReal ↦ 1 + x) rnext.runtime_toProgram.symm

#print axioms UDG.Ram.Exec.readBit
#print axioms lintegral_readBit_cost
#print axioms expectedSteps_readBit_returning

end UDG.Spec
