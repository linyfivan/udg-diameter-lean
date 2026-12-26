module

public import TapeAudit
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

open UDG.Ram MeasureTheory ProbabilityTheory
open Function
open scoped ENNReal

namespace UDG.Ram.Steps

variable {S O : Type} {step : S → Action S O} {tape : BitTape}

public theorem congr_read_prefix {s s' : S} {c k c' : ℕ} {other : BitTape}
    (seg : Steps step tape s c k s' c')
    (agree : ∀ i, c ≤ i → i < c' → tape i = other i) :
    Steps step other s c k s' c' := by
  have cursor_mono {s s' : S} {c k c' : ℕ} (seg : Steps step tape s c k s' c') :
      c ≤ c' := by
    induction seg with
    | refl => exact le_rfl
    | next _ _ ih => exact ih
    | read _ _ ih => exact (Nat.le_succ _).trans ih
  induction seg with
  | refl => exact .refl _ _
  | next h _ ih => exact .next h (ih agree)
  | read h rest ih =>
    refine .read h ?_
    rw [← agree _ le_rfl (cursor_mono rest)]
    exact ih (fun i lo hi ↦ agree i (Nat.le_of_succ_le lo) hi)

public theorem shift {t c k c' : ℕ} {s s' : S}
    (seg : Steps step (Spec.shiftTape t tape) s c k s' c') :
    Steps step tape s (t + c) k s' (t + c') := by
  induction seg with
  | refl => exact .refl _ _
  | next h _ ih => exact .next h ih
  | read h _ ih =>
    apply Steps.read h
    simpa only [Spec.shiftTape, Nat.add_assoc] using ih

end UDG.Ram.Steps

namespace UDG.Spec

public theorem map_shiftTape_restrict_prefix (t : ℕ) {A : Set (Fin t → Bool)}
    (hA : MeasurableSet A) :
    (fairTape.restrict (tapePrefix t ⁻¹' A)).map (shiftTape t) =
      fairTape (tapePrefix t ⁻¹' A) • fairTape := by
  have suffix := measurePreserving_shiftTape t
  ext B hB
  rw [Measure.map_apply suffix.measurable hB, Measure.restrict_apply (suffix.measurable hB),
    Set.inter_comm, (indepFun_tapePrefix_shiftTape t).measure_inter_preimage_eq_mul _ _ hA hB,
    ← Measure.map_apply suffix.measurable hB, suffix.map_eq, Measure.smul_apply, smul_eq_mul]

public theorem lintegral_shiftTape_on_prefix (t : ℕ) {A : Set (Fin t → Bool)}
    (hA : MeasurableSet A) {cost : BitTape → ENNReal} (hc : Measurable cost) :
    (∫⁻ tape in tapePrefix t ⁻¹' A, cost (shiftTape t tape) ∂fairTape) =
      fairTape (tapePrefix t ⁻¹' A) * ∫⁻ tape, cost tape ∂fairTape := by
  rw [← lintegral_map hc (measurePreserving_shiftTape t).measurable,
    map_shiftTape_restrict_prefix t hA, lintegral_smul_measure, smul_eq_mul]

public theorem lintegral_seq_of_prefix_partition {ι : Type*} [Countable ι]
    (read : ι → ℕ) (prefixes : ∀ i, Set (Fin (read i) → Bool))
    (prefixMeasurable : ∀ i, MeasurableSet (prefixes i))
    (disjoint : Pairwise (Disjoint on fun i ↦ tapePrefix (read i) ⁻¹' prefixes i))
    (covers : ∀ᵐ tape ∂fairTape, tape ∈ ⋃ i, tapePrefix (read i) ⁻¹' prefixes i)
    {first total : BitTape → ENNReal} (firstMeasurable : Measurable first)
    (next : ι → BitTape → ENNReal) (nextMeasurable : ∀ i, Measurable (next i))
    (cost : ∀ i tape, tape ∈ tapePrefix (read i) ⁻¹' prefixes i →
      total tape = first tape + next i (shiftTape (read i) tape)) :
    (∫⁻ tape, total tape ∂fairTape) =
      (∫⁻ tape, first tape ∂fairTape) +
        ∑' i, fairTape (tapePrefix (read i) ⁻¹' prefixes i) * ∫⁻ tape, next i tape ∂fairTape := by
  let event (i : ι) := tapePrefix (read i) ⁻¹' prefixes i
  have hm (i : ι) : MeasurableSet (event i) :=
    (measurable_pi_iff.mpr fun j : Fin (read i) ↦ measurable_pi_apply j.val) (prefixMeasurable i)
  have hr : fairTape.restrict (⋃ i, event i) = fairTape :=
    Measure.restrict_eq_self_of_ae_mem covers
  calc
    _ = ∑' i, ∫⁻ tape in event i, total tape ∂fairTape := by
      rw [← lintegral_iUnion hm disjoint, hr]
    _ = ∑' i, ((∫⁻ tape in event i, first tape ∂fairTape) +
        fairTape (event i) * ∫⁻ tape, next i tape ∂fairTape) := by
      apply tsum_congr
      intro i
      rw [← lintegral_shiftTape_on_prefix (read i) (prefixMeasurable i) (nextMeasurable i),
        ← lintegral_add_left firstMeasurable]
      exact setLIntegral_congr_fun (hm i) (cost i)
    _ = _ := by
      rw [ENNReal.tsum_add, ← lintegral_iUnion hm disjoint, hr]

#print axioms UDG.Ram.Steps.congr_read_prefix
#print axioms UDG.Ram.Steps.shift
#print axioms map_shiftTape_restrict_prefix
#print axioms lintegral_shiftTape_on_prefix
#print axioms lintegral_seq_of_prefix_partition

end UDG.Spec
