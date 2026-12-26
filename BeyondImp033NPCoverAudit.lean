module

public import BeyondImp033NPCriterionAudit

namespace UDG.Ram

open MeasureTheory
open scoped ENNReal

public theorem exists_execUG_in_prefixCylinder {w : ℕ} {U : Catalogue w} {prog : Stmt}
    {σ : Store w}
    (h : ∀ᵐ tape ∂Spec.fairTape, ∃ (k : ℕ) (r : ℕ∞), ExecUG U tape prog σ 0 k (.returned r))
    (reference : BitTape) (c : ℕ) :
    ∃ tape' ∈ Spec.prefixCylinder reference c, ∃ (k : ℕ) (r : ℕ∞),
      ExecUG U tape' prog σ 0 k (.returned r) := by
  by_contra hne
  have subset : Spec.prefixCylinder reference c ⊆
      {tape | ¬ ∃ (k : ℕ) (r : ℕ∞), ExecUG U tape prog σ 0 k (.returned r)} :=
    fun tape mem run ↦ hne ⟨tape, mem, run⟩
  have null := measure_mono_null subset (ae_iff.mp h)
  rw [Spec.fairTape_prefixCylinder] at null
  exact (pow_ne_zero _ (by norm_num : (2 : ENNReal)⁻¹ ≠ 0)) null

public theorem npPrefixCover_of_aeReturns {K : ℕ}
    {U : ∀ n, Spec.Input n → Catalogue (wordWidth K n)}
    {prog : Stmt} (h : NPAEReturns K U prog) : NPPrefixCover K U prog := by
  intro n point initial init tape m s c seg
  obtain ⟨tape', mem, k, r, run⟩ :=
    exists_execUG_in_prefixCylinder (h n point initial init) tape c
  exact ⟨tape', k, r, mem, run,
    seg.congr_read_prefix (fun i _ hi ↦ (mem i hi).symm)⟩

public theorem BaselineRelativeNP.of_aeReturns {K : ℕ} {us : List Stmt}
    {cat : ∀ n, Spec.Input n → Catalogue (wordWidth K n)} {prog : Stmt}
    (wf : prog.wellFormedB = true) (overU : Stmt.Over (· ∈ us) prog)
    (closed : ∀ n (point : Spec.Input n), Catalogue.ClosedIn us (cat n point))
    (ae : NPAEReturns K cat prog) : BaselineRelativeNP K us cat prog :=
  ⟨wf, overU, closed, npPrefixCover_of_aeReturns ae⟩

#print axioms exists_execUG_in_prefixCylinder
#print axioms npPrefixCover_of_aeReturns
#print axioms BaselineRelativeNP.of_aeReturns

end UDG.Ram
