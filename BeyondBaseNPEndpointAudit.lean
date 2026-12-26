import BeyondBaseNPEraseAudit
import BeyondBaseNPProduceAudit
import BeyondBaseNPQ5OffAudit
import BeyondBaseNPCountAudit
import BeyondImp038NPCertAudit

set_option autoImplicit false

namespace UDG.Ram.BaseNPEndpoint

open UDG UDG.Ram UDG.Spec BaselineAudit BaseNPLift BaseNPTarget
open BeyondImp038Stage BeyondImp038NPPrefix

def D₀ : ℕ := 19

theorem constants_eq : BaseNPErase.baseNPConstants15_8 = constants15_8 := rfl

theorem baselineEntry38_generatesAt {n : ℕ} (point : Spec.Input n) {st : Stmt}
    {σ : Store (wordWidth 96 n)} (h : BaselineEntry38 point st σ) :
    GeneratesAt (Adm (realLeaves constants15_8 (wordWidth 96 n) point) D₀) st σ := by
  have lift : ∀ {d : ℕ}, d ≤ D₀ → ∀ {st' : Stmt},
      GeneratesAt (Adm (realLeaves constants15_8 (wordWidth 96 n) point) d) st' σ →
      GeneratesAt (Adm (realLeaves constants15_8 (wordWidth 96 n) point) D₀) st' σ :=
    fun hd _ g ↦ g.mono (Adm.mono _ hd)
  cases h with
  | setup e =>
    exact lift (by decide) (BaseNPSetupKeys.setup74_generatesAt (BaselineEntry38.setup e))
  | keys e =>
    exact lift (by decide) (BaseNPSetupKeys.geomKeys74_generatesAt (BaselineEntry38.keys e))
  | produce e =>
    exact BaseNPProduce.produce74_generatesAt (BaselineEntry38.produce e)
  | inside e =>
    have g := BaseNPErase.smallInside74_generatesAt (BaselineEntry38.inside (σ := σ) e)
    rw [constants_eq] at g
    exact lift (by decide) g
  | pairs e =>
    exact BaseNPWrap.allPairs74_generatesAt (BaselineEntry38.pairs e)
  | bfs e =>
    exact lift (by decide) (BaseNPBfs.bfs74_generatesAt (BaselineEntry38.bfs e))
  | row e =>
    exact BaseNPWrap.rowReport_generatesAt (BaselineEntry38.row e)
  | q5 e =>
    exact BaseNPQ5Off.q5TypedPiece74_generatesAt (BaselineEntry38.q5 e)

theorem main38Full_realsBoundedFin :
    RealsBoundedFin main38Full.toProgram 96 D₀ constants15_8 :=
  realsBoundedFin_of_prefixCover BaseNPCount.constants15_8_finite
    BeyondImp038NPCert.final15_8_np.2.cover
    fun _ point _ _ h ↦ baselineEntry38_generatesAt point h

theorem main38Full_realsBoundedFin_19 :
    RealsBoundedFin main38Full.toProgram 96 19 constants15_8 :=
  main38Full_realsBoundedFin

theorem baseNP15_8 : BaseNPTarget.BaseNP15_8 :=
  ⟨D₀, main38Full_realsBoundedFin⟩

theorem final15_8_with_baseNP :
    TargetFields15_8 main38Full.toProgram 96 ∧
      BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry38 point) main38Full ∧
      RealsBoundedFin main38Full.toProgram 96 D₀ constants15_8 :=
  ⟨BeyondImp038NPCert.final15_8_np.1, BeyondImp038NPCert.final15_8_np.2,
    main38Full_realsBoundedFin⟩

theorem main38Full_adm_ncard_le {n : ℕ} (point : Spec.Input n) :
    (Adm (realLeaves constants15_8 (wordWidth 96 n) point) D₀).ncard ≤
      7 ^ (2 ^ D₀ - 1) * (2 * n + 10 + 2 ^ wordWidth 96 n) ^ (2 ^ D₀) :=
  BaseNPCount.baseNP_adm_ncard_le point D₀

end UDG.Ram.BaseNPEndpoint

open UDG.Ram.BaseNPEndpoint in
#print axioms baselineEntry38_generatesAt
open UDG.Ram.BaseNPEndpoint in
#print axioms main38Full_realsBoundedFin
open UDG.Ram.BaseNPEndpoint in
#print axioms main38Full_realsBoundedFin_19
open UDG.Ram.BaseNPEndpoint in
#print axioms baseNP15_8
open UDG.Ram.BaseNPEndpoint in
#print axioms final15_8_with_baseNP
open UDG.Ram.BaseNPEndpoint in
#print axioms main38Full_adm_ncard_le
