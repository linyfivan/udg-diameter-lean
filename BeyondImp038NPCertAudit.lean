import BeyondImp038NPPrefixAudit
import BeyondImp038TargetAudit

set_option autoImplicit false

namespace BeyondImp038NPCert

open UDG UDG.Ram UDG.Spec BeyondImp038Stage BeyondImp038NPPrefix

theorem prefix38Cases_holds : Prefix38Cases := by
  intro n point initial init
  rcases BeyondImp038Target.main38Prefix_cases point init with ⟨-, h⟩ | ⟨-, k0, σ0, L, run, M, -⟩
  · exact Or.inl fun tape ↦ by
      obtain ⟨k, hk, -⟩ := h tape
      exact ⟨k, hk⟩
  · exact Or.inr ⟨k0, σ0, L, run, M⟩

theorem targetFields15_8_main38Full : TargetFields15_8 main38Full.toProgram 96 :=
  ⟨by norm_num,
    fun _ point ↦ (BeyondImp038Target.main38Full_F125 point).1,
    fun _ point ↦ (BeyondImp038Target.main38Full_F125 point).2.1,
    fun _ point ↦ machineRuntime_measurable _ _ point,
    fun _ point ↦ measurableSet_returns _ _ point,
    fun _ point ↦ (BeyondImp038Target.main38Full_F125 point).2.2,
    BeyondImp038Target.main38Full_expected_finite,
    BeyondImp038Target.main38Full_expected_uniform15_8⟩

theorem final15_8_np :
    TargetFields15_8 main38Full.toProgram 96 ∧
      BaselineRelativeNP 96 baseUnits37 (fun _ point ↦ BaselineEntry38 point) main38Full :=
  BeyondImp038NPPrefix.final15_8_np prefix38Cases_holds targetFields15_8_main38Full

theorem exactDiameterLasVegas15_8_of_np : UDG.Improvement.ExactDiameterLasVegas15_8 :=
  exactDiameterLasVegas15_8_iff_exists_fields.mpr ⟨_, _, final15_8_np.1⟩

end BeyondImp038NPCert

#print axioms BeyondImp038NPCert.final15_8_np
#print axioms BeyondImp038NPCert.exactDiameterLasVegas15_8_of_np
