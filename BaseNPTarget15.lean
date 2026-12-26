module

public import BeyondImp033NPCriterionAudit
public import BeyondImp038StageAudit

set_option autoImplicit false

namespace UDG.Ram.BaseNPTarget

open UDG.Ram BeyondImp038Stage

@[expose] public def constants15_8 : Set ℚ :=
  {-2, -1, 0, 1/4, 1/2, 1, 2, 3, 4, 6}

@[expose] public def BaseNP15_8 : Prop :=
  ∃ D : ℕ, RealsBoundedFin main38Full.toProgram 96 D constants15_8

end UDG.Ram.BaseNPTarget
