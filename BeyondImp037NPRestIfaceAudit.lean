module

public import BeyondImp037StageAudit
public import BeyondImp037NPCatalogueAudit

namespace BeyondImp037NPRest

open BaselineAudit ImproveAudit UDG UDG.Ram UDG.Spec BeyondImp035Partition BeyondImp033Layout
  BeyondImp034Stage BeyondImp037Param BeyondImp037Prefix BeyondImp037Stage

@[expose] public def Cont37RestSafe : Prop :=
  ∀ {n : ℕ} (point : Input n) (σ0 : Store (wordWidth 96 n)) (L : StaticData74 n),
    Main37At point σ0 L →
    ∀ (t : Fin (table74Len (main37Ctx point L)) → Bool) (m1 : Mem (wordWidth 96 n)),
      Base31 (main37Ctx point L) L t
        (max (main37Ctx point L).E
          (smallEccMax35 L (main37Ctx point L).graph (main37Ctx point L).Δ)) m1 →
      ∀ (l : List (Fin n)) (out : Mem (wordWidth 96 n)),
        l.length = 1 * (main37Ctx point L).Δ ^ 2 →
        SmpPreInv out m1 128 (lay31Draws n) (1 * (main37Ctx point L).Δ ^ 2) l →
        SafeAtG (BaselineEntry37 point) cont37Rest out

end BeyondImp037NPRest
