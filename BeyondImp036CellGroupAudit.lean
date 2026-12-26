module

public import Static74Audit
public import GridSeedBfsAudit
import all GeometryAudit

set_option autoImplicit false

namespace BeyondImp036CellGroup

open BaselineAudit

variable {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}

public theorem piece_eq_of_cell (h : L.Valid point Δ) {s w : Fin n} (hs : s ∉ L.bd)
    (hc : halfUnitCell (point w) = halfUnitCell (point s)) : L.pieceOf w = L.pieceOf s := by
  by_cases e : w = s
  · rw [e]
  · exact h.closed s hs w ⟨Ne.symm e, (squaredSeparation_lt_one_of_halfUnitCell_eq hc.symm).le⟩

public theorem grp_eq_of_cell (h : L.Valid point Δ) {s w : Fin n} (hs : s ∉ L.bd)
    (hc : halfUnitCell (point w) = halfUnitCell (point s)) : L.grpOf w = L.grpOf s :=
  (h.grp_spec w s).mpr ⟨piece_eq_of_cell h hs hc, hc⟩

public theorem cell_eq_group (h : L.Valid point Δ) {s : Fin n} (hs : s ∉ L.bd) (w : Fin n) :
    halfUnitCell (point w) = halfUnitCell (point s) ↔ L.grpOf w = L.grpOf s :=
  ⟨grp_eq_of_cell h hs, fun hg ↦ ((h.grp_spec w s).mp hg).2⟩

end BeyondImp036CellGroup

#print axioms BeyondImp036CellGroup.piece_eq_of_cell
#print axioms BeyondImp036CellGroup.grp_eq_of_cell
#print axioms BeyondImp036CellGroup.cell_eq_group
