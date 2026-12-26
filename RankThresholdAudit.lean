module

public import CellOffsetArcAudit

namespace BaselineAudit

@[expose] public def allRankThreshold {C H : Type*} [LinearOrder H] (own : H)
    (children : Finset C) (occupied : children.Nonempty) (threshold : C → H) : H :=
  min own (children.sup' occupied threshold)

@[expose] public def anyRankThreshold {C H : Type*} [LinearOrder H] (own : H)
    (children : Finset C) (occupied : children.Nonempty) (threshold : C → H) : H :=
  min own (children.inf' occupied threshold)

public theorem allRankThreshold_cover {C H : Type*} [LinearOrder H] (own inherited query : H)
    (children : Finset C) (occupied : children.Nonempty) (threshold : C → H) :
    min inherited (allRankThreshold own children occupied threshold) ≤ query ↔
      ∀ c ∈ children, min (min inherited own) (threshold c) ≤ query := by
  rw [allRankThreshold, ← min_assoc]
  by_cases hit : min inherited own ≤ query
  · exact ⟨fun _ _ _ ↦ min_le_iff.mpr (Or.inl hit), fun _ ↦ min_le_iff.mpr (Or.inl hit)⟩
  · simpa only [min_le_iff, hit, false_or] using
      (Finset.sup'_le_iff (H := occupied) (f := threshold) (a := query))

public theorem anyRankThreshold_avoid {C H : Type*} [LinearOrder H] (own inherited query : H)
    (children : Finset C) (occupied : children.Nonempty) (threshold : C → H) :
    query < min inherited (anyRankThreshold own children occupied threshold) ↔
      ∀ c ∈ children, query < min (min inherited own) (threshold c) := by
  rw [anyRankThreshold, ← min_assoc]
  constructor
  · intro avoid c hc
    refine lt_min (lt_min_iff.mp avoid).1 ?_
    exact (lt_min_iff.mp avoid).2.trans_le (Finset.inf'_le threshold hc)
  · intro every
    obtain ⟨c, hc⟩ := occupied
    refine lt_min (lt_min_iff.mp (every c hc)).1 ?_
    exact (Finset.lt_inf'_iff _).mpr (fun child mem ↦ (lt_min_iff.mp (every child mem)).2)

@[expose] public def attachedArcThreshold {R : Type*} (records : Finset R)
    (height : R → ℝ) : WithTop ℝ :=
  records.inf (fun disk ↦ (height disk : WithTop ℝ))

public theorem attachedArcThreshold_hit {R : Type*} (records : Finset R)
    (height : R → ℝ) (query : ℝ) :
    attachedArcThreshold records height ≤ (query : WithTop ℝ) ↔
      ∃ disk ∈ records, height disk ≤ query := by
  rw [attachedArcThreshold, Finset.inf_le_iff (WithTop.coe_lt_top query)]
  simp only [WithTop.coe_le_coe]

#print axioms attachedArcThreshold_hit

#print axioms allRankThreshold_cover
#print axioms anyRankThreshold_avoid

end BaselineAudit
