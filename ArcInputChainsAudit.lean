module

public import ArcExtremumCoverAudit

namespace BaselineAudit

open Set

public structure LowerArcFragment where
  lo : ℝ
  hi : ℝ
  center : ℝ × ℝ

@[expose] public def expandLowerArcPieces : ℝ → List (ℝ × (ℝ × ℝ)) → List LowerArcFragment
  | _, [] => []
  | lo, p :: tail => ⟨lo, p.1, p.2⟩ :: expandLowerArcPieces p.1 tail

public theorem expandLowerArcPieces_length (lo : ℝ) (pieces : List (ℝ × (ℝ × ℝ))) :
    (expandLowerArcPieces lo pieces).length = pieces.length := by
  induction pieces generalizing lo with
  | nil => rfl
  | cons p tail ih => simp [expandLowerArcPieces, ih]

public theorem expandLowerArcPieces_sound {R lo hi : ℝ} {value : ℝ → ℝ}
    {pieces : List (ℝ × (ℝ × ℝ))} (valid : arcEndListValid (representsLowerHeight R value) lo hi pieces)
    (r : LowerArcFragment) (mem : r ∈ expandLowerArcPieces lo pieces) :
    lo ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ hi ∧
      ∀ x ∈ Icc r.lo r.hi, representsLowerHeight R value r.center x := by
  induction pieces generalizing lo with
  | nil => simp [expandLowerArcPieces] at mem
  | cons p tail ih =>
    simp only [expandLowerArcPieces, List.mem_cons] at mem
    rcases mem with rfl | later
    · exact ⟨le_rfl, valid.1, valid.2.1, valid.2.2.1⟩
    · obtain ⟨start, positive, stop, semantics⟩ := ih valid.2.2.2 later
      exact ⟨valid.1.le.trans start, positive, stop, semantics⟩

public theorem expandLowerArcPieces_cover {R lo hi x : ℝ} {value : ℝ → ℝ}
    {pieces : List (ℝ × (ℝ × ℝ))} (valid : arcEndListValid (representsLowerHeight R value) lo hi pieces)
    (positive : lo < hi) (inside : x ∈ Icc lo hi) :
    ∃ r ∈ expandLowerArcPieces lo pieces, x ∈ Icc r.lo r.hi := by
  induction pieces generalizing lo with
  | nil => exact False.elim (positive.ne valid)
  | cons p tail ih =>
    by_cases early : x ≤ p.1
    · exact ⟨⟨lo, p.1, p.2⟩, List.mem_cons_self, inside.1, early⟩
    · have after := lt_of_not_ge early
      obtain ⟨r, mem, cover⟩ := ih valid.2.2.2 (after.trans_le inside.2) ⟨after.le, inside.2⟩
      exact ⟨r, List.mem_cons_of_mem _ mem, cover⟩

public theorem flattenedClosedArcExtremum {I : Type*}
    (children : Set I) (pieces : I → List (ℝ × (ℝ × ℝ))) (value : I → ℝ → ℝ)
    (wantMin : Bool) {R lo hi x goal : ℝ}
    (valid : ∀ i ∈ children, arcEndListValid (representsLowerHeight R (value i)) lo hi (pieces i))
    (positive : lo < hi) (inside : x ∈ Icc lo hi)
    (best : attainsArcExtremum wantMin (fun i ↦ value i x) children goal) :
    let expanded := fun i ↦ expandLowerArcPieces lo (pieces i)
    let source := fun id : (Σ i, Fin (expanded i).length) ↦ (expanded id.1).get id.2
    attainsArcExtremum wantMin (fun id ↦ lowerCircularArc R (source id).center.1 (source id).center.2 x)
      {id | id.1 ∈ children ∧ x ∈ Icc (source id).lo (source id).hi} goal := by
  let expanded := fun i ↦ expandLowerArcPieces lo (pieces i)
  let source := fun id : (Σ i, Fin (expanded i).length) ↦ (expanded id.1).get id.2
  let members := fun i ↦ {id | id.1 = i ∧ x ∈ Icc (source id).lo (source id).hi}
  refine attainsArcExtremum_of_cover wantMin _ children members _ (fun id ↦ ?_) (fun i ↦ value i x)
    (fun i iMem ↦ ?_) best
  · constructor
    · rintro ⟨child, cover⟩
      exact ⟨id.1, child, rfl, cover⟩
    · rintro ⟨i, child, same, cover⟩
      exact ⟨same.symm ▸ child, cover⟩
  · obtain ⟨r, mem, covers⟩ := expandLowerArcPieces_cover (valid i iMem) positive inside
    obtain ⟨j, same⟩ := List.mem_iff_get.mp mem
    have semantics := (expandLowerArcPieces_sound (valid i iMem) r mem).2.2.2 x covers
    refine ⟨⟨⟨i, j⟩, ⟨rfl, ?_⟩, ?_⟩, ?_⟩
    · change x ∈ Icc ((expanded i).get j).lo ((expanded i).get j).hi
      rw [same]
      exact covers
    · change lowerCircularArc R ((expanded i).get j).center.1 ((expanded i).get j).center.2 x = _
      rw [same]
      exact semantics.2
    · rintro ⟨child, j⟩ ⟨same, covers⟩
      change child = i at same
      subst child
      have mem := List.get_mem (expanded i) j
      have lookup := (expandLowerArcPieces_sound (valid i iMem) ((expanded i).get j) mem).2.2.2 x covers
      change arcHeightCombine wantMin (value i x)
        (lowerCircularArc R ((expanded i).get j).center.1 ((expanded i).get j).center.2 x) = _
      rw [lookup.2]
      cases wantMin <;> simp [arcHeightCombine]

#print axioms expandLowerArcPieces_length
#print axioms expandLowerArcPieces_sound
#print axioms expandLowerArcPieces_cover
#print axioms flattenedClosedArcExtremum

end BaselineAudit
