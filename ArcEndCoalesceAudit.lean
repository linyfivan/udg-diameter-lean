module

public import ArcSpanAlignmentAudit

namespace BaselineAudit

open Set

@[expose] public def coalesceArcEndsFrom {A : Type*} [DecidableEq A] (pending : ℝ × A) :
    List (ℝ × A) → List (ℝ × A)
  | [] => [pending]
  | next :: rest =>
    if pending.2 = next.2 then coalesceArcEndsFrom next rest
    else pending :: coalesceArcEndsFrom next rest

@[expose] public def coalesceArcEnds {A : Type*} [DecidableEq A] :
    List (ℝ × A) → List (ℝ × A)
  | [] => []
  | first :: rest => coalesceArcEndsFrom first rest

private theorem coalesceArcEndsFrom_valid {A : Type*} [DecidableEq A] (P : A → ℝ → Prop)
    (pending : ℝ × A) (tail : List (ℝ × A)) (lo hi : ℝ)
    (valid : arcEndListValid P lo hi (pending :: tail)) :
    arcEndListValid P lo hi (coalesceArcEndsFrom pending tail) := by
  induction tail generalizing lo pending with
  | nil => exact valid
  | cons next rest ih =>
    simp only [coalesceArcEndsFrom]
    by_cases same : pending.2 = next.2
    · rw [ite_eq_left same]
      apply ih next lo
      refine ⟨valid.1.trans valid.2.2.2.1, valid.2.2.2.2.1, ?_, valid.2.2.2.2.2.2⟩
      intro x hx
      by_cases early : x ≤ pending.1
      · rw [← same]
        exact valid.2.2.1 x ⟨hx.1, early⟩
      · exact valid.2.2.2.2.2.1 x ⟨le_of_not_ge early, hx.2⟩
    · rw [ite_eq_right same]
      exact ⟨valid.1, valid.2.1, valid.2.2.1, ih next pending.1 valid.2.2.2⟩

private theorem coalesceArcEndsFrom_sublist {A : Type*} [DecidableEq A]
    (pending : ℝ × A) (tail : List (ℝ × A)) :
    (coalesceArcEndsFrom pending tail).Sublist (pending :: tail) := by
  induction tail generalizing pending with
  | nil => exact List.Sublist.refl _
  | cons next rest ih =>
    simp only [coalesceArcEndsFrom]
    split
    · exact List.Sublist.cons _ (ih next)
    · exact List.Sublist.cons_cons _ (ih next)

private theorem coalesceArcEndsFrom_shape {A : Type*} [DecidableEq A]
    (pending : ℝ × A) (tail : List (ℝ × A)) :
    ∃ head rest, coalesceArcEndsFrom pending tail = head :: rest ∧ head.2 = pending.2 ∧
      (head :: rest).IsChain (fun a b ↦ a.2 ≠ b.2) := by
  induction tail generalizing pending with
  | nil => exact ⟨pending, [], rfl, rfl, by simp⟩
  | cons next rest ih =>
    obtain ⟨head, rest, eq, payload, chain⟩ := ih next
    simp only [coalesceArcEndsFrom]
    by_cases same : pending.2 = next.2
    · rw [ite_eq_left same]
      exact ⟨head, rest, eq, payload.trans same.symm, chain⟩
    · rw [ite_eq_right same, eq]
      refine ⟨pending, head :: rest, rfl, rfl, List.isChain_cons.mpr ⟨?_, chain⟩⟩
      intro z mem
      have eq : head = z := by simpa using mem
      rw [← eq, payload]
      exact same

public theorem coalesceArcEnds_spec {A : Type*} [DecidableEq A]
    (P : A → ℝ → Prop) (lo hi : ℝ) (pieces : List (ℝ × A))
    (valid : arcEndListValid P lo hi pieces) :
    let out := coalesceArcEnds pieces
    arcEndListValid P lo hi out ∧ out.Sublist pieces ∧ out.IsChain (fun a b ↦ a.2 ≠ b.2) := by
  cases pieces with
  | nil => exact ⟨valid, List.Sublist.refl _, by simp [coalesceArcEnds]⟩
  | cons first rest =>
    obtain ⟨head, suffix, eq, _, chain⟩ := coalesceArcEndsFrom_shape first rest
    refine ⟨coalesceArcEndsFrom_valid P first _ lo hi valid, coalesceArcEndsFrom_sublist first rest,
      ?_⟩
    rw [coalesceArcEnds, eq]
    exact chain

#print axioms coalesceArcEnds_spec

end BaselineAudit
