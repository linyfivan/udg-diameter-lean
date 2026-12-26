module

public import LowerArcIntersectionAudit

namespace BaselineAudit

open Set

@[expose] public def arcEndListValid {A : Type*} (meaning : A → ℝ → Prop) :
    ℝ → ℝ → List (ℝ × A) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, stop :: rest => lo < stop.1 ∧ stop.1 ≤ hi ∧
    (∀ x ∈ Icc lo stop.1, meaning stop.2 x) ∧ arcEndListValid meaning stop.1 hi rest

private theorem arcEndList_trim {A : Type*} {meaning : A → ℝ → Prop} {lo start hi : ℝ}
    {head : ℝ × A} {rest : List (ℝ × A)}
    (valid : arcEndListValid meaning lo hi (head :: rest))
    (after : lo ≤ start) (nonempty : start < head.1) :
    arcEndListValid meaning start hi (head :: rest) := by
  exact ⟨nonempty, valid.2.1, fun x hx ↦ valid.2.2.1 x ⟨after.trans hx.1, hx.2⟩, valid.2.2.2⟩

@[expose] public noncomputable def alignArcEnds {A B : Type*} :
    ℕ → List (ℝ × A) → List (ℝ × B) → List (ℝ × (A × B))
  | 0, _, _ => []
  | fuel + 1, left :: ls, right :: rs => by
    classical
    exact (min left.1 right.1, left.2, right.2) ::
      (if left.1 < right.1 then alignArcEnds fuel ls (right :: rs)
       else if right.1 < left.1 then alignArcEnds fuel (left :: ls) rs
       else alignArcEnds fuel ls rs)
  | _, _, _ => []

public theorem alignArcEnds_spec {A B : Type*} (P : A → ℝ → Prop) (Q : B → ℝ → Prop)
    (fuel : ℕ) (lo hi : ℝ) (left : List (ℝ × A)) (right : List (ℝ × B))
    (lv : arcEndListValid P lo hi left) (rv : arcEndListValid Q lo hi right)
    (enough : left.length + right.length ≤ fuel) :
    let pieces := alignArcEnds fuel left right
    arcEndListValid (fun pair x ↦ P pair.1 x ∧ Q pair.2 x) lo hi pieces ∧
      pieces.length ≤ left.length + right.length := by
  induction fuel generalizing lo left right with
  | zero =>
    cases left with
    | nil => exact ⟨lv, Nat.zero_le _⟩
    | cons a ls => simp at enough
  | succ fuel ih =>
    cases left with
    | nil => exact ⟨lv, Nat.zero_le _⟩
    | cons a ls =>
      cases right with
      | nil => exact ⟨rv, Nat.zero_le _⟩
      | cons b rs =>
        have pairMeaning (x : ℝ) (mem : x ∈ Icc lo (min a.1 b.1)) : P a.2 x ∧ Q b.2 x := by
          exact ⟨lv.2.2.1 x ⟨mem.1, mem.2.trans (min_le_left _ _)⟩,
            rv.2.2.1 x ⟨mem.1, mem.2.trans (min_le_right _ _)⟩⟩
        simp only [alignArcEnds]
        by_cases leftBefore : a.1 < b.1
        · rw [ite_eq_left leftBefore]
          obtain ⟨validTail, count⟩ :=
            ih a.1 ls (b :: rs) lv.2.2.2 (arcEndList_trim rv lv.1.le leftBefore)
              (by simp only [List.length_cons] at enough ⊢; omega)
          refine ⟨⟨lt_min lv.1 rv.1, (min_le_left _ _).trans lv.2.1, pairMeaning, ?_⟩, ?_⟩
          · rwa [min_eq_left leftBefore.le]
          · simp only [List.length_cons] at count ⊢
            omega
        · rw [ite_eq_right leftBefore]
          by_cases rightBefore : b.1 < a.1
          · rw [ite_eq_left rightBefore]
            obtain ⟨validTail, count⟩ :=
              ih b.1 (a :: ls) rs (arcEndList_trim lv rv.1.le rightBefore) rv.2.2.2
                (by simp only [List.length_cons] at enough ⊢; omega)
            refine ⟨⟨lt_min lv.1 rv.1, (min_le_left _ _).trans lv.2.1, pairMeaning, ?_⟩, ?_⟩
            · rwa [min_eq_right rightBefore.le]
            · simp only [List.length_cons] at count ⊢
              omega
          · rw [ite_eq_right rightBefore]
            have endEq : a.1 = b.1 := le_antisymm (le_of_not_gt rightBefore) (le_of_not_gt leftBefore)
            have rest : arcEndListValid Q a.1 hi rs := by rw [endEq]; exact rv.2.2.2
            obtain ⟨validTail, count⟩ :=
              ih a.1 ls rs lv.2.2.2 rest (by simp only [List.length_cons] at enough; omega)
            refine ⟨⟨lt_min lv.1 rv.1, (min_le_left _ _).trans lv.2.1, pairMeaning, ?_⟩, ?_⟩
            · rwa [min_eq_left endEq.le]
            · simp only [List.length_cons] at count ⊢
              omega

#print axioms alignArcEnds_spec

end BaselineAudit
