module

public import LowerEnvelopeMergeAudit

namespace BaselineAudit

@[expose] public def attainsArcExtremum {A : Type*} (wantMin : Bool)
    (height : A → ℝ) (members : Set A) (value : ℝ) : Prop :=
  (∃ a ∈ members, height a = value) ∧
    ∀ a ∈ members, arcHeightCombine wantMin value (height a) = value

private theorem arcHeightCombine_best_trans (wantMin : Bool) {a b c : ℝ}
    (left : arcHeightCombine wantMin a b = a) (right : arcHeightCombine wantMin b c = b) :
    arcHeightCombine wantMin a c = a := by
  cases wantMin
  · exact max_eq_left ((max_eq_left_iff.mp right).trans (max_eq_left_iff.mp left))
  · exact min_eq_left ((min_eq_left_iff.mp left).trans (min_eq_left_iff.mp right))

public theorem attainsArcExtremum_unique {A : Type*} {wantMin : Bool}
    {height : A → ℝ} {members : Set A} {v w : ℝ}
    (first : attainsArcExtremum wantMin height members v)
    (second : attainsArcExtremum wantMin height members w) : v = w := by
  obtain ⟨a, aMem, aValue⟩ := first.1
  obtain ⟨b, bMem, bValue⟩ := second.1
  have firstBest := first.2 b bMem
  have secondBest := second.2 a aMem
  rw [bValue] at firstBest
  rw [aValue] at secondBest
  cases wantMin
  · exact (max_eq_left_iff.mp secondBest).antisymm (max_eq_left_iff.mp firstBest)
  · exact (min_eq_left_iff.mp firstBest).antisymm (min_eq_left_iff.mp secondBest)

public theorem attainsArcExtremum_of_cover {A B : Type*} (wantMin : Bool)
    (height : A → ℝ) (buckets : Set B) (members : B → Set A) (all : Set A)
    (covered : ∀ a, a ∈ all ↔ ∃ b ∈ buckets, a ∈ members b)
    (summary : B → ℝ) (localBest : ∀ b ∈ buckets,
      attainsArcExtremum wantMin height (members b) (summary b))
    {value : ℝ} (best : attainsArcExtremum wantMin summary buckets value) :
    attainsArcExtremum wantMin height all value := by
  obtain ⟨b, member, bValue⟩ := best.1
  obtain ⟨a, mem, aValue⟩ := (localBest b member).1
  refine ⟨⟨a, (covered a).mpr ⟨b, member, mem⟩, aValue.trans bValue⟩, ?_⟩
  intro r inAll
  obtain ⟨q, active, present⟩ := (covered r).mp inAll
  exact arcHeightCombine_best_trans wantMin (best.2 q active) ((localBest q active).2 r present)

#print axioms attainsArcExtremum_unique
#print axioms attainsArcExtremum_of_cover

end BaselineAudit
