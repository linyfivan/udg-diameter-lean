module

public import FiniteArcChainEnvelopeAudit
public import RankArcFieldAudit
import all ArcBucketMicrospanAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def buildOwnArcField {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) : Option (List (ℝ × (ℝ × ℝ))) :=
  let centers := records.toList.map center
  (balancedLowerEnvelopeTree (Nat.clog 2 centers.length) centers).map
    (fun t ↦ t.envelope true R lo hi)

public theorem buildOwnArcField_spec {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    let field := buildOwnArcField records center R lo hi
    let own := fun x ↦ attachedArcThreshold records (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x)
    arcFieldRepresents R lo hi field own ∧ arcFieldPieceCount field ≤ records.card := by
  classical
  by_cases nonempty : records.Nonempty
  · let centers := records.toList.map center
    let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
    let value := finiteArcFamilyHeight true records nonempty height
    have localFull (p : ℝ × ℝ) (member : p ∈ centers) (x : ℝ) (bounds : x ∈ Icc lo hi) :
        0 ≤ R - (x - p.1)^2 := by
      obtain ⟨r, present, rfl⟩ := List.mem_map.mp member
      exact full r (Finset.mem_toList.mp present) x bounds
    have centersNonempty : centers ≠ [] := by
      obtain ⟨r, present⟩ := nonempty
      have member : center r ∈ centers := List.mem_map.mpr ⟨r, Finset.mem_toList.mpr present, rfl⟩
      exact fun h ↦ by simp [h] at member
    obtain ⟨t, built, span, length, _⟩ :=
      balancedLowerEnvelopeTree_envelope true R lo hi centers positive centersNonempty localFull
    have targetContinuous : Continuous value :=
      finiteArcFamilyHeight_continuous _ _ _ _ (fun r _ ↦ continuous_lowerCircularArc R (center r).1 (center r).2)
    have exactOpen : EqOn (t.value true R) value (Ioo lo hi) := by
      intro x inside
      have closed : x ∈ Icc lo hi := ⟨inside.1.le, inside.2.le⟩
      have valueBest := finiteArcFamilyHeight_attains true records nonempty height x
      have currentBest : attainsArcExtremum true (fun r ↦ height r x) (records : Set A) (t.value true R x) := by
        obtain ⟨p, present, _, correct⟩ := arcEndLookup_spec _ _ span.1 positive closed
        obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (span.2.1 p present))
        refine ⟨⟨r, Finset.mem_toList.mp mem, ?_⟩, ?_⟩
        · change lowerCircularArc R (center r).1 (center r).2 x = _
          simpa [eq] using correct.2
        · intro r member
          exact span.2.2 x closed (center r) (List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨r, Finset.mem_toList.mpr member, rfl⟩))
      exact attainsArcExtremum_unique currentBest valueBest
    have continuousTree := t.continuous_value true R
    have valid := arcEndListValid_congr_on_open _ positive continuousTree targetContinuous exactOpen span.1
    have eq : buildOwnArcField records center R lo hi = some (t.envelope true R lo hi) := by
      unfold buildOwnArcField
      dsimp only
      rw [built]
      rfl
    dsimp only
    rw [eq]
    refine ⟨⟨value, targetContinuous, valid, ?_⟩, length.trans ?_⟩
    · intro x
      change records.inf (fun r ↦ (height r x : WithTop ℝ)) =
        ((records.inf' nonempty (fun r ↦ height r x) : ℝ) : WithTop ℝ)
      rw [Finset.apply_inf'_eq_inf'_comp nonempty (fun z : ℝ ↦ (z : WithTop ℝ)) (fun _ _ ↦ rfl)]
      exact (Finset.inf'_eq_inf nonempty _).symm
    · exact (List.toFinset_card_le centers).trans (by simp [centers])
  · have empty : records = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst records
    simp [buildOwnArcField, balancedLowerEnvelopeTree, arcFieldRepresents, arcFieldPieceCount,
      attachedArcThreshold]

#print axioms buildOwnArcField_spec

end BaselineAudit
