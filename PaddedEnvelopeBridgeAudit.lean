module

public import OwnArcFieldAudit
public import PaddedLowerEnvelopeAudit

namespace BaselineAudit

open Set

public theorem LowerEnvelopeMergeTree.family_nonempty (t : LowerEnvelopeMergeTree) :
    t.family.Nonempty := by
  induction t with
  | leaf p => exact ⟨p, by simp [family]⟩
  | join l r ihL _ => exact ihL.mono Finset.subset_union_left

public theorem LowerEnvelopeMergeTree.value_continuous (t : LowerEnvelopeMergeTree)
    (wantMin : Bool) (R : ℝ) : Continuous (t.value wantMin R) := by
  induction t with
  | leaf p => exact continuous_lowerCircularArc R p.1 p.2
  | join l r hl hr =>
    cases wantMin
    · exact hl.max hr
    · exact hl.min hr

public theorem finiteArcFamilyHeight_congr {I : Type*} (wantMin : Bool) {s s' : Finset I}
    (eq : s = s') (h : s.Nonempty) (h' : s'.Nonempty) (value : I → ℝ → ℝ) :
    finiteArcFamilyHeight wantMin s h value = finiteArcFamilyHeight wantMin s' h' value := by
  subst eq
  rfl

public theorem LowerEnvelopeMergeTree.value_eq_familyHeight (t : LowerEnvelopeMergeTree)
    (wantMin : Bool) (R : ℝ) :
    t.value wantMin R = finiteArcFamilyHeight wantMin t.family t.family_nonempty
      (fun p x ↦ lowerCircularArc R p.1 p.2 x) := by
  funext x
  induction t with
  | leaf p => cases wantMin <;> simp [value, family, finiteArcFamilyHeight]
  | join l r ihL ihR =>
    change arcHeightCombine wantMin (l.value wantMin R x) (r.value wantMin R x) = _
    rw [ihL, ihR]
    cases wantMin
    · exact (Finset.sup'_union l.family_nonempty r.family_nonempty _).symm
    · exact (Finset.inf'_union l.family_nonempty r.family_nonempty _).symm

public theorem LowerEnvelopeMergeTree.value_eq_of_family_eq {t t' : LowerEnvelopeMergeTree}
    (same : t.family = t'.family) (wantMin : Bool) (R : ℝ) :
    t.value wantMin R = t'.value wantMin R := by
  rw [t.value_eq_familyHeight, t'.value_eq_familyHeight]
  exact finiteArcFamilyHeight_congr wantMin same _ _ _

public theorem paddedLowerEnvelopeTree_nil :
    paddedLowerEnvelopeTree [] = some (.leaf (0, 0)) := by
  simp [paddedLowerEnvelopeTree, padCenters, bottomUpLowerEnvelopeTree, bottomUpMergeRounds]

@[expose] public def paddedLowerEnvelopePlan (centers : List (ℝ × ℝ)) :
    Option LowerEnvelopeMergeTree :=
  match centers with
  | [] => none
  | _ :: _ => paddedLowerEnvelopeTree centers

public theorem paddedLowerEnvelopePlan_nil (fuel : ℕ) :
    paddedLowerEnvelopePlan [] = balancedLowerEnvelopeTree fuel [] := by
  simp [paddedLowerEnvelopePlan, balancedLowerEnvelopeTree]

public theorem paddedLowerEnvelopePlan_of_ne_nil {centers : List (ℝ × ℝ)} (nonempty : centers ≠ []) :
    paddedLowerEnvelopePlan centers = paddedLowerEnvelopeTree centers := by
  cases centers with
  | nil => exact absurd rfl nonempty
  | cons _ _ => rfl

public theorem paddedLowerEnvelopeTree_family (centers : List (ℝ × ℝ)) (nonempty : centers ≠ []) :
    ∃ t, paddedLowerEnvelopeTree centers = some t ∧ t.family = centers.toFinset ∧
      t.leafCount = 2 ^ Nat.clog 2 centers.length ∧ t.height ≤ Nat.clog 2 centers.length := by
  have padNe : padCenters centers ≠ [] :=
    List.ne_nil_of_length_pos (by rw [padCenters_length]; positivity)
  obtain ⟨t, built, height, leaves, family⟩ := bottomUpLowerEnvelopeTree_spec (padCenters centers) padNe
  have clogPad : Nat.clog 2 (padCenters centers).length = Nat.clog 2 centers.length := by
    rw [padCenters_length, Nat.clog_pow 2 _ (by decide)]
  exact ⟨t, built, family.trans (padCenters_toFinset nonempty),
    leaves.trans (padCenters_length centers), height.trans clogPad.le⟩

public theorem paddedLowerEnvelopePlan_envelope (wantMin : Bool) (R lo hi : ℝ)
    (centers : List (ℝ × ℝ)) (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1)^2) :
    ∃ t, paddedLowerEnvelopePlan centers = some t ∧
      isCommonLowerEnvelope wantMin R lo hi centers.toFinset (t.value wantMin R)
        (t.envelope wantMin R lo hi) ∧
      (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
      t.mergeInputVolume wantMin R lo hi ≤ 2 * (Nat.clog 2 centers.length * centers.length) := by
  obtain ⟨t, built, valid, length, volume, pow, -⟩ :=
    paddedLowerEnvelopeTree_envelope wantMin R lo hi centers positive nonempty full
  refine ⟨t, by rw [paddedLowerEnvelopePlan_of_ne_nil nonempty, built], valid, length, ?_⟩
  calc t.mergeInputVolume wantMin R lo hi
      ≤ Nat.clog 2 centers.length * 2 ^ Nat.clog 2 centers.length := volume
    _ ≤ Nat.clog 2 centers.length * (2 * centers.length) := Nat.mul_le_mul_left _ pow
    _ = 2 * (Nat.clog 2 centers.length * centers.length) := by ring

public theorem paddedLowerEnvelopeTree_value (wantMin : Bool) (R : ℝ)
    (centers : List (ℝ × ℝ)) (nonempty : centers ≠ []) :
    ∃ t, paddedLowerEnvelopeTree centers = some t ∧
      t.value wantMin R = finiteArcFamilyHeight wantMin centers.toFinset
        (List.toFinset_nonempty_iff centers |>.mpr nonempty)
        (fun p x ↦ lowerCircularArc R p.1 p.2 x) := by
  obtain ⟨t, built, family, -, -⟩ := paddedLowerEnvelopeTree_family centers nonempty
  exact ⟨t, built, (t.value_eq_familyHeight wantMin R).trans
    (finiteArcFamilyHeight_congr wantMin family _ _ _)⟩

public theorem paddedLowerEnvelopeTree_value_eq_balanced (wantMin : Bool) (R : ℝ)
    (centers : List (ℝ × ℝ)) (nonempty : centers ≠ []) :
    ∃ t t', balancedLowerEnvelopeTree (Nat.clog 2 centers.length) centers = some t ∧
      paddedLowerEnvelopeTree centers = some t' ∧ t'.value wantMin R = t.value wantMin R := by
  obtain ⟨t, built, -, -, family⟩ := balancedLowerEnvelopeTree_spec (Nat.clog 2 centers.length)
    centers (List.length_pos_iff.mpr nonempty) (Nat.le_pow_clog (by decide) _)
  obtain ⟨t', built', family', -, -⟩ := paddedLowerEnvelopeTree_family centers nonempty
  exact ⟨t, t', built, built',
    LowerEnvelopeMergeTree.value_eq_of_family_eq (family'.trans family.symm) wantMin R⟩

public theorem ownArcField_of_commonEnvelope {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi) (nonempty : records.Nonempty)
    (f : ℝ → ℝ) (continuous : Continuous f) (pieces : List (ℝ × (ℝ × ℝ)))
    (span : isCommonLowerEnvelope true R lo hi (records.toList.map center).toFinset f pieces)
    (length : pieces.length ≤ (records.toList.map center).toFinset.card) :
    let own := fun x ↦ attachedArcThreshold records (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x)
    arcFieldRepresents R lo hi (some pieces) own ∧ arcFieldPieceCount (some pieces) ≤ records.card := by
  intro own
  let centers := records.toList.map center
  let height := fun r x ↦ lowerCircularArc R (center r).1 (center r).2 x
  let value := finiteArcFamilyHeight true records nonempty height
  have targetContinuous : Continuous value :=
    finiteArcFamilyHeight_continuous _ _ _ _ (fun r _ ↦ continuous_lowerCircularArc R (center r).1 (center r).2)
  have exactOpen : EqOn f value (Ioo lo hi) := by
    intro x inside
    have closed : x ∈ Icc lo hi := ⟨inside.1.le, inside.2.le⟩
    have valueBest := finiteArcFamilyHeight_attains true records nonempty height x
    have currentBest : attainsArcExtremum true (fun r ↦ height r x) (records : Set A) (f x) := by
      obtain ⟨p, present, _, correct⟩ := arcEndLookup_spec _ _ span.1 positive closed
      obtain ⟨r, mem, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (span.2.1 p present))
      refine ⟨⟨r, Finset.mem_toList.mp mem, ?_⟩, ?_⟩
      · change lowerCircularArc R (center r).1 (center r).2 x = _
        simpa [eq] using correct.2
      · intro r member
        exact span.2.2 x closed (center r) (List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨r, Finset.mem_toList.mpr member, rfl⟩))
    exact attainsArcExtremum_unique currentBest valueBest
  have valid := arcEndListValid_congr_on_open _ positive continuous targetContinuous exactOpen span.1
  refine ⟨⟨value, targetContinuous, valid, ?_⟩, ?_⟩
  · intro x
    change records.inf (fun r ↦ (height r x : WithTop ℝ)) =
      ((records.inf' nonempty (fun r ↦ height r x) : ℝ) : WithTop ℝ)
    rw [Finset.apply_inf'_eq_inf'_comp nonempty (fun z : ℝ ↦ (z : WithTop ℝ)) (fun _ _ ↦ rfl)]
    exact (Finset.inf'_eq_inf nonempty _).symm
  · change pieces.length ≤ records.card
    exact length.trans ((List.toFinset_card_le centers).trans (by simp [centers]))

@[expose] public noncomputable def buildOwnArcFieldPadded {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) : Option (List (ℝ × (ℝ × ℝ))) :=
  (paddedLowerEnvelopePlan (records.toList.map center)).map (fun t ↦ t.envelope true R lo hi)

public theorem buildOwnArcFieldPadded_spec {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (full : ∀ r ∈ records, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - (center r).1)^2) :
    let field := buildOwnArcFieldPadded records center R lo hi
    let own := fun x ↦ attachedArcThreshold records (fun r ↦ lowerCircularArc R (center r).1 (center r).2 x)
    arcFieldRepresents R lo hi field own ∧ arcFieldPieceCount field ≤ records.card := by
  by_cases nonempty : records.Nonempty
  · let centers := records.toList.map center
    have localFull (p : ℝ × ℝ) (member : p ∈ centers) (x : ℝ) (bounds : x ∈ Icc lo hi) :
        0 ≤ R - (x - p.1)^2 := by
      obtain ⟨r, present, rfl⟩ := List.mem_map.mp member
      exact full r (Finset.mem_toList.mp present) x bounds
    have centersNonempty : centers ≠ [] := by
      obtain ⟨r, present⟩ := nonempty
      have member : center r ∈ centers := List.mem_map.mpr ⟨r, Finset.mem_toList.mpr present, rfl⟩
      exact fun h ↦ by simp [h] at member
    obtain ⟨t, built, span, length, _⟩ :=
      paddedLowerEnvelopePlan_envelope true R lo hi centers positive centersNonempty localFull
    have eq : buildOwnArcFieldPadded records center R lo hi = some (t.envelope true R lo hi) := by
      unfold buildOwnArcFieldPadded
      rw [built]
      rfl
    dsimp only
    rw [eq]
    exact ownArcField_of_commonEnvelope records center R lo hi positive nonempty
      (t.value true R) (t.value_continuous true R) _ span length
  · have empty : records = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst records
    simp [buildOwnArcFieldPadded, paddedLowerEnvelopePlan, arcFieldRepresents, arcFieldPieceCount,
      attachedArcThreshold]

public theorem buildOwnArcFieldPadded_isNone {A : Type*} (records : Finset A)
    (center : A → ℝ × ℝ) (R lo hi : ℝ) :
    (buildOwnArcFieldPadded records center R lo hi).isNone =
      (buildOwnArcField records center R lo hi).isNone := by
  by_cases nonempty : records.Nonempty
  · have centersNonempty : records.toList.map center ≠ [] := by
      simpa [Finset.toList_eq_nil] using nonempty.ne_empty
    obtain ⟨t, built, -, -, -⟩ := balancedLowerEnvelopeTree_spec
      (Nat.clog 2 (records.toList.map center).length) (records.toList.map center)
      (List.length_pos_iff.mpr centersNonempty) (Nat.le_pow_clog (by decide) _)
    obtain ⟨t', built', -, -, -⟩ := paddedLowerEnvelopeTree_family _ centersNonempty
    simp only [buildOwnArcFieldPadded, buildOwnArcField, paddedLowerEnvelopePlan_of_ne_nil centersNonempty,
      built, built', Option.map_some, Option.isNone_some]
  · have empty : records = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst records
    simp [buildOwnArcFieldPadded, buildOwnArcField, paddedLowerEnvelopePlan, balancedLowerEnvelopeTree]

#print axioms LowerEnvelopeMergeTree.family_nonempty
#print axioms LowerEnvelopeMergeTree.value_continuous
#print axioms finiteArcFamilyHeight_congr
#print axioms LowerEnvelopeMergeTree.value_eq_familyHeight
#print axioms LowerEnvelopeMergeTree.value_eq_of_family_eq
#print axioms paddedLowerEnvelopeTree_nil
#print axioms paddedLowerEnvelopePlan_nil
#print axioms paddedLowerEnvelopePlan_of_ne_nil
#print axioms paddedLowerEnvelopeTree_family
#print axioms paddedLowerEnvelopePlan_envelope
#print axioms paddedLowerEnvelopeTree_value
#print axioms paddedLowerEnvelopeTree_value_eq_balanced
#print axioms ownArcField_of_commonEnvelope
#print axioms buildOwnArcFieldPadded_spec
#print axioms buildOwnArcFieldPadded_isNone

end BaselineAudit
