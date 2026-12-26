module

public import LowerArcIntersectionAudit

namespace BaselineAudit

open Set

private theorem continuous_lowerCircularArc (R a b : ℝ) : Continuous (lowerCircularArc R a b) :=
  continuous_const.sub (Real.continuous_sqrt.comp
    (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))

private theorem stableOrderOnClosedSpan {f g : ℝ → ℝ} {lo hi sample : ℝ}
    (cf : Continuous f) (cg : Continuous g) (inside : sample ∈ Ioo lo hi)
    (noTie : ∀ x ∈ Ioo lo hi, f x ≠ g x) (chosen : f sample ≤ g sample) :
    ∀ x ∈ Icc lo hi, f x ≤ g x := by
  intro x hx
  by_contra! misordered
  have strict := lt_of_le_of_ne chosen (noTie sample inside)
  let gap := fun z ↦ f z - g z
  have cont : Continuous gap := cf.sub cg
  have sampleSign : gap sample < 0 := sub_neg.mpr strict
  have otherSign : 0 < gap x := sub_pos.mpr misordered
  by_cases before : x ≤ sample
  · obtain ⟨z, hz, equal⟩ := intermediate_value_Ioo' before cont.continuousOn ⟨sampleSign, otherSign⟩
    exact noTie z ⟨hx.1.trans_lt hz.1, hz.2.trans inside.2⟩ (sub_eq_zero.mp equal)
  · have after := lt_of_not_ge before
    obtain ⟨z, hz, equal⟩ := intermediate_value_Ioo after.le cont.continuousOn ⟨sampleSign, otherSign⟩
    exact noTie z ⟨inside.1.trans hz.1, hz.2.trans_le hx.2⟩ (sub_eq_zero.mp equal)

public structure LowerArcPairPiece where
  lo : ℝ
  hi : ℝ
  useLeft : Bool

@[expose] public noncomputable def lowerArcPairEnvelope (wantMin : Bool) (R a b c e lo hi : ℝ) :
    List LowerArcPairPiece :=
  let f := lowerCircularArc R a b
  let g := lowerCircularArc R c e
  let sample := (lo + hi) / 2
  let whole := [⟨lo, hi, if wantMin then decide (f sample ≤ g sample) else decide (g sample ≤ f sample)⟩]
  match lowerCircularArcCrossing R a b c e with
  | none => whole
  | some (x, _) =>
    if lo < x ∧ x < hi then [⟨lo, x, wantMin⟩, ⟨x, hi, !wantMin⟩] else whole

public theorem lowerArcPairEnvelope_spec (wantMin : Bool) {R a b c e lo hi : ℝ}
    (ordered : a ≤ c) (span : lo < hi)
    (leftSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - a)^2)
    (rightSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c)^2) :
    let pieces := lowerArcPairEnvelope wantMin R a b c e lo hi
    let f := lowerCircularArc R a b
    let g := lowerCircularArc R c e
    pieces.length ≤ 2 ∧
    (∀ p ∈ pieces, lo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ hi) ∧
    (∀ x ∈ Icc lo hi, ∃ p ∈ pieces, x ∈ Icc p.lo p.hi) ∧
    ∀ p ∈ pieces, ∀ x ∈ Icc p.lo p.hi, (if p.useLeft then f x else g x) =
      (if wantMin then min (f x) (g x) else max (f x) (g x)) := by
  let f := lowerCircularArc R a b
  let g := lowerCircularArc R c e
  let sample := (lo + hi) / 2
  have sampleIn : sample ∈ Ioo lo hi := by constructor <;> dsimp [sample] <;> linarith only [span]
  let whole : List LowerArcPairPiece :=
    [⟨lo, hi, if wantMin then decide (f sample ≤ g sample) else decide (g sample ≤ f sample)⟩]
  let valid (pieces : List LowerArcPairPiece) := pieces.length ≤ 2 ∧
    (∀ p ∈ pieces, lo ≤ p.lo ∧ p.lo < p.hi ∧ p.hi ≤ hi) ∧
    (∀ x ∈ Icc lo hi, ∃ p ∈ pieces, x ∈ Icc p.lo p.hi) ∧
    ∀ p ∈ pieces, ∀ x ∈ Icc p.lo p.hi, (if p.useLeft then f x else g x) =
      (if wantMin then min (f x) (g x) else max (f x) (g x))
  have single (fg : f sample ≤ g sample → ∀ x ∈ Icc lo hi, f x ≤ g x)
      (gf : g sample ≤ f sample → ∀ x ∈ Icc lo hi, g x ≤ f x) : valid whole := by
    refine ⟨by simp [whole], ?_, ?_, ?_⟩
    · intro p mem
      rw [List.mem_singleton.mp mem]
      exact ⟨le_rfl, span, le_rfl⟩
    · intro x hx
      exact ⟨_, List.mem_singleton.mpr rfl, hx⟩
    · intro p mem x inside
      rw [List.mem_singleton.mp mem] at inside ⊢
      change (if (if wantMin then decide (f sample ≤ g sample) else decide (g sample ≤ f sample))
        then f x else g x) = _
      cases wantMin
      · by_cases h : g sample ≤ f sample
        · simp [h, max_eq_left (gf h x inside)]
        · simp [h, max_eq_right (fg (le_of_not_ge h) x inside)]
      · by_cases h : f sample ≤ g sample
        · simp [h, min_eq_left (fg h x inside)]
        · simp [h, min_eq_right (gf (le_of_not_ge h) x inside)]
  have unsplit (noTie : ∀ x ∈ Ioo lo hi, f x ≠ g x) : valid whole :=
    single (stableOrderOnClosedSpan (continuous_lowerCircularArc R a b)
      (continuous_lowerCircularArc R c e) sampleIn noTie)
      (stableOrderOnClosedSpan (continuous_lowerCircularArc R c e)
        (continuous_lowerCircularArc R a b) sampleIn (fun x hx ↦ (noTie x hx).symm))
  change valid (lowerArcPairEnvelope wantMin R a b c e lo hi)
  rcases lt_or_eq_of_le ordered with distinct | aligned
  · unfold lowerArcPairEnvelope
    cases found : lowerCircularArcCrossing R a b c e with
    | none =>
      apply unsplit
      intro x inside eq
      have mem := Ioo_subset_Icc_self inside
      have hit := (lowerCircularArcCrossing_exact distinct).mpr
        ⟨⟨leftSupport x mem, rfl⟩, ⟨rightSupport x mem, eq⟩⟩
      rw [found] at hit
      contradiction
    | some location =>
      rcases location with ⟨x, y⟩
      change valid (if lo < x ∧ x < hi then [⟨lo, x, wantMin⟩, ⟨x, hi, !wantMin⟩] else whole)
      by_cases internal : lo < x ∧ x < hi
      · rw [ite_eq_left internal]
        have common := (lowerCircularArcCrossing_exact distinct).mp found
        have equal : f x = g x := common.1.2.symm.trans common.2.2
        have leftSide (z : ℝ) (hz : z ∈ Icc lo x) : f z ≤ g z := by
          rcases lt_or_eq_of_le hz.2 with before | rfl
          · have cmp := strictLowerCircularArcDifference (b := b) (e := e) distinct before
              (rightSupport z ⟨hz.1, hz.2.trans internal.2.le⟩) common.1.1
            change f z - g z < f x - g x at cmp
            linarith only [cmp, equal]
          · exact equal.le
        have rightSide (z : ℝ) (hz : z ∈ Icc x hi) : g z ≤ f z := by
          rcases lt_or_eq_of_le hz.1 with after | same
          · have cmp := strictLowerCircularArcDifference (b := b) (e := e) distinct after
              common.2.1 (leftSupport z ⟨internal.1.le.trans hz.1, hz.2⟩)
            change f x - g x < f z - g z at cmp
            linarith only [cmp, equal]
          · rw [← same]
            exact equal.ge
        refine ⟨by simp, ?_, ?_, ?_⟩
        · intro p mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · exact ⟨le_rfl, internal.1, internal.2.le⟩
          · exact ⟨internal.1.le, internal.2, le_rfl⟩
        · intro z hz
          by_cases low : z ≤ x
          · exact ⟨_, List.mem_cons_self .., ⟨hz.1, low⟩⟩
          · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ⟨le_of_not_ge low, hz.2⟩⟩
        · intro p mem z hz
          simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with rfl | rfl
          · cases wantMin <;> simp [max_eq_right (leftSide z hz), min_eq_left (leftSide z hz)]
          · cases wantMin <;> simp [max_eq_left (rightSide z hz), min_eq_right (rightSide z hz)]
      · rw [ite_eq_right internal]
        apply unsplit
        intro z inside eq
        have mem := Ioo_subset_Icc_self inside
        have hit := (lowerCircularArcCrossing_exact distinct).mpr
          ⟨⟨leftSupport z mem, rfl⟩, ⟨rightSupport z mem, eq⟩⟩
        rw [found] at hit
        have same := congrArg Prod.fst (Option.some.inj hit)
        change x = z at same
        exact internal (same ▸ inside)
  · have miss : lowerCircularArcCrossing R a b c e = none := by
      simp [lowerCircularArcCrossing, aligned]
    unfold lowerArcPairEnvelope
    rw [miss]
    have constant (x : ℝ) : f x - g x = b - e := by
      change lowerCircularArc R a b x - lowerCircularArc R c e x = _
      rw [← aligned, lowerCircularArc_sameAbscissa]
    exact single (fun h x _ ↦ by linarith only [h, constant sample, constant x])
      (fun h x _ ↦ by linarith only [h, constant sample, constant x])

#print axioms lowerArcPairEnvelope_spec

end BaselineAudit
