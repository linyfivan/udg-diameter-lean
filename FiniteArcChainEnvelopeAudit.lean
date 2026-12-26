module

public import HomogeneousArcEnvelopeAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def finiteArcFamilyHeight {I : Type*}
    (wantMin : Bool) (children : Finset I) (nonempty : children.Nonempty)
    (value : I → ℝ → ℝ) (x : ℝ) : ℝ :=
  if wantMin then children.inf' nonempty (fun i ↦ value i x)
  else children.sup' nonempty (fun i ↦ value i x)

public theorem finiteArcFamilyHeight_continuous {I : Type*}
    (wantMin : Bool) (children : Finset I) (nonempty : children.Nonempty)
    (value : I → ℝ → ℝ) (continuous : ∀ i ∈ children, Continuous (value i)) :
    Continuous (finiteArcFamilyHeight wantMin children nonempty value) := by
  cases wantMin
  · have lift : Continuous (children.sup' nonempty value) :=
      Finset.sup'_induction _ _ (fun _ a _ b ↦ a.max b) continuous
    have eq : finiteArcFamilyHeight false children nonempty value = children.sup' nonempty value := by
      funext x
      exact (Finset.sup'_apply nonempty value x).symm
    rwa [eq]
  · have lift : Continuous (children.inf' nonempty value) :=
      Finset.inf'_induction _ _ (fun _ a _ b ↦ a.min b) continuous
    have eq : finiteArcFamilyHeight true children nonempty value = children.inf' nonempty value := by
      funext x
      exact (Finset.inf'_apply nonempty value x).symm
    rwa [eq]

public theorem finiteArcFamilyHeight_attains {I : Type*}
    (wantMin : Bool) (children : Finset I) (nonempty : children.Nonempty)
    (value : I → ℝ → ℝ) (x : ℝ) :
    attainsArcExtremum wantMin (fun i ↦ value i x) (children : Set I)
      (finiteArcFamilyHeight wantMin children nonempty value x) := by
  cases wantMin
  · obtain ⟨i, member, eq⟩ := Finset.exists_mem_eq_sup' nonempty (fun i ↦ value i x)
    refine ⟨⟨i, member, eq.symm⟩, ?_⟩
    intro j mem
    change max (children.sup' nonempty (fun i ↦ value i x)) (value j x) = _
    exact max_eq_left (Finset.le_sup' (fun i ↦ value i x) (show j ∈ children from mem))
  · obtain ⟨i, member, eq⟩ := Finset.exists_mem_eq_inf' nonempty (fun i ↦ value i x)
    refine ⟨⟨i, member, eq.symm⟩, ?_⟩
    intro j mem
    change min (children.inf' nonempty (fun i ↦ value i x)) (value j x) = _
    exact min_eq_left (Finset.inf'_le (fun i ↦ value i x) (show j ∈ children from mem))

@[expose] public def indexedArcChainFragment {I : Type*} (lo : ℝ)
    (pieces : I → List (ℝ × (ℝ × ℝ)))
    (id : Σ i, Fin (expandLowerArcPieces lo (pieces i)).length) : LowerArcFragment :=
  (expandLowerArcPieces lo (pieces id.1)).get id.2

@[expose] public def indexedArcChainFragments {I : Type*} (lo : ℝ)
    (pieces : I → List (ℝ × (ℝ × ℝ))) (children : Finset I) :
    Finset (Σ i, Fin (expandLowerArcPieces lo (pieces i)).length) :=
  children.sigma fun _ ↦ Finset.univ

public theorem indexedArcChainFragments_card {I : Type*} (lo : ℝ)
    (pieces : I → List (ℝ × (ℝ × ℝ))) (children : Finset I) :
    (indexedArcChainFragments lo pieces children).card =
      ∑ i ∈ children, (pieces i).length := by
  simp [indexedArcChainFragments, Finset.card_sigma, expandLowerArcPieces_length]

@[expose] public noncomputable def finiteArcChainEnvelope {I : Type*}
    (wantMin : Bool) (R lo hi : ℝ) (children : Finset I)
    (pieces : I → List (ℝ × (ℝ × ℝ))) : List (ℝ × (ℝ × ℝ)) :=
  let records := indexedArcChainFragments lo pieces children
  let fragment := indexedArcChainFragment lo pieces
  homogeneousArcEnvelope records (fun r ↦ (fragment r).lo) (fun r ↦ (fragment r).hi)
    (fun r ↦ (fragment r).center) wantMin R lo hi

public theorem finiteArcChainEnvelope_spec {I : Type*}
    (wantMin : Bool) (R lo hi : ℝ) (positive : lo < hi)
    (children : Finset I) (nonempty : children.Nonempty)
    (pieces : I → List (ℝ × (ℝ × ℝ))) (value : I → ℝ → ℝ)
    (continuous : ∀ i ∈ children, Continuous (value i))
    (valid : ∀ i ∈ children, arcEndListValid (representsLowerHeight R (value i)) lo hi (pieces i)) :
    let out := finiteArcChainEnvelope wantMin R lo hi children pieces
    let length := ∑ i ∈ children, (pieces i).length
    let digits := Nat.clog 2 (2 * length + 1)
    arcEndListValid (representsLowerHeight R (finiteArcFamilyHeight wantMin children nonempty value))
      lo hi out ∧ out.length ≤ (2 * length + 1 + length * (1 + 2 * digits * 2)) * (digits + 1) := by
  let records := indexedArcChainFragments lo pieces children
  let fragment := indexedArcChainFragment lo pieces
  let target := finiteArcFamilyHeight wantMin children nonempty value
  have original (r : Σ i, Fin (expandLowerArcPieces lo (pieces i)).length) (mem : r ∈ records) :
      lo ≤ (fragment r).lo ∧ (fragment r).lo < (fragment r).hi ∧ (fragment r).hi ≤ hi ∧
        ∀ x ∈ Icc (fragment r).lo (fragment r).hi, representsLowerHeight R (value r.1) (fragment r).center x :=
    expandLowerArcPieces_sound (valid r.1 (Finset.mem_sigma.mp mem).1)
      (fragment r) (List.get_mem _ _)
  have result := homogeneousArcEnvelope_spec records (fun r ↦ (fragment r).lo) (fun r ↦ (fragment r).hi)
    (fun r ↦ (fragment r).center) wantMin R lo hi positive
    (fun r mem ↦ ⟨(original r mem).1, (original r mem).2.1, (original r mem).2.2.1⟩)
    (fun r mem x inside ↦ ((original r mem).2.2.2 x inside).1)
    target (finiteArcFamilyHeight_continuous wantMin children nonempty value continuous)
    (fun x inside ↦ by
      have best := flattenedClosedArcExtremum (children : Set I) pieces value wantMin valid positive
        (show x ∈ Icc lo hi from ⟨inside.1.le, inside.2.le⟩)
        (finiteArcFamilyHeight_attains wantMin children nonempty value x)
      simpa only [records, indexedArcChainFragments, fragment, indexedArcChainFragment, Finset.mem_sigma,
        Finset.mem_univ, Finset.mem_coe, and_true, target] using best)
  change _ ∧ (finiteArcChainEnvelope wantMin R lo hi children pieces).length ≤ _ at result
  simpa only [records, indexedArcChainFragments_card, target, fragment, finiteArcChainEnvelope] using result

#print axioms finiteArcFamilyHeight_continuous
#print axioms finiteArcFamilyHeight_attains
#print axioms indexedArcChainFragments_card
#print axioms finiteArcChainEnvelope_spec

end BaselineAudit
