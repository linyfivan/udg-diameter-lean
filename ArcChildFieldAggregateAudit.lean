module

public import FiniteArcChainEnvelopeAudit
public import RankArcFieldAudit

namespace BaselineAudit

@[expose] public noncomputable def aggregateArcChildFields {I : Type*}
    (wantMin : Bool) (R lo hi : ℝ) (children : Finset I)
    (fields : I → Option (List (ℝ × (ℝ × ℝ)))) :
    Option (List (ℝ × (ℝ × ℝ))) := by
  classical
  let finite := children.filter (fun i ↦ (fields i).isSome)
  exact if finite.Nonempty ∧ (wantMin = true ∨ finite = children) then
    some (finiteArcChainEnvelope wantMin R lo hi finite (fun i ↦ (fields i).getD []))
  else none

@[expose] public noncomputable def arcChildFieldThreshold {I : Type*}
    (wantMin : Bool) (children : Finset I) (nonempty : children.Nonempty)
    (value : I → ℝ → WithTop ℝ) (x : ℝ) : WithTop ℝ :=
  if wantMin then children.inf' nonempty (fun i ↦ value i x)
  else children.sup' nonempty (fun i ↦ value i x)

public theorem aggregateArcChildFields_spec {I : Type*}
    (wantMin : Bool) (R lo hi : ℝ) (positive : lo < hi)
    (children : Finset I) (nonempty : children.Nonempty)
    (fields : I → Option (List (ℝ × (ℝ × ℝ)))) (value : I → ℝ → WithTop ℝ)
    (sound : ∀ i ∈ children, arcFieldRepresents R lo hi (fields i) (value i)) :
    arcFieldRepresents R lo hi (aggregateArcChildFields wantMin R lo hi children fields)
      (arcChildFieldThreshold wantMin children nonempty value) := by
  classical
  let finite := children.filter (fun i ↦ (fields i).isSome)
  have inside (i : I) (mem : i ∈ finite) := (Finset.mem_filter.mp mem).1
  have topAt (i : I) (mem : i ∈ children) (pruned : i ∉ finite) :
      ∀ x, value i x = ⊤ := by
    have missing : fields i = none := by
      cases eq : fields i with
      | none => rfl
      | some p => exact False.elim (pruned (Finset.mem_filter.mpr ⟨mem, by simp [eq]⟩))
    simpa only [missing, arcFieldRepresents] using sound i mem
  have realExists (i : I) : ∃ height : ℝ → ℝ, i ∈ finite →
      Continuous height ∧ arcEndListValid (representsLowerHeight R height) lo hi ((fields i).getD []) ∧
        ∀ x, value i x = (height x : WithTop ℝ) := by
    by_cases mem : i ∈ finite
    · have valid := sound i (inside i mem)
      cases eq : fields i with
      | none => exact False.elim (by simpa [eq] using (Finset.mem_filter.mp mem).2)
      | some ps =>
        obtain ⟨height, continuous, span, exactly⟩ := show
          ∃ height : ℝ → ℝ, Continuous height ∧
            arcEndListValid (representsLowerHeight R height) lo hi ps ∧
              ∀ x, value i x = (height x : WithTop ℝ) from by simpa [arcFieldRepresents, eq] using valid
        exact ⟨height, fun _ ↦ ⟨continuous, by simpa [eq] using span, exactly⟩⟩
    · exact ⟨fun _ ↦ 0, fun h ↦ False.elim (mem h)⟩
  choose height realization using realExists
  change arcFieldRepresents R lo hi
    (if finite.Nonempty ∧ (wantMin = true ∨ finite = children) then
      some (finiteArcChainEnvelope wantMin R lo hi finite (fun i ↦ (fields i).getD [])) else none)
      (arcChildFieldThreshold wantMin children nonempty value)
  by_cases needed : finite.Nonempty ∧ (wantMin = true ∨ finite = children)
  · rw [ite_eq_left needed]
    let actual := finiteArcFamilyHeight wantMin finite needed.1 height
    have continuity := finiteArcFamilyHeight_continuous wantMin finite needed.1 height
      (fun i h ↦ (realization i h).1)
    have construction := (finiteArcChainEnvelope_spec wantMin R lo hi positive finite needed.1
      (fun i ↦ (fields i).getD []) height (fun i mem ↦ (realization i mem).1)
      (fun i mem ↦ (realization i mem).2.1)).1
    refine ⟨actual, continuity, construction, ?_⟩
    intro x
    have he (i : I) (m : i ∈ finite) := (realization i m).2.2 x
    cases wantMin
    · have all : finite = children := needed.2.resolve_left Bool.false_ne_true
      change children.sup' nonempty (fun i ↦ value i x) =
        ((finite.sup' needed.1 (fun i ↦ height i x) : ℝ) : WithTop ℝ)
      rw [Finset.apply_sup'_eq_sup'_comp needed.1 (fun z : ℝ ↦ (z : WithTop ℝ))
        (fun _ _ ↦ rfl)]
      apply Finset.sup'_congr nonempty all.symm
      intro i mem
      exact he i (all ▸ mem)
    · change children.inf' nonempty (fun i ↦ value i x) =
        ((finite.inf' needed.1 (fun i ↦ height i x) : ℝ) : WithTop ℝ)
      rw [Finset.apply_inf'_eq_inf'_comp needed.1 (fun z : ℝ ↦ (z : WithTop ℝ))
        (fun _ _ ↦ rfl)]
      change children.inf' nonempty (fun i ↦ value i x) =
        finite.inf' needed.1 (fun i ↦ (height i x : WithTop ℝ))
      rw [← Finset.inf'_congr needed.1 rfl he]
      apply le_antisymm
      · apply Finset.le_inf'
        intro i mem
        exact Finset.inf'_le (fun j ↦ value j x) (inside i mem)
      · apply Finset.le_inf'
        intro i mem
        by_cases current : i ∈ finite
        · exact Finset.inf'_le (fun j ↦ value j x) current
        · rw [topAt i mem current x]
          exact le_top
  · rw [ite_eq_right needed]
    intro x
    cases wantMin
    · have missing : ∃ i ∈ children, i ∉ finite := by
        by_contra! all
        have same : finite = children := Finset.Subset.antisymm (fun i m ↦ inside i m) all
        exact needed ⟨same.symm ▸ nonempty, Or.inr same⟩
      obtain ⟨i, mem, pruned⟩ := missing
      change children.sup' nonempty (fun i ↦ value i x) = ⊤
      apply top_unique
      rw [← topAt i mem pruned x]
      exact Finset.le_sup' (fun i ↦ value i x) mem
    · change children.inf' nonempty (fun i ↦ value i x) = ⊤
      apply Finset.inf'_eq_of_forall
      intro i mem
      exact topAt i mem (fun current ↦ needed ⟨⟨i, current⟩, Or.inl rfl⟩) x

#print axioms aggregateArcChildFields_spec

end BaselineAudit
