module

public import TypedVCAudit
import all TypedWalkAudit
import all GeometryAudit

namespace BeyondImp038VariableTick

open BaselineAudit

private theorem no_five_pairwise_witnesses {V : Type*} (point : V → ℝ × ℝ) (M : Set V)
    (sample : Fin 5 → V) (center : Fin 5 → Fin 5 → V) (budget : Fin 5 → Fin 5 → ℕ)
    (membership : ∀ i j h, HasTypedLastTick (thresholdGraph point 1) M (center i j) (sample h)
      (budget i j) ↔ h = i ∨ h = j) : False := by
  let G := thresholdGraph point 1
  have paths (i j : Fin 5) :
      Nonempty (LastTickTrajectory G M (center i j) (sample i) (budget i j) ×
        LastTickTrajectory G M (center i j) (sample j) (budget i j)) := by
    obtain ⟨left⟩ := ((membership i j i).mpr (Or.inl rfl)).exists_trajectory
    obtain ⟨right⟩ := ((membership i j j).mpr (Or.inr rfl)).exists_trajectory
    exact ⟨(left, right)⟩
  let w (i j : Fin 5) := (paths i j).some
  have routes (i j : Fin 5) := (w i j).1.exists_pair_route (w i j).2
  choose route covered using routes
  obtain ⟨i, j, u, v, _, _, hiu, hiv, hju, hjv, z, hz₁, hz₂⟩ :=
    k5PolygonalContact (fun i ↦ euclideanCoordinates (point (sample i))) (fun i j _ ↦ route i j)
  have excluded {h f g : Fin 5} (hf : h ≠ f) (hg : h ≠ g) :
      ¬HasTypedLastTick G M (center f g) (sample h) (budget f g) := by
    intro hmem
    rcases (membership f g h).mp hmem with same | same
    · exact hf same
    · exact hg same
  rcases covered i j hz₁ with zl | zl <;> rcases covered u v hz₂ with zr | zr
  · exact ((w i j).1.crossed_of_trace_contact (w u v).1 ⟨z, zl, zr⟩).elim
      (excluded hiu.symm hju.symm) (excluded hiu hiv)
  · exact ((w i j).1.crossed_of_trace_contact (w u v).2 ⟨z, zl, zr⟩).elim
      (excluded hiv.symm hjv.symm) (excluded hiu hiv)
  · exact ((w i j).2.crossed_of_trace_contact (w u v).1 ⟨z, zl, zr⟩).elim
      (excluded hiu.symm hju.symm) (excluded hju hjv)
  · exact ((w i j).2.crossed_of_trace_contact (w u v).2 ⟨z, zl, zr⟩).elim
      (excluded hiv.symm hjv.symm) (excluded hju hjv)

public theorem shattered_card_le_of_lastTickColumns {V X : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (M : Set V) (center : X → V) (budget : X → ℕ) (bit : V → X → Bool)
    (faithful : ∀ x s, bit s x = true → ∀ t,
      bit t x = true ↔ HasTypedLastTick (thresholdGraph point 1) M (center x) t (budget x))
    (columns : Finset X) (rows : Finset V)
    (shatters : (dualTraces columns rows bit).Shatters rows) : rows.card ≤ 4 := by
  classical
  by_contra! large
  have enough : 5 ≤ Fintype.card rows := by rw [Fintype.card_coe]; omega
  let embed : Fin 5 ↪ rows :=
    (Fin.castLEEmb enough).trans (Fintype.equivFin rows).symm.toEmbedding
  let sample (i : Fin 5) : V := (embed i).val
  have distinct : Function.Injective sample := fun _ _ h ↦ embed.injective (Subtype.ext h)
  have inRows (i : Fin 5) : sample i ∈ rows := (embed i).property
  have witness (i j : Fin 5) : ∃ x : X, ∀ h : Fin 5,
      HasTypedLastTick (thresholdGraph point 1) M (center x) (sample h) (budget x) ↔
        h = i ∨ h = j := by
    obtain ⟨trace, member, exactTrace⟩ := shatters (t := {sample i, sample j}) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact inRows i
      · exact inRows j)
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp member
    have bitIff (h : Fin 5) : bit (sample h) x = true ↔ h = i ∨ h = j := by
      have e := Finset.ext_iff.mp exactTrace (sample h)
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton, inRows h, true_and, distinct.eq_iff] at e
      exact e
    refine ⟨x, fun h ↦ ?_⟩
    rw [← faithful x (sample i) ((bitIff i).mpr (Or.inl rfl)) (sample h)]
    exact bitIff h
  choose col hcol using witness
  exact no_five_pairwise_witnesses point M sample (fun i j ↦ center (col i j))
    (fun i j ↦ budget (col i j)) hcol

public theorem lastTickTrace_variableBudget {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (M : Set V) (columns : Finset (V × ℕ)) :
    DualTraceBound columns
      (fun s z ↦ open Classical in
        decide (HasTypedLastTick (thresholdGraph point 1) M z.1 s z.2)) 5 4 := by
  classical
  exact dualTraceBound_of_shattered_card columns _ 4 (fun rows h ↦
    shattered_card_le_of_lastTickColumns point M Prod.fst Prod.snd _
      (fun _ _ _ _ ↦ decide_eq_true_iff) columns rows h)

public theorem signedTypedTrace_variableRadius {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (M : Set V) (columns : Finset (V × ℤ)) :
    DualTraceBound columns
      (fun s z ↦ open Classical in
        decide (z.1 ∈ signedTypedBall (thresholdGraph point 1) M z.2 s)) 5 4 := by
  classical
  refine dualTraceBound_of_shattered_card columns _ 4 (fun rows h ↦
    shattered_card_le_of_lastTickColumns point M Prod.fst (fun z ↦ (z.2 - 1).toNat) _
      ?_ columns rows h)
  intro x s hs t
  have positive : 0 < x.2 := (of_decide_eq_true hs).1
  rw [decide_eq_true_iff]
  simp only [signedTypedBall, Set.mem_ofPred_eq, positive, true_and]
  exact hasTypedFirstTick_iff_hasTypedLastTick_reverse

public theorem fixedTick_dualTraceBound_of_variableBudget {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (M : Set V) (ticks : ℕ) (columns : Finset V) :
    DualTraceBound columns (lastTickBit (thresholdGraph point 1) M ticks) 5 4 := by
  classical
  intro rows
  have same : dualTraces columns rows (lastTickBit (thresholdGraph point 1) M ticks) =
      dualTraces (columns.image fun x ↦ (x, ticks)) rows
        (fun s z ↦ decide (HasTypedLastTick (thresholdGraph point 1) M z.1 s z.2)) := by
    unfold dualTraces
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    ext s
    simp [lastTickBit]
  rw [same]
  exact lastTickTrace_variableBudget point M _ rows

public theorem lastTickDimensionFour_of_variableBudget {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) : LastTickDimensionFour (thresholdGraph point 1) := by
  intro types ticks columns rows shatters
  exact shattered_card_le_of_lastTickColumns point types id (fun _ ↦ ticks)
    (lastTickBit _ types ticks) (fun _ _ _ _ ↦ by simp [lastTickBit]) columns rows shatters

@[expose] public noncomputable def linePoint (i : Fin 3) : ℝ × ℝ := (((i : ℕ) : ℝ), 0)

private theorem linePoint_adj_zero_one : (thresholdGraph linePoint 1).Adj 0 1 :=
  ⟨by decide, by norm_num [squaredSeparation, linePoint]⟩

private theorem linePoint_adj_one_two : (thresholdGraph linePoint 1).Adj 1 2 :=
  ⟨by decide, by norm_num [squaredSeparation, linePoint]⟩

private theorem linePoint_not_adj_zero_two : ¬(thresholdGraph linePoint 1).Adj 0 2 := by
  rintro ⟨_, h⟩
  norm_num [squaredSeparation, linePoint] at h

private theorem linePoint_reach_budget_one :
    HasTypedLastTick (thresholdGraph linePoint 1) Set.univ 0 2 1 :=
  ⟨1, Set.mem_univ _, .step linePoint_adj_zero_one (.nil 1), Or.inr linePoint_adj_one_two⟩

private theorem linePoint_not_reach_budget_zero :
    ¬HasTypedLastTick (thresholdGraph linePoint 1) Set.univ 0 2 0 := by
  rintro ⟨w, _, walk, final⟩
  cases walk
  rcases final with h | h
  · exact absurd h (by decide)
  · exact linePoint_not_adj_zero_two h

public theorem variableBudget_trace_example :
    (dualTraces ({(0, 0), (0, 1)} : Finset (Fin 3 × ℕ)) Finset.univ
      (fun s z ↦ open Classical in
        decide (HasTypedLastTick (thresholdGraph linePoint 1) Set.univ z.1 s z.2))).card = 2 := by
  classical
  unfold dualTraces
  rw [Finset.image_insert, Finset.image_singleton]
  apply Finset.card_pair
  intro h
  have e := Finset.ext_iff.mp h 2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at e
  exact linePoint_not_reach_budget_zero (e.mpr linePoint_reach_budget_one)

#print axioms shattered_card_le_of_lastTickColumns
#print axioms lastTickTrace_variableBudget
#print axioms signedTypedTrace_variableRadius
#print axioms fixedTick_dualTraceBound_of_variableBudget
#print axioms lastTickDimensionFour_of_variableBudget
#print axioms variableBudget_trace_example

end BeyondImp038VariableTick
