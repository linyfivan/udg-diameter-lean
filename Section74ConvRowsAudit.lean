module

public import Section74RowsAudit
public import Section74RoundProjAudit

namespace BaselineAudit

@[expose] public def RoundConversion.movedFamily : RoundConversion → RoundRowFamily
  | .oldToSearch _ => .previousFull
  | .searchToTyped t => .typed t
  | .previousToAuxiliary t => .cumulative (t - 1)
  | .typedToAuxiliary t => .typed t
  | .auxiliaryToCumulative t => .cumulative t
  | .oldToBoundary _ => .previousFull
  | .boundaryToCumulative last => .cumulative last

@[expose] public def RoundConversion.coarseView : RoundConversion → RoundPathView
  | .oldToSearch _ => .previousFull
  | .searchToTyped t => .typed t
  | .previousToAuxiliary t => .cumulative (t - 1)
  | .typedToAuxiliary t => .typed t
  | .auxiliaryToCumulative t => .cumulative t
  | .oldToBoundary _ => .previousFull
  | .boundaryToCumulative last => .cumulative last

@[expose] public def RoundConversion.fineView : RoundConversion → RoundPathView
  | .oldToSearch t => .search t
  | .searchToTyped t => .search t
  | .previousToAuxiliary t => .auxiliary t
  | .typedToAuxiliary t => .auxiliary t
  | .auxiliaryToCumulative t => .auxiliary t
  | .oldToBoundary last => .boundaryBridge last
  | .boundaryToCumulative last => .boundaryBridge last

@[expose] public def conversionRows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (step : RoundConversion) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ tag i = step.movedFamily)

public theorem roundConversion_endpoints (step : RoundConversion) :
    step.views = (step.coarseView, step.fineView) ∨
      step.views = (step.fineView, step.coarseView) := by
  cases step <;> simp [RoundConversion.views, RoundConversion.coarseView, RoundConversion.fineView]

public theorem roundConversion_coarse_families (step : RoundConversion) :
    step.coarseView.families = {step.movedFamily} ∧
      step.coarseView.families ⊆ step.fineView.families := by
  cases step <;>
    simp [RoundConversion.coarseView, RoundConversion.fineView, RoundConversion.movedFamily,
      RoundPathView.families]

public theorem roundConversion_coarse_families_eq_inter (step : RoundConversion) :
    step.coarseView.families = step.views.1.families ∩ step.views.2.families := by
  have sub := (roundConversion_coarse_families step).2
  rcases roundConversion_endpoints step with h | h
  · rw [h]
    exact (Finset.inter_eq_left.mpr sub).symm
  · rw [h]
    exact (Finset.inter_eq_right.mpr sub).symm

public theorem conversionRows_eq_coarse {m : ℕ} (tag : Fin m → RoundRowFamily)
    (step : RoundConversion) :
    conversionRows tag step = viewRows tag step.coarseView ∧
      viewRows tag step.coarseView = viewRows tag step.views.1 ∩ viewRows tag step.views.2 ∧
      viewRows tag step.coarseView ⊆ viewRows tag step.fineView := by
  obtain ⟨single, sub⟩ := roundConversion_coarse_families step
  have inter := roundConversion_coarse_families_eq_inter step
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp [conversionRows, viewRows, single]
  · ext i
    simp only [viewRows, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    rw [inter, Finset.mem_inter]
  · intro i hi
    simp only [viewRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact sub hi

public theorem sampledCoarseRows_subset_conversionRows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (step : RoundConversion) :
    Finset.univ.filter (fun i ↦ viewSample tag draw step.coarseView i = true) ⊆
      conversionRows tag step := by
  intro i hi
  have picked := (Finset.mem_filter.mp hi).2
  have member : i ∈ viewRows tag step.coarseView := by
    simp only [viewSample, Bool.and_eq_true, decide_eq_true_eq] at picked
    exact picked.1
  rw [(conversionRows_eq_coarse tag step).1]
  exact member

@[expose] public def roundConversionList (last : ℕ) : List RoundConversion :=
  [.oldToBoundary last, .boundaryToCumulative last] ++
    (List.range last).flatMap (fun i ↦
      [.oldToSearch (i + 1), .searchToTyped (i + 1), .previousToAuxiliary (i + 1),
        .typedToAuxiliary (i + 1), .auxiliaryToCumulative (i + 1)])

public theorem roundConversionList_length (last : ℕ) :
    (roundConversionList last).length = 5 * last + 2 := by
  simp [roundConversionList, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

public theorem mem_roundConversionList (last : ℕ) (step : RoundConversion) :
    step ∈ roundConversionList last ↔ step.inRound last := by
  have shift (t : ℕ) : (∃ i, i < last ∧ t = i + 1) ↔ 0 < t ∧ t ≤ last :=
    ⟨fun ⟨i, lt, eq⟩ ↦ by omega, fun h ↦ ⟨t - 1, by omega, by omega⟩⟩
  cases step <;> simp [roundConversionList, RoundConversion.inRound, shift]

public theorem roundConversionList_rows {m : ℕ} (tag : Fin m → RoundRowFamily) (last : ℕ) :
    ∀ step ∈ roundConversionList last,
      conversionRows tag step = viewRows tag step.coarseView ∧
      conversionRows tag step = viewRows tag step.views.1 ∩ viewRows tag step.views.2 ∧
      step.coarseView.families = {step.movedFamily} ∧
      step.coarseView.families ⊆ step.fineView.families ∧
      step.coarseView ∈ roundViews last ∧ step.fineView ∈ roundViews last := by
  intro step listed
  have valid := (mem_roundConversionList last step).mp listed
  obtain ⟨rowsEq, interEq, _⟩ := conversionRows_eq_coarse tag step
  obtain ⟨single, sub⟩ := roundConversion_coarse_families step
  obtain ⟨left, right⟩ := roundConversion_views_mem step valid
  have both : step.coarseView ∈ roundViews last ∧ step.fineView ∈ roundViews last := by
    rcases roundConversion_endpoints step with h | h <;> rw [h] at left right
    · exact ⟨left, right⟩
    · exact ⟨right, left⟩
  exact ⟨rowsEq, rowsEq.trans interEq, single, sub, both⟩

public theorem conversionRowsAt_subset_disjoint {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (center : Fin m → Fin n) (step : RoundConversion) (P Q : Finset (Fin n)) :
    (conversionRows tag step).filter (fun i ↦ center i ∈ P) ⊆ viewRows tag step.coarseView ∧
      (Disjoint P Q → Disjoint ((conversionRows tag step).filter (fun i ↦ center i ∈ P))
        ((conversionRows tag step).filter (fun i ↦ center i ∈ Q))) := by
  refine ⟨?_, fun disjoint ↦ ?_⟩
  · rw [← (conversionRows_eq_coarse tag step).1]
    exact Finset.filter_subset _ _
  · apply Finset.disjoint_left.mpr
    intro i hP hQ
    exact Finset.disjoint_left.mp disjoint (Finset.mem_filter.mp hP).2 (Finset.mem_filter.mp hQ).2

#print axioms roundConversion_endpoints
#print axioms roundConversion_coarse_families
#print axioms roundConversion_coarse_families_eq_inter
#print axioms conversionRows_eq_coarse
#print axioms sampledCoarseRows_subset_conversionRows
#print axioms roundConversionList_length
#print axioms mem_roundConversionList
#print axioms roundConversionList_rows
#print axioms conversionRowsAt_subset_disjoint

public inductive RoundProduction where

  | intervalSearch (t : ℕ)

  | cumulativeUnion (t : ℕ)

  | boundaryInsert (last : ℕ)

@[expose] public def RoundProduction.hostView : RoundProduction → RoundPathView
  | .intervalSearch t => .search t
  | .cumulativeUnion t => .auxiliary t
  | .boundaryInsert last => .boundaryBridge last

@[expose] public def RoundProduction.producedFamily : RoundProduction → RoundRowFamily
  | .intervalSearch t => .typed t
  | .cumulativeUnion t => .cumulative t
  | .boundaryInsert last => .cumulative last

@[expose] public def RoundProduction.inputFamilies : RoundProduction → Finset RoundRowFamily
  | .intervalSearch _ => {.previousFull}
  | .cumulativeUnion t => {.cumulative (t - 1), .typed t}
  | .boundaryInsert _ => {.previousFull}

@[expose] public def RoundProduction.incoming : RoundProduction → List RoundConversion
  | .intervalSearch t => [.oldToSearch t]
  | .cumulativeUnion t => [.previousToAuxiliary t, .typedToAuxiliary t]
  | .boundaryInsert last => [.oldToBoundary last]

@[expose] public def RoundProduction.outgoing : RoundProduction → RoundConversion
  | .intervalSearch t => .searchToTyped t
  | .cumulativeUnion t => .auxiliaryToCumulative t
  | .boundaryInsert last => .boundaryToCumulative last

@[expose] public def RoundProduction.inRound (last : ℕ) : RoundProduction → Prop
  | .intervalSearch t | .cumulativeUnion t => 0 < t ∧ t ≤ last
  | .boundaryInsert t => t = last

@[expose] public def producedRows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (p : RoundProduction) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ tag i = p.producedFamily)

@[expose] public def productionInputRows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (p : RoundProduction) : Finset (Fin m) :=
  Finset.univ.filter (fun i ↦ tag i ∈ p.inputFamilies)

public theorem roundProduction_host_families (p : RoundProduction) :
    p.hostView.families = p.inputFamilies ∪ {p.producedFamily} := by
  cases p <;> ext f <;>
    simp [RoundProduction.hostView, RoundProduction.inputFamilies,
      RoundProduction.producedFamily, RoundPathView.families]

public theorem roundProduction_rows {m : ℕ} (tag : Fin m → RoundRowFamily)
    (p : RoundProduction) :
    producedRows tag p ⊆ viewRows tag p.hostView ∧
      productionInputRows tag p ⊆ viewRows tag p.hostView ∧
      viewRows tag p.hostView = productionInputRows tag p ∪ producedRows tag p := by
  have fam := roundProduction_host_families p
  have mem (i : Fin m) : i ∈ viewRows tag p.hostView ↔
      i ∈ productionInputRows tag p ∨ i ∈ producedRows tag p := by
    simp only [viewRows, productionInputRows, producedRows, Finset.mem_filter, Finset.mem_univ,
      true_and, fam, Finset.mem_union, Finset.mem_singleton]
  refine ⟨fun i hi ↦ (mem i).mpr (Or.inr hi), fun i hi ↦ (mem i).mpr (Or.inl hi), ?_⟩
  ext i
  rw [Finset.mem_union]
  exact mem i

public theorem roundProduction_wiring {m : ℕ} (tag : Fin m → RoundRowFamily)
    (p : RoundProduction) :
    (∀ c ∈ p.incoming, c.views.2 = p.hostView ∧ c.fineView = p.hostView) ∧
      p.outgoing.views.1 = p.hostView ∧ p.outgoing.fineView = p.hostView ∧
      p.inputFamilies = (p.incoming.map RoundConversion.movedFamily).toFinset ∧
      producedRows tag p = conversionRows tag p.outgoing := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases p <;> simp [RoundProduction.incoming, RoundProduction.hostView,
      RoundConversion.views, RoundConversion.fineView]
  · cases p <;> rfl
  · cases p <;> rfl
  · cases p <;> ext f <;> simp [RoundProduction.inputFamilies, RoundProduction.incoming,
      RoundConversion.movedFamily]
  · cases p <;> rfl

public theorem roundProduction_inRound {last : ℕ} (p : RoundProduction)
    (valid : p.inRound last) :
    (∀ c ∈ p.incoming, c.inRound last) ∧ p.outgoing.inRound last ∧
      p.hostView ∈ roundViews last := by
  have outValid : p.outgoing.inRound last := by
    cases p <;> exact valid
  have inValid : ∀ c ∈ p.incoming, c.inRound last := by
    cases p <;> simp [RoundProduction.incoming] <;> first | exact valid | exact ⟨valid, valid⟩
  refine ⟨inValid, outValid, ?_⟩
  have := (roundConversion_views_mem p.outgoing outValid).1
  rwa [(roundProduction_wiring (m := 0) (fun i ↦ i.elim0) p).2.1] at this

#print axioms roundProduction_host_families
#print axioms roundProduction_rows
#print axioms roundProduction_wiring
#print axioms roundProduction_inRound

public theorem intervalSearch_row {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {r : ℤ} (positive : 0 < r) (t : ℕ) (s : V) (region : Set V) :
    roundBallRow G kind r (.typed t) s ∩ region =
      ⋃ w ∈ {v | kind v + 1 = t} ∩ {w | w = s ∨ G.Adj s w},
        (roundBallRow G kind r .previousFull w ∩ region) :=
  signedTypedBall_clipped_growth G _ region positive s

public theorem cumulativeUnion_row {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) {t : ℕ} (positive : 0 < t) (s : V) (region : Set V) :
    roundBallRow G kind r (.cumulative t) s ∩ region =
      (roundBallRow G kind r (.cumulative (t - 1)) s ∩ region) ∪
        (roundBallRow G kind r (.typed t) s ∩ region) := by
  cases t with
  | zero => omega
  | succ k => simpa using roundBallRow_cumulative_clipped G kind r k s region

public theorem boundaryInsert_row {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {σ : ℕ} (cover : ∀ v, kind v < σ) {r : ℤ} (positive : 0 < r) (s : V) (region : Set V) :
    roundBallRow G kind r (.cumulative σ) s ∩ region =
      (roundBallRow G kind r .previousFull s ∩ region) ∪ (signedDistanceLayer G r s ∩ region) := by
  rw [roundBallRow_allTypes G kind cover positive]
  exact (signedBall_boundary_insert G r s region).symm

#print axioms intervalSearch_row
#print axioms cumulativeUnion_row
#print axioms boundaryInsert_row

public theorem cumulativeZero_rows_empty {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (s t : V) :
    roundBallRow G kind r (.cumulative 0) s = ∅ ∧
      roundBallBit G kind r (.cumulative 0) s t = false := by
  refine ⟨roundBallRow_cumulative_zero G kind r s, ?_⟩
  simp [roundBallBit, roundBallRow_cumulative_zero]

public theorem roundTag_cumulativeZero (σ n : ℕ) :
    viewRows (roundTag σ n) (.cumulative 0) = ∅ ∧
      conversionRows (roundTag σ n) (.previousToAuxiliary 1) = ∅ := by
  have none : ∀ i, roundTag σ n i ≠ .cumulative 0 := by
    intro i h
    unfold roundTag slotFamily at h
    split_ifs at h with h0 h1
    simp only [RoundRowFamily.cumulative.injEq] at h
    omega
  refine ⟨?_, ?_⟩
  · ext i
    simp [viewRows, RoundPathView.families, none i]
  · ext i
    simp [conversionRows, RoundConversion.movedFamily, none i]

#print axioms cumulativeZero_rows_empty
#print axioms roundTag_cumulativeZero

end BaselineAudit
