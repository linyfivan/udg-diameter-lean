module

public import Section74LegBudgetAudit

namespace BaselineAudit

open scoped BigOperators

@[expose] public noncomputable def unitRoundRow {m n : ℕ} (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) : Fin m → Fin n → Bool :=
  fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x

@[expose] public noncomputable def orderRunCount {m n : ℕ} (row : Fin m → Fin n → Bool)
    (rows : Finset (Fin m)) (order : Fin n ≃ Fin n) : ℕ :=
  ∑ i ∈ rows, (runStartPositions (fun x ↦ row i (order x))).card

public theorem coalescedLength_eq_orderRunCount {m n : ℕ} (row : Fin m → Fin n → Bool)
    (rows : Finset (Fin m)) (order : Fin n ≃ Fin n) (fragments : Fin m → List (ℕ × ℕ))
    (bounds : ∀ i ∈ rows, ∀ run ∈ fragments i, run.1 < run.2 ∧ run.2 ≤ n)
    (ordered : ∀ i ∈ rows, (fragments i).Pairwise (fun a b ↦ a.2 ≤ b.1))
    (denotes : ∀ i ∈ rows, ∀ x : Fin n, row i (order x) = true ↔
      ∃ run ∈ fragments i, run.1 ≤ x.val ∧ x.val < run.2) :
    (∑ i ∈ rows, (coalesceRuns (fragments i)).length) = orderRunCount row rows order := by
  unfold orderRunCount
  apply Finset.sum_congr rfl
  intro i hi
  exact coalesceRuns_length_eq_runStarts _ _ (bounds i hi) (ordered i hi) (denotes i hi)

@[expose] public def viewClassBudget {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) : ℕ :=
  (25 * ((Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card + 1)^8) *
    (viewRows tag view).card

public theorem roundViewRunBudget_eq {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (n limit : ℕ) :
    roundViewRunBudget tag draw view n limit = viewClassBudget tag draw view + n * limit := rfl

public theorem orderRunCount_le_roundViewRunBudget {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (view : RoundPathView) (order : Fin n ≃ Fin n) (rows : Finset (Fin m))
    (inside : rows ⊆ viewRows tag view)
    (grouped : Respects (viewSample tag draw view)
      (fun i x ↦ unitRoundRow point kind r tag center i (order x))) :
    orderRunCount (unitRoundRow point kind r tag center) rows order ≤
      roundViewRunBudget tag draw view n
        (viewCrossing tag draw (unitRoundRow point kind r tag center) view) := by
  unfold orderRunCount
  refine (Finset.sum_le_sum_of_subset inside).trans ?_
  exact unitThreshold_view_runStarts_le point kind r tag center draw view order _ grouped
    (unit_not_mem_sampleHittingFailure_maxClassCrossing draw (viewRows tag view) Finset.univ _)

#print axioms coalescedLength_eq_orderRunCount
#print axioms roundViewRunBudget_eq
#print axioms orderRunCount_le_roundViewRunBudget

public theorem RowBlockPartition.length_le_signatures {m n : ℕ} {sample : Fin m → Bool}
    {matrix : Fin m → Fin n → Bool} {source target : Fin n ≃ Fin n} {blocks : List RowBlock}
    {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature sample matrix x a) :
    blocks.length ≤ (Finset.univ.image (sampleSignature sample matrix)).card := by
  have pick (k : Fin blocks.length) : ∃ a : Fin n, ∀ x : Fin n, x ∈ members blocks[k] ↔
      SameSignature sample matrix x a := classes _ (List.getElem_mem k.isLt)
  choose anchor spec using pick
  have self (k : Fin blocks.length) : anchor k ∈ members blocks[k] :=
    (spec k (anchor k)).mpr ((sampleSignature_eq_iff sample matrix _ _).mp rfl)
  have inj : Function.Injective (fun k ↦ sampleSignature sample matrix (anchor k)) := by
    intro j k eq
    by_contra ne
    have inK : anchor j ∈ members blocks[k] :=
      (spec k (anchor j)).mpr ((sampleSignature_eq_iff sample matrix _ _).mp eq)
    have apart : Disjoint (members blocks[j]) (members blocks[k]) :=
      partition.members_disjoint (Finset.mem_coe.mpr (Finset.mem_univ j))
        (Finset.mem_coe.mpr (Finset.mem_univ k)) ne
    exact Finset.disjoint_left.mp apart (self j) inK
  calc
    blocks.length = (Finset.univ : Finset (Fin blocks.length)).card := by simp
    _ = (Finset.univ.image fun k ↦ sampleSignature sample matrix (anchor k)).card :=
      (Finset.card_image_of_injective _ inj).symm
    _ ≤ _ := Finset.card_le_card (fun s hs ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _))

public theorem blockRows_le_viewClassBudget {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (view : RoundPathView) {source target : Fin n ≃ Fin n} {blocks : List RowBlock}
    {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature (viewSample tag draw view) (unitRoundRow point kind r tag center) x a)
    (rows : Finset (Fin m)) (inside : rows ⊆ viewRows tag view) :
    blocks.length * rows.card ≤ viewClassBudget tag draw view ∧
      rows.card ≤ viewClassBudget tag draw view := by
  have count := (partition.length_le_signatures classes).trans
    (unitThreshold_viewSample_signatureCount_le point kind r Finset.univ tag center draw view)
  have rowsLe := Finset.card_le_card inside
  unfold viewClassBudget
  have one : 0 < 25 * ((Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card +
      1) ^ 8 := Nat.mul_pos (by norm_num) (Nat.pow_pos (Nat.succ_pos _))
  exact ⟨Nat.mul_le_mul count rowsLe, rowsLe.trans (Nat.le_mul_of_pos_left _ one)⟩

#print axioms RowBlockPartition.length_le_signatures
#print axioms blockRows_le_viewClassBudget

public structure ConversionLegData (n : ℕ) where
  source : Fin n ≃ Fin n
  shared : Fin n ≃ Fin n
  target : Fin n ≃ Fin n
  firstBlocks : List RowBlock
  secondBlocks : List RowBlock
  firstMembers : RowBlock → Finset (Fin n)
  secondMembers : RowBlock → Finset (Fin n)

public structure ConversionLegData.Valid {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    (d : ConversionLegData n) : Prop where
  sharedFirst : Respects (viewSample tag draw step.views.1) (fun i x ↦ matrix i (d.shared.symm x))
  sharedSecond : Respects (viewSample tag draw step.views.2) (fun i x ↦ matrix i (d.shared.symm x))
  firstPartition : RowBlockPartition d.source d.shared d.firstBlocks d.firstMembers
  secondPartition : RowBlockPartition d.shared d.target d.secondBlocks d.secondMembers
  firstClasses : ∀ b ∈ d.firstBlocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ d.firstMembers b ↔
    SameSignature (viewSample tag draw step.views.1) matrix x a
  secondClasses : ∀ b ∈ d.secondBlocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ d.secondMembers b ↔
    SameSignature (viewSample tag draw step.views.2) matrix x a

@[expose] public def RoundConversion.legView (step : RoundConversion) : Bool → RoundPathView
  | false => step.views.1
  | true => step.views.2

@[expose] public def ConversionLegData.blocks {n : ℕ} (d : ConversionLegData n) :
    Bool → List RowBlock
  | false => d.firstBlocks
  | true => d.secondBlocks

@[expose] public def ConversionLegData.members {n : ℕ} (d : ConversionLegData n) :
    Bool → RowBlock → Finset (Fin n)
  | false => d.firstMembers
  | true => d.secondMembers

public theorem ConversionLegData.Valid.leg {m n : ℕ} {tag : Fin m → RoundRowFamily}
    {draw : Fin m → Bool} {matrix : Fin m → Fin n → Bool} {step : RoundConversion}
    {d : ConversionLegData n} (valid : d.Valid tag draw matrix step) (b : Bool) :
    (step.legView b = step.views.1 ∨ step.legView b = step.views.2) ∧
      Respects (viewSample tag draw (step.legView b)) (fun i x ↦ matrix i (d.shared.symm x)) ∧
      (∃ source target : Fin n ≃ Fin n,
        RowBlockPartition source target (d.blocks b) (d.members b)) ∧
      ∀ blk ∈ d.blocks b, ∃ a : Fin n, ∀ x : Fin n, x ∈ d.members b blk ↔
        SameSignature (viewSample tag draw (step.legView b)) matrix x a := by
  cases b
  · exact ⟨Or.inl rfl, valid.sharedFirst, ⟨_, _, valid.firstPartition⟩, valid.firstClasses⟩
  · exact ⟨Or.inr rfl, valid.sharedSecond, ⟨_, _, valid.secondPartition⟩, valid.secondClasses⟩

public theorem exists_conversionLegData {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    (source target : Fin n ≃ Fin n)
    (sourceRespects : Respects (viewSample tag draw step.views.1)
      (fun i x ↦ matrix i (source.symm x)))
    (targetRespects : Respects (viewSample tag draw step.views.2)
      (fun i x ↦ matrix i (target.symm x))) :
    ∃ d : ConversionLegData n, d.source = source ∧ d.target = target ∧
      d.Valid tag draw matrix step := by
  obtain ⟨order, left, right⟩ := roundConversion_sharedOrder tag draw matrix step
  obtain ⟨first, firstMembers, fp, _, fc⟩ :=
    exists_sampleRowBlockPartition _ matrix source order.symm sourceRespects left
  obtain ⟨second, secondMembers, sp, _, sc⟩ :=
    exists_sampleRowBlockPartition _ matrix order.symm target right targetRespects
  exact ⟨⟨source, order.symm, target, first, second, firstMembers, secondMembers⟩, rfl, rfl,
    ⟨left, right, fp, sp, fc, sc⟩⟩

#print axioms ConversionLegData.Valid.leg
#print axioms exists_conversionLegData

@[expose] public noncomputable def sharedRecords {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (matrix : Fin m → Fin n → Bool) (step : RoundConversion) (d : ConversionLegData n) : ℕ :=
  orderRunCount matrix (conversionRows tag step) d.shared.symm

@[expose] public def legCharge {ι : Type*} {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (center : Fin m → Fin n) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    (d : ConversionLegData n) (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (b : Bool) : ℕ :=
  legMinorityTotal matrix (d.blocks b) pieces (fun blk p ↦ d.members b blk ∩ ground p)
    (fun p ↦ pieceConversionRows tag center step (piece p) (bd p))

public theorem conversionRows_subset_legView {m : ℕ} (tag : Fin m → RoundRowFamily)
    (step : RoundConversion) (b : Bool) :
    conversionRows tag step ⊆ viewRows tag (step.legView b) := by
  obtain ⟨coarse, common, _⟩ := conversionRows_eq_coarse tag step
  rw [coarse, common]
  cases b
  · exact Finset.inter_subset_left
  · exact Finset.inter_subset_right

public theorem sharedRecords_le {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (step : RoundConversion) {d : ConversionLegData n}
    (valid : d.Valid tag draw (unitRoundRow point kind r tag center) step) (b : Bool) :
    sharedRecords tag (unitRoundRow point kind r tag center) step d ≤
      roundViewRunBudget tag draw (step.legView b) n
        (viewCrossing tag draw (unitRoundRow point kind r tag center) (step.legView b)) :=
  orderRunCount_le_roundViewRunBudget point kind r tag center draw (step.legView b) d.shared.symm
    _ (conversionRows_subset_legView tag step b) (valid.leg b).2.1

public theorem legCharge_le_coarse {ι : Type*} {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (center : Fin m → Fin n) (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool)
    (step : RoundConversion) {d : ConversionLegData n} (valid : d.Valid tag draw matrix step)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) (b : Bool) :
    legCharge tag center matrix step d pieces piece bd ground b ≤
      n * viewCrossing tag draw matrix step.coarseView := by
  obtain ⟨endpoint, _, ⟨source, target, partition⟩, classes⟩ := valid.leg b
  exact conversionLeg_charge_centers_le tag center draw matrix step endpoint partition classes
    pieces piece bd ground disjoint

public theorem sharedOrder_legCosts_le_roundLegBudgetSum {ι : Type*} {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last : ℕ)
    (data : RoundConversion → ConversionLegData n)
    (valid : ∀ step ∈ roundConversionList last,
      (data step).Valid tag draw (unitRoundRow point kind r tag center) step)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) :
    ((roundConversionList last).map fun step ↦
        (sharedRecords tag (unitRoundRow point kind r tag center) step (data step) +
          legCharge tag center (unitRoundRow point kind r tag center) step (data step) pieces
            piece bd ground false) +
        (sharedRecords tag (unitRoundRow point kind r tag center) step (data step) +
          legCharge tag center (unitRoundRow point kind r tag center) step (data step) pieces
            piece bd ground true)).sum ≤
      roundLegBudgetSum tag draw (unitRoundRow point kind r tag center) last :=
  legCosts_le_roundLegBudgetSum tag draw _ last
    (fun step _ ↦ sharedRecords tag (unitRoundRow point kind r tag center) step (data step))
    (fun step b ↦ legCharge tag center (unitRoundRow point kind r tag center) step (data step)
      pieces piece bd ground b)
    (fun step listed ↦ sharedRecords_le point kind r tag center draw step (valid step listed) false)
    (fun step listed ↦ sharedRecords_le point kind r tag center draw step (valid step listed) true)
    (fun step listed b ↦ legCharge_le_coarse tag center draw _ step (valid step listed) pieces piece bd
      ground disjoint b)

#print axioms conversionRows_subset_legView
#print axioms sharedRecords_le
#print axioms legCharge_le_coarse
#print axioms sharedOrder_legCosts_le_roundLegBudgetSum

public theorem ownOrder_viewRecords_le_roundLegBudgetSum {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last : ℕ)
    (own : RoundPathView → Fin n ≃ Fin n)
    (respects : ∀ view ∈ roundViews last, Respects (viewSample tag draw view)
      (fun i x ↦ unitRoundRow point kind r tag center i (own view x))) :
    ((roundConversionList last).map fun step ↦
        orderRunCount (unitRoundRow point kind r tag center) (viewRows tag step.views.1)
            (own step.views.1) +
          orderRunCount (unitRoundRow point kind r tag center) (viewRows tag step.views.2)
            (own step.views.2)).sum ≤
      roundLegBudgetSum tag draw (unitRoundRow point kind r tag center) last := by
  have bound := legCosts_le_roundLegBudgetSum tag draw (unitRoundRow point kind r tag center) last
    (fun step b ↦ orderRunCount (unitRoundRow point kind r tag center)
      (viewRows tag (step.legView b)) (own (step.legView b)))
    (fun _ _ ↦ 0)
    (fun step listed ↦ orderRunCount_le_roundViewRunBudget point kind r tag center draw _ _ _
      (Finset.Subset.refl _) (respects _ (roundConversion_views_mem step
        ((mem_roundConversionList last step).mp listed)).1))
    (fun step listed ↦ orderRunCount_le_roundViewRunBudget point kind r tag center draw _ _ _
      (Finset.Subset.refl _) (respects _ (roundConversion_views_mem step
        ((mem_roundConversionList last step).mp listed)).2))
    (fun _ _ _ ↦ Nat.zero_le _)
  simpa [RoundConversion.legView] using bound

private theorem sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℕ) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

public theorem searchAuxiliary_records_le_roundLegBudgetSum {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last : ℕ)
    (own : RoundPathView → Fin n ≃ Fin n)
    (respects : ∀ view ∈ roundViews last, Respects (viewSample tag draw view)
      (fun i x ↦ unitRoundRow point kind r tag center i (own view x))) :
    ((List.range last).map fun i ↦
        orderRunCount (unitRoundRow point kind r tag center) (viewRows tag (.search (i + 1)))
            (own (.search (i + 1))) +
          orderRunCount (unitRoundRow point kind r tag center) (viewRows tag (.auxiliary (i + 1)))
            (own (.auxiliary (i + 1)))).sum ≤
      roundLegBudgetSum tag draw (unitRoundRow point kind r tag center) last := by
  refine le_trans ?_ (ownOrder_viewRecords_le_roundLegBudgetSum point kind r tag center draw last
    own respects)
  set f : RoundConversion → ℕ := fun step ↦
    orderRunCount (unitRoundRow point kind r tag center) (viewRows tag step.views.1)
        (own step.views.1) +
      orderRunCount (unitRoundRow point kind r tag center) (viewRows tag step.views.2)
        (own step.views.2) with hf
  rw [roundConversionList, List.map_append, List.sum_append, sum_map_flatMap]
  refine le_trans ?_ (Nat.le_add_left _ _)
  apply List.sum_le_sum
  intro i _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf,
    RoundConversion.views]
  omega

#print axioms ownOrder_viewRecords_le_roundLegBudgetSum
#print axioms searchAuxiliary_records_le_roundLegBudgetSum

@[expose] public def convRowOverhead : ℕ := 44

@[expose] public def convBlockOverhead (w : ℕ) : ℕ := 53 * w + 225

@[expose] public def convMinorityCost (w : ℕ) : ℕ := 15 * w ^ 2 + 108 * w + 143

@[expose] public def convLegFactor (w : ℕ) : ℕ :=
  convRowOverhead + convBlockOverhead w + convMinorityCost w

public theorem convLegFactor_eq (w : ℕ) : convLegFactor w = 15 * w ^ 2 + 161 * w + 412 := by
  unfold convLegFactor convRowOverhead convBlockOverhead convMinorityCost
  ring

public theorem convLegFactor_le (w : ℕ) : convLegFactor w ≤ 412 * (w + 1) ^ 2 := by
  rw [convLegFactor_eq]
  nlinarith [Nat.zero_le w, Nat.zero_le (w * w)]

public theorem rowConversionSteps_eq (w : ℕ) (runs : Array RankedRun) (blocks : List RowBlock) :
    43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks =
      convRowOverhead + convBlockOverhead w * blocks.length +
        convMinorityCost w * (blocks.map fun b ↦ (b.minority runs).length).sum := by
  have core : ∀ bs : List RowBlock,
      (bs.map fun b ↦ rowBlockSteps w (b.minority runs).length + 2).sum +
          29 * (bs.map fun b ↦ (b.minority runs).length + 1).sum =
        convBlockOverhead w * bs.length +
          convMinorityCost w * (bs.map fun b ↦ (b.minority runs).length).sum := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      unfold rowBlockSteps convBlockOverhead convMinorityCost at *
      nlinarith [ih]
  unfold rowLoopSteps rowFragmentCapacity convRowOverhead
  have := core blocks
  omega

public theorem RowBlockPartition.conversionSteps_eq {X : Type*} {n w : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members)
    (row : X → Bool) {runs : Array RankedRun} (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x) :
    43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks =
      convRowOverhead + convBlockOverhead w * blocks.length +
        convMinorityCost w * (blocks.map fun b ↦
          (blockExceptions (members b) row (blockMajority (members b) row)).card).sum := by
  rw [rowConversionSteps_eq]
  have same : (blocks.map fun b ↦ (b.minority runs).length) = blocks.map fun b ↦
      (blockExceptions (members b) row (blockMajority (members b) row)).card := by
    apply List.map_congr_left
    intro b hb
    exact (sourceMinority_charge source (members b) row runs valid (partition.sourceOrder b hb)
      (partition.sourceEnd b hb) (partition.sourceBlock b hb) (fun x _ ↦ represented x)).2
  rw [same]

#print axioms convLegFactor_eq
#print axioms convLegFactor_le
#print axioms rowConversionSteps_eq
#print axioms RowBlockPartition.conversionSteps_eq

public theorem legOverhead_sum_le {P : Type*} {m n : ℕ} (w : ℕ) (matrix : Fin m → Fin n → Bool)
    (blocks : List RowBlock) (pieces : Finset P) (region : RowBlock → P → Finset (Fin n))
    (rows : P → Finset (Fin m)) (cost : P → Fin m → ℕ)
    (costLe : ∀ p ∈ pieces, ∀ i ∈ rows p, cost p i ≤
      convRowOverhead + convBlockOverhead w * blocks.length +
        convMinorityCost w * (blocks.map fun b ↦ (blockExceptions (region b p) (matrix i)
          (blockMajority (region b p) (matrix i))).card).sum) :
    ∑ p ∈ pieces, ∑ i ∈ rows p, cost p i ≤
      (convRowOverhead + convBlockOverhead w * blocks.length) * ∑ p ∈ pieces, (rows p).card +
        convMinorityCost w * legMinorityTotal matrix blocks pieces region rows := by
  calc
    _ ≤ ∑ p ∈ pieces, ∑ i ∈ rows p,
        ((convRowOverhead + convBlockOverhead w * blocks.length) +
          convMinorityCost w * (blocks.map fun b ↦ (blockExceptions (region b p) (matrix i)
            (blockMajority (region b p) (matrix i))).card).sum) :=
      Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun i hi ↦ costLe p hp i hi
    _ = _ := by
      unfold legMinorityTotal
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm]

public theorem sum_pieceConversionRows_card_le {ι : Type*} {m n : ℕ}
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (step : RoundConversion)
    (pieces : Finset ι) (piece bd : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) :
    ∑ p ∈ pieces, (pieceConversionRows tag center step (piece p) (bd p)).card ≤
      (conversionRows tag step).card := by
  rw [← Finset.card_biUnion (pieceConversionRows_pairwiseDisjoint tag center step pieces piece bd
    disjoint)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun p _ ↦ Finset.filter_subset _ _)

#print axioms legOverhead_sum_le
#print axioms sum_pieceConversionRows_card_le

@[expose] public def legWork {ι : Type*} {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (center : Fin m → Fin n) (step : RoundConversion) (pieces : Finset ι)
    (piece bd : ι → Finset (Fin n)) (cost : ι → Fin m → ℕ) : ℕ :=
  ∑ p ∈ pieces, ∑ i ∈ pieceConversionRows tag center step (piece p) (bd p), cost p i

public theorem legWork_le_roundLegBudget {ι : Type*} {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (w : ℕ)
    (step : RoundConversion) {d : ConversionLegData n}
    (valid : d.Valid tag draw (unitRoundRow point kind r tag center) step)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) (b : Bool)
    (cost : ι → Fin m → ℕ)
    (costLe : ∀ p ∈ pieces, ∀ i ∈ pieceConversionRows tag center step (piece p) (bd p),
      cost p i ≤ convRowOverhead + convBlockOverhead w * (d.blocks b).length +
        convMinorityCost w * ((d.blocks b).map fun blk ↦
          (blockExceptions (d.members b blk ∩ ground p) (unitRoundRow point kind r tag center i)
            (blockMajority (d.members b blk ∩ ground p)
              (unitRoundRow point kind r tag center i))).card).sum) :
    legWork tag center step pieces piece bd cost ≤
      convLegFactor w * roundLegBudget tag draw (unitRoundRow point kind r tag center) step
        (step.legView b) := by
  set row := unitRoundRow point kind r tag center
  obtain ⟨endpoint, _, ⟨source, target, partition⟩, classes⟩ := valid.leg b
  have sum := legOverhead_sum_le w row (d.blocks b) pieces (fun blk p ↦ d.members b blk ∩ ground p)
    (fun p ↦ pieceConversionRows tag center step (piece p) (bd p)) cost costLe
  have rowsLe := sum_pieceConversionRows_card_le tag center step pieces piece bd disjoint
  obtain ⟨blockRows, rowsBudget⟩ := blockRows_le_viewClassBudget point kind r tag center draw
    (step.legView b) partition classes _ (conversionRows_subset_legView tag step b)
  have charge := legCharge_le_coarse tag center draw row step valid pieces piece bd ground disjoint b
  unfold legCharge at charge
  unfold legWork roundLegBudget
  rw [roundViewRunBudget_eq]
  set R := ∑ p ∈ pieces, (pieceConversionRows tag center step (piece p) (bd p)).card
  set B := (d.blocks b).length
  set X := viewClassBudget tag draw (step.legView b)
  set Y := n * viewCrossing tag draw row (step.legView b)
  set Z := n * viewCrossing tag draw row step.coarseView
  set E := legMinorityTotal row (d.blocks b) pieces (fun blk p ↦ d.members b blk ∩ ground p)
    (fun p ↦ pieceConversionRows tag center step (piece p) (bd p))
  set c := convRowOverhead
  set O := convBlockOverhead w
  set M := convMinorityCost w
  have hR : R ≤ X := rowsLe.trans rowsBudget
  have hBR : B * R ≤ X := (Nat.mul_le_mul_left B rowsLe).trans blockRows
  calc
    _ ≤ (c + O * B) * R + M * E := sum
    _ = c * R + O * (B * R) + M * E := by ring
    _ ≤ c * X + O * X + M * Z :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left c hR) (Nat.mul_le_mul_left O hBR))
        (Nat.mul_le_mul_left M charge)
    _ ≤ c * (X + Y + Z) + O * (X + Y + Z) + M * (X + Y + Z) := by
      apply Nat.add_le_add (Nat.add_le_add _ _) _ <;> apply Nat.mul_le_mul_left <;> omega
    _ = convLegFactor w * (X + Y + Z) := by unfold convLegFactor; ring

public theorem roundConversionCost_le_roundLegBudgetSum {ι : Type*} {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool) (last w : ℕ)
    (data : RoundConversion → ConversionLegData n)
    (valid : ∀ step ∈ roundConversionList last,
      (data step).Valid tag draw (unitRoundRow point kind r tag center) step)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece)
    (cost : RoundConversion → Bool → ι → Fin m → ℕ)
    (costLe : ∀ step ∈ roundConversionList last, ∀ b, ∀ p ∈ pieces,
      ∀ i ∈ pieceConversionRows tag center step (piece p) (bd p),
      cost step b p i ≤ convRowOverhead + convBlockOverhead w * ((data step).blocks b).length +
        convMinorityCost w * (((data step).blocks b).map fun blk ↦
          (blockExceptions ((data step).members b blk ∩ ground p)
            (unitRoundRow point kind r tag center i)
            (blockMajority ((data step).members b blk ∩ ground p)
              (unitRoundRow point kind r tag center i))).card).sum) :
    ((roundConversionList last).map fun step ↦
        legWork tag center step pieces piece bd (cost step false) +
          legWork tag center step pieces piece bd (cost step true)).sum ≤
      convLegFactor w * roundLegBudgetSum tag draw (unitRoundRow point kind r tag center) last := by
  unfold roundLegBudgetSum
  rw [← List.sum_map_mul_left]
  apply List.sum_le_sum
  intro step listed
  have first := legWork_le_roundLegBudget point kind r tag center draw w step (valid step listed)
    pieces piece bd ground disjoint false (cost step false) (costLe step listed false)
  have second := legWork_le_roundLegBudget point kind r tag center draw w step (valid step listed)
    pieces piece bd ground disjoint true (cost step true) (costLe step listed true)
  simp only [RoundConversion.legView] at first second
  rw [Nat.mul_add]
  exact Nat.add_le_add first second

#print axioms legWork_le_roundLegBudget
#print axioms roundConversionCost_le_roundLegBudgetSum

end BaselineAudit
