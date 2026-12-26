module

public import Section74GrowRestrictAudit
public import Section74LegChargeAudit

namespace BaselineAudit

public inductive CenterClass where

  | all

  | interior

  | boundary

@[expose] public def CenterClass.select {α : Type*} [DecidableEq α] (P bd : Finset α) :
    CenterClass → Finset α
  | .all => P
  | .interior => P \ bd
  | .boundary => P ∩ bd

@[expose] public def RoundConversion.centerClass : RoundConversion → CenterClass
  | .oldToSearch _ => .all
  | .searchToTyped _ => .interior
  | .previousToAuxiliary _ => .interior
  | .typedToAuxiliary _ => .interior
  | .auxiliaryToCumulative _ => .interior
  | .oldToBoundary _ => .boundary
  | .boundaryToCumulative _ => .boundary

@[expose] public def RoundProduction.centerClass : RoundProduction → CenterClass
  | .intervalSearch _ => .interior
  | .cumulativeUnion _ => .interior
  | .boundaryInsert _ => .boundary

@[expose] public def conversionCenters {α : Type*} [DecidableEq α] (step : RoundConversion)
    (P bd : Finset α) : Finset α :=
  step.centerClass.select P bd

@[expose] public def productionCenters {α : Type*} [DecidableEq α] (p : RoundProduction)
    (P bd : Finset α) : Finset α :=
  p.centerClass.select P bd

public theorem CenterClass.select_subset {α : Type*} [DecidableEq α] (P bd : Finset α)
    (c : CenterClass) : c.select P bd ⊆ P := by
  cases c
  · exact Finset.Subset.refl _
  · exact Finset.sdiff_subset
  · exact Finset.inter_subset_left

public theorem conversionCenters_subset {α : Type*} [DecidableEq α] (step : RoundConversion)
    (P bd : Finset α) : conversionCenters step P bd ⊆ P :=
  CenterClass.select_subset P bd _

public theorem conversionCenters_disjoint {α : Type*} [DecidableEq α]
    (a b : RoundConversion) {P Q bdP bdQ : Finset α} (disjoint : Disjoint P Q) :
    Disjoint (conversionCenters a P bdP) (conversionCenters b Q bdQ) :=
  (disjoint.mono_left (conversionCenters_subset a P bdP)).mono_right
    (conversionCenters_subset b Q bdQ)

public theorem conversionCenters_pairwiseDisjoint {ι α : Type*} [DecidableEq α]
    (step : RoundConversion) (pieces : Finset ι) (piece bd : ι → Finset α)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) :
    Set.PairwiseDisjoint (↑pieces : Set ι) (fun p ↦ conversionCenters step (piece p) (bd p)) :=
  disjoint.mono fun p ↦ conversionCenters_subset step (piece p) (bd p)

public theorem outputCenters_partition {α : Type*} [DecidableEq α] (σ : ℕ) (P bd : Finset α) :
    conversionCenters (.auxiliaryToCumulative σ) P bd ∪
        conversionCenters (.boundaryToCumulative σ) P bd = P ∧
      Disjoint (conversionCenters (.auxiliaryToCumulative σ) P bd)
        (conversionCenters (.boundaryToCumulative σ) P bd) :=
  ⟨Finset.sdiff_union_inter P bd, Finset.disjoint_sdiff_inter P bd⟩

#print axioms CenterClass.select_subset
#print axioms conversionCenters_subset
#print axioms conversionCenters_disjoint
#print axioms conversionCenters_pairwiseDisjoint
#print axioms outputCenters_partition

public theorem roundProduction_centers_wiring {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (P bd : Finset V) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    (p : RoundProduction) :
    conversionCenters p.outgoing P bd = productionCenters p P bd ∧
      (∀ c ∈ p.incoming, productionCenters p P bd ⊆ conversionCenters c P bd) ∧
      (∀ t, p = .intervalSearch t → ∀ s ∈ productionCenters p P bd, ∀ w,
        (w = s ∨ G.Adj s w) → w ∈ conversionCenters (.oldToSearch t) P bd) ∧
      ((∀ t, p ≠ .intervalSearch t) →
        ∀ c ∈ p.incoming, conversionCenters c P bd = productionCenters p P bd) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases p <;> rfl
  · intro c hc
    cases p <;> simp only [RoundProduction.incoming, List.mem_cons, List.not_mem_nil,
      or_false] at hc
    · subst hc
      exact Finset.sdiff_subset
    · rcases hc with rfl | rfl <;> exact Finset.Subset.refl _
    · subst hc
      exact Finset.Subset.refl _
  · intro t ht s hs w hw
    subst ht
    have member : s ∈ P \ bd := hs
    obtain ⟨inP, notBd⟩ := Finset.mem_sdiff.mp member
    show w ∈ P
    rcases hw with rfl | adj
    · exact inP
    · exact closed s inP notBd w adj
  · intro notSearch c hc
    cases p with
    | intervalSearch t => exact absurd rfl (notSearch t)
    | cumulativeUnion t =>
      simp only [RoundProduction.incoming, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rfl
    | boundaryInsert last =>
      simp only [RoundProduction.incoming, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      rfl

#print axioms roundProduction_centers_wiring

@[expose] public def pieceConversionRows {m : ℕ} {α : Type*} [DecidableEq α]
    (tag : Fin m → RoundRowFamily) (center : Fin m → α) (step : RoundConversion)
    (P bd : Finset α) : Finset (Fin m) :=
  (conversionRows tag step).filter (fun i ↦ center i ∈ conversionCenters step P bd)

public theorem mem_pieceConversionRows {m : ℕ} {α : Type*} [DecidableEq α]
    (tag : Fin m → RoundRowFamily) (center : Fin m → α) (step : RoundConversion)
    (P bd : Finset α) (i : Fin m) :
    i ∈ pieceConversionRows tag center step P bd ↔
      tag i = step.movedFamily ∧ center i ∈ conversionCenters step P bd := by
  simp [pieceConversionRows, conversionRows]

public theorem pieceConversionRows_subset_coarse {m : ℕ} {α : Type*} [DecidableEq α]
    (tag : Fin m → RoundRowFamily) (center : Fin m → α) (step : RoundConversion)
    (P bd : Finset α) :
    pieceConversionRows tag center step P bd ⊆ viewRows tag step.coarseView := by
  rw [← (conversionRows_eq_coarse tag step).1]
  exact Finset.filter_subset _ _

public theorem pieceConversionRows_pairwiseDisjoint {m : ℕ} {ι α : Type*} [DecidableEq α]
    (tag : Fin m → RoundRowFamily) (center : Fin m → α) (step : RoundConversion)
    (pieces : Finset ι) (piece bd : ι → Finset α)
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) :
    Set.PairwiseDisjoint (↑pieces : Set ι)
      (fun p ↦ pieceConversionRows tag center step (piece p) (bd p)) := by
  intro p hp q hq ne
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp (conversionCenters_pairwiseDisjoint step pieces piece bd
    disjoint hp hq ne) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

public theorem conversionLeg_charge_centers_le {ι : Type*} {m n : ℕ}
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    {view : RoundPathView} (endpoint : view = step.views.1 ∨ view = step.views.2)
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature (viewSample tag draw view) matrix x a)
    (pieces : Finset ι) (piece bd ground : ι → Finset (Fin n))
    (disjoint : Set.PairwiseDisjoint (↑pieces : Set ι) piece) :
    legMinorityTotal matrix blocks pieces (fun b p ↦ members b ∩ ground p)
        (fun p ↦ pieceConversionRows tag center step (piece p) (bd p)) ≤
      n * maxClassCrossing draw (viewRows tag step.coarseView) Finset.univ matrix :=
  conversionLeg_charge_pieces_le tag center draw matrix step endpoint partition classes pieces
    (fun p ↦ conversionCenters step (piece p) (bd p)) ground
    (conversionCenters_pairwiseDisjoint step pieces piece bd disjoint)

#print axioms mem_pieceConversionRows
#print axioms pieceConversionRows_subset_coarse
#print axioms pieceConversionRows_pairwiseDisjoint
#print axioms conversionLeg_charge_centers_le

public theorem movedFamily_scheduled {σ : ℕ} (step : RoundConversion) (valid : step.inRound σ)
    (nonzero : step.movedFamily ≠ .cumulative 0) :
    step.movedFamily = .previousFull ∨
      ∃ t, 1 ≤ t ∧ t ≤ σ ∧ (step.movedFamily = .typed t ∨ step.movedFamily = .cumulative t) := by
  cases step with
  | oldToSearch t => exact Or.inl rfl
  | searchToTyped t => exact Or.inr ⟨t, valid.1, valid.2, Or.inl rfl⟩
  | previousToAuxiliary t =>
    refine Or.inr ⟨t - 1, ?_, ?_, Or.inr rfl⟩
    · have : t - 1 ≠ 0 := fun h ↦ nonzero (by simp [RoundConversion.movedFamily, h])
      omega
    · have := valid.2
      omega
  | typedToAuxiliary t => exact Or.inr ⟨t, valid.1, valid.2, Or.inl rfl⟩
  | auxiliaryToCumulative t => exact Or.inr ⟨t, valid.1, valid.2, Or.inr rfl⟩
  | oldToBoundary last => exact Or.inl rfl
  | boundaryToCumulative last =>
    have same : last = σ := valid
    subst same
    refine Or.inr ⟨last, ?_, le_refl _, Or.inr rfl⟩
    have : last ≠ 0 := fun h ↦ nonzero (by simp [RoundConversion.movedFamily, h])
    omega

public theorem roundPieceRows_centers {σ n : ℕ} (step : RoundConversion) (valid : step.inRound σ)
    (nonzero : step.movedFamily ≠ .cumulative 0) (P bd : Finset (Fin n)) :
    (pieceConversionRows (roundTag σ n) (roundCenter σ n) step P bd).image (roundCenter σ n) =
        conversionCenters step P bd ∧
      Set.InjOn (roundCenter σ n)
        ↑(pieceConversionRows (roundTag σ n) (roundCenter σ n) step P bd) ∧
      (pieceConversionRows (roundTag σ n) (roundCenter σ n) step P bd).card =
        (conversionCenters step P bd).card := by
  have inj : Set.InjOn (roundCenter σ n)
      ↑(pieceConversionRows (roundTag σ n) (roundCenter σ n) step P bd) := by
    intro a ha b hb same
    have ha' := (mem_pieceConversionRows _ _ step P bd a).mp ha
    have hb' := (mem_pieceConversionRows _ _ step P bd b).mp hb
    exact roundTag_center_injective (ha'.1.trans hb'.1.symm) same
  have image : (pieceConversionRows (roundTag σ n) (roundCenter σ n) step P bd).image
      (roundCenter σ n) = conversionCenters step P bd := by
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ((mem_pieceConversionRows _ _ step P bd i).mp hi).2
    · intro hc
      obtain ⟨i, tagEq, centerEq⟩ :=
        exists_roundRow σ n step.movedFamily (movedFamily_scheduled step valid nonzero) c
      refine ⟨i, (mem_pieceConversionRows _ _ step P bd i).mpr ⟨tagEq, ?_⟩, centerEq⟩
      rw [centerEq]
      exact hc
  refine ⟨image, inj, ?_⟩
  rw [← Finset.card_image_of_injOn inj, image]

#print axioms movedFamily_scheduled
#print axioms roundPieceRows_centers

@[expose] public noncomputable def conversionPieceRow {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (σ : ℕ) (region bd : Set V) (r0 : ℤ) (init : V → Set V) (j : ℕ) :
    RoundConversion → V → Set V
  | .oldToSearch _ => pieceRows G kind σ region bd r0 init j
  | .searchToTyped t => pieceTyped G kind (pieceRows G kind σ region bd r0 init j) t
  | .previousToAuxiliary t =>
      pieceCumulative G kind (pieceRows G kind σ region bd r0 init j) (t - 1)
  | .typedToAuxiliary t => pieceTyped G kind (pieceRows G kind σ region bd r0 init j) t
  | .auxiliaryToCumulative t =>
      pieceCumulative G kind (pieceRows G kind σ region bd r0 init j) t
  | .oldToBoundary _ => pieceRows G kind σ region bd r0 init j
  | .boundaryToCumulative _ =>
      pieceBoundary G (r0 + j + 1) region (pieceRows G kind σ region bd r0 init j)

public theorem conversionPieceRow_output {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (kind : V → ℕ) (σ : ℕ) (region : Set V) (P bd : Finset V) (r0 : ℤ) (init : V → Set V)
    (j : ℕ) :
    (∀ s ∈ conversionCenters (.auxiliaryToCumulative σ) P bd,
        conversionPieceRow G kind σ region ↑bd r0 init j (.auxiliaryToCumulative σ) s =
          pieceRows G kind σ region ↑bd r0 init (j + 1) s) ∧
      (∀ s ∈ conversionCenters (.boundaryToCumulative σ) P bd,
        conversionPieceRow G kind σ region ↑bd r0 init j (.boundaryToCumulative σ) s =
          pieceRows G kind σ region ↑bd r0 init (j + 1) s) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · have notBd : s ∉ (↑bd : Set V) := (Finset.mem_sdiff.mp hs).2
    simp only [conversionPieceRow, pieceRows, pieceRound]
    rw [ite_eq_right notBd]
  · have inBd : s ∈ (↑bd : Set V) := Finset.mem_coe.mpr (Finset.mem_inter.mp hs).2
    simp only [conversionPieceRow, pieceRows, pieceRound]
    rw [ite_eq_left inBd]

public theorem conversionPieceRow_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (kind : V → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ) (region : Set V) (P bd : Finset V)
    (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {r0 : ℤ} (start : 0 ≤ r0) {init : V → Set V}
    (initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ region) (j : ℕ)
    (step : RoundConversion) (valid : step.inRound σ) :
    ∀ s ∈ conversionCenters step P bd,
      conversionPieceRow G kind σ region ↑bd r0 init j step s =
        roundBallRow G kind (r0 + j + 1) step.movedFamily s ∩ region := by
  obtain ⟨_, prev, inner, _⟩ := pieceRows_eq G kind cover (↑P : Set V) region (↑bd : Set V)
    (fun s hs nb w adj ↦ Finset.mem_coe.mpr (closed s hs nb w adj)) start
    (fun s hs ↦ initial s hs) j
  intro s hs
  cases step with
  | oldToSearch t => exact prev s (Finset.mem_coe.mpr hs)
  | searchToTyped t =>
    obtain ⟨inP, notBd⟩ := Finset.mem_sdiff.mp hs
    exact (inner s (Finset.mem_coe.mpr inP) (by simpa using notBd) t).1
  | previousToAuxiliary t =>
    obtain ⟨inP, notBd⟩ := Finset.mem_sdiff.mp hs
    exact (inner s (Finset.mem_coe.mpr inP) (by simpa using notBd) (t - 1)).2
  | typedToAuxiliary t =>
    obtain ⟨inP, notBd⟩ := Finset.mem_sdiff.mp hs
    exact (inner s (Finset.mem_coe.mpr inP) (by simpa using notBd) t).1
  | auxiliaryToCumulative t =>
    obtain ⟨inP, notBd⟩ := Finset.mem_sdiff.mp hs
    exact (inner s (Finset.mem_coe.mpr inP) (by simpa using notBd) t).2
  | oldToBoundary last =>
    exact prev s (Finset.mem_coe.mpr (Finset.mem_inter.mp hs).1)
  | boundaryToCumulative last =>
    have same : last = σ := valid
    subst same
    have inP : s ∈ (↑P : Set V) := Finset.mem_coe.mpr (Finset.mem_inter.mp hs).1
    exact (pieceBoundary_eq G kind cover region (prev s inP)).2 (by omega)

#print axioms conversionPieceRow_output
#print axioms conversionPieceRow_eq

public theorem pieceConversionRows_semantics {m n : ℕ} (G : SimpleGraph (Fin n))
    (kind : Fin n → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ) (region : Set (Fin n))
    (P bd : Finset (Fin n)) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {r0 : ℤ} (start : 0 ≤ r0) {init : Fin n → Set (Fin n)}
    (initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ region) (j : ℕ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n)
    (step : RoundConversion) (valid : step.inRound σ) :
    ∀ i ∈ pieceConversionRows tag center step P bd,
      center i ∈ P ∧
      conversionPieceRow G kind σ region ↑bd r0 init j step (center i) =
        roundBallRow G kind (r0 + j + 1) (tag i) (center i) ∩ region ∧
      ∀ x ∈ region, (roundBallBit G kind (r0 + j + 1) (tag i) (center i) x = true ↔
        x ∈ conversionPieceRow G kind σ region ↑bd r0 init j step (center i)) := by
  intro i hi
  obtain ⟨tagEq, centerIn⟩ := (mem_pieceConversionRows tag center step P bd i).mp hi
  have row := conversionPieceRow_eq G kind cover region P bd closed start initial j step valid
    (center i) centerIn
  rw [← tagEq] at row
  refine ⟨conversionCenters_subset step P bd centerIn, row, fun x hx ↦ ?_⟩
  rw [row]
  simp [roundBallBit, hx]

#print axioms pieceConversionRows_semantics

public theorem clamped_conversionPieceRow_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (connected : G.Connected) (kind : V → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ)
    (P bd : Finset V) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {sP : V} {eP E Δ : ℕ} (close : ∀ s ∈ P, G.dist sP s ≤ Δ) (retained : E < eP + Δ)
    (j : ℕ) (step : RoundConversion) (valid : step.inRound σ) :
    let R := relevantRegion G sP eP Δ
    let r0 : ℤ := max ((E : ℤ) - 4 * Δ) 0
    let init : V → Set V := fun s ↦ if (E : ℤ) - 4 * Δ < 0 then {s} ∩ R else ∅
    0 < r0 + j + 1 ∧
      ∀ s ∈ conversionCenters step P bd,
        conversionPieceRow G kind σ R ↑bd r0 init j step s =
          roundBallRow G kind (r0 + j + 1) step.movedFamily s ∩ R := by
  intro R r0 init
  have start : 0 ≤ r0 := le_max_right _ _
  have initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ R := by
    intro s hs
    have base := retained_window_rows_clamped connected kind cover (↑P : Set V) (↑bd : Set V)
      (fun s hs nb w adj ↦ Finset.mem_coe.mpr (closed s hs nb w adj)) close retained 0 s
      (Finset.mem_coe.mpr hs)
    simp only [pieceRows, Nat.cast_zero, add_zero] at base
    exact base
  exact ⟨by omega, conversionPieceRow_eq G kind cover R P bd closed start initial j step valid⟩

#print axioms clamped_conversionPieceRow_eq

end BaselineAudit
