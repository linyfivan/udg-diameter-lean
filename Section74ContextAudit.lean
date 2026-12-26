module

public import Section74WindowRoundsAudit
public import Section74RoundBudgetAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public structure Section74Context (n : ℕ) where

  point : Fin n → ℝ × ℝ

  kind : Fin n → ℕ

  σ : ℕ
  sigmaPos : 0 < σ
  cover : ∀ v, kind v < σ

  E : ℕ

  Δ : ℕ

namespace Section74Context

variable {n : ℕ}

@[expose] public def graph (ctx : Section74Context n) : SimpleGraph (Fin n) :=
  thresholdGraph ctx.point 1

@[expose] public def last (ctx : Section74Context n) : ℕ := ctx.σ

@[expose] public def r0 (ctx : Section74Context n) : ℤ := max ((ctx.E : ℤ) - 4 * ctx.Δ) 0

@[expose] public def activeRounds (ctx : Section74Context n) : ℕ := windowRounds ctx.E ctx.Δ

@[expose] public def rounds (ctx : Section74Context n) : ℕ := 5 * ctx.Δ + 1

@[expose] public def radius (ctx : Section74Context n) (j : ℕ) : ℤ := ctx.r0 + j + 1

@[expose] public def tag (ctx : Section74Context n) : Fin ((2 * ctx.σ + 1) * n) → RoundRowFamily :=
  roundTag ctx.σ n

@[expose] public def center (ctx : Section74Context n) : Fin ((2 * ctx.σ + 1) * n) → Fin n :=
  roundCenter ctx.σ n

@[expose] public noncomputable def rowMatrix (ctx : Section74Context n) (j : ℕ) :
    Fin ((2 * ctx.σ + 1) * n) → Fin n → Bool :=
  fun i x ↦ roundBallBit ctx.graph ctx.kind (ctx.radius j) (ctx.tag i) (ctx.center i) x

@[expose] public def roundDraw (ctx : Section74Context n) {Ω : Type*}
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool) (j : Fin ctx.rounds) :
    Fin ((2 * ctx.σ + 1) * n) → Ω → Bool :=
  fun i ↦ raw (roundTableIndex j i)

@[expose] public def paper (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ)
    (cover : ∀ v, kind v < 36) (E Δ : ℕ) : Section74Context n where
  point := point
  kind := kind
  σ := 36
  sigmaPos := by norm_num
  cover := cover
  E := E
  Δ := Δ

public theorem last_eq_sigma (ctx : Section74Context n) :
    ctx.last = ctx.σ ∧ 0 < ctx.σ ∧ 0 < ctx.last :=
  ⟨rfl, ctx.sigmaPos, ctx.sigmaPos⟩

public theorem sigma_pos_of_eq_36 (ctx : Section74Context n) (h : ctx.σ = 36) : 0 < ctx.σ := by
  rw [h]
  norm_num

public theorem paper_sigma (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ)
    (cover : ∀ v, kind v < 36) (E Δ : ℕ) :
    (paper point kind cover E Δ).σ = 36 ∧ (paper point kind cover E Δ).last = 36 ∧
      0 < (paper point kind cover E Δ).σ :=
  ⟨rfl, rfl, Nat.zero_lt_succ 35⟩

#print axioms last_eq_sigma
#print axioms sigma_pos_of_eq_36
#print axioms paper_sigma

public theorem r0_spec (ctx : Section74Context n) :
    ctx.r0 = ((ctx.E - 4 * ctx.Δ : ℕ) : ℤ) ∧ 0 ≤ ctx.r0 ∧ ctx.r0 ≤ (ctx.E : ℤ) + ctx.Δ ∧
      ctx.r0 + (ctx.activeRounds : ℤ) = (ctx.E : ℤ) + ctx.Δ := by
  obtain ⟨h0, h1, -, -, h4, -⟩ := windowRounds_spec ctx.E ctx.Δ
  exact ⟨clampedStart_eq_natSub ctx.E ctx.Δ, h0, h1, h4⟩

public theorem activeRounds_succ_le_rounds (ctx : Section74Context n) :
    ctx.activeRounds + 1 ≤ ctx.rounds := by
  obtain ⟨-, -, -, le, -, -⟩ := windowRounds_spec ctx.E ctx.Δ
  unfold rounds activeRounds
  omega

public theorem rounds_spec (ctx : Section74Context n) :
    ctx.rounds = 5 * ctx.Δ + 1 ∧ ctx.activeRounds = windowRounds ctx.E ctx.Δ ∧
      ctx.activeRounds + 1 ≤ ctx.rounds ∧
      ctx.activeRounds ≤ 5 * ctx.Δ ∧ ctx.rounds ≤ 5 * ctx.Δ + 1 ∧
      ∀ j < ctx.activeRounds, j < ctx.rounds ∧ j + 1 < ctx.rounds := by
  obtain ⟨-, -, -, le, -, -⟩ := windowRounds_spec ctx.E ctx.Δ
  have succ := ctx.activeRounds_succ_le_rounds
  exact ⟨rfl, rfl, succ, le, le_rfl, fun j hj ↦ ⟨by omega, by omega⟩⟩

public theorem rounds_indep_E (ctx ctx' : Section74Context n) (same : ctx.Δ = ctx'.Δ) :
    ctx.rounds = ctx'.rounds := by
  unfold rounds
  rw [same]

public theorem radius_spec (ctx : Section74Context n) :
    (∀ j, 0 < ctx.radius j) ∧ (∀ j, ctx.radius (j + 1) = ctx.radius j + 1) ∧
      (∀ j, ctx.radius j - 1 = ctx.r0 + j) ∧
      (∀ j < ctx.activeRounds, 1 ≤ ctx.radius j ∧ ctx.radius j ≤ (ctx.E : ℤ) + ctx.Δ) ∧
      (0 < ctx.activeRounds → ctx.radius (ctx.activeRounds - 1) = (ctx.E : ℤ) + ctx.Δ) := by
  obtain ⟨_, nonneg, _, sum⟩ := ctx.r0_spec
  obtain ⟨-, -, -, -, -, window⟩ := windowRounds_spec ctx.E ctx.Δ
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ window j hj, fun pos ↦ ?_⟩
  · unfold radius
    omega
  · unfold radius
    push_cast
    ring
  · unfold radius
    ring
  · unfold radius
    have cast : ((ctx.activeRounds - 1 : ℕ) : ℤ) = (ctx.activeRounds : ℤ) - 1 := by omega
    rw [cast]
    omega

#print axioms r0_spec
#print axioms activeRounds_succ_le_rounds
#print axioms rounds_spec
#print axioms rounds_indep_E
#print axioms radius_spec

public theorem pieceRows_succ_radius (ctx : Section74Context n) (R bd : Set (Fin n))
    (init : Fin n → Set (Fin n)) (j : ℕ) :
    pieceRows ctx.graph ctx.kind ctx.σ R bd ctx.r0 init (j + 1) =
      pieceRound ctx.graph ctx.kind ctx.σ R bd (ctx.radius j)
        (pieceRows ctx.graph ctx.kind ctx.σ R bd ctx.r0 init j) :=
  rfl

public theorem pieceRows_roundRows (ctx : Section74Context n) (connected : ctx.graph.Connected)
    (P bd : Set (Fin n)) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, ctx.graph.Adj s w → w ∈ P)
    {sP : Fin n} {eP : ℕ} (close : ∀ s ∈ P, ctx.graph.dist sP s ≤ ctx.Δ)
    (retained : ctx.E < eP + ctx.Δ) (j : ℕ) :
    let R := relevantRegion ctx.graph sP eP ctx.Δ
    let init : Fin n → Set (Fin n) := fun s ↦ (startTable (ctx.graph.dist sP) eP ctx.E ctx.Δ s : Set (Fin n))
    ∀ s ∈ P,
      pieceRows ctx.graph ctx.kind ctx.σ R bd ctx.r0 init j s =
          roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull s ∩ R ∧
        pieceRows ctx.graph ctx.kind ctx.σ R bd ctx.r0 init (j + 1) s =
          roundBallRow ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.last) s ∩ R := by
  intro R init s hs
  have rows := (retained_window_rows_startTable connected ctx.kind ctx.cover P bd closed close
    retained).1
  obtain ⟨pos, -, pred, -, -⟩ := ctx.radius_spec
  have rj : ∀ k, pieceRows ctx.graph ctx.kind ctx.σ R bd ctx.r0 init k s =
      signedBall ctx.graph (ctx.r0 + k) s ∩ R := fun k ↦ rows k s hs
  refine ⟨?_, ?_⟩
  · rw [rj j]
    simp only [roundBallRow, pred]
  · rw [rj (j + 1), last, roundBallRow_allTypes ctx.graph ctx.kind ctx.cover (pos j)]
    unfold radius
    push_cast
    rw [add_assoc]

#print axioms pieceRows_succ_radius
#print axioms pieceRows_roundRows

public theorem slotFamily_scheduled (σ : ℕ) (s : Fin (2 * σ + 1)) :
    slotFamily σ s = .previousFull ∨
      ∃ t, 1 ≤ t ∧ t ≤ σ ∧ (slotFamily σ s = .typed t ∨ slotFamily σ s = .cumulative t) := by
  have hs := s.isLt
  unfold slotFamily
  split_ifs with h0 h1
  · exact Or.inl rfl
  · exact Or.inr ⟨s.val, by omega, h1, Or.inl rfl⟩
  · exact Or.inr ⟨s.val - σ, by omega, by omega, Or.inr rfl⟩

public theorem roundViews_families_scheduled {last : ℕ} {view : RoundPathView}
    (mem : view ∈ roundViews last) {f : RoundRowFamily} (hf : f ∈ view.families)
    (nonzero : f ≠ .cumulative 0) :
    f = .previousFull ∨ ∃ t, 1 ≤ t ∧ t ≤ last ∧ (f = .typed t ∨ f = .cumulative t) := by
  simp only [roundViews, roundViewList, List.mem_toFinset, List.mem_append, List.mem_cons,
    List.mem_flatMap, List.mem_range, List.not_mem_nil, or_false] at mem
  rcases mem with ((rfl | rfl | rfl) | ⟨i, hi, (rfl | rfl | rfl | rfl)⟩) <;>
    simp only [RoundPathView.families, Finset.mem_singleton, Finset.mem_insert] at hf
  · exact Or.inl hf
  · exact absurd hf nonzero
  · rcases hf with rfl | rfl
    · exact Or.inl rfl
    · rcases Nat.eq_zero_or_pos last with h | h
      · subst h
        exact absurd rfl nonzero
      · exact Or.inr ⟨last, h, le_rfl, Or.inr rfl⟩
  · exact Or.inr ⟨i + 1, by omega, by omega, Or.inl hf⟩
  · exact Or.inr ⟨i + 1, by omega, by omega, Or.inr hf⟩
  · rcases hf with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr ⟨i + 1, by omega, by omega, Or.inl rfl⟩
  · rcases hf with rfl | rfl | rfl
    · rcases Nat.eq_zero_or_pos i with h | h
      · subst h
        exact absurd rfl nonzero
      · exact Or.inr ⟨i, h, by omega, Or.inr (by simp)⟩
    · exact Or.inr ⟨i + 1, by omega, by omega, Or.inl rfl⟩
    · exact Or.inr ⟨i + 1, by omega, by omega, Or.inr rfl⟩

public theorem row_scheduled (ctx : Section74Context n) (i : Fin ((2 * ctx.σ + 1) * n)) :
    ∃ step ∈ roundConversionList ctx.last,
      i ∈ conversionRows ctx.tag step ∧ i ∈ viewRows ctx.tag step.coarseView ∧
        step.coarseView ∈ roundViews ctx.last ∧ step.fineView ∈ roundViews ctx.last := by
  have pick : ∃ step ∈ roundConversionList ctx.last, i ∈ conversionRows ctx.tag step := by
    have tagEq : ctx.tag i = slotFamily ctx.σ (finProdFinEquiv.symm i).1 := rfl
    have moved (step : RoundConversion) (valid : step.inRound ctx.last)
        (same : ctx.tag i = step.movedFamily) :
        ∃ step ∈ roundConversionList ctx.last, i ∈ conversionRows ctx.tag step :=
      ⟨step, (mem_roundConversionList _ step).mpr valid, by simp [conversionRows, same]⟩
    rcases slotFamily_scheduled ctx.σ (finProdFinEquiv.symm i).1 with h | ⟨t, low, high, h | h⟩
    · exact moved (.oldToBoundary ctx.last) rfl (tagEq.trans h)
    · exact moved (.searchToTyped t) ⟨low, high⟩ (tagEq.trans h)
    · exact moved (.auxiliaryToCumulative t) ⟨low, high⟩ (tagEq.trans h)
  obtain ⟨step, listed, member⟩ := pick
  obtain ⟨rowsEq, -, -, -, coarse, fine⟩ := roundConversionList_rows ctx.tag ctx.last step listed
  exact ⟨step, listed, member, rowsEq ▸ member, coarse, fine⟩

public theorem view_family_present (ctx : Section74Context n) {view : RoundPathView}
    (mem : view ∈ roundViews ctx.last) {f : RoundRowFamily} (hf : f ∈ view.families)
    (nonzero : f ≠ .cumulative 0) (c : Fin n) :
    ∃ i, ctx.tag i = f ∧ ctx.center i = c :=
  exists_roundRow ctx.σ n f (roundViews_families_scheduled mem hf nonzero) c

public theorem shared_cell_boundary (ctx : Section74Context n) {j : ℕ} (lt : j + 1 < ctx.rounds)
    (c : Fin n) :
    roundTableIndex (rounds := ctx.rounds) ⟨j + 1, lt⟩
        (finProdFinEquiv (⟨0, by omega⟩, c)) =
      roundTableIndex (rounds := ctx.rounds) ⟨j, by omega⟩
        (finProdFinEquiv (Fin.last (2 * ctx.σ), c)) ∧
    ctx.tag (finProdFinEquiv (⟨0, by omega⟩, c)) =
      (RoundConversion.oldToBoundary ctx.last).movedFamily ∧
    ctx.tag (finProdFinEquiv (Fin.last (2 * ctx.σ), c)) =
      (RoundConversion.boundaryToCumulative ctx.last).movedFamily ∧
    (RoundConversion.boundaryToCumulative ctx.last).movedFamily = .cumulative ctx.σ := by
  refine ⟨roundTableIndex_shared ctx.sigmaPos j lt c, ?_, ?_, rfl⟩
  · simp [tag, slotFamily, RoundConversion.movedFamily]
  · simp only [tag, roundTag_local, RoundConversion.movedFamily]
    exact slotFamily_last ctx.sigmaPos

public theorem shared_cell_boundary_active (ctx : Section74Context n) {j : ℕ}
    (active : j < ctx.activeRounds) (c : Fin n) :
    ∃ lt : j + 1 < ctx.rounds,
      roundTableIndex (rounds := ctx.rounds) ⟨j + 1, lt⟩
          (finProdFinEquiv (⟨0, by omega⟩, c)) =
        roundTableIndex (rounds := ctx.rounds) ⟨j, by omega⟩
          (finProdFinEquiv (Fin.last (2 * ctx.σ), c)) ∧
      ctx.tag (finProdFinEquiv (⟨0, by omega⟩, c)) =
        (RoundConversion.oldToBoundary ctx.last).movedFamily ∧
      ctx.tag (finProdFinEquiv (Fin.last (2 * ctx.σ), c)) =
        (RoundConversion.boundaryToCumulative ctx.last).movedFamily ∧
      (RoundConversion.boundaryToCumulative ctx.last).movedFamily = .cumulative ctx.σ :=
  have lt : j + 1 < ctx.rounds := ((ctx.rounds_spec.2.2.2.2.2) j active).2
  ⟨lt, ctx.shared_cell_boundary lt c⟩

#print axioms slotFamily_scheduled
#print axioms roundViews_families_scheduled
#print axioms row_scheduled
#print axioms view_family_present
#print axioms shared_cell_boundary
#print axioms shared_cell_boundary_active

public theorem roundDraw_law_ctx (ctx : Section74Context n) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ k, Measurable (raw k)) (q : ℝ≥0∞)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) ≤ q) (j : Fin ctx.rounds) :
    iIndepFun (ctx.roundDraw raw j) μ ∧ (∀ i, Measurable (ctx.roundDraw raw j i)) ∧
      ∀ i, μ (ctx.roundDraw raw j i ⁻¹' {false}) ≤ q :=
  roundDraw_law independent meas q miss j

public theorem roundTableBudget_ctx (ctx : Section74Context n) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (j : Fin ctx.rounds) :
    (∀ ω, RoundConversionOrdersFitPerView ctx.tag (fun i ↦ ctx.roundDraw raw j i ω)
      (ctx.rowMatrix j) ctx.last
      (fun view ↦ maxClassCrossing (fun i ↦ ctx.roundDraw raw j i ω)
        (viewRows ctx.tag view) Finset.univ (ctx.rowMatrix j))) ∧
    ∫⁻ ω, (roundBudgetSum ctx.tag (fun i ↦ ctx.roundDraw raw j i ω) (ctx.rowMatrix j) ctx.last :
        ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((4 * ctx.σ + 3) *
        (75 * n * (3 * ρ + 8) ^ 8 + n * ((n / ρ) * (2 * Real.log n + 1) + 1))) :=
  unitThreshold_roundTableBudget independent meas ρ ρPos ρLe miss j ctx.point ctx.kind
    (ctx.radius j) ctx.last

#print axioms roundDraw_law_ctx
#print axioms roundTableBudget_ctx

end Section74Context

end BaselineAudit
