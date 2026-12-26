module

public import Imp12RoundTotalAudit
public import Imp12CompressGeomAudit
public import Imp12ConvMathAudit
public import Q5RecordsBudgetAudit
public import Boundary74InsertAudit
public import RankArcClassifierRamAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory UDG.Ram
open scoped ENNReal

section Step5

variable {n : ℕ}

@[expose] public def ifTypedRow (ctx : Section74Context n) (t : Fin ctx.σ) (s : Fin n) :
    Fin ((2 * ctx.σ + 1) * n) :=
  finProdFinEquiv (⟨t.val + 1, by have := t.isLt; omega⟩, s)

public theorem if_roundTag_typedRow (ctx : Section74Context n) (t : Fin ctx.σ) (s : Fin n) :
    roundTag ctx.σ n (ifTypedRow ctx t s) = .typed (t.val + 1) := by
  have := t.isLt
  simp [ifTypedRow, slotFamily, show t.val + 1 ≤ ctx.σ by omega]

public theorem if_roundCenter_typedRow (ctx : Section74Context n) (t : Fin ctx.σ) (s : Fin n) :
    roundCenter ctx.σ n (ifTypedRow ctx t s) = s := by
  simp [ifTypedRow]

public theorem if_typedRow_roundCenter (ctx : Section74Context n) (t : Fin ctx.σ)
    {i : Fin ((2 * ctx.σ + 1) * n)} (hi : i ∈ famRows ctx.σ n (.typed (t.val + 1))) :
    ifTypedRow ctx t (roundCenter ctx.σ n i) = i :=
  roundTag_center_injective (by rw [if_roundTag_typedRow, (mem_filter.mp hi).2])
    (if_roundCenter_typedRow ctx t _)

public theorem if_unitRow_typedRow (ctx : Section74Context n) (j : ℕ) (t : Fin ctx.σ)
    (s x : Fin n) :
    unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (ifTypedRow ctx t s) x = true ↔
      x ∈ q5GlobalTyped74 ctx j (t.val + 1) s := by
  unfold unitRow
  simp only [roundBallBit, decide_eq_true_eq, if_roundTag_typedRow, if_roundCenter_typedRow,
    q5GlobalTyped74]
  exact Iff.rfl

public theorem if_q5TypedRow_eq (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (j : ℕ) (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (t : ℕ) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L) {s : Fin n}
    (hs : s ∈ L.piece p \ L.bd) :
    q5TypedRow74 ctx L prev t p s = q5GlobalTyped74 ctx j t s ∩ ↑(pieceGround74 ctx L p) := by
  obtain ⟨sP, sbd⟩ := Finset.mem_sdiff.mp hs
  unfold q5TypedRow74 q5GlobalTyped74
  rw [pieceTyped_eq ctx.graph ctx.kind (↑(pieceGround74 ctx L p)) (s := s)
    (r := ctx.radius j) (fun w hw ↦ stored p hp w ?_) t, Set.inter_assoc, Set.inter_self]
  rcases hw with rfl | adj
  · exact sP
  · have same := hL.closed s sbd w adj
    have ps : L.pieceOf s = p := L.mem_piece.mp sP
    exact L.mem_piece.mpr (same.trans ps)

public theorem if_q5Row_length_eq_rowRuns (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (j : ℕ) (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (t : Fin ctx.σ) (order : Fin n ≃ Fin n) {p : Fin L.count} (hp : p ∈ largePieces74 ctx L)
    {s : Fin n} (hs : s ∈ L.piece p \ L.bd) {row : List (ℕ × ℕ)} (hc : CanonicalRuns row)
    (hstop : ∀ r ∈ row, r.2 ≤ (pieceGround74 ctx L p).card)
    (hrep : LocalRuns order (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
      row) :
    row.length = rowRuns (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (ifTypedRow ctx t s))
      (restrictOrder order (pieceGround74 ctx L p)) := by
  refine localRuns_length_eq_rowRuns _ ?_ hc hrep hstop
  intro x hx
  rw [if_q5TypedRow_eq ctx L hL j prev stored _ hp hs, if_unitRow_typedRow]
  simp only [Set.mem_inter_iff, Finset.mem_coe, hx, and_true]

public theorem if_q5OutRuns_eq_sourceRuns (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (j : ℕ) (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (t : Fin ctx.σ) (order : Fin n ≃ Fin n) (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out t p s) ∧ ∀ x ∈ out t p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns order (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out t p s)) :
    ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out t p =
      ∑ p ∈ largePieces74 ctx L, ∑ i ∈ pieceRowsInterior ctx L (.typed (t.val + 1)) p,
        rowRuns (fun x => unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x &&
            decide (x ∈ pieceGround74 ctx L p))
          (((List.finRange n).map order.symm).filter
            (fun x => decide (x ∈ pieceGround74 ctx L p))) := by
  refine sum_congr rfl fun p hp => ?_
  unfold q5OutRunsOf74
  refine sum_nbij' (ifTypedRow ctx t) (roundCenter ctx.σ n) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨sP, sbd⟩ := Finset.mem_sdiff.mp hs
    simp only [pieceRowsInterior, famRows, Finset.mem_filter, Finset.mem_univ, true_and,
      if_roundTag_typedRow, if_roundCenter_typedRow]
    exact ⟨L.mem_piece.mp sP, sbd⟩
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_sdiff.mpr ⟨L.mem_piece.mpr h.1, h.2⟩
  · intro s _
    exact if_roundCenter_typedRow ctx t s
  · intro i hi
    exact if_typedRow_roundCenter ctx t (Finset.mem_filter.mp hi).1
  · intro s hs
    obtain ⟨hc, hst⟩ := canon p hp s hs
    rw [if_q5Row_length_eq_rowRuns ctx L hL j prev stored t order hp hs hc hst (rep p hp s hs),
      restrictOrder_eq_filter]
    exact (rowRuns_clip_filter (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ
      (ifTypedRow ctx t s)) (fun x => decide (x ∈ pieceGround74 ctx L p)) _).symm

public theorem if_q5OutRuns_le_totalRuns (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (j : ℕ) (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (t : Fin ctx.σ) (order : Fin n ≃ Fin n) (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out t p s) ∧ ∀ x ∈ out t p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns order (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out t p s)) :
    ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out t p ≤
      totalRuns (famRows ctx.σ n (.typed (t.val + 1)))
        (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ) ((List.finRange n).map order.symm) := by
  rw [if_q5OutRuns_eq_sourceRuns ctx L hL j prev stored t order out canon rep]
  exact sum_piece_localRuns_le (largePieces74 ctx L)
    (pieceRowsInterior ctx L (.typed (t.val + 1))) (famRows ctx.σ n (.typed (t.val + 1)))
    (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
    (fun P x => decide (x ∈ pieceGround74 ctx L P)) _ (fun _ _ => filter_subset _ _)
    (interiorPieceRows_disjoint L _ _ _)

public theorem if_q5OutRuns_le_step10Cost (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (ch : OrderChoices (Fin n)) {rounds : ℕ} (j : Fin rounds)
    (S D : RoundOrder ctx.σ → ℕ) (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (x : RoundTape ctx.σ n j S D)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (t : Fin ctx.σ) (order : Fin n ≃ Fin n)
    (horder : (List.finRange n).map order.symm =
      ledgerOrder ctx ch j S D z b (.search t) (x (.search t)))
    (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out t p s) ∧ ∀ x ∈ out t p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns order (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out t p s)) :
    ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out t p ≤
      (RoundLeg.step10 t).cost ctx L ch j S D z b x := by
  rw [if_q5OutRuns_eq_sourceRuns ctx L hL j prev stored t order out canon rep, horder]
  simp only [RoundLeg.cost, convCost, RoundLeg.sourceList, RoundLeg.source, RoundLeg.rows,
    RoundLeg.family, reduceCtorEq, ↓reduceIte, add_zero]
  refine sum_le_sum fun P _ => ?_
  unfold legPieceCost
  omega

public theorem if_q5OutRuns_round_le_ledger (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) (ch : OrderChoices (Fin n)) {rounds : ℕ} (j : Fin rounds)
    (S D : RoundOrder ctx.σ → ℕ) (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (x : RoundTape ctx.σ n j S D)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (order : Fin ctx.σ → Fin n ≃ Fin n)
    (horder : ∀ t, (List.finRange n).map (order t).symm =
      ledgerOrder ctx ch j S D z b (.search t) (x (.search t)))
    (out : ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ t : Fin ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out t p s) ∧ ∀ x ∈ out t p s, x.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ t : Fin ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (order t) (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out t p s)) :
    ∑ t : Fin ctx.σ, ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L out t p ≤
      ∑ leg : RoundLeg ctx.σ, leg.cost ctx L ch j S D z b x := by
  have hinj : Function.Injective (RoundLeg.step10 : Fin ctx.σ → RoundLeg ctx.σ) :=
    fun a c h => by cases h; rfl
  calc _ ≤ ∑ t : Fin ctx.σ, (RoundLeg.step10 t).cost ctx L ch j S D z b x :=
        sum_le_sum fun t _ => if_q5OutRuns_le_step10Cost ctx L hL ch j S D z b x prev stored t
          (order t) (horder t) out (canon t) (rep t)
    _ = ∑ leg ∈ univ.image RoundLeg.step10, leg.cost ctx L ch j S D z b x :=
        (sum_image fun a _ c _ h => hinj h).symm
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

public theorem if_ledgerOrder_exists_order (ctx : Section74Context n) (ch : OrderChoices (Fin n))
    {rounds : ℕ} (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (b : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) (o : RoundOrder ctx.σ)
    (tp : OrderTape ctx.σ n j S D o) :
    ∃ order : Fin n ≃ Fin n,
      (List.finRange n).map order.symm = ledgerOrder ctx ch j S D z b o tp := by
  have h := finalOrder_perm ch (viewRow ctx.point ctx.kind (o.radius ctx j) ctx.σ (o.view j)) 25 8
    (fun k ↦ b (roundTableIndex (o.round j) (viewIdx (roundTag ctx.σ n) (o.view j) k)))
    (extTape (z o) tp) univ
  have hnd : (ledgerOrder ctx ch j S D z b o tp).Nodup := h.1
  have hfin : (ledgerOrder ctx ch j S D z b o tp).toFinset = univ := h.2
  have hlen : (ledgerOrder ctx ch j S D z b o tp).length = n := by
    have := List.toFinset_card_of_nodup hnd
    rw [hfin, card_univ, Fintype.card_fin] at this
    exact this.symm
  exact ⟨listOrder _ hnd hlen, map_listOrder _ hnd hlen⟩

private theorem if_measurable_bits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {raw : Fin N → Ω → Bool} (meas : ∀ k, Measurable (raw k)) (F : (Fin N → Bool) → ℝ≥0∞) :
    Measurable fun ω ↦ F (fun k ↦ raw k ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

public theorem if_q5OutRuns_expected_le_runBudget (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ)
    (ρLe : ρ ≤ n) (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (hn : 1 ≤ n) (ch : OrderChoices (Fin n)) (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (hS : ∀ o, shrinkS 25 8 n ≤ S o) (hD : ∀ o, n ≤ shrinkB 25 8 * 2 ^ D o)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (t : Fin ctx.σ)
    (order : (Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) → RoundTape ctx.σ n j S D →
      Fin n ≃ Fin n)
    (horder : ∀ b x, (List.finRange n).map (order b x).symm =
      ledgerOrder ctx ch j S D z b (.search t) (x (.search t)))
    (out : (Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) → RoundTape ctx.σ n j S D →
      ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ b x, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out b x t p s) ∧ ∀ y ∈ out b x t p s, y.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ b x, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (order b x) (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out b x t p s)) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ)))
        ∂μ ≤
      ENNReal.ofReal (runBudget n ρ) := by
  have : ∀ o, Nonempty (OrderTape ctx.σ n j S D o) := fun o => ⟨fun _ => z o⟩
  have pt : ∀ b (x : RoundTape ctx.σ n j S D),
      ∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L (out b x) t p ≤
        totalRuns (famRows ctx.σ n (.typed (t.val + 1)))
          (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
          (ledgerOrder ctx ch j S D z b (.search t) (x (.search t))) := by
    intro b x
    rw [← horder b x]
    exact if_q5OutRuns_le_totalRuns ctx L hL j prev stored t (order b x) (out b x) (canon b x)
      (rep b x)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
          ((totalRuns (famRows ctx.σ n (.typed (t.val + 1)))
            (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
            (ledgerOrder ctx ch j S D z (fun k ↦ raw k ω) (.search t) (x (.search t))) : ℕ) : ℝ)))
          ∂μ := by
        refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (uavg_mono fun x => ?_)
        exact_mod_cast pt _ x
    _ = ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : OrderTape ctx.σ n j S D (.search t) =>
          ((totalRuns (famRows ctx.σ n (.typed (t.val + 1)))
            (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
            (ledgerOrder ctx ch j S D z (fun k ↦ raw k ω) (.search t) tp) : ℕ) : ℝ))) ∂μ := by
        refine lintegral_congr fun ω => congrArg ENNReal.ofReal ?_
        exact uavg_pi_single (A := OrderTape ctx.σ n j S D) (RoundOrder.search t)
          (fun tp => ((totalRuns (famRows ctx.σ n (.typed (t.val + 1)))
            (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
            (ledgerOrder ctx ch j S D z (fun k ↦ raw k ω) (.search t) tp) : ℕ) : ℝ))
    _ ≤ _ := view_family_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss j ctx.point
        ctx.kind (ctx.radius j) ((RoundOrder.search t : RoundOrder ctx.σ).view j)
        (.typed (t.val + 1)) (by simp [RoundOrder.view, RoundPathView.families]) ch
        (RoundOrder.viewRows_pos hn ctx.sigmaPos j _) hn (z _) (D _) (hS _) (hD _)

public theorem if_q5OutRuns_round_expected_le (ctx : Section74Context n) (L : StaticData74 n)
    (hL : L.Valid ctx.point ctx.Δ) {rounds : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ)
    (ρLe : ρ ≤ n) (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (hn : 1 ≤ n) (ch : OrderChoices (Fin n)) (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (hS : ∀ o, shrinkS 25 8 n ≤ S o) (hD : ∀ o, n ≤ shrinkB 25 8 * 2 ^ D o)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (order : Fin ctx.σ → (Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) →
      RoundTape ctx.σ n j S D → Fin n ≃ Fin n)
    (horder : ∀ t b x, (List.finRange n).map (order t b x).symm =
      ledgerOrder ctx ch j S D z b (.search t) (x (.search t)))
    (out : (Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) → RoundTape ctx.σ n j S D →
      ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ b x, ∀ t : Fin ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out b x t p s) ∧ ∀ y ∈ out b x t p s, y.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ b x, ∀ t : Fin ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (order t b x) (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out b x t p s)) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ t : Fin ctx.σ, ∑ p ∈ largePieces74 ctx L,
          q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal (ctx.σ * runBudget n ρ) := by
  have hsplit : ∀ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ t : Fin ctx.σ, ∑ p ∈ largePieces74 ctx L,
          q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ))) =
      ∑ t : Fin ctx.σ, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ))) := by
    intro ω
    rw [show (fun x : RoundTape ctx.σ n j S D => ((∑ t : Fin ctx.σ, ∑ p ∈ largePieces74 ctx L,
        q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ)) =
        fun x => ∑ t : Fin ctx.σ, ((∑ p ∈ largePieces74 ctx L,
          q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ) from
        funext fun x => by push_cast; rfl]
    rw [uavg_sum, ENNReal.ofReal_sum_of_nonneg (fun t _ => uavg_natCast_nonneg _)]
  have hR := runBudget_nonneg hn ρPos
  calc _ = ∫⁻ ω, ∑ t : Fin ctx.σ, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
          ((∑ p ∈ largePieces74 ctx L,
            q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ))) ∂μ :=
        lintegral_congr hsplit
    _ = ∑ t : Fin ctx.σ, ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
          ((∑ p ∈ largePieces74 ctx L,
            q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ))) ∂μ :=
        lintegral_finsetSum _ fun t _ => if_measurable_bits meas (fun b => ENNReal.ofReal
          (uavg (fun x : RoundTape ctx.σ n j S D =>
            ((∑ p ∈ largePieces74 ctx L, q5OutRunsOf74 L (out b x) t p : ℕ) : ℝ))))
    _ ≤ ∑ _t : Fin ctx.σ, ENNReal.ofReal (runBudget n ρ) :=
        sum_le_sum fun t _ => if_q5OutRuns_expected_le_runBudget ctx L hL independent meas ρ ρPos
          ρLe miss hn ch j S D z hS hD prev stored t (order t) (horder t) out
          (fun b x => canon b x t) (fun b x => rep b x t)
    _ = ENNReal.ofReal (ctx.σ * runBudget n ρ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

public theorem if_q5OutRuns_round_expected_le_ledger (ctx : Section74Context n)
    (L : StaticData74 n) (hL : L.Valid ctx.point ctx.Δ) {rounds : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ)
    (ρLe : ρ ≤ n) (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (hn : 1 ≤ n) (ch : OrderChoices (Fin n)) (j : Fin rounds) (S D : RoundOrder ctx.σ → ℕ)
    (z : (o : RoundOrder ctx.σ) → OrderSeed ctx.σ n j S o)
    (hS : ∀ o, shrinkS 25 8 n ≤ S o) (hD : ∀ o, n ≤ shrinkB 25 8 * 2 ^ D o)
    (prev : Fin L.count → Fin n → Set (Fin n))
    (stored : ∀ p ∈ largePieces74 ctx L, ∀ w ∈ L.piece p,
      prev p w = roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull w ∩
        ↑(pieceGround74 ctx L p))
    (order : Fin ctx.σ → (Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) →
      RoundTape ctx.σ n j S D → Fin n ≃ Fin n)
    (horder : ∀ t b x, (List.finRange n).map (order t b x).symm =
      ledgerOrder ctx ch j S D z b (.search t) (x (.search t)))
    (out : (Fin (rounds * ((2 * ctx.σ + 1) * n)) → Bool) → RoundTape ctx.σ n j S D →
      ℕ → Fin L.count → Fin n → List (ℕ × ℕ))
    (canon : ∀ b x, ∀ t : Fin ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      CanonicalRuns (out b x t p s) ∧ ∀ y ∈ out b x t p s, y.2 ≤ (pieceGround74 ctx L p).card)
    (rep : ∀ b x, ∀ t : Fin ctx.σ, ∀ p ∈ largePieces74 ctx L, ∀ s ∈ L.piece p \ L.bd,
      LocalRuns (order t b x) (pieceGround74 ctx L p) (q5TypedRow74 ctx L prev (t.val + 1) p s)
        (out b x t p s)) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun x : RoundTape ctx.σ n j S D =>
        ((∑ t : Fin ctx.σ, ∑ p ∈ largePieces74 ctx L,
          q5OutRunsOf74 L (out (fun k ↦ raw k ω) x) t p : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal ((3 * ctx.σ + 1) * legBase ctx L ρ + 2 * (layerCountUniv ctx L j : ℝ)) := by
  refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (uavg_mono fun x => ?_))
    (roundLedger_expected_le ctx L independent meas ρ ρPos ρLe miss hn ch j S D z hS hD)
  exact_mod_cast if_q5OutRuns_round_le_ledger ctx L hL ch j S D z _ x prev stored
    (fun t => order t _ x) (fun t => horder t _ x) (out _ x) (canon _ x) (rep _ x)

public theorem if_range_sum_eq_fin_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ t : Fin m, f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

end Step5

section Normalize

public theorem if_unionRuns_normalizes {as bs : List (ℕ × ℕ)} (posA : ∀ r ∈ as, r.1 < r.2)
    (posB : ∀ r ∈ bs, r.1 < r.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1))
    (sortB : bs.Pairwise (fun a b ↦ a.1 ≤ b.1)) {K : ℕ} (stopA : ∀ r ∈ as, r.2 ≤ K)
    (stopB : ∀ r ∈ bs, r.2 ≤ K) :
    CanonicalRuns (unionRuns as bs) ∧ runSet (unionRuns as bs) = runSet as ∪ runSet bs ∧
      (unionRuns as bs).length ≤ as.length + bs.length ∧ ∀ r ∈ unionRuns as bs, r.2 ≤ K := by
  obtain ⟨pos, strict, cover, len⟩ := unionRuns_correct posA posB sortA sortB
  refine ⟨⟨pos, strict⟩, cover, len, cg_stop_le_of_runSet_lt pos fun k hk => ?_⟩
  rw [cover] at hk
  rcases hk with hk | hk
  · exact cg_lt_of_mem_runSet stopA hk
  · exact cg_lt_of_mem_runSet stopB hk

public theorem if_unionRunsProgram_normalizes {w C a b p : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (ctrlA : C + 14 ≤ a) (ctrlB : C + 14 ≤ b)
    (aBelow : a + 3 * as.length ≤ p) (bBelow : b + 3 * bs.length ≤ p)
    (fits : p + 3 * (as.length + bs.length) < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w a)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (pO : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)))
    (wa : RunPairWords m a as) (wb : RunPairWords m b bs)
    (posA : ∀ r ∈ as, r.1 < r.2) (posB : ∀ r ∈ bs, r.1 < r.2)
    (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) (sortB : bs.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    MemSpec (unionRunsProgram C) m fun k m' ↦ ∃ out : List (ℕ × ℕ), out = unionRuns as bs ∧
      RunPairWords m' p out ∧ CanonicalRuns out ∧ runSet out = runSet as ∪ runSet bs ∧
      out.length ≤ as.length + bs.length ∧ k ≤ 120 * (as.length + bs.length) + 18 := by
  refine (unionRunsProgram_spec ctrlA ctrlB aBelow bBelow fits cA pA cB pB pO wa wb).mono ?_
  rintro k m' ⟨words, -, -, -, -, -, -, hk⟩
  obtain ⟨pos, strict, cover, len⟩ := unionRuns_correct posA posB sortA sortB
  exact ⟨_, rfl, words, ⟨pos, strict⟩, cover, len, hk⟩

public theorem if_runSet_nil : runSet ([] : List (ℕ × ℕ)) = ∅ := by
  ext x
  simp [runSet]

public theorem if_unionRuns_nil_normalizes {as : List (ℕ × ℕ)} (posA : ∀ r ∈ as, r.1 < r.2)
    (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    CanonicalRuns (unionRuns as []) ∧ runSet (unionRuns as []) = runSet as ∧
      (unionRuns as []).length ≤ as.length := by
  obtain ⟨pos, strict, cover, len⟩ :=
    unionRuns_correct posA (bs := []) (by simp) sortA List.Pairwise.nil
  refine ⟨⟨pos, strict⟩, by rw [cover, if_runSet_nil, Set.union_empty], by simpa using len⟩

public theorem if_unionRunsProgram_nil_normalizes {w C a b p : ℕ} {as : List (ℕ × ℕ)}
    {m : Mem w} (ctrlA : C + 14 ≤ a) (ctrlB : C + 14 ≤ b)
    (aBelow : a + 3 * as.length ≤ p) (bBelow : b ≤ p)
    (fits : p + 3 * as.length < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w a)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w 0)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (pO : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)))
    (wa : RunPairWords m a as)
    (posA : ∀ r ∈ as, r.1 < r.2) (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    MemSpec (unionRunsProgram C) m fun k m' ↦ ∃ out : List (ℕ × ℕ), out = unionRuns as [] ∧
      RunPairWords m' p out ∧ CanonicalRuns out ∧ runSet out = runSet as ∧
      out.length ≤ as.length ∧ k ≤ 120 * as.length + 18 := by
  refine (unionRunsProgram_spec (bs := []) ctrlA ctrlB aBelow (by simpa using bBelow)
    (by simpa using fits) cA pA (by simpa using cB) pB pO wa trivial).mono ?_
  rintro k m' ⟨words, -, -, -, -, -, -, hk⟩
  obtain ⟨can, cover, len⟩ := if_unionRuns_nil_normalizes posA sortA
  exact ⟨_, rfl, words, can, cover, len, by simpa using hk⟩

public theorem if_coalesceRunsProgram_normalizes {w a p : ℕ} {runs : List (ℕ × ℕ)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + 3 * runs.length < 2 ^ w)
    (outputFit : p + 3 * runs.length < 2 ^ w)
    (disjoint : a + 3 * runs.length ≤ p ∨ p + 3 * runs.length ≤ a)
    (entries : RunPairWords σ.memory a runs)
    (positive : ∀ r ∈ runs, r.1 < r.2) (ordered : runs.Pairwise (fun a b ↦ a.2 ≤ b.1)) :
    ∃ out : Store w, Steps (machineStep coalesceRunsProgram.toProgram) tape
      (σ.at 0) cursor (coalesceRunsSteps runs) (out.at coalesceRunsProgram.size) cursor ∧
      RunPairWords out.memory p (coalesceRuns runs) ∧ CanonicalRuns (coalesceRuns runs) ∧
      runSet (coalesceRuns runs) = runSet runs ∧ (coalesceRuns runs).length ≤ runs.length ∧
      coalesceRunsSteps runs ≤ 17 * runs.length + 10 := by
  obtain ⟨out, steps, -, -, -, words, -⟩ := coalesceRunsProgram_steps (tape := tape)
    (cursor := cursor) count input output one inputFit outputFit disjoint entries
  obtain ⟨pos, strict, same⟩ := coalesceRuns_correct positive ordered
  refine ⟨out, steps, words, ⟨pos, strict⟩, ?_, coalesceRuns_length runs,
    coalesceRunsSteps_le runs⟩
  ext x
  exact same x

public theorem if_unitRuns_not_canonical :
    unitRuns [0, 1] = [(0, 1), (1, 2)] ∧ ¬ CanonicalRuns (unitRuns [0, 1]) ∧
      unionRuns (unitRuns [0, 1]) [] = [(0, 2)] := by
  refine ⟨rfl, fun h => ?_, by simp [unionRuns, mergeRuns, unitRuns, sweepRuns, sweepFrom]⟩
  have := h.2
  simp [unitRuns] at this

public theorem if_coalesce_needs_disjoint :
    coalesceRuns [(0, 2), (1, 3)] = [(0, 2), (1, 3)] ∧ ¬ CanonicalRuns [(0, 2), (1, 3)] ∧
      unionRuns [(0, 2), (1, 3)] [] = [(0, 3)] := by
  refine ⟨by decide, fun h => ?_, by simp [unionRuns, mergeRuns, sweepRuns, sweepFrom]⟩
  have := h.2
  simp at this

public theorem if_converter_needs_canonical :
    runSet [(0, 2), (1, 3)] = ((({0, 1, 2} : Finset ℕ)) : Set ℕ) ∧
      ¬ CanonicalRuns [(0, 2), (1, 3)] ∧
      1 ∈ oddPart (runEndpoints [(0, 2), (1, 3)]) ∧ 1 ∉ bd ({0, 1, 2} : Finset ℕ) := by
  refine ⟨?_, (if_coalesce_needs_disjoint).2.1, ?_, ?_⟩
  · ext x
    simp only [runSet, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
      exists_eq_left, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rw [mem_oddPart]
    decide
  · rw [mem_bd]
    simp [PrevIn]

public theorem if_noncanonical_length_ne_runs :
    runSet [(0, 1), (1, 2)] = ((({0, 1} : Finset ℕ)) : Set ℕ) ∧
      [(0, 1), (1, 2)].length = 2 ∧ (starts ({0, 1} : Finset ℕ)).card = 1 := by
  refine ⟨?_, rfl, by decide⟩
  ext x
  simp only [runSet, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp,
    exists_eq_left, Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

end Normalize

end ImproveAudit

#print axioms ImproveAudit.if_roundTag_typedRow
#print axioms ImproveAudit.if_roundCenter_typedRow
#print axioms ImproveAudit.if_typedRow_roundCenter
#print axioms ImproveAudit.if_unitRow_typedRow
#print axioms ImproveAudit.if_q5TypedRow_eq
#print axioms ImproveAudit.if_q5Row_length_eq_rowRuns
#print axioms ImproveAudit.if_q5OutRuns_eq_sourceRuns
#print axioms ImproveAudit.if_q5OutRuns_le_totalRuns
#print axioms ImproveAudit.if_q5OutRuns_le_step10Cost
#print axioms ImproveAudit.if_q5OutRuns_round_le_ledger
#print axioms ImproveAudit.if_ledgerOrder_exists_order
#print axioms ImproveAudit.if_q5OutRuns_expected_le_runBudget
#print axioms ImproveAudit.if_q5OutRuns_round_expected_le
#print axioms ImproveAudit.if_q5OutRuns_round_expected_le_ledger
#print axioms ImproveAudit.if_range_sum_eq_fin_sum
#print axioms ImproveAudit.if_unionRuns_normalizes
#print axioms ImproveAudit.if_unionRunsProgram_normalizes
#print axioms ImproveAudit.if_runSet_nil
#print axioms ImproveAudit.if_unionRuns_nil_normalizes
#print axioms ImproveAudit.if_unionRunsProgram_nil_normalizes
#print axioms ImproveAudit.if_coalesceRunsProgram_normalizes
#print axioms ImproveAudit.if_unitRuns_not_canonical
#print axioms ImproveAudit.if_coalesce_needs_disjoint
#print axioms ImproveAudit.if_converter_needs_canonical
#print axioms ImproveAudit.if_noncanonical_length_ne_runs
