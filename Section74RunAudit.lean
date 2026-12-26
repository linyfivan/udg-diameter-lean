module

public import TypedVCAudit
public import IntervalAssemblyAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

open Classical
open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public def previousPosition {n : ℕ} (x : Fin n) : Fin n :=
  ⟨x.val - 1, (Nat.sub_le ..).trans_lt x.isLt⟩

@[expose] public noncomputable def runStartPositions {n : ℕ} (bit : Fin n → Bool) :
    Finset (Fin n) :=
  Finset.univ.filter fun x ↦ bit x = true ∧ (x.val = 0 ∨ bit (previousPosition x) = false)

private def classStarts {K : Type*} [DecidableEq K] {n : ℕ} (key : Fin n → K) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ x.val = 0 ∨ key (previousPosition x) ≠ key x

private theorem classStarts_card_le {K : Type*} [DecidableEq K] {n : ℕ}
    (key : Fin n → K)
    (grouped : ∀ a b c, a ≤ b → b ≤ c → key a = key c → key a = key b) :
    (classStarts key).card ≤ (Finset.univ.image key).card := by
  have different (a c : Fin n) (lt : a < c) (hc : c ∈ classStarts key) :
      key a ≠ key c := by
    have positive : 0 < c.val := Nat.zero_lt_of_lt (show a.val < c.val from lt)
    have boundary := (Finset.mem_filter.mp hc).2.resolve_left positive.ne'
    intro eq
    apply boundary
    have lePrev : a ≤ previousPosition c := by
      change a.val ≤ c.val - 1
      omega
    have prevLe : previousPosition c ≤ c := Nat.sub_le ..
    exact (grouped a (previousPosition c) c lePrev prevLe eq).symm.trans eq
  rw [← Finset.card_image_of_injOn (f := key) (s := classStarts key) (by
    intro a ha c hc eq
    apply le_antisymm
    · exact le_of_not_gt (fun h ↦ different c a h ha eq.symm)
    · exact le_of_not_gt (fun h ↦ different a c h hc eq))]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))

public theorem total_runStarts_le {I K : Type*} [DecidableEq K] {n : ℕ}
    (rows : Finset I) (bit : I → Fin n → Bool) (key : Fin n → K) (limit : ℕ)
    (grouped : ∀ a b c, a ≤ b → b ≤ c → key a = key c → key a = key b)
    (hitting : ∀ x : Fin n, 0 < x.val → key (previousPosition x) = key x →
      (separatingRows rows bit (previousPosition x) x).card ≤ limit) :
    (∑ i ∈ rows, (runStartPositions (bit i)).card) ≤
      (Finset.univ.image key).card * rows.card + n * limit := by
  let startsAt (x : Fin n) := rows.filter fun i ↦
    bit i x = true ∧ (x.val = 0 ∨ bit i (previousPosition x) = false)
  have exchange : (∑ i ∈ rows, (runStartPositions (bit i)).card) =
      ∑ x : Fin n, (startsAt x).card := by
    simpa only [runStartPositions, startsAt, Finset.sum_boole (R := ℕ), Nat.cast_id] using
      (Finset.sum_comm (s := rows) (t := Finset.univ)
        (f := fun i (x : Fin n) ↦
          if bit i x = true ∧ (x.val = 0 ∨ bit i (previousPosition x) = false) then (1 : ℕ) else 0))
  have interior (x : Fin n) (h : x ∉ classStarts key) : (startsAt x).card ≤ limit := by
    have positive : 0 < x.val := Nat.pos_of_ne_zero (fun hx ↦
      h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hx⟩))
    have equal : key (previousPosition x) = key x := by
      by_contra different
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr different⟩)
    apply (Finset.card_le_card ?_).trans (hitting x positive equal)
    intro i hi
    have ⟨member, here, earlier⟩ := Finset.mem_filter.mp hi
    have prevFalse := earlier.resolve_left positive.ne'
    apply Finset.mem_filter.mpr
    exact ⟨member, by simp [here, prevFalse]⟩
  rw [exchange, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x ↦ x ∈ classStarts key) (fun x ↦ (startsAt x).card)]
  apply Nat.add_le_add
  · calc
      _ ≤ ∑ _x ∈ Finset.univ.filter (fun x ↦ x ∈ classStarts key), rows.card :=
        Finset.sum_le_sum (fun _ _ ↦ Finset.card_filter_le _ _)
      _ = (classStarts key).card * rows.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (classStarts_card_le key grouped)
  · calc
      _ ≤ ∑ _x ∈ Finset.univ.filter (fun x ↦ x ∉ classStarts key), limit :=
        Finset.sum_le_sum (fun x hx ↦ interior x (Finset.mem_filter.mp hx).2)
      _ ≤ _ := by
        simpa using (Nat.mul_le_mul_right limit
          (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun x ↦ x ∉ classStarts key)))

public theorem unitThreshold_view_runStarts_le {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (view : RoundPathView) (order : Fin n ≃ Fin n) (limit : ℕ)
    (grouped : Respects (viewSample tag draw view)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) (order x)))
    (good : () ∉ sampleHittingFailure (fun i (_ : Unit) ↦ draw i)
      (viewRows tag view) Finset.univ
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) limit) :
    (∑ i ∈ viewRows tag view, (runStartPositions
      (fun x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) (order x))).card) ≤
    (25 * ((Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card + 1)^8) *
      (viewRows tag view).card + n * limit := by
  let row := fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x
  let ordered := fun i x ↦ row i (order x)
  let sample := viewSample tag draw view
  let key := sampleSignature sample ordered
  have contiguous (a b c : Fin n) (ab : a ≤ b) (bc : b ≤ c) (ac : key a = key c) :
      key a = key b :=
    (sampleSignature_eq_iff sample ordered a b).mpr
      (grouped a b c ab bc ((sampleSignature_eq_iff sample ordered a c).mp ac))
  have hitting (x : Fin n) (_ : 0 < x.val) (eq : key (previousPosition x) = key x) :
      (separatingRows (viewRows tag view) ordered (previousPosition x) x).card ≤ limit := by
    have agree := (sampleSignature_eq_iff sample ordered (previousPosition x) x).mp eq
    have crossing := anchor_crossings_le_of_not_failure good (Finset.mem_univ (order (previousPosition x)))
      (Finset.mem_univ (order x)) (fun i hi selected ↦ agree i (by
        change viewSample tag draw view i = true
        rwa [viewSample_eq_on_rows tag draw view hi]))
    rw [crossingCount_eq_card] at crossing
    exact_mod_cast crossing
  have sameKeys : Finset.univ.image key = Finset.univ.image (sampleSignature sample row) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨order x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨order.symm x, ?_⟩
      change sampleSignature sample row (order (order.symm x)) = _
      rw [order.apply_symm_apply]
  refine (total_runStarts_le (viewRows tag view) ordered key limit contiguous hitting).trans ?_
  rw [sameKeys]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _
    (unitThreshold_viewSample_signatureCount_le point kind r Finset.univ tag center draw view)) _

private theorem separated_or_equal {runs : List (ℕ × ℕ)} {a b : ℕ × ℕ}
    (ordered : runs.Pairwise (fun u v ↦ u.2 < v.1)) (ha : a ∈ runs) (hb : b ∈ runs) :
    a = b ∨ a.2 < b.1 ∨ b.2 < a.1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
  rcases lt_trichotomy i j with before | rfl | after
  · exact Or.inr (Or.inl (ordered.rel_get_of_lt before))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (ordered.rel_get_of_lt after))

public theorem canonicalRuns_length_eq_runStarts {n : ℕ} (bit : Fin n → Bool)
    (runs : List (ℕ × ℕ))
    (bounds : ∀ r ∈ runs, r.1 < r.2 ∧ r.2 ≤ n)
    (ordered : runs.Pairwise (fun a b ↦ a.2 < b.1))
    (denotes : ∀ x : Fin n, bit x = true ↔ ∃ r ∈ runs, r.1 ≤ x.val ∧ x.val < r.2) :
    runs.length = (runStartPositions bit).card := by
  have atStart (x : Fin n) :
      x ∈ runStartPositions bit ↔ ∃ r ∈ runs, r.1 = x.val := by
    constructor
    · intro hx
      obtain ⟨here, prior⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨r, hr, lo, hi⟩ := (denotes x).mp here
      refine ⟨r, hr, le_antisymm lo ?_⟩
      by_contra! earlier
      have prev := (denotes (previousPosition x)).mpr ⟨r, hr, by
        change r.1 ≤ x.val - 1 ∧ x.val - 1 < r.2
        omega⟩
      have positive : x.val ≠ 0 := by omega
      exact Bool.noConfusion (prev.symm.trans (prior.resolve_left positive))
    · rintro ⟨r, hr, eq⟩
      have rpos := (bounds r hr).1
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, (denotes x).mpr ⟨r, hr, by omega, by omega⟩, ?_⟩
      by_cases zero : x.val = 0
      · exact Or.inl zero
      · right
        by_contra h
        have prev : bit (previousPosition x) = true := by
          cases hbit : bit (previousPosition x) <;> simp_all
        obtain ⟨q, hq, lo, hi⟩ := (denotes (previousPosition x)).mp prev
        change q.1 ≤ x.val - 1 at lo
        change x.val - 1 < q.2 at hi
        rcases separated_or_equal ordered hr hq with same | first | second
        · rw [← same] at lo
          omega
        · omega
        · omega
  let index : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have starts : (runStartPositions bit).map index = (runs.map Prod.fst).toFinset := by
    ext x
    simp only [Finset.mem_map, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (atStart p).mp hp
    · rintro ⟨r, hr, rfl⟩
      have inside : r.1 < n := (bounds r hr).1.trans_le (bounds r hr).2
      exact ⟨⟨r.1, inside⟩, (atStart _).mpr ⟨r, hr, rfl⟩, rfl⟩
  have nodup : (runs.map Prod.fst).Nodup := by
    have strict : runs.Pairwise (fun a b ↦ a.1 < b.1) := by
      apply List.pairwise_iff_get.mpr
      intro i j hij
      exact (bounds (runs.get i) (List.mem_iff_get.mpr ⟨i, rfl⟩)).1.trans
        (ordered.rel_get_of_lt hij)
    have mapped : (runs.map Prod.fst).Pairwise (fun a b ↦ a < b) :=
      List.pairwise_map.mpr strict
    exact mapped.imp (fun h ↦ h.ne)
  calc
    runs.length = (runs.map Prod.fst).length := (List.length_map _).symm
    _ = (runs.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup nodup).symm
    _ = _ := by rw [← starts, Finset.card_map]

public theorem coalesceRuns_length_eq_runStarts {n : ℕ} (bit : Fin n → Bool)
    (runs : List (ℕ × ℕ))
    (bounds : ∀ r ∈ runs, r.1 < r.2 ∧ r.2 ≤ n)
    (ordered : runs.Pairwise (fun a b ↦ a.2 ≤ b.1))
    (denotes : ∀ x : Fin n, bit x = true ↔ ∃ r ∈ runs, r.1 ≤ x.val ∧ x.val < r.2) :
    (coalesceRuns runs).length = (runStartPositions bit).card := by
  obtain ⟨positive, separated, same⟩ := coalesceRuns_correct (fun r hr ↦ (bounds r hr).1) ordered
  apply canonicalRuns_length_eq_runStarts bit (coalesceRuns runs) ?_ separated
    (fun x ↦ (denotes x).trans (same x.val).symm)
  intro r hr
  refine ⟨positive r hr, ?_⟩
  have pos := positive r hr
  obtain ⟨s, hs, _, high⟩ := (same (r.2 - 1)).mp ⟨r, hr, by omega, by omega⟩
  have upper := (bounds s hs).2
  omega

public theorem unitThreshold_view_coalescedLength_le {m n : ℕ}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (draw : Fin m → Bool)
    (view : RoundPathView) (order : Fin n ≃ Fin n) (limit : ℕ)
    (fragments : Fin m → List (ℕ × ℕ))
    (grouped : Respects (viewSample tag draw view)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) (order x)))
    (good : () ∉ sampleHittingFailure (fun i (_ : Unit) ↦ draw i)
      (viewRows tag view) Finset.univ
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) limit)
    (bounds : ∀ i ∈ viewRows tag view, ∀ run ∈ fragments i, run.1 < run.2 ∧ run.2 ≤ n)
    (ordered : ∀ i ∈ viewRows tag view, (fragments i).Pairwise (fun a b ↦ a.2 ≤ b.1))
    (denotes : ∀ i ∈ viewRows tag view, ∀ x : Fin n,
      roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) (order x) = true ↔
        ∃ run ∈ fragments i, run.1 ≤ x.val ∧ x.val < run.2) :
    (∑ i ∈ viewRows tag view, (coalesceRuns (fragments i)).length) ≤
    (25 * ((Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card + 1)^8) *
      (viewRows tag view).card + n * limit := by
  calc
    _ = ∑ i ∈ viewRows tag view, (runStartPositions
        (fun x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) (order x))).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact coalesceRuns_length_eq_runStarts _ _ (bounds i hi) (ordered i hi) (denotes i hi)
    _ ≤ _ := unitThreshold_view_runStarts_le point kind r tag center draw view order limit grouped good

@[expose] public def roundViewRunBudget {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (n limit : ℕ) : ℕ :=
  (25 * ((Finset.univ.filter (fun i ↦ viewSample tag draw view i = true)).card + 1)^8) *
    (viewRows tag view).card + n * limit

public theorem roundViewRunBudget_le {m : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (view : RoundPathView) (n limit : ℕ)
    (bounded : ∀ f ∈ view.families, (Finset.univ.filter (fun i ↦ tag i = f)).card ≤ n) :
    roundViewRunBudget tag draw view n limit ≤
      (25 * ((Finset.univ.filter (fun i ↦ draw i = true)).card + 1)^8) * (3 * n) + n * limit := by
  have included : Finset.univ.filter (fun i ↦ viewSample tag draw view i = true) ⊆
      Finset.univ.filter (fun i ↦ draw i = true) := by
    intro i hi
    have picked := (Finset.mem_filter.mp hi).2
    have both : tag i ∈ view.families ∧ draw i = true := by
      simpa [viewSample, viewRows] using picked
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, both.2⟩
  unfold roundViewRunBudget
  exact Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Finset.card_le_card included)) _))
    (viewRows_card_le tag view n bounded)) _

private theorem snapshot_not_hittingFailure {I X Ω : Type*} (raw : I → Ω → Bool)
    (rows : Finset I) (columns : Finset X) (row : I → X → Bool)
    (limit : ℕ) (ω : Ω) (good : ω ∉ sampleHittingFailure raw rows columns row limit) :
    () ∉ sampleHittingFailure (fun i (_ : Unit) ↦ raw i ω) rows columns row limit := by
  intro failure
  unfold sampleHittingFailure at failure
  obtain ⟨pair, inside, failed⟩ := Set.mem_iUnion₂.mp failure
  apply good
  apply Set.mem_iUnion₂.mpr
  refine ⟨pair, inside, ?_⟩
  by_cases large : limit < (separatingRows rows row pair.1 pair.2).card
  · rw [ite_eq_left large] at failed ⊢
    simpa only [missRows, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] using failed
  · rw [ite_eq_right large] at failed
    exact failed.elim

@[expose] public def RoundConversionOrdersFit {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (row : Fin m → Fin n → Bool) (last limit : ℕ) : Prop :=
  ∀ step : RoundConversion, step.inRound last → ∃ order : Fin n ≃ Fin n,
    ∀ view : RoundPathView, view = step.views.1 ∨ view = step.views.2 →
      Respects (viewSample tag draw view) (fun i x ↦ row i (order x)) ∧
      ∀ fragments : Fin m → List (ℕ × ℕ),
        (∀ i ∈ viewRows tag view, ∀ run ∈ fragments i, run.1 < run.2 ∧ run.2 ≤ n) →
        (∀ i ∈ viewRows tag view, (fragments i).Pairwise (fun a b ↦ a.2 ≤ b.1)) →
        (∀ i ∈ viewRows tag view, ∀ x : Fin n, row i (order x) = true ↔
          ∃ run ∈ fragments i, run.1 ≤ x.val ∧ x.val < run.2) →
        (∑ i ∈ viewRows tag view, (coalesceRuns (fragments i)).length) ≤
          roundViewRunBudget tag draw view n limit

public theorem unitThreshold_roundConversionOrdersFit_of_good {m n : ℕ} {Ω : Type*}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (raw : Fin m → Ω → Bool)
    (last limit : ℕ) (ω : Ω)
    (good : ω ∉ scheduledHittingFailure (roundViews last) (fun _ ↦ raw) (viewRows tag)
      (fun _ ↦ Finset.univ)
      (fun _ i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)
      (fun _ ↦ limit)) :
    RoundConversionOrdersFit tag (fun i ↦ raw i ω)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) last limit := by
  let row := fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x
  let draw := fun i ↦ raw i ω
  intro step valid
  obtain ⟨order, left, right⟩ := roundConversion_sharedOrder tag draw row step
  obtain ⟨leftMem, rightMem⟩ := roundConversion_views_mem step valid
  refine ⟨order, fun view endpoint ↦ ?_⟩
  have grouped : Respects (viewSample tag draw view) (fun i x ↦ row i (order x)) := by
    rcases endpoint with rfl | rfl
    · exact left
    · exact right
  have mem : view ∈ roundViews last := by
    rcases endpoint with rfl | rfl
    · exact leftMem
    · exact rightMem
  have goodView := snapshot_not_hittingFailure raw (viewRows tag view) Finset.univ row limit ω
    (hitting_of_not_scheduledFailure good mem)
  exact ⟨grouped, fun fragments bounds ordered denotes ↦
    unitThreshold_view_coalescedLength_le point kind r tag center draw view order limit fragments
      grouped goodView bounds ordered denotes⟩

public theorem measure_unitThreshold_roundConversionOrders_bad_le {m n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω}
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (tag : Fin m → RoundRowFamily) (center : Fin m → Fin n) (raw : Fin m → Ω → Bool)
    (last limit : ℕ) (p loss : ℝ) (nPos : 0 < n) (pNonneg : 0 ≤ p)
    (independent : iIndepFun raw μ)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p))
    (threshold : Real.log (4 * last + 3 : ℕ) + 2 * Real.log n + loss ≤ (limit + 1 : ℕ) * p) :
    μ {ω | ¬RoundConversionOrdersFit tag (fun i ↦ raw i ω)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x) last limit} ≤
      ENNReal.ofReal (Real.exp (-loss)) := by
  apply le_trans (measure_mono ?_) (measure_roundHittingFailure_exp tag raw
    (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)
    last limit p loss nPos pNonneg independent miss threshold)
  intro ω failed
  by_contra good
  exact failed (unitThreshold_roundConversionOrdersFit_of_good point kind r tag center raw last limit ω good)

#print axioms total_runStarts_le
#print axioms unitThreshold_view_runStarts_le
#print axioms canonicalRuns_length_eq_runStarts
#print axioms coalesceRuns_length_eq_runStarts
#print axioms unitThreshold_view_coalescedLength_le
#print axioms roundViewRunBudget_le
#print axioms unitThreshold_roundConversionOrdersFit_of_good
#print axioms measure_unitThreshold_roundConversionOrders_bad_le

end BaselineAudit
