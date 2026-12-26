module

public import Imp10TopLevelAudit
public import Imp03ConversionAudit
public import Section74RoundBudgetAudit
public import Section74ContextAudit
public import Static74Audit
public import Global74RoundCostAudit
public import TypedVCAudit
public import Ldd74LogicAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section Runs

variable {X : Type*}

public theorem runsFrom_congr {p q : X → Bool} : ∀ (prev : Bool) (l : List X),
    (∀ x ∈ l, p x = q x) → runsFrom p prev l = runsFrom q prev l
  | _, [], _ => rfl
  | prev, a :: l, h => by
    have ha : p a = q a := h a List.mem_cons_self
    simp only [runsFrom, ha]
    rw [runsFrom_congr (q a) l (fun x hx => h x (List.mem_cons_of_mem a hx))]

public theorem runsFrom_true_le (p : X → Bool) (l : List X) :
    runsFrom p true l ≤ runsFrom p false l := by
  cases l with
  | nil => simp [runsFrom]
  | cons a l =>
    simp only [runsFrom]
    by_cases h : p a = true <;> simp [h]

public theorem runsFrom_false_le (p : X → Bool) (l : List X) :
    runsFrom p false l ≤ runsFrom p true l + 1 := by
  cases l with
  | nil => simp [runsFrom]
  | cons a l =>
    simp only [runsFrom]
    by_cases h : p a = true <;> simp [h] <;> omega

public theorem runsFrom_filter_le (p Y : X → Bool) : ∀ (prev : Bool) (l : List X),
    runsFrom p prev (l.filter Y) ≤ runsFrom p prev l
  | _, [] => by simp [runsFrom]
  | prev, a :: l => by
    have h1 := runsFrom_filter_le p Y prev l
    have h2 := runsFrom_filter_le p Y (p a) l
    have h3 := runsFrom_true_le p l
    have h4 := runsFrom_false_le p l
    by_cases hY : Y a = true
    · rw [List.filter_cons_of_pos hY]
      simp only [runsFrom]
      omega
    · rw [List.filter_cons_of_neg hY]
      simp only [runsFrom]
      rcases Bool.eq_false_or_eq_true (p a) with hpa | hpa <;> rw [hpa] <;> cases prev <;>
        simp <;> omega

public theorem rowRuns_filter_le (p Y : X → Bool) (l : List X) :
    rowRuns p (l.filter Y) ≤ rowRuns p l :=
  runsFrom_filter_le p Y false l

public theorem rowRuns_clip_filter (p Y : X → Bool) (l : List X) :
    rowRuns (fun x => p x && Y x) (l.filter Y) = rowRuns p (l.filter Y) := by
  unfold rowRuns
  refine runsFrom_congr false _ fun x hx => ?_
  have hY : Y x = true := (List.mem_filter.mp hx).2
  simp [hY]

public theorem sum_piece_localRuns_le {ι I : Type*} [DecidableEq I] (pieces : Finset ι)
    (rowsOf : ι → Finset I) (rows : Finset I) (membership : I → X → Bool) (dom : ι → X → Bool)
    (π : List X) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) :
    ∑ P ∈ pieces, ∑ i ∈ rowsOf P, rowRuns (fun x => membership i x && dom P x) (π.filter (dom P))
      ≤ totalRuns rows membership π := by
  calc
    _ = ∑ P ∈ pieces, ∑ i ∈ rowsOf P, rowRuns (membership i) (π.filter (dom P)) := by
      refine sum_congr rfl fun P _ => sum_congr rfl fun i _ => ?_
      exact rowRuns_clip_filter _ _ _
    _ ≤ ∑ P ∈ pieces, ∑ i ∈ rowsOf P, rowRuns (membership i) π :=
      sum_le_sum fun P _ => sum_le_sum fun i _ => rowRuns_filter_le _ _ _
    _ = ∑ i ∈ pieces.biUnion rowsOf, rowRuns (membership i) π := (sum_biUnion hdisj).symm
    _ ≤ ∑ i ∈ rows, rowRuns (membership i) π :=
      sum_le_sum_of_subset (biUnion_subset.mpr hsub)
    _ = totalRuns rows membership π := rfl

public theorem runsFrom_le_add_diff (p q : X → Bool) : ∀ (a b : Bool) (l : List X),
    runsFrom p a l ≤ runsFrom q b l + (l.filter (fun x => p x ≠ q x)).length +
      (if a = false ∧ b = true then 1 else 0)
  | a, b, [] => by simp [runsFrom]
  | a, b, x :: l => by
    have ih := runsFrom_le_add_diff p q (p x) (q x) l
    rcases Bool.eq_false_or_eq_true (p x) with hp | hp <;>
    rcases Bool.eq_false_or_eq_true (q x) with hq | hq <;>
    cases a <;> cases b <;> simp [runsFrom, List.filter_cons, hp, hq] at ih ⊢ <;> omega

public theorem rowRuns_le_add_diff (p q : X → Bool) (l : List X) :
    rowRuns p l ≤ rowRuns q l + (l.filter (fun x => p x ≠ q x)).length := by
  have h := runsFrom_le_add_diff p q false false l
  simpa [rowRuns] using h

public theorem totalRuns_le_add_diff {I : Type*} (rows : Finset I) (old new : I → X → Bool)
    (l : List X) :
    totalRuns rows old l ≤
      totalRuns rows new l + ∑ i ∈ rows, (l.filter (fun x => old i x ≠ new i x)).length := by
  unfold totalRuns
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => rowRuns_le_add_diff _ _ _

end Runs

section Pieces

public theorem staticPieceRows_disjoint {n m : ℕ} (L : StaticData74 n) (center : Fin m → Fin n)
    (rows : Finset (Fin m)) :
    ((univ : Finset (Fin L.count)) : Set (Fin L.count)).PairwiseDisjoint
      (fun p => rows.filter (fun i => L.pieceOf (center i) = p)) := by
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i ha hb
  exact hab ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

public theorem carvePieceRows_disjoint {n m : ℕ} {G : SimpleGraph (Fin n)} {C : Carve74 n}
    {Δ ℓ : ℕ} (h : C.Valid G Δ ℓ) (center : Fin m → Fin n) (rows : Finset (Fin m)) :
    ((univ : Finset (Fin C.k)) : Set (Fin C.k)).PairwiseDisjoint
      (fun P => rows.filter (fun i => center i ∈ C.piece G P)) := by
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i ha hb
  exact hab (Carve74.mem_piece_unique h (mem_filter.mp ha).2 (mem_filter.mp hb).2)

end Pieces

section Exceptions

variable {I X : Type*} [DecidableEq I] [DecidableEq X]

@[expose] public def pieceExc (rowsP : Finset I) (membership : I → X → Bool) (pr : X → X)
    (dom : Finset X) : ℕ :=
  ∑ i ∈ rowsP, (dom.filter (fun x => membership i x ≠ membership i (pr x))).card

public theorem pieceExc_eq_sum (rowsP : Finset I) (membership : I → X → Bool) (pr : X → X)
    (dom : Finset X) :
    pieceExc rowsP membership pr dom = ∑ x ∈ dom, crossDist rowsP membership x (pr x) := by
  unfold pieceExc
  simp_rw [crossDist_eq_sum, Finset.card_filter]
  exact Finset.sum_comm

public theorem sum_pieceExc_le {ι : Type*} (pieces : Finset ι) (rowsOf : ι → Finset I)
    (rows : Finset I) (membership : I → X → Bool) (pr : X → X) (dom : ι → Finset X)
    (V : Finset X) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) (hdom : ∀ P ∈ pieces, dom P ⊆ V) :
    ∑ P ∈ pieces, pieceExc (rowsOf P) membership pr (dom P) ≤
      ∑ x ∈ V, crossDist rows membership x (pr x) := by
  calc
    _ = ∑ P ∈ pieces, ∑ x ∈ dom P, crossDist (rowsOf P) membership x (pr x) :=
      sum_congr rfl fun P _ => pieceExc_eq_sum _ _ _ _
    _ ≤ ∑ P ∈ pieces, ∑ x ∈ V, crossDist (rowsOf P) membership x (pr x) :=
      sum_le_sum fun P hP => sum_le_sum_of_subset (hdom P hP)
    _ = ∑ x ∈ V, ∑ P ∈ pieces, crossDist (rowsOf P) membership x (pr x) := Finset.sum_comm
    _ ≤ ∑ x ∈ V, crossDist rows membership x (pr x) := by
      refine sum_le_sum fun x _ => ?_
      simp_rw [crossDist_eq_sum]
      rw [← sum_biUnion hdisj]
      exact sum_le_sum_of_subset (biUnion_subset.mpr hsub)

public theorem sum_crossDist_rep_le (draw : I → Bool) (rows : Finset I) (V : Finset X)
    (membership : I → X → Bool) (pr : X → X) (hmem : ∀ x ∈ V, pr x ∈ V)
    (hcls : ∀ x ∈ V, ∀ i ∈ separatingRows rows membership x (pr x), draw i = false) :
    ∑ x ∈ V, crossDist rows membership x (pr x) ≤
      V.card * maxClassCrossing draw rows V membership := by
  have each : ∀ x ∈ V, crossDist rows membership x (pr x) ≤
      maxClassCrossing draw rows V membership := by
    intro x hx
    unfold crossDist maxClassCrossing
    have hm : (x, pr x) ∈ (V ×ˢ V).filter (fun pair ↦
        ∀ i ∈ separatingRows rows membership pair.1 pair.2, draw i = false) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hx, hmem x hx⟩, hcls x hx⟩
    exact Finset.le_sup (f := fun pair => (separatingRows rows membership pair.1 pair.2).card) hm
  simpa [smul_eq_mul] using Finset.sum_le_card_nsmul V _ _ each

@[expose] public def famKey (rows : Finset I) (membership : I → X → Bool) (b : I → Bool)
    (x : X) : Finset I :=
  (rows.filter (fun i => b i = true)).filter (fun i => membership i x = true)

@[expose] public def famRep {K : Type*} [DecidableEq K] (ch : OrderChoices X) (κ : X → K)
    (V : Finset X) (x : X) : X :=
  ch.pick (V.filter (fun y => κ y = κ x))

public theorem famRep_spec {K : Type*} [DecidableEq K] (ch : OrderChoices X) (κ : X → K)
    {V : Finset X} {x : X} (hx : x ∈ V) : famRep ch κ V x ∈ V ∧ κ (famRep ch κ V x) = κ x := by
  have hne : (V.filter (fun y => κ y = κ x)).Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  exact mem_filter.mp (ch.pick_mem _ hne)

public theorem famKey_eq_sep (rows : Finset I) (membership : I → X → Bool) (b : I → Bool)
    {x y : X} (h : famKey rows membership b x = famKey rows membership b y) :
    ∀ i ∈ separatingRows rows membership x y, b i = false := by
  intro i hi
  obtain ⟨hir, hne⟩ := mem_filter.mp hi
  by_contra hb
  have hb' : b i = true := by simpa using hb
  have key : i ∈ famKey rows membership b x ↔ i ∈ famKey rows membership b y := by rw [h]
  simp only [famKey, mem_filter, hir, hb', true_and] at key
  rcases Bool.eq_false_or_eq_true (membership i x) with hx | hx <;>
    rcases Bool.eq_false_or_eq_true (membership i y) with hy | hy <;> simp_all

public theorem sum_pieceExc_famRep_le {ι : Type*} (ch : OrderChoices X) (rows : Finset I)
    (membership : I → X → Bool) (b : I → Bool) (V : Finset X) (pieces : Finset ι)
    (rowsOf : ι → Finset I) (dom : ι → Finset X) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) (hdom : ∀ P ∈ pieces, dom P ⊆ V) :
    ∑ P ∈ pieces, pieceExc (rowsOf P) membership (famRep ch (famKey rows membership b) V) (dom P)
      ≤ V.card * maxClassCrossing b rows V membership := by
  refine (sum_pieceExc_le pieces rowsOf rows membership _ dom V hsub hdisj hdom).trans ?_
  refine sum_crossDist_rep_le b rows V membership _ (fun x hx => (famRep_spec ch _ hx).1) ?_
  intro x hx
  exact famKey_eq_sep rows membership b (famRep_spec ch _ hx).2.symm

public theorem card_image_famRep_le (ch : OrderChoices X) (rows : Finset I)
    (membership : I → X → Bool) (b : I → Bool) (V : Finset X) :
    (V.image (famRep ch (famKey rows membership b) V)).card ≤
      (dualTraces V (rows.filter (fun i => b i = true)) membership).card := by
  have himg : V.image (famRep ch (famKey rows membership b) V) =
      (V.image (famKey rows membership b)).image
        (fun k => ch.pick (V.filter (fun y => famKey rows membership b y = k))) := by
    rw [image_image]
    rfl
  rw [himg]
  exact card_image_le

@[expose] public def maskRow (R : Finset X) (membership : I → X → Bool) (i : I) (x : X) : Bool :=
  decide (x ∈ R) && membership i x

public theorem maxClassCrossing_universal (draw : I → Bool) (rows : Finset I) (V : Finset X)
    (membership : I → X → Bool) (huniv : ∀ i ∈ rows, ∀ x, membership i x = true) :
    maxClassCrossing draw rows V membership = 0 := by
  unfold maxClassCrossing
  refine Nat.le_zero.mp (Finset.sup_le fun pair _ => ?_)
  rw [Nat.le_zero, card_eq_zero]
  unfold separatingRows
  rw [filter_eq_empty_iff]
  intro i hi
  simp [huniv i hi]

public theorem masked_fullDomain_exceptions (rows : Finset I) (V R : Finset X) (hR : R ⊆ V)
    (membership : I → X → Bool) (pr : X → X) (huniv : ∀ i ∈ rows, ∀ x, membership i x = true) :
    ∑ i ∈ rows, (V.filter (fun x => maskRow R membership i x ≠ membership i (pr x))).card =
      rows.card * (V.card - R.card) := by
  have each : ∀ i ∈ rows,
      (V.filter (fun x => maskRow R membership i x ≠ membership i (pr x))).card =
        V.card - R.card := by
    intro i hi
    have hset : V.filter (fun x => maskRow R membership i x ≠ membership i (pr x)) = V \ R := by
      ext x
      simp [maskRow, huniv i hi]
    rw [hset, card_sdiff_of_subset hR]
  rw [sum_congr rfl each, sum_const, smul_eq_mul]

public theorem masked_exceptions_exceed (draw : I → Bool) (rows : Finset I) (V R : Finset X)
    (hR : R ⊆ V) (hlt : R.card < V.card) (hrows : rows.Nonempty) (membership : I → X → Bool)
    (pr : X → X) (huniv : ∀ i ∈ rows, ∀ x, membership i x = true) :
    V.card * maxClassCrossing draw rows V membership <
      ∑ i ∈ rows, (V.filter (fun x => maskRow R membership i x ≠ membership i (pr x))).card := by
  rw [maxClassCrossing_universal draw rows V membership huniv,
    masked_fullDomain_exceptions rows V R hR membership pr huniv, Nat.mul_zero]
  exact Nat.mul_pos (card_pos.mpr hrows) (by omega)

public theorem card_excPos_eq (σ : ℕ → X) (N : ℕ) (dom : Finset X) (pr : X → X) (S : Finset X)
    (hinj : Set.InjOn σ (Set.Iio N)) (himg : (range N).image σ = dom) :
    (excPos σ N pr S).card = (dom.filter (IsExc pr S)).card := by
  unfold excPos posSet
  rw [← himg, filter_image, card_image_of_injOn]
  intro a ha b hb hab
  exact hinj (by simpa using (mem_range.mp (mem_filter.mp ha).1))
    (by simpa using (mem_range.mp (mem_filter.mp hb).1)) hab

public theorem isExc_row_iff (membership : X → Bool) (V : Finset X) (pr : X → X) {x : X}
    (hx : pr x ∈ V) (hx' : x ∈ V) :
    IsExc pr (V.filter (fun y => membership y = true)) x ↔ membership x ≠ membership (pr x) := by
  unfold IsExc
  simp only [mem_filter, hx, hx', true_and]
  rcases Bool.eq_false_or_eq_true (membership x) with h | h <;>
    rcases Bool.eq_false_or_eq_true (membership (pr x)) with h' | h' <;> simp [h, h']

end Exceptions

section Expectation

variable {m n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_ofDraw11 {raw : Fin m → Ω → Bool} (meas : ∀ i, Measurable (raw i))
    (F : (Fin m → Bool) → ℝ≥0∞) : Measurable fun ω ↦ F (fun i ↦ raw i ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

private theorem measure_hit_eq11 {b : Ω → Bool} (meas : Measurable b) {p : ℝ} (pLe : p ≤ 1)
    (miss : μ (b ⁻¹' {false}) = ENNReal.ofReal (1 - p)) :
    μ (b ⁻¹' {true}) = ENNReal.ofReal p := by
  have compl : b ⁻¹' {true} = (b ⁻¹' {false})ᶜ := by
    ext ω
    simp
  rw [compl, prob_compl_eq_one_sub (meas (measurableSet_singleton false)), miss,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - p)]
  congr 1
  ring

private theorem iIndepSet_hit11 {raw : Fin m → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ i, Measurable (raw i)) :
    iIndepSet (fun i ↦ raw i ⁻¹' {true}) μ := by
  rw [iIndepSet_iff_meas_biInter fun i ↦ meas i (measurableSet_singleton true)]
  intro S
  exact independent.measure_inter_preimage_eq_mul S
    (sets := fun _ ↦ {true}) fun _ _ ↦ measurableSet_singleton true

private theorem card_sampled_eq_eventCount (F : Finset (Fin m)) (raw : Fin m → Ω → Bool) (ω : Ω) :
    (F.filter (fun i => raw i ω = true)).card = eventCount F (fun i ↦ raw i ⁻¹' {true}) ω := by
  rw [Finset.card_filter]
  unfold eventCount
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : raw i ω = true <;> simp [h]

private theorem rho_div_facts {ρ : ℝ} (ρPos : 0 < ρ) (ρLe : ρ ≤ n) :
    0 < ρ / n ∧ ρ / n ≤ 1 := by
  have hn : (0 : ℝ) < n := lt_of_lt_of_le ρPos ρLe
  exact ⟨div_pos ρPos hn, (div_le_one hn).mpr ρLe⟩

public theorem lintegral_sum_pieceExc_le {ι : Type*} (ch : OrderChoices (Fin n))
    (F : Finset (Fin m)) (row : Fin m → Fin n → Bool) {raw : Fin m → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i)) (ρ : ℝ) (ρPos : 0 < ρ)
    (ρLe : ρ ≤ n) (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (pieces : Finset ι) (rowsOf : ι → Finset (Fin m)) (dom : ι → Finset (Fin n))
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ F) (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) :
    ∫⁻ ω, (∑ P ∈ pieces, pieceExc (rowsOf P) row
        (famRep ch (famKey F row (fun i => raw i ω)) univ) (dom P) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (n * ((n / ρ) * (2 * Real.log n + 1) + 1)) := by
  obtain ⟨pPos, pLe⟩ := rho_div_facts ρPos ρLe
  have hn : (0 : ℝ) < n := lt_of_lt_of_le ρPos ρLe
  set W : Ω → ℕ := fun ω => maxClassCrossing (fun i => raw i ω) F univ row
  have pointwise : ∀ ω, (∑ P ∈ pieces, pieceExc (rowsOf P) row
      (famRep ch (famKey F row (fun i => raw i ω)) univ) (dom P) : ℝ≥0∞) ≤ n * (W ω : ℝ≥0∞) := by
    intro ω
    have h := sum_pieceExc_famRep_le ch F row (fun i => raw i ω) univ pieces rowsOf dom hsub hdisj
      (fun _ _ => subset_univ _)
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have measW : Measurable fun ω ↦ (W ω : ℝ≥0∞) :=
    measurable_ofDraw11 meas fun d ↦ (maxClassCrossing d F univ row : ℝ≥0∞)
  have hW := lintegral_maxClassCrossing_le independent meas F (univ : Finset (Fin n)) row n
    (by simp) (ρ / n) pPos pLe (fun i _ => le_of_eq (miss i))
  calc
    _ ≤ ∫⁻ ω, n * (W ω : ℝ≥0∞) ∂μ := lintegral_mono pointwise
    _ = n * ∫⁻ ω, (W ω : ℝ≥0∞) ∂μ := lintegral_const_mul _ measW
    _ ≤ n * ENNReal.ofReal ((2 * Real.log n + 1) / (ρ / n) + 1) := by gcongr
    _ = _ := by
      rw [show (2 * Real.log n + 1) / (ρ / n) = (n / ρ) * (2 * Real.log n + 1) by
          field_simp,
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

private theorem lintegral_sampled_pow_le (F : Finset (Fin m)) (famCard : F.card ≤ n)
    {raw : Fin m → Ω → Bool} (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (d : ℕ) :
    ∫⁻ ω, (((F.filter (fun i => raw i ω = true)).card : ℝ≥0∞) + 1) ^ d ∂μ ≤
      (ENNReal.ofReal ρ + d) ^ d := by
  obtain ⟨_, pLe⟩ := rho_div_facts (n := n) ρPos ρLe
  have hn : (0 : ℝ) < n := lt_of_lt_of_le ρPos ρLe
  set A : Fin m → Set Ω := fun i ↦ raw i ⁻¹' {true}
  have measA (i : Fin m) : MeasurableSet (A i) := meas i (measurableSet_singleton true)
  have mean : ∑ i ∈ F, μ (A i) ≤ ENNReal.ofReal ρ := by
    calc
      ∑ i ∈ F, μ (A i) = F.card * ENNReal.ofReal (ρ / n) := by
        rw [Finset.sum_congr rfl fun i _ ↦ measure_hit_eq11 (meas i) pLe (miss i)]
        simp
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (ρ / n) := by gcongr
      _ = ENNReal.ofReal ρ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        congr 1
        field_simp
  simp_rw [card_sampled_eq_eventCount F raw]
  refine (lintegral_eventCount_add_pow_le measA (iIndepSet_hit11 independent meas) d 1).trans ?_
  calc
    _ ≤ ∏ _a ∈ range d, (ENNReal.ofReal ρ + d) := by
      refine Finset.prod_le_prod' fun a ha => ?_
      have ha' : (a : ℝ≥0∞) + 1 ≤ d := by exact_mod_cast (mem_range.mp ha)
      calc
        _ = ∑ i ∈ F, μ (A i) + ((a : ℝ≥0∞) + 1) := by ring
        _ ≤ _ := add_le_add mean ha'
    _ = _ := by rw [prod_const, card_range]

public theorem lintegral_card_famRep_le (ch : OrderChoices (Fin n)) (F : Finset (Fin m))
    (famCard : F.card ≤ n) (row : Fin m → Fin n → Bool) (c d : ℕ)
    (hT : ∀ R ⊆ F, (dualTraces univ R row).card ≤ c * (R.card + 1) ^ d)
    {raw : Fin m → Ω → Bool} (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) :
    ∫⁻ ω, ((univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card : ℝ≥0∞) ∂μ ≤
      c * (ENNReal.ofReal ρ + d) ^ d := by
  have pointwise : ∀ ω, ((univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card
      : ℝ≥0∞) ≤ c * (((F.filter (fun i => raw i ω = true)).card : ℝ≥0∞) + 1) ^ d := by
    intro ω
    have h := (card_image_famRep_le ch F row (fun i => raw i ω) univ).trans
      (hT _ (filter_subset _ _))
    exact_mod_cast h
  have measZ : Measurable fun ω ↦
      (((F.filter (fun i => raw i ω = true)).card : ℝ≥0∞) + 1) ^ d :=
    measurable_ofDraw11 meas fun b ↦ (((F.filter (fun i => b i = true)).card : ℝ≥0∞) + 1) ^ d
  calc
    _ ≤ ∫⁻ ω, c * (((F.filter (fun i => raw i ω = true)).card : ℝ≥0∞) + 1) ^ d ∂μ :=
      lintegral_mono pointwise
    _ = c * ∫⁻ ω, (((F.filter (fun i => raw i ω = true)).card : ℝ≥0∞) + 1) ^ d ∂μ :=
      lintegral_const_mul _ measZ
    _ ≤ _ := by
      gcongr
      exact lintegral_sampled_pow_le F famCard independent meas ρ ρPos ρLe miss d

public theorem lintegral_sum_rows_mul_card_famRep_le {ι : Type*} (ch : OrderChoices (Fin n))
    (F : Finset (Fin m)) (famCard : F.card ≤ n) (row : Fin m → Fin n → Bool) (c d : ℕ)
    (hT : ∀ R ⊆ F, (dualTraces univ R row).card ≤ c * (R.card + 1) ^ d)
    {raw : Fin m → Ω → Bool} (independent : iIndepFun raw μ) (meas : ∀ i, Measurable (raw i))
    (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ i, μ (raw i ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (pieces : Finset ι) (rowsOf : ι → Finset (Fin m)) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ F)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) :
    ∫⁻ ω, (∑ P ∈ pieces, (rowsOf P).card *
        (univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card : ℝ≥0∞) ∂μ ≤
      n * (c * (ENNReal.ofReal ρ + d) ^ d) := by
  have total : ∑ P ∈ pieces, (rowsOf P).card ≤ n := by
    rw [← card_biUnion hdisj]
    exact (card_le_card (biUnion_subset.mpr hsub)).trans famCard
  have pointwise : ∀ ω, (∑ P ∈ pieces, (rowsOf P).card *
      (univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card : ℝ≥0∞) ≤
      n * ((univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card : ℝ≥0∞) := by
    intro ω
    rw [← sum_mul]
    gcongr
    exact_mod_cast total
  have measQ : Measurable fun ω ↦
      ((univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card : ℝ≥0∞) :=
    measurable_ofDraw11 meas fun b ↦ ((univ.image (famRep ch (famKey F row b) univ)).card : ℝ≥0∞)
  calc
    _ ≤ ∫⁻ ω, n * ((univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card
        : ℝ≥0∞) ∂μ := lintegral_mono pointwise
    _ = n * ∫⁻ ω, ((univ.image (famRep ch (famKey F row (fun i => raw i ω)) univ)).card
        : ℝ≥0∞) ∂μ := lintegral_const_mul _ measQ
    _ ≤ _ := by
      gcongr
      exact lintegral_card_famRep_le ch F famCard row c d hT independent meas ρ ρPos ρLe miss

end Expectation

section Round

variable {n : ℕ}

@[expose] public def famRows (σ n : ℕ) (f : RoundRowFamily) : Finset (Fin ((2 * σ + 1) * n)) :=
  univ.filter (fun i => roundTag σ n i = f)

public theorem famRows_dualTraces_le (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (f : RoundRowFamily) :
    ∀ R ⊆ famRows σ n f, (dualTraces univ R (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r
      (roundTag σ n i) (roundCenter σ n i) x)).card ≤ 5 * (R.card + 1) ^ 4 := by
  intro R hR
  set target := roundBallBit (thresholdGraph point 1) kind r f
  have same : ∀ i ∈ R, ∀ x, roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
      (roundCenter σ n i) x = target (roundCenter σ n i) x := by
    intro i hi x
    rw [(mem_filter.mp (hR hi)).2]
  have bound := unitThreshold_roundBallBit_dualTraceBound point kind r univ f
  let decode (trace : Finset (Fin n)) := R.filter fun i ↦ roundCenter σ n i ∈ trace
  have included : dualTraces univ R (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r
      (roundTag σ n i) (roundCenter σ n i) x) ⊆
      (dualTraces univ (R.image (roundCenter σ n)) target).image decode := by
    intro trace measured
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp measured
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    ext i
    simp only [decode, Finset.mem_filter]
    constructor
    · rintro ⟨hi, _, bit⟩
      exact ⟨hi, (same i hi x).trans bit⟩
    · rintro ⟨hi, bit⟩
      exact ⟨hi, Finset.mem_image_of_mem _ hi, (same i hi x).symm.trans bit⟩
  calc
    _ ≤ ((dualTraces univ (R.image (roundCenter σ n)) target).image decode).card :=
      Finset.card_le_card included
    _ ≤ (dualTraces univ (R.image (roundCenter σ n)) target).card := Finset.card_image_le
    _ ≤ _ := (bound _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ Finset.card_image_le) _))

public theorem globalRound_expectedRepresentationBudget {rounds σ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (f : RoundRowFamily)
    (ch : OrderChoices (Fin n)) (L : StaticData74 n) (dom : Fin L.count → Finset (Fin n)) :
    let row := fun (i : Fin ((2 * σ + 1) * n)) x ↦
      roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i) (roundCenter σ n i) x
    let draw := fun ω (i : Fin ((2 * σ + 1) * n)) ↦ raw (roundTableIndex j i) ω
    let rowsOf := fun p : Fin L.count ↦
      (famRows σ n f).filter (fun i => L.pieceOf (roundCenter σ n i) = p)
    let pr := fun ω ↦ famRep ch (famKey (famRows σ n f) row (draw ω)) univ
    let q := fun ω ↦ (univ.image (pr ω)).card
    (∀ ω, ∑ p, pieceExc (rowsOf p) row (pr ω) (dom p) ≤
        n * maxClassCrossing (draw ω) (famRows σ n f) univ row) ∧
    (∀ ω, q ω ≤ 5 * (((famRows σ n f).filter (fun i => draw ω i = true)).card + 1) ^ 4) ∧
    ∫⁻ ω, (∑ p, pieceExc (rowsOf p) row (pr ω) (dom p) : ℝ≥0∞) ∂μ ≤
        ENNReal.ofReal (n * ((n / ρ) * (2 * Real.log n + 1) + 1)) ∧
    ∫⁻ ω, (q ω : ℝ≥0∞) ∂μ ≤ 5 * (ENNReal.ofReal ρ + 4) ^ 4 ∧
    ∫⁻ ω, (∑ p, (rowsOf p).card * q ω : ℝ≥0∞) ∂μ ≤ n * (5 * (ENNReal.ofReal ρ + 4) ^ 4) := by
  intro row draw rowsOf pr q
  have indep : iIndepFun (fun i ↦ raw (roundTableIndex j i)) μ :=
    iIndepFun_reindex independent (roundTableIndex_injective j)
  have measj : ∀ i, Measurable (raw (roundTableIndex j i)) := fun i ↦ meas _
  have missj : ∀ i, μ (raw (roundTableIndex j i) ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n) :=
    fun i ↦ miss _
  have famCard : (famRows σ n f).card ≤ n := roundTag_card_le σ n f
  have hsub : ∀ p ∈ (univ : Finset (Fin L.count)), rowsOf p ⊆ famRows σ n f :=
    fun _ _ ↦ filter_subset _ _
  have hdisj := staticPieceRows_disjoint L (roundCenter σ n) (famRows σ n f)
  have hT := famRows_dualTraces_le point kind r σ f
  refine ⟨fun ω ↦ ?_, fun ω ↦ ?_, ?_, ?_, ?_⟩
  · have h := sum_pieceExc_famRep_le ch (famRows σ n f) row (draw ω) univ univ rowsOf dom hsub
      hdisj (fun _ _ ↦ subset_univ _)
    simpa [card_univ, Fintype.card_fin] using h
  · exact (card_image_famRep_le ch _ row (draw ω) univ).trans (hT _ (filter_subset _ _))
  · exact lintegral_sum_pieceExc_le ch (famRows σ n f) row indep measj ρ ρPos ρLe missj univ
      rowsOf dom hsub hdisj
  · exact_mod_cast lintegral_card_famRep_le ch (famRows σ n f) famCard row 5 4 hT indep measj ρ
      ρPos ρLe missj
  · exact_mod_cast lintegral_sum_rows_mul_card_famRep_le ch (famRows σ n f) famCard row 5 4 hT
      indep measj ρ ρPos ρLe missj univ rowsOf hsub hdisj

public theorem cumulative_one_eq_typed_one {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (s : V) :
    roundBallRow G kind r (.cumulative 1) s = roundBallRow G kind r (.typed 1) s := by
  rw [roundBallRow_cumulative_succ, roundBallRow_cumulative_zero, Set.empty_union]

public theorem auxiliary_pointwise_union {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (k : ℕ) (s : V) :
    roundBallRow G kind r (.cumulative (k + 1)) s =
      roundBallRow G kind r (.cumulative k) s ∪ roundBallRow G kind r (.typed (k + 1)) s :=
  roundBallRow_cumulative_succ G kind r k s

end Round

#print axioms runsFrom_filter_le
#print axioms sum_piece_localRuns_le
#print axioms runsFrom_le_add_diff
#print axioms totalRuns_le_add_diff
#print axioms staticPieceRows_disjoint
#print axioms carvePieceRows_disjoint
#print axioms sum_pieceExc_le
#print axioms sum_pieceExc_famRep_le
#print axioms card_image_famRep_le
#print axioms masked_fullDomain_exceptions
#print axioms masked_exceptions_exceed
#print axioms card_excPos_eq
#print axioms isExc_row_iff
#print axioms lintegral_sum_pieceExc_le
#print axioms lintegral_card_famRep_le
#print axioms lintegral_sum_rows_mul_card_famRep_le
#print axioms famRows_dualTraces_le
#print axioms globalRound_expectedRepresentationBudget
#print axioms cumulative_one_eq_typed_one

end ImproveAudit
