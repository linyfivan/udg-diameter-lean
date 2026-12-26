module

public import Imp11ViewStepAudit
public import Imp12SemanticAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section PieceCounts

variable {n : ℕ}

public theorem card_mul_le_of_large (L : StaticData74 n) (pieces : Finset (Fin L.count)) (A : ℕ)
    (hlarge : ∀ p ∈ pieces, L.Large A p) : pieces.card * A ≤ n := by
  have hdisj : (pieces : Set (Fin L.count)).PairwiseDisjoint L.piece := by
    intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x ha hb
    exact hab ((L.mem_piece.mp ha).symm.trans (L.mem_piece.mp hb))
  calc pieces.card * A = ∑ _p ∈ pieces, A := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ p ∈ pieces, (L.piece p).card := sum_le_sum hlarge
    _ = (pieces.biUnion L.piece).card := (card_biUnion hdisj).symm
    _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
    _ = n := by simp

public theorem largePieces74_large (ctx : Section74Context n) (L : StaticData74 n) :
    ∀ p ∈ largePieces74 ctx L, L.Large (ctx.Δ ^ 2) p := by
  intro p hp
  classical
  simp only [largePieces74, Finset.mem_filter] at hp
  exact hp.2.1

public theorem largePieces74_card_mul_le (ctx : Section74Context n) (L : StaticData74 n) :
    (largePieces74 ctx L).card * ctx.Δ ^ 2 ≤ n :=
  card_mul_le_of_large L _ _ (largePieces74_large ctx L)

public theorem largePieces74_card_le_div (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : 0 < ctx.Δ) : (largePieces74 ctx L).card ≤ n / ctx.Δ ^ 2 :=
  (Nat.le_div_iff_mul_le (by positivity)).mpr (largePieces74_card_mul_le ctx L)

public theorem sum_pieceGround74_le (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ p ∈ largePieces74 ctx L, (pieceGround74 ctx L p).card ≤ n * (largePieces74 ctx L).card := by
  calc ∑ p ∈ largePieces74 ctx L, (pieceGround74 ctx L p).card ≤ ∑ _p ∈ largePieces74 ctx L, n :=
        sum_le_sum fun p _ => (card_le_univ _).trans (by simp)
    _ = n * (largePieces74 ctx L).card := by rw [sum_const, smul_eq_mul, mul_comm]

public theorem sum_pieceGround74_mul_le (ctx : Section74Context n) (L : StaticData74 n) :
    (∑ p ∈ largePieces74 ctx L, (pieceGround74 ctx L p).card) * ctx.Δ ^ 2 ≤ n * n := by
  calc (∑ p ∈ largePieces74 ctx L, (pieceGround74 ctx L p).card) * ctx.Δ ^ 2
        ≤ n * (largePieces74 ctx L).card * ctx.Δ ^ 2 :=
          Nat.mul_le_mul_right _ (sum_pieceGround74_le ctx L)
    _ = n * ((largePieces74 ctx L).card * ctx.Δ ^ 2) := by ring
    _ ≤ n * n := Nat.mul_le_mul_left _ (largePieces74_card_mul_le ctx L)

public theorem sum_pieceGround74_le_div (ctx : Section74Context n) (L : StaticData74 n)
    (hΔ : 0 < ctx.Δ) :
    ∑ p ∈ largePieces74 ctx L, (pieceGround74 ctx L p).card ≤ n * (n / ctx.Δ ^ 2) :=
  (sum_pieceGround74_le ctx L).trans (Nat.mul_le_mul_left _ (largePieces74_card_le_div ctx L hΔ))

end PieceCounts

section Amortized

variable {n : ℕ}

public theorem sum_boundaryInsertions_radius_le (ctx : Section74Context n) (s : Fin n) (J : ℕ) :
    ∑ j ∈ range J, (boundaryInsertions ctx.graph (ctx.radius j) s univ).card ≤ n := by
  have hdisj : ((range J : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => boundaryInsertions ctx.graph (ctx.radius j) s univ) := by
    intro a _ b _ hab
    refine boundaryInsertions_disjoint _ _ _ ?_
    intro h
    apply hab
    simp only [Section74Context.radius] at h
    omega
  rw [← card_biUnion hdisj]
  exact (card_le_univ _).trans (by simp)

public theorem sum_layerCountUniv_le (ctx : Section74Context n) (L : StaticData74 n) (J : ℕ) :
    ∑ j ∈ range J, layerCountUniv ctx L j ≤
      n * ∑ p ∈ largePieces74 ctx L, (L.piece p ∩ L.bd).card := by
  unfold layerCountUniv
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [sum_comm, card_eq_sum_ones, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_one]
  exact sum_boundaryInsertions_radius_le ctx s J

public theorem sum_large_boundary_eq (ctx : Section74Context n) (L : StaticData74 n) :
    ∑ p ∈ largePieces74 ctx L, (L.piece p ∩ L.bd).card =
      ((largePieces74 ctx L).biUnion (fun p => L.piece p ∩ L.bd)).card := by
  refine (card_biUnion ?_).symm
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x ha hb
  exact hab ((L.mem_piece.mp (mem_inter.mp ha).1).symm.trans (L.mem_piece.mp (mem_inter.mp hb).1))

public theorem sum_layerCountUniv_le_boundary (ctx : Section74Context n) (L : StaticData74 n)
    (J : ℕ) :
    ∑ j ∈ range J, layerCountUniv ctx L j ≤
        n * ((largePieces74 ctx L).biUnion (fun p => L.piece p ∩ L.bd)).card ∧
      ∑ j ∈ range J, layerCountUniv ctx L j ≤ n * L.bd.card := by
  have h := sum_layerCountUniv_le ctx L J
  rw [sum_large_boundary_eq] at h
  refine ⟨h, h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  exact biUnion_subset.mpr fun p _ => inter_subset_right

end Amortized

section Deterministic

variable {X I : Type*} [DecidableEq X] [DecidableEq I]

@[expose] public def legPieceCost (RP : Finset X) (IP : Finset I) (row : I → X → Bool) (q : ℕ)
    (πs πt : List X) (EP : ℕ) : ℕ :=
  RP.card + IP.card * q +
    ∑ i ∈ IP, rowRuns (fun x => row i x && decide (x ∈ RP)) (πs.filter (fun x => decide (x ∈ RP))) +
    ∑ i ∈ IP, rowRuns (fun x => row i x && decide (x ∈ RP)) (πt.filter (fun x => decide (x ∈ RP))) +
    EP

@[expose] public def step13PieceCost (RP : Finset X) (IP : Finset I) (old : I → X → Bool) (q : ℕ)
    (πs πt : List X) (EP : ℕ) (ins : I → Finset X) : ℕ :=
  legPieceCost RP IP old q πs πt EP + ∑ i ∈ IP, ((ins i).filter (fun x => x ∈ RP)).card

public theorem sum_legPieceCost_le {ι : Type*} (pieces : Finset ι) (dom : ι → Finset X)
    (rowsOf : ι → Finset I) (rows : Finset I) (row : I → X → Bool) (q : ℕ) (πs πt : List X)
    (exc : ι → ℕ) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) :
    ∑ P ∈ pieces, legPieceCost (dom P) (rowsOf P) row q πs πt (exc P) ≤
      (∑ P ∈ pieces, (dom P).card + ∑ P ∈ pieces, (rowsOf P).card * q + ∑ P ∈ pieces, exc P) +
        totalRuns rows row πs + totalRuns rows row πt := by
  have h1 := sum_piece_localRuns_le pieces rowsOf rows row (fun P x => decide (x ∈ dom P)) πs
    hsub hdisj
  have h2 := sum_piece_localRuns_le pieces rowsOf rows row (fun P x => decide (x ∈ dom P)) πt
    hsub hdisj
  beta_reduce at h1 h2
  unfold legPieceCost
  simp only [sum_add_distrib]
  omega

public theorem sum_piece_localRuns_insert_le {ι : Type*} (pieces : Finset ι) (dom : ι → Finset X)
    (rowsOf : ι → Finset I) (rows : Finset I) (old new : I → X → Bool) (ins : I → Finset X)
    (π : List X) (hπ : π.Nodup) (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (hnew : ∀ i ∈ rows, ∀ x, new i x = (old i x || decide (x ∈ ins i))) :
    ∑ P ∈ pieces, ∑ i ∈ rowsOf P,
        rowRuns (fun x => old i x && decide (x ∈ dom P)) (π.filter (fun x => decide (x ∈ dom P)))
      ≤ totalRuns rows new π + ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (ins i).card := by
  have each : ∀ P ∈ pieces, ∀ i ∈ rowsOf P,
      rowRuns (fun x => old i x && decide (x ∈ dom P)) (π.filter (fun x => decide (x ∈ dom P))) ≤
        rowRuns (fun x => new i x && decide (x ∈ dom P))
          (π.filter (fun x => decide (x ∈ dom P))) + (ins i).card := by
    intro P hP i hi
    have hnd : (π.filter (fun x => decide (x ∈ dom P))).Nodup := hπ.filter _
    have heq : new i = fun x => old i x || decide (x ∈ ins i) :=
      funext fun x => hnew i (hsub P hP hi) x
    rw [rowRuns_clip_filter (old i) (fun x => decide (x ∈ dom P)),
      rowRuns_clip_filter (new i) (fun x => decide (x ∈ dom P)), heq]
    exact (step13_runs_le _ hnd (old i) (ins i)).1
  have hloc := sum_piece_localRuns_le pieces rowsOf rows new (fun P x => decide (x ∈ dom P)) π
    hsub hdisj
  beta_reduce at hloc
  calc _ ≤ ∑ P ∈ pieces, ∑ i ∈ rowsOf P,
        (rowRuns (fun x => new i x && decide (x ∈ dom P))
          (π.filter (fun x => decide (x ∈ dom P))) + (ins i).card) :=
        sum_le_sum fun P hP => sum_le_sum fun i hi => each P hP i hi
    _ = _ := by simp only [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hloc _

public theorem sum_step13PieceCost_le {ι : Type*} (pieces : Finset ι) (dom : ι → Finset X)
    (rowsOf : ι → Finset I) (rows : Finset I) (old new : I → X → Bool) (ins : I → Finset X)
    (q : ℕ) (πs πt : List X) (hπt : πt.Nodup) (exc : ι → ℕ)
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ rows) (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (hnew : ∀ i ∈ rows, ∀ x, new i x = (old i x || decide (x ∈ ins i))) :
    ∑ P ∈ pieces, step13PieceCost (dom P) (rowsOf P) old q πs πt (exc P) ins ≤
      (∑ P ∈ pieces, (dom P).card + ∑ P ∈ pieces, (rowsOf P).card * q + ∑ P ∈ pieces, exc P +
          2 * ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (ins i).card) +
        totalRuns rows old πs + totalRuns rows new πt := by
  have h1 := sum_piece_localRuns_le pieces rowsOf rows old (fun P x => decide (x ∈ dom P)) πs
    hsub hdisj
  beta_reduce at h1
  have h2 := sum_piece_localRuns_insert_le pieces dom rowsOf rows old new ins πt hπt hsub hdisj hnew
  have h3 : ∑ P ∈ pieces, ∑ i ∈ rowsOf P, ((ins i).filter (fun x => x ∈ dom P)).card ≤
      ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (ins i).card :=
    sum_le_sum fun P _ => sum_le_sum fun i _ => card_filter_le _ _
  unfold step13PieceCost legPieceCost
  simp only [sum_add_distrib]
  omega

end Deterministic

@[expose] public noncomputable def excBudget (n : ℕ) (ρ : ℝ) : ℝ :=
  n * ((n / ρ) * (2 * Real.log n + 1) + 1)

@[expose] public noncomputable def repBudget (n : ℕ) (ρ : ℝ) : ℝ :=
  5 * n * (ρ + 4) ^ 4

@[expose] public noncomputable def runBudget (n : ℕ) (ρ : ℝ) : ℝ :=
  3 * n + 3 * n / 2 * (25 : ℝ) ^ ((7 : ℝ) / 8) * logFactor 25 8 n * (3 * ρ + 7) ^ 7 +
    excBudget n ρ

public theorem excBudget_nonneg {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (ρPos : 0 < ρ) :
    0 ≤ excBudget n ρ := by
  have hl := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  unfold excBudget
  positivity

public theorem repBudget_nonneg (n : ℕ) {ρ : ℝ} (ρPos : 0 < ρ) : 0 ≤ repBudget n ρ := by
  unfold repBudget
  positivity

public theorem runBudget_nonneg {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (ρPos : 0 < ρ) :
    0 ≤ runBudget n ρ := by
  have hH := logFactor_nonneg (c := 25) (d := 8) (n := n) (by norm_num) hn
  have hJ := excBudget_nonneg hn ρPos
  unfold runBudget
  positivity

public theorem viewRunsBound_le_runBudget {M n : ℕ} (hM : M ≤ 3 * n) (hn : 1 ≤ n) {ρ : ℝ}
    (ρPos : 0 < ρ) :
    (M : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal (M * ((25 : ℕ) : ℝ) ^ (1 - 1 / ((8 : ℕ) : ℝ)) * logFactor 25 8 n) *
            (ENNReal.ofReal (3 * ρ) + (8 - 1 : ℕ)) ^ (8 - 1) +
          2 * n * ENNReal.ofReal ((2 * Real.log n + 1) / (ρ / n) + 1)) ≤
      ENNReal.ofReal (runBudget n ρ) := by
  have hH := logFactor_nonneg (c := 25) (d := 8) (n := n) (by norm_num) hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_nonneg hnR
  have hc : ((25 : ℕ) : ℝ) ^ (1 - 1 / ((8 : ℕ) : ℝ)) = (25 : ℝ) ^ ((7 : ℝ) / 8) := by norm_num
  rw [hc]
  set H := logFactor 25 8 n
  set c := (25 : ℝ) ^ ((7 : ℝ) / 8) with hcdef
  have c0 : 0 ≤ c := by positivity
  have hy : (2 * Real.log n + 1) / (ρ / n) + 1 = (n / ρ) * (2 * Real.log n + 1) + 1 := by
    field_simp
  rw [hy]
  have e1 : (ENNReal.ofReal (3 * ρ) + ((8 - 1 : ℕ) : ℝ≥0∞)) ^ (8 - 1) =
      ENNReal.ofReal ((3 * ρ + 7) ^ 7) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by norm_num)]
    norm_num
  have e2 : (2 : ℝ≥0∞) * n = ENNReal.ofReal (2 * n) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have e3 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [e1, e2, e3, ← ENNReal.ofReal_natCast M,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hM' : (M : ℝ) ≤ 3 * n := by exact_mod_cast hM
  have K0 : 0 ≤ c * H * (3 * ρ + 7) ^ 7 := by positivity
  have hMK : (M : ℝ) * (c * H * (3 * ρ + 7) ^ 7) ≤ 3 * n * (c * H * (3 * ρ + 7) ^ 7) :=
    mul_le_mul_of_nonneg_right hM' K0
  unfold runBudget excBudget
  nlinarith [hMK]

section ViewRuns

variable {n : ℕ}

@[expose] public noncomputable def unitRow (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (i : Fin ((2 * σ + 1) * n)) (x : Fin n) : Bool :=
  roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i) (roundCenter σ n i) x

@[expose] public noncomputable def viewOrder (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (v : RoundPathView) (ch : OrderChoices (Fin n)) {rounds S D : ℕ}
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (j : Fin rounds)
    (b : Fin (rounds * ((2 * σ + 1) * n)) → Bool)
    (tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card) : List (Fin n) :=
  finalOrder ch (viewRow point kind r σ v) 25 8
    (fun k ↦ b (roundTableIndex j (viewIdx (roundTag σ n) v k))) (extTape z tp) univ

@[expose] public noncomputable def roundRep (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (f : RoundRowFamily) (ch : OrderChoices (Fin n)) {rounds : ℕ} (j : Fin rounds)
    (b : Fin (rounds * ((2 * σ + 1) * n)) → Bool) : Fin n → Fin n :=
  famRep ch (famKey (famRows σ n f) (unitRow point kind r σ) (fun i ↦ b (roundTableIndex j i)))
    univ

public theorem totalRuns_transport_le {m : ℕ} {X : Type*} (tag : Fin m → RoundRowFamily)
    (v : RoundPathView) (F : Finset (Fin m)) (row rowv : Fin m → X → Bool) (e : Fin m → Fin m)
    (hinj : Set.InjOn e F) (hmem : ∀ i ∈ F, e i ∈ viewRows tag v)
    (hrow : ∀ i ∈ F, ∀ x, row i x = rowv (e i) x) (π : List X) :
    totalRuns F row π ≤ totalRuns univ (fun k x => rowv (viewIdx tag v k) x) π := by
  rw [totalRuns_viewIdx]
  unfold totalRuns
  calc ∑ i ∈ F, rowRuns (row i) π = ∑ i ∈ F, rowRuns (rowv (e i)) π :=
        sum_congr rfl fun i hi => by
          congr 1
          funext x
          exact hrow i hi x
    _ = ∑ k ∈ F.image e, rowRuns (rowv k) π := (sum_image (f := fun k => rowRuns (rowv k) π) hinj).symm
    _ ≤ ∑ k ∈ viewRows tag v, rowRuns (rowv k) π :=
        sum_le_sum_of_subset (image_subset_iff.mpr hmem)

public theorem view_expected_runs_transport_le {rounds σ S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (rv : ℤ) (v : RoundPathView)
    (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) v).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (D : ℕ)
    (hS : shrinkS 25 8 (univ : Finset (Fin n)).card ≤ S)
    (hD : (univ : Finset (Fin n)).card ≤ shrinkB 25 8 * 2 ^ D)
    (F : Finset (Fin ((2 * σ + 1) * n))) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool)
    (e : Fin ((2 * σ + 1) * n) → Fin ((2 * σ + 1) * n)) (hinj : Set.InjOn e F)
    (hmem : ∀ i ∈ F, e i ∈ viewRows (roundTag σ n) v)
    (hrow : ∀ i ∈ F, ∀ x, row i x = unitRow point kind rv σ (e i) x) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns F row
          (finalOrder ch (viewRow point kind rv σ v) 25 8
            (fun k ↦ raw (roundTableIndex j (viewIdx (roundTag σ n) v k)) ω)
            (extTape z tp) univ) : ℝ))) ∂μ ≤
      (viewRows (roundTag σ n) v).card * μ Set.univ + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal ((viewRows (roundTag σ n) v).card *
            ((25 : ℕ) : ℝ) ^ (1 - 1 / ((8 : ℕ) : ℝ)) * logFactor 25 8 n) *
            (ENNReal.ofReal (3 * ρ) + (8 - 1 : ℕ)) ^ (8 - 1) +
          2 * n * ENNReal.ofReal ((2 * Real.log n + 1) / (ρ / n) + 1)) := by
  obtain ⟨indep, measv, missv, mean⟩ := viewDraw_law independent meas ρ ρPos ρLe miss j v
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le ρPos ρLe
  have pPos : 0 < ρ / n := div_pos ρPos hnr
  have pLe : ρ / n ≤ 1 := (div_le_one hnr).mpr ρLe
  set vrow := viewRow point kind rv σ v
  set vdraw := fun (k : Fin (viewRows (roundTag σ n) v).card) ω ↦
    raw (roundTableIndex j (viewIdx (roundTag σ n) v k)) ω
  have step : ∀ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S →
        Fin (viewRows (roundTag σ n) v).card =>
      (totalRuns F row (finalOrder ch vrow 25 8 (fun k ↦ vdraw k ω) (extTape z tp) univ) : ℝ))) ≤
      ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
      (totalRuns univ vrow (finalOrder ch vrow 25 8 (fun k ↦ vdraw k ω) (extTape z tp) univ)
        : ℝ))) := by
    intro ω
    apply ENNReal.ofReal_le_ofReal
    apply uavg_mono
    intro tp
    exact Nat.cast_le.mpr (totalRuns_transport_le (roundTag σ n) v F row
      (unitRow point kind rv σ) e hinj hmem hrow _)
  refine (lintegral_mono step).trans ?_
  refine (lintegral_finalOrder_runs_le (P := μ) (membership := vrow) (ch := ch) (c := 25) (d := 8)
    z D univ measv hM).trans ?_
  gcongr
  exact lintegral_finalOrder_cost_le ch vrow 25 8 hM (by norm_num) (by norm_num) hn (by simp)
    (viewRow_dualTraceBound point kind rv σ _ univ) z D hS hD indep measv (ρ / n) pPos pLe
    (fun k => le_of_eq (missv k)) _ mean

public theorem view_expected_runs_le {rounds σ S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (v : RoundPathView)
    (f : RoundRowFamily) (hf : f ∈ v.families) (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) v).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (D : ℕ)
    (hS : shrinkS 25 8 (univ : Finset (Fin n)).card ≤ S)
    (hD : (univ : Finset (Fin n)).card ≤ shrinkB 25 8 * 2 ^ D) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns (famRows σ n f)
          (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
            (roundCenter σ n i) x)
          (finalOrder ch (viewRow point kind r σ v) 25 8
            (fun k ↦ raw (roundTableIndex j (viewIdx (roundTag σ n) v k)) ω)
            (extTape z tp) univ) : ℝ))) ∂μ ≤
      (viewRows (roundTag σ n) v).card * μ Set.univ + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal ((viewRows (roundTag σ n) v).card *
            ((25 : ℕ) : ℝ) ^ (1 - 1 / ((8 : ℕ) : ℝ)) * logFactor 25 8 n) *
            (ENNReal.ofReal (3 * ρ) + (8 - 1 : ℕ)) ^ (8 - 1) +
          2 * n * ENNReal.ofReal ((2 * Real.log n + 1) / (ρ / n) + 1)) :=
  view_expected_runs_transport_le independent meas ρ ρPos ρLe miss j point kind r v ch hM hn z D
    hS hD (famRows σ n f) _ id (Set.injOn_id _) (fun _ hi => famRows_subset_viewRows σ hf hi)
    (fun _ _ _ => rfl)

public theorem view_expected_runs_le_runBudget {rounds σ S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (rv : ℤ) (v : RoundPathView)
    (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) v).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (D : ℕ)
    (hS : shrinkS 25 8 n ≤ S) (hD : n ≤ shrinkB 25 8 * 2 ^ D)
    (F : Finset (Fin ((2 * σ + 1) * n))) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool)
    (e : Fin ((2 * σ + 1) * n) → Fin ((2 * σ + 1) * n)) (hinj : Set.InjOn e F)
    (hmem : ∀ i ∈ F, e i ∈ viewRows (roundTag σ n) v)
    (hrow : ∀ i ∈ F, ∀ x, row i x = unitRow point kind rv σ (e i) x) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns F row (viewOrder point kind rv σ v ch z j (fun k ↦ raw k ω) tp) : ℝ))) ∂μ ≤
      ENNReal.ofReal (runBudget n ρ) := by
  have h := view_expected_runs_transport_le independent meas ρ ρPos ρLe miss j point kind rv v ch
    hM hn z D (by simpa using hS) (by simpa using hD) F row e hinj hmem hrow
  rw [measure_univ, mul_one] at h
  refine h.trans (viewRunsBound_le_runBudget ?_ hn ρPos)
  exact viewRows_card_le (roundTag σ n) v n (fun f _ => roundTag_card_le σ n f)

public theorem view_family_expected_runs_le_runBudget {rounds σ S : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (v : RoundPathView)
    (f : RoundRowFamily) (hf : f ∈ v.families) (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) v).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) v).card) (D : ℕ)
    (hS : shrinkS 25 8 n ≤ S) (hD : n ≤ shrinkB 25 8 * 2 ^ D) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S → Fin (viewRows (roundTag σ n) v).card =>
        (totalRuns (famRows σ n f) (unitRow point kind r σ)
          (viewOrder point kind r σ v ch z j (fun k ↦ raw k ω) tp) : ℝ))) ∂μ ≤
      ENNReal.ofReal (runBudget n ρ) :=
  view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss j point kind r v ch hM hn z D
    hS hD (famRows σ n f) _ id (Set.injOn_id _) (fun _ hi => famRows_subset_viewRows σ hf hi)
    (fun _ _ _ => rfl)

end ViewRuns

section Plumbing

private theorem measurable_ofBits {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {raw : Fin N → Ω → Bool} (meas : ∀ k, Measurable (raw k)) (F : (Fin N → Bool) → ℝ≥0∞) :
    Measurable fun ω ↦ F (fun k ↦ raw k ω) :=
  (measurable_of_countable F).comp (measurable_pi_iff.mpr meas)

public theorem uavg_pair_le {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (K : ℝ) (g : A → ℝ) (h : B → ℝ) (c : A × B → ℝ) (hc : ∀ p, c p ≤ K + g p.1 + h p.2) :
    uavg c ≤ K + uavg g + uavg h := by
  refine (uavg_mono hc).trans (le_of_eq ?_)
  have h1 : uavg (fun p : A × B => g p.1) = uavg g := by
    rw [uavg_prod]
    simp only [uavg_const]
  have h2 : uavg (fun p : A × B => h p.2) = uavg h := by
    rw [uavg_prod]
    simp only [uavg_const]
  rw [uavg_add, uavg_add, uavg_const, h1, h2]

public theorem lintegral_leg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} {raw : Fin N → Ω → Bool} (meas : ∀ k, Measurable (raw k))
    {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (cost : (Fin N → Bool) → A × B → ℕ) (K : ℕ) (X E : (Fin N → Bool) → ℕ)
    (ys : (Fin N → Bool) → A → ℕ) (yt : (Fin N → Bool) → B → ℕ)
    (hc : ∀ b p, cost b p ≤ K + X b + E b + ys b p.1 + yt b p.2) (cX cE cS cT : ℝ≥0∞)
    (hX : ∫⁻ ω, (X (fun k ↦ raw k ω) : ℝ≥0∞) ∂μ ≤ cX)
    (hE : ∫⁻ ω, (E (fun k ↦ raw k ω) : ℝ≥0∞) ∂μ ≤ cE)
    (hS : ∫⁻ ω, ENNReal.ofReal (uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ))) ∂μ ≤ cS)
    (hT : ∫⁻ ω, ENNReal.ofReal (uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ))) ∂μ ≤ cT) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun p => (cost (fun k ↦ raw k ω) p : ℝ))) ∂μ ≤
      K + cX + cE + cS + cT := by
  have hpt : ∀ ω, ENNReal.ofReal (uavg (fun p => (cost (fun k ↦ raw k ω) p : ℝ))) ≤
      (K : ℝ≥0∞) + (X (fun k ↦ raw k ω) : ℝ≥0∞) + (E (fun k ↦ raw k ω) : ℝ≥0∞) +
        ENNReal.ofReal (uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ))) +
        ENNReal.ofReal (uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ))) := by
    intro ω
    have hu := uavg_pair_le ((K + X (fun k ↦ raw k ω) + E (fun k ↦ raw k ω) : ℕ) : ℝ)
      (fun a => (ys (fun k ↦ raw k ω) a : ℝ)) (fun c => (yt (fun k ↦ raw k ω) c : ℝ))
      (fun p => (cost (fun k ↦ raw k ω) p : ℝ)) (fun p => by exact_mod_cast hc _ p)
    have hys : 0 ≤ uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ)) := by
      unfold uavg
      positivity
    have hyt : 0 ≤ uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ)) := by
      unfold uavg
      positivity
    calc _ ≤ ENNReal.ofReal (((K + X (fun k ↦ raw k ω) + E (fun k ↦ raw k ω) : ℕ) : ℝ) +
          uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ)) +
          uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ))) := ENNReal.ofReal_le_ofReal hu
      _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) hyt, ENNReal.ofReal_add (by positivity) hys,
          ENNReal.ofReal_natCast]
        push_cast
        ring
  have mX : Measurable fun ω ↦ (X (fun k ↦ raw k ω) : ℝ≥0∞) :=
    measurable_ofBits meas fun b ↦ (X b : ℝ≥0∞)
  have mE : Measurable fun ω ↦ (E (fun k ↦ raw k ω) : ℝ≥0∞) :=
    measurable_ofBits meas fun b ↦ (E b : ℝ≥0∞)
  have mS : Measurable fun ω ↦ ENNReal.ofReal (uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ))) :=
    measurable_ofBits meas fun b ↦ ENNReal.ofReal (uavg (fun a => (ys b a : ℝ)))
  have mT : Measurable fun ω ↦ ENNReal.ofReal (uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ))) :=
    measurable_ofBits meas fun b ↦ ENNReal.ofReal (uavg (fun c => (yt b c : ℝ)))
  calc _ ≤ ∫⁻ ω, ((K : ℝ≥0∞) + (X (fun k ↦ raw k ω) : ℝ≥0∞) + (E (fun k ↦ raw k ω) : ℝ≥0∞) +
        ENNReal.ofReal (uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ))) +
        ENNReal.ofReal (uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ)))) ∂μ := lintegral_mono hpt
    _ = (K : ℝ≥0∞) + ∫⁻ ω, (X (fun k ↦ raw k ω) : ℝ≥0∞) ∂μ +
        ∫⁻ ω, (E (fun k ↦ raw k ω) : ℝ≥0∞) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (uavg (fun a => (ys (fun k ↦ raw k ω) a : ℝ))) ∂μ +
        ∫⁻ ω, ENNReal.ofReal (uavg (fun c => (yt (fun k ↦ raw k ω) c : ℝ))) ∂μ := by
      rw [lintegral_add_right _ mT, lintegral_add_right _ mS, lintegral_add_right _ mE,
        lintegral_add_right _ mX, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by gcongr

public theorem ennreal_budget_eq (K : ℕ) {Q R J : ℝ} (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hJ : 0 ≤ J) :
    (K : ℝ≥0∞) + ENNReal.ofReal Q + ENNReal.ofReal J + ENNReal.ofReal R + ENNReal.ofReal R =
      ENNReal.ofReal ((K : ℝ) + Q + 2 * R + J) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [show (K : ℝ) + Q + 2 * R + J = (K : ℝ) + Q + J + R + R by ring,
    ENNReal.ofReal_add (by linarith) hR, ENNReal.ofReal_add (by linarith) hR,
    ENNReal.ofReal_add (by linarith) hJ, ENNReal.ofReal_add hK hQ, ENNReal.ofReal_natCast]

end Plumbing

section Representation

variable {n : ℕ}

public theorem repBudget_eq {ρ : ℝ} (ρPos : 0 < ρ) :
    (n : ℝ≥0∞) * (((5 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ρ + ((4 : ℕ) : ℝ≥0∞)) ^ 4) =
      ENNReal.ofReal (repBudget n ρ) := by
  unfold repBudget
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add ρPos.le (by norm_num)]
  simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast, Nat.cast_ofNat]
  ring

public theorem lintegral_rows_mul_q_le {rounds σ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (f : RoundRowFamily)
    (ch : OrderChoices (Fin n)) (jr : Fin rounds) {ι : Type*} (pieces : Finset ι)
    (rowsOf : ι → Finset (Fin ((2 * σ + 1) * n)))
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ famRows σ n f)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) :
    ∫⁻ ω, (∑ P ∈ pieces, (rowsOf P).card *
        (univ.image (roundRep point kind r σ f ch jr (fun k ↦ raw k ω))).card : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (repBudget n ρ) := by
  have indep := iIndepFun_reindex independent (roundTableIndex_injective (σ := σ) (n := n) jr)
  rw [← repBudget_eq ρPos]
  exact lintegral_sum_rows_mul_card_famRep_le ch (famRows σ n f) (roundTag_card_le σ n f)
    (unitRow point kind r σ) 5 4 (famRows_dualTraces_le point kind r σ f) indep (fun _ => meas _)
    ρ ρPos ρLe (fun _ => miss _) pieces rowsOf hsub hdisj

public theorem lintegral_sum_exc_le {rounds σ : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (f : RoundRowFamily)
    (ch : OrderChoices (Fin n)) (jr : Fin rounds) {ι : Type*} (pieces : Finset ι)
    (rowsOf : ι → Finset (Fin ((2 * σ + 1) * n))) (dom : ι → Finset (Fin n))
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ famRows σ n f)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf) :
    ∫⁻ ω, (∑ P ∈ pieces, pieceExc (rowsOf P) (unitRow point kind r σ)
        (roundRep point kind r σ f ch jr (fun k ↦ raw k ω)) (dom P) : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal (excBudget n ρ) :=
  lintegral_sum_pieceExc_le ch (famRows σ n f) (unitRow point kind r σ)
    (iIndepFun_reindex independent (roundTableIndex_injective (σ := σ) (n := n) jr))
    (fun _ => meas _) ρ ρPos ρLe (fun _ => miss _) pieces rowsOf dom hsub hdisj

end Representation

section Leg

variable {n : ℕ}

public theorem conversionLeg_expected_le {rounds σ Ss St : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (ch : OrderChoices (Fin n))
    (f : RoundRowFamily) (r : ℤ) (jr : Fin rounds)
    {ι : Type*} (pieces : Finset ι) (dom : ι → Finset (Fin n))
    (rowsOf : ι → Finset (Fin ((2 * σ + 1) * n)))
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ famRows σ n f)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (vs : RoundPathView) (rs : ℤ) (js : Fin rounds)
    (es : Fin ((2 * σ + 1) * n) → Fin ((2 * σ + 1) * n)) (hes : Set.InjOn es (famRows σ n f))
    (hesv : ∀ i ∈ famRows σ n f, es i ∈ viewRows (roundTag σ n) vs)
    (hesr : ∀ i ∈ famRows σ n f, ∀ x,
      unitRow point kind r σ i x = unitRow point kind rs σ (es i) x)
    (hMs : 0 < (viewRows (roundTag σ n) vs).card)
    (zs : Fin Ss → Fin (viewRows (roundTag σ n) vs).card) (Ds : ℕ)
    (hSs : shrinkS 25 8 n ≤ Ss) (hDs : n ≤ shrinkB 25 8 * 2 ^ Ds)
    (vt : RoundPathView) (rt : ℤ) (jt : Fin rounds)
    (et : Fin ((2 * σ + 1) * n) → Fin ((2 * σ + 1) * n)) (het : Set.InjOn et (famRows σ n f))
    (hetv : ∀ i ∈ famRows σ n f, et i ∈ viewRows (roundTag σ n) vt)
    (hetr : ∀ i ∈ famRows σ n f, ∀ x,
      unitRow point kind r σ i x = unitRow point kind rt σ (et i) x)
    (hMt : 0 < (viewRows (roundTag σ n) vt).card)
    (zt : Fin St → Fin (viewRows (roundTag σ n) vt).card) (Dt : ℕ)
    (hSt : shrinkS 25 8 n ≤ St) (hDt : n ≤ shrinkB 25 8 * 2 ^ Dt) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp :
          (Fin Ds → Fin Ss → Fin (viewRows (roundTag σ n) vs).card) ×
            (Fin Dt → Fin St → Fin (viewRows (roundTag σ n) vt).card) =>
        ((∑ P ∈ pieces, legPieceCost (dom P) (rowsOf P) (unitRow point kind r σ)
            (univ.image (roundRep point kind r σ f ch jr (fun k ↦ raw k ω))).card
            (viewOrder point kind rs σ vs ch zs js (fun k ↦ raw k ω) tp.1)
            (viewOrder point kind rt σ vt ch zt jt (fun k ↦ raw k ω) tp.2)
            (pieceExc (rowsOf P) (unitRow point kind r σ)
              (roundRep point kind r σ f ch jr (fun k ↦ raw k ω)) (dom P)) : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal ((∑ P ∈ pieces, (dom P).card : ℕ) + repBudget n ρ + 2 * runBudget n ρ +
        excBudget n ρ) := by
  have : Nonempty (Fin Ss → Fin (viewRows (roundTag σ n) vs).card) := ⟨zs⟩
  have : Nonempty (Fin St → Fin (viewRows (roundTag σ n) vt).card) := ⟨zt⟩
  have hX := lintegral_rows_mul_q_le independent meas ρ ρPos ρLe miss point kind r f ch jr pieces
    rowsOf hsub hdisj
  have hE := lintegral_sum_exc_le independent meas ρ ρPos ρLe miss point kind r f ch jr pieces
    rowsOf dom hsub hdisj
  have hS := view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss js point kind rs vs
    ch hMs hn zs Ds hSs hDs (famRows σ n f) (unitRow point kind r σ) es hes hesv hesr
  have hT := view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss jt point kind rt vt
    ch hMt hn zt Dt hSt hDt (famRows σ n f) (unitRow point kind r σ) et het hetv hetr
  refine (lintegral_leg_le (μ := μ) meas
    (fun b tp => ∑ P ∈ pieces, legPieceCost (dom P) (rowsOf P) (unitRow point kind r σ)
      (univ.image (roundRep point kind r σ f ch jr b)).card
      (viewOrder point kind rs σ vs ch zs js b tp.1) (viewOrder point kind rt σ vt ch zt jt b tp.2)
      (pieceExc (rowsOf P) (unitRow point kind r σ) (roundRep point kind r σ f ch jr b) (dom P)))
    (∑ P ∈ pieces, (dom P).card)
    (fun b => ∑ P ∈ pieces, (rowsOf P).card * (univ.image (roundRep point kind r σ f ch jr b)).card)
    (fun b => ∑ P ∈ pieces,
      pieceExc (rowsOf P) (unitRow point kind r σ) (roundRep point kind r σ f ch jr b) (dom P))
    (fun b a => totalRuns (famRows σ n f) (unitRow point kind r σ)
      (viewOrder point kind rs σ vs ch zs js b a))
    (fun b c => totalRuns (famRows σ n f) (unitRow point kind r σ)
      (viewOrder point kind rt σ vt ch zt jt b c))
    (fun b p => sum_legPieceCost_le pieces dom rowsOf (famRows σ n f) (unitRow point kind r σ) _ _ _
      _ hsub hdisj)
    _ _ _ _ (by simpa only [Nat.cast_sum, Nat.cast_mul] using hX)
    (by simpa only [Nat.cast_sum] using hE) hS hT).trans (le_of_eq ?_)
  exact ennreal_budget_eq _ (repBudget_nonneg n ρPos) (runBudget_nonneg hn ρPos)
    (excBudget_nonneg hn ρPos)

public theorem handoffRow_injOn (σ : ℕ) :
    Set.InjOn (handoffRow σ n) (famRows σ n .previousFull) := by
  intro a ha b hb h
  have ta := (mem_filter.mp (Finset.mem_coe.mp ha)).2
  have tb := (mem_filter.mp (Finset.mem_coe.mp hb)).2
  have hc := congrArg (roundCenter σ n) h
  rw [roundCenter_handoffRow, roundCenter_handoffRow] at hc
  exact roundTag_center_injective (ta.trans tb.symm) hc

public theorem handoffRow_mem_viewRows {σ : ℕ} (hσ : 0 < σ) {v : RoundPathView}
    (hv : RoundRowFamily.cumulative σ ∈ v.families) (i : Fin ((2 * σ + 1) * n)) :
    handoffRow σ n i ∈ viewRows (roundTag σ n) v :=
  mem_filter.mpr ⟨mem_univ _, by rw [roundTag_handoffRow hσ]; exact hv⟩

public theorem handoff_unitRow_insert (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) {σ : ℕ}
    (hσ : 0 < σ) (cover : ∀ v, kind v < σ) {r : ℤ} (hr : 0 < r) :
    ∀ i ∈ famRows σ n .previousFull, ∀ x,
      unitRow point kind r σ (handoffRow σ n i) x =
        (unitRow point kind r σ i x ||
          decide (x ∈ boundaryInsertions (thresholdGraph point 1) r (roundCenter σ n i) univ)) := by
  classical
  intro i hi x
  have htag : roundTag σ n i = .previousFull := (mem_filter.mp hi).2
  have hset := signedBall_boundary_insert (thresholdGraph point 1) r (roundCenter σ n i) Set.univ
  simp only [Set.inter_univ] at hset
  unfold unitRow
  rw [roundTag_handoffRow hσ, roundCenter_handoffRow, htag]
  simp only [roundBallBit]
  rw [roundBallRow_allTypes _ kind cover hr]
  rw [Bool.eq_iff_iff]
  simp only [roundBallRow, Bool.or_eq_true, decide_eq_true_eq, mem_boundaryInsertions, mem_univ,
    true_and]
  rw [← hset, Set.mem_union]
  exact or_congr decide_eq_true_iff.symm Iff.rfl

public theorem step13Leg_expected_le {rounds σ Ss St : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (ch : OrderChoices (Fin n))
    (r : ℤ) (jr : Fin rounds)
    {ι : Type*} (pieces : Finset ι) (dom : ι → Finset (Fin n))
    (rowsOf : ι → Finset (Fin ((2 * σ + 1) * n)))
    (hsub : ∀ P ∈ pieces, rowsOf P ⊆ famRows σ n .previousFull)
    (hdisj : (pieces : Set ι).PairwiseDisjoint rowsOf)
    (vs : RoundPathView) (rs : ℤ) (js : Fin rounds)
    (es : Fin ((2 * σ + 1) * n) → Fin ((2 * σ + 1) * n))
    (hes : Set.InjOn es (famRows σ n .previousFull))
    (hesv : ∀ i ∈ famRows σ n .previousFull, es i ∈ viewRows (roundTag σ n) vs)
    (hesr : ∀ i ∈ famRows σ n .previousFull, ∀ x,
      unitRow point kind r σ i x = unitRow point kind rs σ (es i) x)
    (hMs : 0 < (viewRows (roundTag σ n) vs).card)
    (zs : Fin Ss → Fin (viewRows (roundTag σ n) vs).card) (Ds : ℕ)
    (hSs : shrinkS 25 8 n ≤ Ss) (hDs : n ≤ shrinkB 25 8 * 2 ^ Ds)
    (vt : RoundPathView) (hσ : 0 < σ) (hvt : RoundRowFamily.cumulative σ ∈ vt.families)
    (jt : Fin rounds) (hMt : 0 < (viewRows (roundTag σ n) vt).card)
    (zt : Fin St → Fin (viewRows (roundTag σ n) vt).card) (Dt : ℕ)
    (hSt : shrinkS 25 8 n ≤ St) (hDt : n ≤ shrinkB 25 8 * 2 ^ Dt)
    (ins : Fin ((2 * σ + 1) * n) → Finset (Fin n))
    (hins : ∀ i ∈ famRows σ n .previousFull, ∀ x,
      unitRow point kind r σ (handoffRow σ n i) x =
        (unitRow point kind r σ i x || decide (x ∈ ins i))) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp :
          (Fin Ds → Fin Ss → Fin (viewRows (roundTag σ n) vs).card) ×
            (Fin Dt → Fin St → Fin (viewRows (roundTag σ n) vt).card) =>
        ((∑ P ∈ pieces, step13PieceCost (dom P) (rowsOf P) (unitRow point kind r σ)
            (univ.image (roundRep point kind r σ .previousFull ch jr (fun k ↦ raw k ω))).card
            (viewOrder point kind rs σ vs ch zs js (fun k ↦ raw k ω) tp.1)
            (viewOrder point kind r σ vt ch zt jt (fun k ↦ raw k ω) tp.2)
            (pieceExc (rowsOf P) (unitRow point kind r σ)
              (roundRep point kind r σ .previousFull ch jr (fun k ↦ raw k ω)) (dom P)) ins : ℕ)
          : ℝ))) ∂μ ≤
      ENNReal.ofReal ((∑ P ∈ pieces, (dom P).card : ℕ) + repBudget n ρ + 2 * runBudget n ρ +
        excBudget n ρ + 2 * (∑ P ∈ pieces, ∑ i ∈ rowsOf P, (ins i).card : ℕ)) := by
  have : Nonempty (Fin Ss → Fin (viewRows (roundTag σ n) vs).card) := ⟨zs⟩
  have : Nonempty (Fin St → Fin (viewRows (roundTag σ n) vt).card) := ⟨zt⟩
  have hX := lintegral_rows_mul_q_le independent meas ρ ρPos ρLe miss point kind r .previousFull
    ch jr pieces rowsOf hsub hdisj
  have hE := lintegral_sum_exc_le independent meas ρ ρPos ρLe miss point kind r .previousFull ch
    jr pieces rowsOf dom hsub hdisj
  have hS := view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss js point kind rs vs
    ch hMs hn zs Ds hSs hDs (famRows σ n .previousFull) (unitRow point kind r σ) es hes hesv hesr
  have hT := view_expected_runs_le_runBudget independent meas ρ ρPos ρLe miss jt point kind r vt
    ch hMt hn zt Dt hSt hDt (famRows σ n .previousFull)
    (fun i x => unitRow point kind r σ (handoffRow σ n i) x) (handoffRow σ n)
    (handoffRow_injOn σ) (fun i _ => handoffRow_mem_viewRows hσ hvt i) (fun _ _ _ => rfl)
  refine (lintegral_leg_le (μ := μ) meas
    (fun b tp => ∑ P ∈ pieces, step13PieceCost (dom P) (rowsOf P) (unitRow point kind r σ)
      (univ.image (roundRep point kind r σ .previousFull ch jr b)).card
      (viewOrder point kind rs σ vs ch zs js b tp.1) (viewOrder point kind r σ vt ch zt jt b tp.2)
      (pieceExc (rowsOf P) (unitRow point kind r σ) (roundRep point kind r σ .previousFull ch jr b)
        (dom P)) ins)
    (∑ P ∈ pieces, (dom P).card + 2 * ∑ P ∈ pieces, ∑ i ∈ rowsOf P, (ins i).card)
    (fun b => ∑ P ∈ pieces,
      (rowsOf P).card * (univ.image (roundRep point kind r σ .previousFull ch jr b)).card)
    (fun b => ∑ P ∈ pieces, pieceExc (rowsOf P) (unitRow point kind r σ)
      (roundRep point kind r σ .previousFull ch jr b) (dom P))
    (fun b a => totalRuns (famRows σ n .previousFull) (unitRow point kind r σ)
      (viewOrder point kind rs σ vs ch zs js b a))
    (fun b c => totalRuns (famRows σ n .previousFull)
      (fun i x => unitRow point kind r σ (handoffRow σ n i) x)
      (viewOrder point kind r σ vt ch zt jt b c))
    (fun b p => (sum_step13PieceCost_le pieces dom rowsOf (famRows σ n .previousFull)
      (unitRow point kind r σ) (fun i x => unitRow point kind r σ (handoffRow σ n i) x) ins
      (univ.image (roundRep point kind r σ .previousFull ch jr b)).card
      (viewOrder point kind rs σ vs ch zs js b p.1) (viewOrder point kind r σ vt ch zt jt b p.2)
      (show (viewOrder point kind r σ vt ch zt jt b p.2).Nodup from
        (finalOrder_perm ch _ 25 8 _ _ univ).1) _ hsub hdisj hins).trans (le_of_eq (by ring)))
    _ _ _ _ (by simpa only [Nat.cast_sum, Nat.cast_mul] using hX)
    (by simpa only [Nat.cast_sum] using hE) hS hT).trans (le_of_eq ?_)
  rw [ennreal_budget_eq _ (repBudget_nonneg n ρPos) (runBudget_nonneg hn ρPos)
    (excBudget_nonneg hn ρPos)]
  congr 1
  push_cast
  ring

public theorem staticPieceRows_disjoint_on {m : ℕ} (L : StaticData74 n) (center : Fin m → Fin n)
    (rows : Finset (Fin m)) (pieces : Finset (Fin L.count)) :
    (pieces : Set (Fin L.count)).PairwiseDisjoint
      (fun p => rows.filter (fun i => L.pieceOf (center i) = p)) :=
  (staticPieceRows_disjoint L center rows).subset (by simp)

public theorem boundaryPieceRows_disjoint {m : ℕ} (L : StaticData74 n) (center : Fin m → Fin n)
    (rows : Finset (Fin m)) (pieces : Finset (Fin L.count)) :
    (pieces : Set (Fin L.count)).PairwiseDisjoint
      (fun p => rows.filter (fun i => L.pieceOf (center i) = p ∧ center i ∈ L.bd)) := by
  intro a _ b _ hab
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro i ha hb
  exact hab ((mem_filter.mp ha).2.1.symm.trans (mem_filter.mp hb).2.1)

public theorem step13_insertions_le_layerCountUniv (ctx : Section74Context n)
    (L : StaticData74 n) (j : ℕ) :
    ∑ p ∈ largePieces74 ctx L, ∑ i ∈ (famRows ctx.σ n .previousFull).filter
        (fun i => L.pieceOf (roundCenter ctx.σ n i) = p ∧ roundCenter ctx.σ n i ∈ L.bd),
      (boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ).card ≤
      layerCountUniv ctx L j := by
  unfold layerCountUniv
  refine sum_le_sum fun p _ => ?_
  have hinj : Set.InjOn (roundCenter ctx.σ n) ((famRows ctx.σ n .previousFull).filter
      (fun i => L.pieceOf (roundCenter ctx.σ n i) = p ∧ roundCenter ctx.σ n i ∈ L.bd)) := by
    intro a ha b hb h
    have ta := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp ha)).1).2
    have tb := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hb)).1).2
    exact roundTag_center_injective (ta.trans tb.symm) h
  rw [← sum_image (f := fun s => (boundaryInsertions ctx.graph (ctx.radius j) s univ).card) hinj]
  refine sum_le_sum_of_subset ?_
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  have h := (mem_filter.mp hi).2
  exact mem_inter.mpr ⟨L.mem_piece.mpr h.1, h.2⟩

public theorem conversionLeg_expected_le_ctx (ctx : Section74Context n) (L : StaticData74 n)
    {rounds Ss St : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (ch : OrderChoices (Fin n)) (f : RoundRowFamily) (r : ℤ) (jr : Fin rounds)
    (vs : RoundPathView) (rs : ℤ) (js : Fin rounds)
    (es : Fin ((2 * ctx.σ + 1) * n) → Fin ((2 * ctx.σ + 1) * n))
    (hes : Set.InjOn es (famRows ctx.σ n f))
    (hesv : ∀ i ∈ famRows ctx.σ n f, es i ∈ viewRows (roundTag ctx.σ n) vs)
    (hesr : ∀ i ∈ famRows ctx.σ n f, ∀ x,
      unitRow ctx.point ctx.kind r ctx.σ i x = unitRow ctx.point ctx.kind rs ctx.σ (es i) x)
    (hMs : 0 < (viewRows (roundTag ctx.σ n) vs).card)
    (zs : Fin Ss → Fin (viewRows (roundTag ctx.σ n) vs).card) (Ds : ℕ)
    (hSs : shrinkS 25 8 n ≤ Ss) (hDs : n ≤ shrinkB 25 8 * 2 ^ Ds)
    (vt : RoundPathView) (rt : ℤ) (jt : Fin rounds)
    (et : Fin ((2 * ctx.σ + 1) * n) → Fin ((2 * ctx.σ + 1) * n))
    (het : Set.InjOn et (famRows ctx.σ n f))
    (hetv : ∀ i ∈ famRows ctx.σ n f, et i ∈ viewRows (roundTag ctx.σ n) vt)
    (hetr : ∀ i ∈ famRows ctx.σ n f, ∀ x,
      unitRow ctx.point ctx.kind r ctx.σ i x = unitRow ctx.point ctx.kind rt ctx.σ (et i) x)
    (hMt : 0 < (viewRows (roundTag ctx.σ n) vt).card)
    (zt : Fin St → Fin (viewRows (roundTag ctx.σ n) vt).card) (Dt : ℕ)
    (hSt : shrinkS 25 8 n ≤ St) (hDt : n ≤ shrinkB 25 8 * 2 ^ Dt) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp :
          (Fin Ds → Fin Ss → Fin (viewRows (roundTag ctx.σ n) vs).card) ×
            (Fin Dt → Fin St → Fin (viewRows (roundTag ctx.σ n) vt).card) =>
        ((∑ P ∈ largePieces74 ctx L, legPieceCost (pieceGround74 ctx L P)
            ((famRows ctx.σ n f).filter (fun i => L.pieceOf (roundCenter ctx.σ n i) = P))
            (unitRow ctx.point ctx.kind r ctx.σ)
            (univ.image (roundRep ctx.point ctx.kind r ctx.σ f ch jr (fun k ↦ raw k ω))).card
            (viewOrder ctx.point ctx.kind rs ctx.σ vs ch zs js (fun k ↦ raw k ω) tp.1)
            (viewOrder ctx.point ctx.kind rt ctx.σ vt ch zt jt (fun k ↦ raw k ω) tp.2)
            (pieceExc ((famRows ctx.σ n f).filter (fun i => L.pieceOf (roundCenter ctx.σ n i) = P))
              (unitRow ctx.point ctx.kind r ctx.σ)
              (roundRep ctx.point ctx.kind r ctx.σ f ch jr (fun k ↦ raw k ω))
              (pieceGround74 ctx L P)) : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal ((∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card : ℕ) +
        repBudget n ρ + 2 * runBudget n ρ + excBudget n ρ) :=
  conversionLeg_expected_le independent meas ρ ρPos ρLe miss hn ctx.point ctx.kind ch f r jr
    (largePieces74 ctx L) (pieceGround74 ctx L)
    (fun P => (famRows ctx.σ n f).filter (fun i => L.pieceOf (roundCenter ctx.σ n i) = P))
    (fun _ _ => filter_subset _ _) (staticPieceRows_disjoint_on L _ _ _)
    vs rs js es hes hesv hesr hMs zs Ds hSs hDs vt rt jt et het hetv hetr hMt zt Dt hSt hDt

public theorem step13Leg_expected_le_ctx (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ)
    {rounds Ss St : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * ctx.σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) (hn : 1 ≤ n)
    (ch : OrderChoices (Fin n)) (jr : Fin rounds)
    (vs : RoundPathView) (rs : ℤ) (js : Fin rounds)
    (es : Fin ((2 * ctx.σ + 1) * n) → Fin ((2 * ctx.σ + 1) * n))
    (hes : Set.InjOn es (famRows ctx.σ n .previousFull))
    (hesv : ∀ i ∈ famRows ctx.σ n .previousFull, es i ∈ viewRows (roundTag ctx.σ n) vs)
    (hesr : ∀ i ∈ famRows ctx.σ n .previousFull, ∀ x,
      unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x =
        unitRow ctx.point ctx.kind rs ctx.σ (es i) x)
    (hMs : 0 < (viewRows (roundTag ctx.σ n) vs).card)
    (zs : Fin Ss → Fin (viewRows (roundTag ctx.σ n) vs).card) (Ds : ℕ)
    (hSs : shrinkS 25 8 n ≤ Ss) (hDs : n ≤ shrinkB 25 8 * 2 ^ Ds)
    (vt : RoundPathView) (hvt : RoundRowFamily.cumulative ctx.σ ∈ vt.families)
    (jt : Fin rounds) (hMt : 0 < (viewRows (roundTag ctx.σ n) vt).card)
    (zt : Fin St → Fin (viewRows (roundTag ctx.σ n) vt).card) (Dt : ℕ)
    (hSt : shrinkS 25 8 n ≤ St) (hDt : n ≤ shrinkB 25 8 * 2 ^ Dt) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp :
          (Fin Ds → Fin Ss → Fin (viewRows (roundTag ctx.σ n) vs).card) ×
            (Fin Dt → Fin St → Fin (viewRows (roundTag ctx.σ n) vt).card) =>
        ((∑ P ∈ largePieces74 ctx L, step13PieceCost (pieceGround74 ctx L P)
            ((famRows ctx.σ n .previousFull).filter
              (fun i => L.pieceOf (roundCenter ctx.σ n i) = P ∧ roundCenter ctx.σ n i ∈ L.bd))
            (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
            (univ.image (roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ .previousFull ch jr
              (fun k ↦ raw k ω))).card
            (viewOrder ctx.point ctx.kind rs ctx.σ vs ch zs js (fun k ↦ raw k ω) tp.1)
            (viewOrder ctx.point ctx.kind (ctx.radius j) ctx.σ vt ch zt jt (fun k ↦ raw k ω) tp.2)
            (pieceExc ((famRows ctx.σ n .previousFull).filter
                (fun i => L.pieceOf (roundCenter ctx.σ n i) = P ∧ roundCenter ctx.σ n i ∈ L.bd))
              (unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ)
              (roundRep ctx.point ctx.kind (ctx.radius j) ctx.σ .previousFull ch jr
                (fun k ↦ raw k ω))
              (pieceGround74 ctx L P))
            (fun i => boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ)
            : ℕ) : ℝ))) ∂μ ≤
      ENNReal.ofReal ((∑ P ∈ largePieces74 ctx L, (pieceGround74 ctx L P).card : ℕ) +
        repBudget n ρ + 2 * runBudget n ρ + excBudget n ρ + 2 * (layerCountUniv ctx L j : ℝ)) := by
  refine (step13Leg_expected_le independent meas ρ ρPos ρLe miss hn ctx.point ctx.kind ch
    (ctx.radius j) jr (largePieces74 ctx L) (pieceGround74 ctx L)
    (fun P => (famRows ctx.σ n .previousFull).filter
      (fun i => L.pieceOf (roundCenter ctx.σ n i) = P ∧ roundCenter ctx.σ n i ∈ L.bd))
    (fun _ _ => filter_subset _ _) (boundaryPieceRows_disjoint L _ _ _)
    vs rs js es hes hesv hesr hMs zs Ds hSs hDs vt ctx.sigmaPos hvt jt hMt zt Dt hSt hDt
    (fun i => boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ)
    (handoff_unitRow_insert ctx.point ctx.kind ctx.sigmaPos ctx.cover
      (ctx.radius_spec.1 j))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hB : ((∑ P ∈ largePieces74 ctx L, ∑ i ∈ (famRows ctx.σ n .previousFull).filter
      (fun i => L.pieceOf (roundCenter ctx.σ n i) = P ∧ roundCenter ctx.σ n i ∈ L.bd),
      (boundaryInsertions ctx.graph (ctx.radius j) (roundCenter ctx.σ n i) univ).card : ℕ) : ℝ) ≤
      (layerCountUniv ctx L j : ℝ) := by
    exact_mod_cast step13_insertions_le_layerCountUniv ctx L j
  linarith

public theorem step3_source_transport (ctx : Section74Context n) (j : ℕ) :
    Set.InjOn (handoffRow ctx.σ n) (famRows ctx.σ n .previousFull) ∧
      (∀ i ∈ famRows ctx.σ n .previousFull,
        handoffRow ctx.σ n i ∈ viewRows (roundTag ctx.σ n) (.auxiliary ctx.σ)) ∧
      ∀ i ∈ famRows ctx.σ n .previousFull, ∀ x,
        unitRow ctx.point ctx.kind (ctx.radius (j + 1)) ctx.σ i x =
          unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (handoffRow ctx.σ n i) x := by
  obtain ⟨pos, succ, -⟩ := ctx.radius_spec
  refine ⟨handoffRow_injOn ctx.σ, fun i _ => handoffRow_mem_viewRows ctx.sigmaPos
    (by simp [RoundPathView.families]) i, fun i hi x => ?_⟩
  have mem : i ∈ viewRows (roundTag ctx.σ n) .previousFull :=
    mem_filter.mpr ⟨mem_univ _, by rw [(mem_filter.mp hi).2]; simp [RoundPathView.families]⟩
  unfold unitRow
  rw [succ j]
  exact roundBallBit_handoff (thresholdGraph ctx.point 1) ctx.kind ctx.sigmaPos ctx.cover (pos j) id
    mem x

end Leg

#print axioms card_mul_le_of_large
#print axioms largePieces74_card_mul_le
#print axioms largePieces74_card_le_div
#print axioms sum_pieceGround74_le
#print axioms sum_pieceGround74_mul_le
#print axioms sum_pieceGround74_le_div
#print axioms sum_boundaryInsertions_radius_le
#print axioms sum_layerCountUniv_le
#print axioms sum_large_boundary_eq
#print axioms sum_layerCountUniv_le_boundary
#print axioms sum_legPieceCost_le
#print axioms sum_piece_localRuns_insert_le
#print axioms sum_step13PieceCost_le
#print axioms excBudget_nonneg
#print axioms repBudget_nonneg
#print axioms runBudget_nonneg
#print axioms viewRunsBound_le_runBudget
#print axioms totalRuns_transport_le
#print axioms view_expected_runs_transport_le
#print axioms view_expected_runs_le
#print axioms view_expected_runs_le_runBudget
#print axioms view_family_expected_runs_le_runBudget
#print axioms uavg_pair_le
#print axioms lintegral_leg_le
#print axioms ennreal_budget_eq
#print axioms repBudget_eq
#print axioms lintegral_rows_mul_q_le
#print axioms lintegral_sum_exc_le
#print axioms conversionLeg_expected_le
#print axioms handoffRow_injOn
#print axioms handoffRow_mem_viewRows
#print axioms handoff_unitRow_insert
#print axioms step13Leg_expected_le
#print axioms staticPieceRows_disjoint_on
#print axioms boundaryPieceRows_disjoint
#print axioms step13_insertions_le_layerCountUniv
#print axioms conversionLeg_expected_le_ctx
#print axioms step13Leg_expected_le_ctx
#print axioms step3_source_transport

end ImproveAudit
