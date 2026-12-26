module

public import Imp11GlobalBudgetAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory
open scoped ENNReal

section View

variable {m : ℕ}

@[expose] public noncomputable def viewIdx (tag : Fin m → RoundRowFamily) (v : RoundPathView)
    (k : Fin (viewRows tag v).card) : Fin m :=
  ((viewRows tag v).equivFin.symm k).1

public theorem viewIdx_injective (tag : Fin m → RoundRowFamily) (v : RoundPathView) :
    Function.Injective (viewIdx tag v) := fun _ _ h =>
  (viewRows tag v).equivFin.symm.injective (Subtype.ext h)

public theorem viewIdx_mem (tag : Fin m → RoundRowFamily) (v : RoundPathView)
    (k : Fin (viewRows tag v).card) : viewIdx tag v k ∈ viewRows tag v :=
  ((viewRows tag v).equivFin.symm k).2

public theorem sum_viewIdx {β : Type*} [AddCommMonoid β] (tag : Fin m → RoundRowFamily)
    (v : RoundPathView) (f : Fin m → β) :
    ∑ k, f (viewIdx tag v k) = ∑ i ∈ viewRows tag v, f i := by
  unfold viewIdx
  rw [Equiv.sum_comp (viewRows tag v).equivFin.symm (fun x => f x.1)]
  exact Finset.sum_coe_sort _ _

public theorem totalRuns_viewIdx {X : Type*} (tag : Fin m → RoundRowFamily) (v : RoundPathView)
    (row : Fin m → X → Bool) (π : List X) :
    totalRuns univ (fun k x => row (viewIdx tag v k) x) π = totalRuns (viewRows tag v) row π := by
  unfold totalRuns
  exact sum_viewIdx tag v (fun i => rowRuns (row i) π)

end View

section Round

variable {n : ℕ}

@[expose] public noncomputable def viewRow (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (v : RoundPathView) (k : Fin (viewRows (roundTag σ n) v).card) (x : Fin n) : Bool :=
  roundBallBit (thresholdGraph point 1) kind r (roundTag σ n (viewIdx (roundTag σ n) v k))
    (roundCenter σ n (viewIdx (roundTag σ n) v k)) x

public theorem viewRow_dualTraceBound (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ)
    (σ : ℕ) (v : RoundPathView) (Y : Finset (Fin n)) :
    DualTraceBound Y (viewRow point kind r σ v) 25 8 := by
  intro R
  exact unitThreshold_roundView_dualTraces_le point kind r Y
    (fun k => roundTag σ n (viewIdx (roundTag σ n) v k))
    (fun k => roundCenter σ n (viewIdx (roundTag σ n) v k)) v R
    (fun k _ => (mem_filter.mp (viewIdx_mem (roundTag σ n) v k)).2)

public theorem famRows_subset_viewRows (σ : ℕ) {f : RoundRowFamily} {v : RoundPathView}
    (hf : f ∈ v.families) : famRows σ n f ⊆ viewRows (roundTag σ n) v := by
  intro i hi
  have h := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, by rw [h]; exact hf⟩

public theorem totalRuns_fam_le_view {X : Type*} (σ : ℕ) {f : RoundRowFamily}
    {v : RoundPathView} (hf : f ∈ v.families) (row : Fin ((2 * σ + 1) * n) → X → Bool)
    (π : List X) :
    totalRuns (famRows σ n f) row π ≤
      totalRuns univ (fun k x => row (viewIdx (roundTag σ n) v k) x) π := by
  rw [totalRuns_viewIdx]
  exact sum_le_sum_of_subset (famRows_subset_viewRows σ hf)

public theorem cumulative_mem_auxiliary (t : ℕ) :
    RoundRowFamily.cumulative t ∈ (RoundPathView.auxiliary t).families := by
  simp [RoundPathView.families]

public theorem viewDraw_law {rounds σ : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ)
    (ρLe : ρ ≤ n) (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (v : RoundPathView) :
    let draw := fun (k : Fin (viewRows (roundTag σ n) v).card) ω ↦
      raw (roundTableIndex j (viewIdx (roundTag σ n) v k)) ω
    iIndepFun draw μ ∧ (∀ k, Measurable (draw k)) ∧
      (∀ k, μ (draw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n)) ∧
      ∑ k, μ (draw k ⁻¹' {true}) ≤ ENNReal.ofReal (3 * ρ) := by
  intro draw
  have hn : (0 : ℝ) < n := lt_of_lt_of_le ρPos ρLe
  have pLe : ρ / n ≤ 1 := (div_le_one hn).mpr ρLe
  have inj : Function.Injective (fun k => roundTableIndex j (viewIdx (roundTag σ n) v k)) :=
    (roundTableIndex_injective j).comp (viewIdx_injective _ v)
  refine ⟨iIndepFun_reindex independent inj, fun k => meas _, fun k => miss _, ?_⟩
  have hit : ∀ k, μ (draw k ⁻¹' {true}) = ENNReal.ofReal (ρ / n) := by
    intro k
    have compl : draw k ⁻¹' {true} = (draw k ⁻¹' {false})ᶜ := by
      ext ω
      simp
    rw [compl, prob_compl_eq_one_sub (meas _ (measurableSet_singleton false)), miss,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith : (0 : ℝ) ≤ 1 - ρ / n)]
    congr 1
    ring
  have rowsLe : (viewRows (roundTag σ n) v).card ≤ 3 * n :=
    viewRows_card_le (roundTag σ n) v n (fun f _ => roundTag_card_le σ n f)
  calc
    _ = (viewRows (roundTag σ n) v).card * ENNReal.ofReal (ρ / n) := by
      rw [Finset.sum_congr rfl fun k _ ↦ hit k]
      simp
    _ ≤ ((3 * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal (ρ / n) := by gcongr
    _ = ENNReal.ofReal (3 * ρ) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      push_cast
      field_simp

public theorem step12_expected_runs_le {rounds σ S : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (ρ : ℝ) (ρPos : 0 < ρ) (ρLe : ρ ≤ n)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) = ENNReal.ofReal (1 - ρ / n))
    (j : Fin rounds) (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (r : ℤ) (t : ℕ)
    (ch : OrderChoices (Fin n))
    (hM : 0 < (viewRows (roundTag σ n) (.auxiliary t)).card) (hn : 1 ≤ n)
    (z : Fin S → Fin (viewRows (roundTag σ n) (.auxiliary t)).card) (D : ℕ)
    (hS : shrinkS 25 8 (univ : Finset (Fin n)).card ≤ S)
    (hD : (univ : Finset (Fin n)).card ≤ shrinkB 25 8 * 2 ^ D) :
    ∫⁻ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S →
          Fin (viewRows (roundTag σ n) (.auxiliary t)).card =>
        (totalRuns (famRows σ n (.cumulative t))
          (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
            (roundCenter σ n i) x)
          (finalOrder ch (viewRow point kind r σ (.auxiliary t)) 25 8
            (fun k ↦ raw (roundTableIndex j (viewIdx (roundTag σ n) (.auxiliary t) k)) ω)
            (extTape z tp) univ) : ℝ))) ∂μ ≤
      (viewRows (roundTag σ n) (.auxiliary t)).card * μ Set.univ + (1 / 2 : ℝ≥0∞) *
        (ENNReal.ofReal ((viewRows (roundTag σ n) (.auxiliary t)).card *
            ((25 : ℕ) : ℝ) ^ (1 - 1 / ((8 : ℕ) : ℝ)) * logFactor 25 8 n) *
            (ENNReal.ofReal (3 * ρ) + (8 - 1 : ℕ)) ^ (8 - 1) +
          2 * n * ENNReal.ofReal ((2 * Real.log n + 1) / (ρ / n) + 1)) := by
  obtain ⟨indep, measv, missv, mean⟩ :=
    viewDraw_law independent meas ρ ρPos ρLe miss j (.auxiliary t)
  have hnr : (0 : ℝ) < n := lt_of_lt_of_le ρPos ρLe
  have pPos : 0 < ρ / n := div_pos ρPos hnr
  have pLe : ρ / n ≤ 1 := (div_le_one hnr).mpr ρLe
  set vrow := viewRow point kind r σ (.auxiliary t)
  set vdraw := fun (k : Fin (viewRows (roundTag σ n) (.auxiliary t)).card) ω ↦
    raw (roundTableIndex j (viewIdx (roundTag σ n) (.auxiliary t) k)) ω
  have step : ∀ ω, ENNReal.ofReal (uavg (fun tp : Fin D → Fin S →
        Fin (viewRows (roundTag σ n) (.auxiliary t)).card =>
      (totalRuns (famRows σ n (.cumulative t))
        (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i)
          (roundCenter σ n i) x)
        (finalOrder ch vrow 25 8 (fun k ↦ vdraw k ω) (extTape z tp) univ) : ℝ))) ≤
      ENNReal.ofReal (uavg (fun tp : Fin D → Fin S →
        Fin (viewRows (roundTag σ n) (.auxiliary t)).card =>
      (totalRuns univ vrow (finalOrder ch vrow 25 8 (fun k ↦ vdraw k ω) (extTape z tp) univ)
        : ℝ))) := by
    intro ω
    apply ENNReal.ofReal_le_ofReal
    apply uavg_mono
    intro tp
    exact Nat.cast_le.mpr (totalRuns_fam_le_view (n := n) σ (cumulative_mem_auxiliary t)
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (roundTag σ n i) (roundCenter σ n i) x)
      _)
  refine (lintegral_mono step).trans ?_
  refine (lintegral_finalOrder_runs_le (P := μ) (membership := vrow) (ch := ch) (c := 25) (d := 8)
    z D univ measv hM).trans ?_
  gcongr
  exact lintegral_finalOrder_cost_le ch vrow 25 8 hM (by norm_num) (by norm_num) hn (by simp)
    (viewRow_dualTraceBound point kind r σ _ univ) z D hS hD indep measv (ρ / n) pPos pLe
    (fun k => le_of_eq (missv k)) _ mean

end Round

section Step13

variable {X : Type*} [DecidableEq X]

public theorem diff_insert_length_le (π : List X) (hπ : π.Nodup) (old : X → Bool)
    (ins : Finset X) :
    (π.filter (fun x => old x ≠ (old x || decide (x ∈ ins)))).length ≤ ins.card := by
  have hnd : (π.filter (fun x => old x ≠ (old x || decide (x ∈ ins)))).Nodup := hπ.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun x hx => ?_
  have hx' := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  by_contra hxi
  simp [hxi] at hx'

public theorem step13_runs_le (π : List X) (hπ : π.Nodup) (old : X → Bool) (ins : Finset X) :
    rowRuns old π ≤ rowRuns (fun x => old x || decide (x ∈ ins)) π + ins.card ∧
      rowRuns (fun x => old x || decide (x ∈ ins)) π ≤ rowRuns old π + ins.card := by
  have hd := diff_insert_length_le π hπ old ins
  refine ⟨(rowRuns_le_add_diff old _ π).trans (Nat.add_le_add_left hd _),
    (rowRuns_le_add_diff _ old π).trans ?_⟩
  have : (π.filter (fun x => (old x || decide (x ∈ ins)) ≠ old x)).length =
      (π.filter (fun x => old x ≠ (old x || decide (x ∈ ins)))).length := by
    congr 1
    exact List.filter_congr fun x _ => by
      rcases Bool.eq_false_or_eq_true (old x) with h | h <;> by_cases hx : x ∈ ins <;> simp [h, hx]
  omega

public theorem step13_boundary_runs_le {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℤ) (s : Fin n)
    (region : Finset (Fin n)) (π : List (Fin n)) (hπ : π.Nodup) (old : Fin n → Bool) :
    rowRuns (fun x => old x || decide (x ∈ boundaryInsertions G r s region)) π ≤
      rowRuns old π + (boundaryInsertions G r s univ).card :=
  (step13_runs_le π hπ old _).2.trans
    (Nat.add_le_add_left (boundaryInsertions_card_le_univ G r s region) _)

end Step13

#print axioms viewRow_dualTraceBound
#print axioms totalRuns_fam_le_view
#print axioms viewDraw_law
#print axioms step12_expected_runs_le
#print axioms step13_runs_le
#print axioms step13_boundary_runs_le

end ImproveAudit
