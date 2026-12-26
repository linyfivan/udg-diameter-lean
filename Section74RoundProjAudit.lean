module

public import Section74MaxCrossAudit

namespace BaselineAudit

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public theorem iIndepFun_reindex {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {raw : J → Ω → Bool} (independent : iIndepFun raw μ) {idx : I → J}
    (injective : Function.Injective idx) :
    iIndepFun (fun i ↦ raw (idx i)) μ :=
  independent.precomp injective

public theorem reindex_law {I J Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {raw : J → Ω → Bool} (independent : iIndepFun raw μ) (meas : ∀ j, Measurable (raw j))
    (q : ℝ≥0∞) (miss : ∀ j, μ (raw j ⁻¹' {false}) ≤ q) {idx : I → J}
    (injective : Function.Injective idx) :
    iIndepFun (fun i ↦ raw (idx i)) μ ∧ (∀ i, Measurable (raw (idx i))) ∧
      ∀ i, μ (raw (idx i) ⁻¹' {false}) ≤ q :=
  ⟨iIndepFun_reindex independent injective, fun i ↦ meas (idx i), fun i ↦ miss (idx i)⟩

#print axioms iIndepFun_reindex
#print axioms reindex_law

@[expose] public def slotFamily (σ : ℕ) (s : Fin (2 * σ + 1)) : RoundRowFamily :=
  if s.val = 0 then .previousFull
  else if s.val ≤ σ then .typed s.val
  else .cumulative (s.val - σ)

public theorem slotFamily_injective (σ : ℕ) : Function.Injective (slotFamily σ) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  unfold slotFamily at h
  split_ifs at h <;>
    simp (config := { failIfUnchanged := false }) only [
      RoundRowFamily.typed.injEq, RoundRowFamily.cumulative.injEq] at h <;> omega

public theorem slotFamily_last {σ : ℕ} (positive : 0 < σ) :
    slotFamily σ (Fin.last (2 * σ)) = .cumulative σ := by
  unfold slotFamily
  simp only [Fin.val_last]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  congr 1
  omega

public theorem exists_slotFamily (σ : ℕ) (f : RoundRowFamily)
    (scheduled : f = .previousFull ∨
      ∃ t, 1 ≤ t ∧ t ≤ σ ∧ (f = .typed t ∨ f = .cumulative t)) :
    ∃ s, slotFamily σ s = f := by
  rcases scheduled with rfl | ⟨t, low, high, rfl | rfl⟩
  · exact ⟨⟨0, by omega⟩, by simp [slotFamily]⟩
  · refine ⟨⟨t, by omega⟩, ?_⟩
    simp only [slotFamily]
    rw [ite_eq_right (by omega), ite_eq_left high]
  · refine ⟨⟨σ + t, by omega⟩, ?_⟩
    simp only [slotFamily]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 1
    omega

@[expose] public def roundTag (σ n : ℕ) (i : Fin ((2 * σ + 1) * n)) : RoundRowFamily :=
  slotFamily σ (finProdFinEquiv.symm i).1

@[expose] public def roundCenter (σ n : ℕ) (i : Fin ((2 * σ + 1) * n)) : Fin n :=
  (finProdFinEquiv.symm i).2

@[simp] public theorem roundTag_local (σ n : ℕ) (s : Fin (2 * σ + 1)) (c : Fin n) :
    roundTag σ n (finProdFinEquiv (s, c)) = slotFamily σ s := by
  simp [roundTag]

@[simp] public theorem roundCenter_local (σ n : ℕ) (s : Fin (2 * σ + 1)) (c : Fin n) :
    roundCenter σ n (finProdFinEquiv (s, c)) = c := by
  simp [roundCenter]

public theorem roundTag_center_injective {σ n : ℕ} {a b : Fin ((2 * σ + 1) * n)}
    (sameTag : roundTag σ n a = roundTag σ n b) (sameCenter : roundCenter σ n a = roundCenter σ n b) :
    a = b := by
  apply finProdFinEquiv.symm.injective
  exact Prod.ext (slotFamily_injective σ sameTag) sameCenter

public theorem exists_roundRow (σ n : ℕ) (f : RoundRowFamily)
    (scheduled : f = .previousFull ∨
      ∃ t, 1 ≤ t ∧ t ≤ σ ∧ (f = .typed t ∨ f = .cumulative t)) (c : Fin n) :
    ∃ i, roundTag σ n i = f ∧ roundCenter σ n i = c := by
  obtain ⟨s, hs⟩ := exists_slotFamily σ f scheduled
  exact ⟨finProdFinEquiv (s, c), by simp [hs], by simp⟩

public theorem roundTag_card_le (σ n : ℕ) (f : RoundRowFamily) :
    (Finset.univ.filter (fun i ↦ roundTag σ n i = f)).card ≤ n := by
  calc
    _ ≤ (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_le_card_of_injOn (roundCenter σ n)
      · intro i _
        simp
      · intro a ha b hb same
        have ta := (Finset.mem_filter.mp ha).2
        have tb := (Finset.mem_filter.mp hb).2
        exact roundTag_center_injective (ta.trans tb.symm) same
    _ = n := by simp

#print axioms slotFamily_injective
#print axioms slotFamily_last
#print axioms exists_slotFamily
#print axioms roundTag_local
#print axioms roundCenter_local
#print axioms roundTag_center_injective
#print axioms exists_roundRow
#print axioms roundTag_card_le

@[expose] public def roundSource {rounds σ n : ℕ} (j : Fin rounds) (i : Fin ((2 * σ + 1) * n)) :
    Fin rounds × Fin ((2 * σ + 1) * n) :=
  if (finProdFinEquiv.symm i).1.val = 0 ∧ 0 < j.val then
    (⟨j.val - 1, by omega⟩, finProdFinEquiv (Fin.last (2 * σ), (finProdFinEquiv.symm i).2))
  else (j, i)

@[expose] public def roundTableIndex {rounds σ n : ℕ} (j : Fin rounds)
    (i : Fin ((2 * σ + 1) * n)) : Fin (rounds * ((2 * σ + 1) * n)) :=
  finProdFinEquiv (roundSource j i)

public theorem roundTableIndex_injective {rounds σ n : ℕ} (j : Fin rounds) :
    Function.Injective (roundTableIndex (σ := σ) (n := n) j) := by
  intro a b h
  have same := finProdFinEquiv.injective h
  unfold roundSource at same
  split_ifs at same with ha hb hb
  · obtain ⟨-, centers⟩ := Prod.mk.inj same
    have c := congrArg (fun x ↦ (finProdFinEquiv.symm x).2) centers
    simp only [Equiv.symm_apply_apply] at c
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (Fin.ext (ha.1.trans hb.1.symm)) c
  · have := congrArg (fun x ↦ x.1.val) same
    simp only at this
    omega
  · have := congrArg (fun x ↦ x.1.val) same
    simp only at this
    omega
  · exact (Prod.mk.inj same).2

public theorem roundTableIndex_shared {rounds σ n : ℕ} (positiveTypes : 0 < σ) (j : ℕ)
    (lt : j + 1 < rounds) (c : Fin n) :
    roundTableIndex (rounds := rounds) ⟨j + 1, lt⟩ (finProdFinEquiv (⟨0, by omega⟩, c)) =
      roundTableIndex ⟨j, by omega⟩ (finProdFinEquiv (Fin.last (2 * σ), c)) := by
  unfold roundTableIndex roundSource
  rw [ite_eq_left (by simp), ite_eq_right (by simp; omega)]
  simp

public theorem roundTableIndex_eq {rounds σ n : ℕ} {j j' : Fin rounds}
    {a b : Fin ((2 * σ + 1) * n)} (h : roundTableIndex j a = roundTableIndex j' b) :
    (j = j' ∧ a = b) ∨
      (j.val = j'.val + 1 ∧ (finProdFinEquiv.symm a).1.val = 0 ∧
        b = finProdFinEquiv (Fin.last (2 * σ), (finProdFinEquiv.symm a).2)) ∨
      (j'.val = j.val + 1 ∧ (finProdFinEquiv.symm b).1.val = 0 ∧
        a = finProdFinEquiv (Fin.last (2 * σ), (finProdFinEquiv.symm b).2)) := by
  have same := finProdFinEquiv.injective h
  unfold roundSource at same
  split_ifs at same with ha hb hb
  · obtain ⟨rounds, centers⟩ := Prod.mk.inj same
    have r := congrArg Fin.val rounds
    simp only at r
    have c := congrArg (fun x ↦ (finProdFinEquiv.symm x).2) centers
    simp only [Equiv.symm_apply_apply] at c
    refine Or.inl ⟨Fin.ext (by omega), ?_⟩
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (Fin.ext (ha.1.trans hb.1.symm)) c
  · obtain ⟨rounds, cells⟩ := Prod.mk.inj same
    have r := congrArg Fin.val rounds
    simp only at r
    exact Or.inr (Or.inl ⟨by omega, ha.1, cells.symm⟩)
  · obtain ⟨rounds, cells⟩ := Prod.mk.inj same
    have r := congrArg Fin.val rounds
    simp only at r
    exact Or.inr (Or.inr ⟨by omega, hb.1, cells⟩)
  · exact Or.inl (Prod.mk.inj same)

#print axioms roundTableIndex_injective
#print axioms roundTableIndex_shared
#print axioms roundTableIndex_eq

public theorem roundDraw_law {rounds σ n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (q : ℝ≥0∞) (miss : ∀ k, μ (raw k ⁻¹' {false}) ≤ q)
    (j : Fin rounds) :
    iIndepFun (fun i ↦ raw (roundTableIndex j i)) μ ∧
      (∀ i, Measurable (raw (roundTableIndex j i))) ∧
      ∀ i, μ (raw (roundTableIndex j i) ⁻¹' {false}) ≤ q :=
  reindex_law independent meas q miss (roundTableIndex_injective j)

public theorem lintegral_roundViewMaxCrossing_le {rounds σ n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool} (independent : iIndepFun raw μ)
    (meas : ∀ k, Measurable (raw k)) (p : ℝ) (pPos : 0 < p) (pLe : p ≤ 1)
    (miss : ∀ k, μ (raw k ⁻¹' {false}) ≤ ENNReal.ofReal (1 - p))
    (j : Fin rounds) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool) (view : RoundPathView) :
    ∫⁻ ω, (maxClassCrossing (fun i ↦ raw (roundTableIndex j i) ω)
        (viewRows (roundTag σ n) view) Finset.univ row : ℝ≥0∞) ∂μ ≤
      ENNReal.ofReal ((2 * Real.log n + 1) / p + 1) := by
  obtain ⟨indep, measurable, missBound⟩ := roundDraw_law independent meas _ miss j
  exact lintegral_viewMaxCrossing_le (roundTag σ n) (fun i ↦ raw (roundTableIndex j i)) row view
    indep measurable p pPos pLe (fun i _ ↦ missBound i)

#print axioms roundDraw_law
#print axioms lintegral_roundViewMaxCrossing_le

public theorem roundBallBit_previousFull_succ {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {σ : ℕ} (cover : ∀ v, kind v < σ) {r : ℤ} (positive : 0 < r) (s t : V) :
    roundBallBit G kind (r + 1) .previousFull s t = roundBallBit G kind r (.cumulative σ) s t := by
  have rows : roundBallRow G kind (r + 1) .previousFull s =
      roundBallRow G kind r (.cumulative σ) s := by
    rw [roundBallRow_allTypes G kind cover positive]
    simp only [roundBallRow, add_sub_cancel_right]
  simp only [roundBallBit, decide_eq_decide, rows]

public theorem roundBallBit_shared_slots {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    {σ : ℕ} (positiveTypes : 0 < σ) (cover : ∀ v, kind v < σ) {r : ℤ} (positive : 0 < r)
    (s t : V) :
    roundBallBit G kind (r + 1) (slotFamily σ ⟨0, by omega⟩) s t =
      roundBallBit G kind r (slotFamily σ (Fin.last (2 * σ))) s t := by
  rw [slotFamily_last positiveTypes]
  simpa [slotFamily] using roundBallBit_previousFull_succ G kind cover positive s t

#print axioms roundBallBit_previousFull_succ
#print axioms roundBallBit_shared_slots

end BaselineAudit
