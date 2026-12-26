module

public import Imp11GlobalBudgetAudit
public import Section74RoundHandoffAudit
public import Section74ContextAudit

namespace ImproveAudit

open Finset BaselineAudit MeasureTheory ProbabilityTheory

public theorem slotFamily_ne_cumulative_zero (σ : ℕ) (s : Fin (2 * σ + 1)) :
    slotFamily σ s ≠ .cumulative 0 := by
  intro h
  unfold slotFamily at h
  split_ifs at h with h0 h1 <;>
    first
    | cases h
    | (simp only [RoundRowFamily.cumulative.injEq] at h; omega)

public theorem roundTag_ne_cumulative_zero (σ n : ℕ) (i : Fin ((2 * σ + 1) * n)) :
    roundTag σ n i ≠ .cumulative 0 :=
  slotFamily_ne_cumulative_zero σ _

public theorem famRows_cumulative_zero (σ n : ℕ) : famRows σ n (.cumulative 0) = ∅ := by
  ext i
  simp [famRows, roundTag_ne_cumulative_zero]

public theorem viewRows_cumulative_zero (σ n : ℕ) :
    viewRows (roundTag σ n) (.cumulative 0) = ∅ := by
  ext i
  simp [viewRows, RoundPathView.families, roundTag_ne_cumulative_zero]

public theorem viewRows_auxiliary_one (σ n : ℕ) :
    viewRows (roundTag σ n) (.auxiliary 1) =
      famRows σ n (.typed 1) ∪ famRows σ n (.cumulative 1) := by
  ext i
  simp [viewRows, RoundPathView.families, famRows, roundTag_ne_cumulative_zero]

public theorem roundTableIndex_ne_of_tag_ne {rounds σ n : ℕ} (j : Fin rounds)
    {a b : Fin ((2 * σ + 1) * n)} (h : roundTag σ n a ≠ roundTag σ n b) :
    roundTableIndex j a ≠ roundTableIndex j b := fun e ↦ h (by rw [roundTableIndex_injective j e])

public theorem roundBits_indep_of_tag_ne {rounds σ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (j : Fin rounds) {a b : Fin ((2 * σ + 1) * n)}
    (h : roundTag σ n a ≠ roundTag σ n b) :
    IndepFun (raw (roundTableIndex j a)) (raw (roundTableIndex j b)) μ :=
  independent.indepFun (roundTableIndex_ne_of_tag_ne j h)

public theorem typed_one_cumulative_one_indep {rounds σ n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {raw : Fin (rounds * ((2 * σ + 1) * n)) → Ω → Bool}
    (independent : iIndepFun raw μ) (j : Fin rounds) (G : SimpleGraph (Fin n)) (kind : Fin n → ℕ)
    (r : ℤ) {a b : Fin ((2 * σ + 1) * n)} (ha : roundTag σ n a = .typed 1)
    (hb : roundTag σ n b = .cumulative 1) (same : roundCenter σ n a = roundCenter σ n b) :
    roundBallRow G kind r (roundTag σ n a) (roundCenter σ n a) =
        roundBallRow G kind r (roundTag σ n b) (roundCenter σ n b) ∧
      IndepFun (raw (roundTableIndex j a)) (raw (roundTableIndex j b)) μ := by
  refine ⟨?_, roundBits_indep_of_tag_ne independent j (by rw [ha, hb]; simp)⟩
  rw [ha, hb, same, cumulative_one_eq_typed_one]

public theorem ctx_handoff_semantics {n : ℕ} (ctx : Section74Context n) (j : ℕ)
    (lt : j + 1 < ctx.rounds) {i : Fin ((2 * ctx.σ + 1) * n)}
    (mem : i ∈ viewRows (roundTag ctx.σ n) .previousFull) :
    roundTag ctx.σ n (handoffRow ctx.σ n i) = .cumulative ctx.σ ∧
      roundTableIndex (rounds := ctx.rounds) ⟨j + 1, lt⟩ i =
        roundTableIndex ⟨j, by omega⟩ (handoffRow ctx.σ n i) ∧
      ∀ v, ctx.rowMatrix (j + 1) i v = ctx.rowMatrix j (handoffRow ctx.σ n i) v := by
  obtain ⟨pos, succ, -⟩ := ctx.radius_spec
  refine ⟨roundTag_handoffRow ctx.sigmaPos i, roundTableIndex_handoff ctx.sigmaPos j lt mem,
    fun v ↦ ?_⟩
  simp only [Section74Context.rowMatrix, Section74Context.tag, Section74Context.center]
  rw [succ j]
  exact roundBallBit_handoff ctx.graph ctx.kind ctx.sigmaPos ctx.cover (pos j) id mem v

end ImproveAudit

#print axioms ImproveAudit.slotFamily_ne_cumulative_zero
#print axioms ImproveAudit.famRows_cumulative_zero
#print axioms ImproveAudit.viewRows_cumulative_zero
#print axioms ImproveAudit.viewRows_auxiliary_one
#print axioms ImproveAudit.roundBits_indep_of_tag_ne
#print axioms ImproveAudit.typed_one_cumulative_one_indep
#print axioms ImproveAudit.ctx_handoff_semantics
