module

public import SampleStagedCostAudit
public import TapeAudit
public import RamCostAudit
import all BaselineTarget
import all RealRam

namespace BaselineAudit

open UDG UDG.Ram UDG.Spec MeasureTheory
open scoped ENNReal

private theorem observe_returned_unique {code : Program} {K n : ℕ} {point : Input n}
    {tape : BitTape} {a b ta tb : ℕ} {ra rb : ℕ∞}
    (ha : observe code K point tape a = .returned ra ta)
    (hb : observe code K point tape b = .returned rb tb) : ra = rb := by
  cases init : initialState (wordWidth K n) point with
  | none => simp [observe, init] at ha
  | some initial =>
    simp only [observe, init] at ha hb
    rcases le_total a b with h | h
    · exact (RunPrefix.returned.inj ((returned_at_later_horizon _ _ _ h ha).symm.trans hb)).1
    · exact (RunPrefix.returned.inj ((returned_at_later_horizon _ _ _ h hb).symm.trans ha)).1.symm

public theorem returned_eq_of_ae_returned (code : Program) (K : ℕ) {n : ℕ} (point : Input n)
    (d : ℕ∞)
    (almostSure : ∀ᵐ tape ∂fairTape, ∃ steps time, observe code K point tape steps = .returned d time) :
    ∀ tape steps time result, observe code K point tape steps = .returned result time →
      result = d := by
  intro reference steps time result ret
  by_contra hne
  have subset : prefixCylinder reference steps ⊆
      {tape | ¬ ∃ steps time, observe code K point tape steps = .returned d time} := by
    intro tape same returned
    obtain ⟨other, otherTime, ret'⟩ := returned
    have agree : observe code K point tape steps = observe code K point reference steps := by
      cases init : initialState (wordWidth K n) point with
      | none => simp [observe, init]
      | some initial =>
        simp only [observe, init]
        exact runFor_eq_of_tape_prefix (machineStep code) initial tape reference steps same
    exact hne (observe_returned_unique (agree.trans ret) ret')
  have null := measure_mono_null subset (ae_iff.mp almostSure)
  rw [fairTape_prefixCylinder] at null
  exact (pow_ne_zero _ (by norm_num : (2 : ENNReal)⁻¹ ≠ 0)) null

public theorem returned_eq_of_ae_exec {st : Stmt} {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial) (d : ℕ∞)
    (almostSure : ∀ᵐ tape ∂fairTape, ∃ k, Exec tape st initial.store 0 k (.returned d)) :
    ∀ tape steps time result, observe st.toProgram K point tape steps = .returned result time →
      result = d :=
  returned_eq_of_ae_returned st.toProgram K point d (by
    filter_upwards [almostSure] with tape h
    obtain ⟨k, run⟩ := h
    exact ⟨k, k, (returns_of_exec init run).1⟩)

public theorem lasVegasInput_of_ae_exec {st : Stmt} {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial) (d : ℕ∞)
    (almostSure : ∀ᵐ tape ∂fairTape, ∃ k, Exec tape st initial.store 0 k (.returned d)) :
    (∀ tape steps, observe st.toProgram K point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe st.toProgram K point tape steps = .returned result time →
        result = d) ∧
      (∀ᵐ tape ∂fairTape, Returns st.toProgram K point tape) := by
  have returns : ∀ᵐ tape ∂fairTape, Returns st.toProgram K point tape := by
    filter_upwards [almostSure] with tape h
    obtain ⟨k, run⟩ := h
    exact (returns_of_exec init run).2.2.1
  exact ⟨noFault_of_ae_returns st.toProgram K point returns,
    returned_eq_of_ae_exec init d almostSure, returns⟩

private theorem exec_seq_prefix_inv {w : ℕ} {tape : BitTape} {pre d : Stmt}
    {σ σ0 final : Store w} {k0 k cursor : ℕ}
    (prefixRun : Exec tape pre σ 0 k0 (.normal σ0 0))
    (run : Exec tape (.seq pre d) σ 0 k (.normal final cursor)) :
    ∃ k2, k = k0 + k2 ∧ Exec tape d σ0 0 k2 (.normal final cursor) := by
  cases run with
  | seqNormal r1 r2 =>
    obtain ⟨hk, ho⟩ := r1.deterministic prefixRun
    cases ho
    subst hk
    exact ⟨_, rfl, r2⟩

public theorem lintegral_runtime_prefix_bernFamily_le {w m r work p N : ℕ} (σ σ0 : Store w)
    (pre target next : Stmt) (k0 overhead : ℕ)
    (prefixRun : ∀ tape, Exec tape pre σ 0 k0 (.normal σ0 0))
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ w) (st : BernFamilyState σ0 m r work p N)
    (compose : ∀ {tape familySteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ0 0 familySteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target σ 0 (k0 + familySteps + overhead + nextSteps) (.returned result))
    (C : (Fin N → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ0 0 k (.normal final cursor) → StoresTable final p t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    (∫⁻ tape, runtime (machineStep target.toProgram) (σ.at 0) tape ∂fairTape) ≤
      k0 + (33 * N + 1) + overhead + ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  obtain ⟨cost, meas, integral, dom⟩ :=
    bernFamilyProgram_expected_steps σ0 pos le fits apart room st
  have key := lintegral_runtime_staged_le_ae σ target (.seq pre (bernFamilyProgram work)) next
    overhead
    (fun rfirst rnext ↦ by
      obtain ⟨kb, rfl, rb⟩ := exec_seq_prefix_inv (prefixRun _) rfirst
      exact compose rb rnext)
    (by
      filter_upwards [bernFamilyProgram_ae_terminates σ0 pos le fits apart room st] with tape h
      obtain ⟨k, final, cursor, run⟩ := h
      exact ⟨k0 + k, final, cursor, Exec.seqNormal (prefixRun tape) run⟩)
    (fun tape ↦ (k0 : ℝ≥0∞) + cost tape) (measurable_const.add meas)
    (fun tape ↦ C (bernOutcomeVec m r N tape))
    (by
      filter_upwards [dom, bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room st]
        with tape hdom hout k final cursor run
      obtain ⟨kb, rfl, rb⟩ := exec_seq_prefix_inv (prefixRun tape) run
      have h := continues (bernOutcomeVec m r N tape) tape kb final cursor rb
        (fun j ↦ hout kb final cursor rb j j.isLt)
      refine ⟨?_, h.1, h.2⟩
      push_cast
      exact add_le_add (le_refl _) (hdom kb final cursor rb))
  rw [lintegral_add_left measurable_const, lintegral_const, fairTape_univ, mul_one, integral,
    lintegral_comp_bernOutcomeVec] at key
  simpa only [add_assoc] using key

private theorem initialState_store_at_zero {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial) : initial.store.at 0 = initial := by
  have pc0 : initial.pc = 0 := by
    unfold initialState at init
    split_ifs at init
    cases init
    rfl
  cases initial
  simp_all [MachineState.store, Store.at]

public theorem expectedSteps_prefix_bernFamily_le {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial)
    {m r work p N : ℕ} (σ0 : Store (wordWidth K n)) (pre target next : Stmt) (k0 overhead : ℕ)
    (prefixRun : ∀ tape, Exec tape pre initial.store 0 k0 (.normal σ0 0))
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ wordWidth K n) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ wordWidth K n) (st : BernFamilyState σ0 m r work p N)
    (compose : ∀ {tape familySteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ0 0 familySteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial.store 0 (k0 + familySteps + overhead + nextSteps)
        (.returned result))
    (C : (Fin N → Bool) → ℝ≥0∞)
    (continues : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ0 0 k (.normal final cursor) → StoresTable final p t →
        (∀ᵐ suffix ∂fairTape, ∃ k result, Exec suffix next final 0 k (.returned result)) ∧
        ∫⁻ suffix, runtime (machineStep next.toProgram) (final.at 0) suffix ∂fairTape ≤ C t) :
    expectedSteps target.toProgram K n point ≤
      k0 + (33 * N + 1) + overhead + ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  have atZero := initialState_store_at_zero init
  have h := lintegral_runtime_prefix_bernFamily_le initial.store σ0 pre target next k0 overhead
    prefixRun pos le fits apart room st compose C continues
  simpa only [expectedSteps, machineRuntime, init, atZero] using h

public theorem expectedSteps_prefix_bernFamily_tapeFree {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial)
    {m r work p N : ℕ} (σ0 : Store (wordWidth K n)) (pre target next : Stmt) (k0 overhead : ℕ)
    (prefixRun : ∀ tape, Exec tape pre initial.store 0 k0 (.normal σ0 0))
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ wordWidth K n) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ wordWidth K n) (st : BernFamilyState σ0 m r work p N)
    (compose : ∀ {tape familySteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ0 0 familySteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial.store 0 (k0 + familySteps + overhead + nextSteps)
        (.returned result))
    (d : ℕ∞) (C : (Fin N → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ0 0 k (.normal final cursor) → StoresTable final p t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix next final 0 steps (.returned d)) :
    (∀ᵐ tape ∂fairTape, ∃ k, Exec tape target initial.store 0 k (.returned d)) ∧
      expectedSteps target.toProgram K n point ≤
        k0 + (33 * N + 1) + overhead + ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  refine ⟨?_, expectedSteps_prefix_bernFamily_le init σ0 pre target next k0 overhead prefixRun
    pos le fits apart room st compose C fun t tape k final cursor run table ↦ ?_⟩
  · filter_upwards [bernFamilyProgram_ae_terminates σ0 pos le fits apart room st,
      bernFamilyProgram_output_eq_bernOutcome σ0 pos le fits apart room st] with tape h hout
    obtain ⟨k, final, cursor, run⟩ := h
    obtain ⟨steps, -, every⟩ := free (bernOutcomeVec m r N tape) tape k final cursor run
      (fun j ↦ hout k final cursor run j j.isLt)
    have shifted := (every (shiftTape cursor tape)).shift (t := cursor)
    simp only [Outcome.shiftCursor, Nat.add_zero] at shifted
    exact ⟨_, compose run shifted⟩
  · obtain ⟨steps, hle, every⟩ := free t tape k final cursor run table
    obtain ⟨returns, eq⟩ := RunsTapeFree.lintegral_runtime (next := next) (final := final)
      ⟨d, every⟩
    exact ⟨returns, eq ▸ hle⟩

public theorem mainPath_of_prefix_bernFamily_tapeFree {K n : ℕ} {point : Input n}
    {initial : MachineState (wordWidth K n)}
    (init : initialState (wordWidth K n) point = some initial)
    {m r work p N : ℕ} (σ0 : Store (wordWidth K n)) (pre target next : Stmt) (k0 overhead : ℕ)
    (prefixRun : ∀ tape, Exec tape pre initial.store 0 k0 (.normal σ0 0))
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ wordWidth K n) (apart : work + 2 ≤ p)
    (room : p + N < 2 ^ wordWidth K n) (st : BernFamilyState σ0 m r work p N)
    (compose : ∀ {tape familySteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ0 0 familySteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape target initial.store 0 (k0 + familySteps + overhead + nextSteps)
        (.returned result))
    (d : ℕ∞) (C : (Fin N → Bool) → ℝ≥0∞)
    (free : ∀ (t : Fin N → Bool) (tape : BitTape) k final cursor,
      Exec tape (bernFamilyProgram work) σ0 0 k (.normal final cursor) → StoresTable final p t →
        ∃ steps : ℕ, (steps : ℝ≥0∞) ≤ C t ∧
          ∀ suffix : BitTape, Exec suffix next final 0 steps (.returned d)) :
    (∀ tape steps, observe target.toProgram K point tape steps ≠ .faulted) ∧
      (∀ tape steps time result, observe target.toProgram K point tape steps = .returned result time →
        result = d) ∧
      (∀ᵐ tape ∂fairTape, Returns target.toProgram K point tape) ∧
      expectedSteps target.toProgram K n point ≤
        k0 + (33 * N + 1) + overhead + ∑ t : Fin N → Bool, (∏ j, bernProb m r (t j)) * C t := by
  obtain ⟨almostSure, bound⟩ := expectedSteps_prefix_bernFamily_tapeFree init σ0 pre target next
    k0 overhead prefixRun pos le fits apart room st compose d C free
  obtain ⟨noFault, value, returns⟩ := lasVegasInput_of_ae_exec init d almostSure
  exact ⟨noFault, value, returns, bound⟩

public theorem compose_seq_prefix_bernFamily {w work k0 : ℕ} {σ σ0 : Store w} {pre next : Stmt}
    (prefixRun : ∀ tape, Exec tape pre σ 0 k0 (.normal σ0 0)) :
    ∀ {tape familySteps nextSteps cursor final result},
      Exec tape (bernFamilyProgram work) σ0 0 familySteps (.normal final cursor) →
      Exec tape next final cursor nextSteps (.returned result) →
      Exec tape (.seq pre (.seq (bernFamilyProgram work) next)) σ 0
        (k0 + familySteps + 0 + nextSteps) (.returned result) := by
  intro tape familySteps nextSteps cursor final result rfamily rnext
  rw [Nat.add_zero, Nat.add_assoc]
  exact Exec.seqNormal (prefixRun tape) (Exec.seqNormal rfamily rnext)

#print axioms returned_eq_of_ae_returned
#print axioms returned_eq_of_ae_exec
#print axioms lasVegasInput_of_ae_exec
#print axioms lintegral_runtime_prefix_bernFamily_le
#print axioms expectedSteps_prefix_bernFamily_le
#print axioms expectedSteps_prefix_bernFamily_tapeFree
#print axioms mainPath_of_prefix_bernFamily_tapeFree
#print axioms compose_seq_prefix_bernFamily

end BaselineAudit
