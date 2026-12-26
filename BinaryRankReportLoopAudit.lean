module

public import BinaryRankWorklistAudit
public import RamWordExec

namespace BaselineAudit

open UDG.Ram

public theorem execBinaryReportLoop {w : ℕ} {tape : BitTape} {cursor : ℕ}
    (classify : ℕ → ℕ → Option Bool) (overhead : ℕ) (body : Stmt)
    (ready : List ReportFrame → List (ℕ × ℕ) → Store w → Prop)
    (stable : Store w → Store w → Prop)
    (stableRefl : ∀ s, stable s s)
    (stableTrans : ∀ {s t u}, stable s t → stable t u → stable s u)
    (readyTest : ∀ frames emitted σ, ready frames emitted σ →
      ∃ v : BitVec w, σ.reg 7 = some (.word v) ∧ (v = 0 ↔ frames = []))
    (visit : ∀ f tail emitted σ, ready (f :: tail) emitted σ →
      ∃ (k : ℕ) (out : Store w), Exec tape body σ cursor k (.normal out cursor) ∧ stable σ out ∧
        ready (reportStep classify f tail).1 (emitted ++ (reportStep classify f tail).2.toList) out ∧
        k ≤ overhead)
    (frames : List ReportFrame) (emitted : List (ℕ × ℕ)) {σ : Store w}
    (initial : ready frames emitted σ) :
    ∃ (k : ℕ) (out : Store w),
      Exec tape (.loop 7 body) σ cursor k (.normal out cursor) ∧ stable σ out ∧
      ready [] (emitted ++ reportFrames classify frames) out ∧
      k ≤ (overhead + 2) * frameVisits classify frames + 1 := by
  induction hv : frameVisits classify frames using Nat.strong_induction_on
    generalizing frames emitted σ with
  | _ n ih =>
    cases frames with
    | nil =>
      obtain ⟨v, test, empty⟩ := readyTest [] emitted σ initial
      have zero : v = 0 := empty.mpr rfl
      subst zero
      refine ⟨1, σ, Exec.loopExit test, stableRefl σ, by simpa [reportFrames] using initial, by omega⟩
    | cons f tail =>
      obtain ⟨v, test, empty⟩ := readyTest (f :: tail) emitted σ initial
      have nonzero : v ≠ 0 := fun h ↦ by simpa using empty.mp h
      obtain ⟨k, mid, run, update, next, cost⟩ := visit f tail emitted σ initial
      have visits := reportStep_visits classify f tail
      obtain ⟨rest, out, loop, preserved, final, bound⟩ :=
        ih _ (by omega) _ _ next rfl
      refine ⟨k + 2 + rest, out, Exec.loopNormal test nonzero run loop,
        stableTrans update preserved, ?_, ?_⟩
      · rw [reportStep_output classify f tail, ← List.append_assoc]
        exact final
      · rw [← hv, visits, Nat.mul_add, Nat.mul_one]
        omega

#print axioms execBinaryReportLoop

end BaselineAudit
