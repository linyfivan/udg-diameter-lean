module

public import RankArcWorklistAudit
public import RamWordExec

namespace BaselineAudit

open UDG.Ram

public theorem execRankArcWorkLoop {w : ℕ} {tape : BitTape} {cursor : ℕ}
    (avoid : Bool) (R x y : ℝ) (lo hi overhead : ℕ) (body : Stmt)
    (ready : List RankArcWork → Store w → Prop) (stable : Store w → Store w → Prop)
    (stableRefl : ∀ s, stable s s)
    (stableTrans : ∀ {s t u}, stable s t → stable t u → stable s u)
    (oneFits : 1 < 2 ^ w)
    (readyTest : ∀ pending σ, ready pending σ →
      σ.reg 7 = some (comparisonWord w !pending.isEmpty))
    (readyResult : ∀ pending σ, ready pending σ → σ.reg 6 = some (comparisonWord w true))
    (visit : ∀ item tail σ, ready (item :: tail) σ →
      ∃ (k : ℕ) (out : Store w), Exec tape body σ cursor k (.normal out cursor) ∧ stable σ out ∧
        match stepRankArcWork avoid R x y lo hi item tail with
        | none => out.reg 7 = some (.word 0) ∧ out.reg 6 = some (comparisonWord w false) ∧ k ≤ overhead
        | some next => ready next out ∧ k + 10 * tail.length ≤ overhead + 10 * next.length)
    (pending : List RankArcWork) {σ : Store w} (initial : ready pending σ) :
    ∃ (k : ℕ) (out : Store w),
      Exec tape (.loop 7 body) σ cursor k (.normal out cursor) ∧ stable σ out ∧
      out.reg 6 = some (comparisonWord w (runRankArcWork avoid R x y lo hi pending).1) ∧
      k + 10 * pending.length ≤ (overhead + 12) * rankArcWorkBudget lo hi pending + 1 := by
  have nonzero : (1 : BitVec w) ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits] at this
  induction pending using runRankArcWork.induct avoid R x y lo hi generalizing σ with
  | case1 =>
    have stop : σ.reg 7 = some (.word 0) := by simpa [comparisonWord] using readyTest [] σ initial
    refine ⟨1, σ, Exec.loopExit stop, stableRefl σ, ?_, by simp [rankArcWorkBudget]⟩
    simpa [runRankArcWork] using readyResult [] σ initial
  | case2 item tail failed =>
    have start : σ.reg 7 = some (.word 1) := by
      simpa [comparisonWord] using readyTest (item :: tail) σ initial
    obtain ⟨k, out, run, update, follow⟩ := visit item tail σ initial
    simp only [failed] at follow
    obtain ⟨stop, result, charged⟩ := follow
    have runLoop : Exec tape (.loop 7 body) σ cursor (k + 2 + 1) (.normal out cursor) :=
      Exec.loopNormal start nonzero run (Exec.loopExit stop)
    have budget := rankArcWork_length_le_budget lo hi (item :: tail)
    have positive : 1 ≤ rankArcWorkBudget lo hi (item :: tail) := by
      simpa only [failed] using stepRankArcWork_budget avoid R x y lo hi item tail
    have basePaid := Nat.mul_le_mul_left (overhead + 2) positive
    have stackPaid := Nat.mul_le_mul_left 10 budget
    refine ⟨_, out, runLoop, update, ?_, ?_⟩
    · rwa [runRankArcWork, failed]
    · rw [show overhead + 12 = (overhead + 2) + 10 by omega, Nat.add_mul]
      rw [Nat.mul_one] at basePaid
      omega
  | case3 item tail next continued ih =>
    have start : σ.reg 7 = some (.word 1) := by
      simpa [comparisonWord] using readyTest (item :: tail) σ initial
    obtain ⟨k, out, run, update, follow⟩ := visit item tail σ initial
    simp only [continued] at follow
    obtain ⟨last, result, rest, preserved, value, bound⟩ := ih follow.1
    have installed := follow.2
    have budget : 1 + rankArcWorkBudget lo hi next = rankArcWorkBudget lo hi (item :: tail) := by
      simpa only [continued] using stepRankArcWork_budget avoid R x y lo hi item tail
    refine ⟨_, result, Exec.loopNormal start nonzero run rest, stableTrans update preserved, ?_, ?_⟩
    · rwa [runRankArcWork, continued]
    · rw [← budget, Nat.mul_add, Nat.mul_one]
      simp only [List.length_cons]
      omega

#print axioms execRankArcWorkLoop

end BaselineAudit
