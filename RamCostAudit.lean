module

public import RamRun
import all RamRun

namespace UDG.Ram

public theorem returned_at_later_horizon {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) {n m time : ℕ} {result : O} (le : n ≤ m)
    (ret : runFor step initial tape n = .returned result time) :
    runFor step initial tape m = .returned result time := by
  induction m, le using Nat.le_induction with
  | base => exact ret
  | succ m _ ih => rw [runFor, ih]; rfl

public theorem returned_at_recorded_time {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) {n time : ℕ} {result : O}
    (ret : runFor step initial tape n = .returned result time) :
    time ≤ n ∧ runFor step initial tape time = .returned result time := by
  induction n with
  | zero => simp [runFor] at ret
  | succ n ih =>
    rw [runFor] at ret
    cases before : runFor step initial tape n with
    | faulted => simp [before, advance] at ret
    | returned value oldTime =>
      have equality : RunPrefix.returned (State := S) value oldTime = .returned result time := by
        simpa only [before, advance] using ret
      obtain ⟨bound, observed⟩ := ih (before.trans equality)
      exact ⟨bound.trans (Nat.le_succ _), observed⟩
    | running state cursor =>
      cases action : step state <;> simp [before, advance, action] at ret
      obtain ⟨eqResult, eqTime⟩ := ret
      subst time
      exact ⟨le_rfl, by simp [runFor, before, advance, action, eqResult]⟩

public theorem runtime_eq_return_time {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) {n time : ℕ} {result : O}
    (ret : runFor step initial tape n = .returned result time) :
    runtime step initial tape = (time : ENNReal) := by
  have atTime := (returned_at_recorded_time step initial tape ret).2
  unfold runtime
  apply le_antisymm
  · apply iSup_le
    intro m
    by_cases hm : time ≤ m
    · rw [truncatedCost, returned_at_later_horizon step initial tape hm atTime]
    · cases earlier : runFor step initial tape m with
      | running | faulted =>
        rw [truncatedCost, earlier]
        exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hm))
      | returned value oldTime =>
        have same := (returned_at_later_horizon step initial tape
          (Nat.le_of_lt (Nat.lt_of_not_ge hm)) earlier).symm.trans atTime
        have eqTime := (RunPrefix.returned.inj same).2
        simp only [truncatedCost, earlier, eqTime, le_refl]
  · have lower := le_iSup (fun k : ℕ ↦ (truncatedCost step initial tape k : ENNReal)) time
    simpa only [truncatedCost, atTime] using lower

#print axioms runtime_eq_return_time

end UDG.Ram
