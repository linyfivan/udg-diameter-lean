module

public import BaselineTarget
public import RamCostAudit
import all RamRun
import all RealRam

namespace UDG.Ram

public theorem faulted_at_later_horizon {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) {n m : ℕ} (le : n ≤ m) (fault : runFor step initial tape n = .faulted) :
    runFor step initial tape m = .faulted := by
  induction m, le using Nat.le_induction with
  | base => exact fault
  | succ m _ ih => rw [runFor, ih]; rfl

public theorem never_faulted_of_returned {S O : Type} (step : S → Action S O) (initial : S)
    (tape : BitTape) {n time : ℕ} {result : O}
    (ret : runFor step initial tape n = .returned result time) (m : ℕ) :
    runFor step initial tape m ≠ .faulted := by
  intro fault
  rcases le_total m n with le | le
  · rw [faulted_at_later_horizon step initial tape le fault] at ret
    cases ret
  · rw [returned_at_later_horizon step initial tape le ret] at fault
    cases fault

public inductive Steps {S O : Type} (step : S → Action S O) (tape : BitTape) :
    S → ℕ → ℕ → S → ℕ → Prop
  | refl (s : S) (c : ℕ) : Steps step tape s c 0 s c
  | next {s t : S} {c k : ℕ} {s' : S} {c' : ℕ} :
      step s = .next t → Steps step tape t c k s' c' → Steps step tape s c (k + 1) s' c'
  | read {s : S} {resume : Bool → S} {c k : ℕ} {s' : S} {c' : ℕ} :
      step s = .readBit resume → Steps step tape (resume (tape c)) (c + 1) k s' c' →
        Steps step tape s c (k + 1) s' c'

namespace Steps

variable {S O : Type} {step : S → Action S O} {tape : BitTape}

public theorem trans {s₁ s₂ s₃ : S} {c₁ c₂ c₃ k₁ k₂ : ℕ}
    (first : Steps step tape s₁ c₁ k₁ s₂ c₂) (second : Steps step tape s₂ c₂ k₂ s₃ c₃) :
    Steps step tape s₁ c₁ (k₁ + k₂) s₃ c₃ := by
  induction first with
  | refl => simpa using second
  | next h _ ih => rw [Nat.add_right_comm]; exact .next h (ih second)
  | read h _ ih => rw [Nat.add_right_comm]; exact .read h (ih second)

public theorem single {s t : S} {c : ℕ} (h : step s = .next t) : Steps step tape s c 1 t c :=
  .next h (.refl t c)

public theorem singleRead {s : S} {resume : Bool → S} {c : ℕ} (h : step s = .readBit resume) :
    Steps step tape s c 1 (resume (tape c)) (c + 1) :=
  .read h (.refl _ _)

public theorem runFor_add {initial s s' : S} {n c k c' : ℕ}
    (seg : Steps step tape s c k s' c')
    (running : runFor step initial tape n = .running s c) :
    runFor step initial tape (n + k) = .running s' c' := by
  induction seg generalizing n with
  | refl => simpa using running
  | @next s t c k s' c' h _ ih =>
    have stepped : runFor step initial tape (n + 1) = .running t c := by
      rw [runFor, running]; simp only [advance, h]
    simpa only [Nat.add_right_comm, Nat.add_assoc] using ih stepped
  | @read s resume c k s' c' h _ ih =>
    have stepped : runFor step initial tape (n + 1) = .running (resume (tape c)) (c + 1) := by
      rw [runFor, running]; simp only [advance, h]
    simpa only [Nat.add_right_comm, Nat.add_assoc] using ih stepped

public theorem runFor_eq {initial s' : S} {k c' : ℕ}
    (seg : Steps step tape initial 0 k s' c') :
    runFor step initial tape k = .running s' c' := by
  simpa using seg.runFor_add (n := 0) (initial := initial) rfl

end Steps

public theorem runFor_returned_of_steps {S O : Type} {step : S → Action S O} {tape : BitTape}
    {initial s : S} {k c : ℕ} {result : O}
    (seg : Steps step tape initial 0 k s c) (ret : step s = .ret result) :
    runFor step initial tape (k + 1) = .returned result (k + 1) := by
  rw [runFor, seg.runFor_eq]
  simp only [advance, ret]

end UDG.Ram

namespace UDG.Spec

open UDG.Ram

public theorem returns_of_steps {code : Program} {K n : ℕ} {point : Input n} {tape : BitTape}
    {initial s : MachineState (wordWidth K n)} {k c : ℕ} {result : ℕ∞}
    (init : initialState (wordWidth K n) point = some initial)
    (seg : Steps (machineStep code) tape initial 0 k s c)
    (ret : machineStep code s = .ret result) :
    observe code K point tape (k + 1) = .returned result (k + 1) ∧
      (∀ m, observe code K point tape m ≠ .faulted) ∧
      Returns code K point tape ∧
      machineRuntime code K point tape = ((k + 1 : ℕ) : ENNReal) := by
  have obs : observe code K point tape (k + 1) = .returned result (k + 1) := by
    unfold observe; rw [init]; exact runFor_returned_of_steps seg ret
  refine ⟨obs, ?_, ⟨k + 1, k + 1, result, obs⟩, ?_⟩
  · intro m
    have h := never_faulted_of_returned (machineStep code) initial tape
      (by unfold observe at obs; rw [init] at obs; exact obs) m
    unfold observe; rw [init]; exact h
  · unfold machineRuntime; rw [init]
    exact runtime_eq_return_time _ _ _ (by unfold observe at obs; rw [init] at obs; exact obs)

public theorem initialState_isSome_iff {n : ℕ} (w : ℕ) (point : Input n) :
    (initialState w point).isSome ↔ 2 * n < 2 ^ w := by
  unfold initialState
  split_ifs with h <;> simp [h]

#print axioms faulted_at_later_horizon
#print axioms never_faulted_of_returned
#print axioms Steps.trans
#print axioms Steps.runFor_add
#print axioms returns_of_steps
#print axioms initialState_isSome_iff

end UDG.Spec
