module

public import Section74RefinementRowsAudit
import all IntervalRowRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def SampledMembershipWords {w n : ℕ} (mem : BitVec w → Option (Value w)) :
    ℕ → List (Fin n → Bool) → Prop
  | _, [] => True
  | p, bit :: rest =>
    PositionWords p ((List.finRange n).map (fun x ↦ (bit x).toNat)) mem ∧
    SampledMembershipWords mem (p + n) rest

public theorem sampledMembershipWords_frame {w n p : ℕ} {rows : List (Fin n → Bool)}
    {before after : BitVec w → Option (Value w)} (words : SampledMembershipWords before p rows)
    (agree : ∀ i, p ≤ i → i < p + n * rows.length →
      after (BitVec.ofNat w i) = before (BitVec.ofNat w i)) :
    SampledMembershipWords after p rows := by
  induction rows generalizing p with
  | nil => trivial
  | cons value tail ih =>
    obtain ⟨first, rest⟩ := words
    simp only [List.length_cons, Nat.mul_succ] at agree
    constructor
    · intro k hk
      have fit : k < n := by simpa using hk
      rw [agree _ (by omega) (by omega)]
      exact first k hk
    · exact ih rest (fun i lo hi ↦ agree i (by omega) (by omega))

@[expose] public def refineMembershipRows {n : ℕ}
    (old : Fin n → ℕ) (rows : List (Fin n → Bool)) : Fin n → ℕ :=
  rows.foldl (fun labels bit ↦ numberRefinementKeys
    (fun x ↦ signatureRefinementKey (labels x) (bit x))) old

public theorem refineMembershipRows_reverse {m n : ℕ} (matrix : Fin m → Fin n → Bool)
    (indices : List (Fin m)) :
    refineMembershipRows (fun _ ↦ 0) (indices.reverse.map matrix) =
      signatureRefinementLabels matrix indices := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    rw [List.reverse_cons, List.map_append]
    simp only [List.map_cons, List.map_nil, refineMembershipRows, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change numberRefinementKeys (fun x ↦ signatureRefinementKey
      (refineMembershipRows (fun _ ↦ 0) (rest.reverse.map matrix) x) (matrix i x)) = _
    rw [ih]
    rfl

@[expose] public def sampledRefinementLoop : Stmt := .loop 0 sampledRefinementBody

public theorem sampledRefinementLoop_steps {w n raw table a b bits : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (rows : List (Fin n → Bool)) (old : Fin n → ℕ)
    (state : SampledRefinementHeader n raw table a b bits rows.length σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w rows.length)))
    (oldFit : ∀ x, old x < n)
    (oldWords : PositionWords a ((List.finRange n).map old) σ.memory)
    (bitWords : SampledMembershipWords σ.memory bits rows)
    (header : 24 ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table)
    (bitAfter : table + 2 * n ≤ bits) (bitFit : bits + n * rows.length < 2 ^ w)
    (countFit : rows.length < 2 ^ w) :
    let final := if rows.length % 2 = 0 then a else b
    let spare := if rows.length % 2 = 0 then b else a
    ∃ (out : Store w) (cost : ℕ),
      Exec tape sampledRefinementLoop σ cursor cost (.normal out cursor) ∧
      Steps (machineStep sampledRefinementLoop.toProgram) tape (σ.at 0) cursor cost
        (out.at sampledRefinementLoop.size) cursor ∧
      out.reg 0 = some (.word 0) ∧
      SampledRefinementHeader n raw table final spare (bits + n * rows.length) 0 out.memory ∧
      PositionWords final ((List.finRange n).map (refineMembershipRows old rows)) out.memory ∧
      cost ≤ (35 * n + 50) * rows.length + 1 ∧
      (∀ addr, addr ≠ 20 → addr ≠ 21 → addr ≠ 22 → addr ≠ 23 →
        OutsidePositions raw n addr → OutsidePositions a n addr → OutsidePositions b n addr →
        OutsidePositions table (2 * n) addr → out.memory addr = σ.memory addr) := by
  induction rows generalizing a b bits old σ with
  | nil =>
    have exec : Exec tape sampledRefinementLoop σ cursor 1 (.normal σ cursor) := Exec.loopExit count
    refine ⟨σ, 1, exec, ?_, count, ?_, oldWords, by simp, fun _ _ _ _ _ _ _ _ _ ↦ rfl⟩
    · simpa [Reaches] using exec.compile_correct sampledRefinementLoop.toProgram 0
        sampledRefinementLoop.contains_toProgram
    · simpa using state
  | cons row rest ih =>
    let next := numberRefinementKeys (fun x ↦ signatureRefinementKey (old x) (row x))
    have len : (row :: rest).length = rest.length + 1 := rfl
    rw [len, Nat.mul_succ] at bitFit
    obtain ⟨first, tail⟩ := bitWords
    have tableFit : table + 2 * n < 2 ^ w := by omega
    obtain ⟨mid, headCost, body, nextCount, nextState, nextWords, bound, frame⟩ :=
      sampledRefinementBody_exec (tape := tape) (cursor := cursor) old row state oldFit
        oldWords first header rawA rawB afterA afterB (Or.inr (by omega)) (by omega) tableFit
    have tailWords : SampledMembershipWords mid.memory (bits + n) rest := by
      apply sampledMembershipWords_frame tail
      intro i lo hi
      have fit : i < 2 ^ w := by omega
      have natural : (BitVec.ofNat w i).toNat = i := by simp [Nat.mod_eq_of_lt fit]
      have apart (j : ℕ) (small : j ≤ 23) : BitVec.ofNat w i ≠ BitVec.ofNat w j := by
        intro eq
        have h := congrArg BitVec.toNat eq
        simp only [natural, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ w)] at h
        omega
      apply frame _ (apart 20 (by decide)) (apart 21 (by decide))
        (apart 22 (by decide)) (apart 23 (by decide))
      all_goals exact Or.inr (by rw [natural]; omega)
    obtain ⟨out, tailCost, loop, _, zero, finalState, words, total, tailFrame⟩ :=
      ih (old := next) nextState nextCount (numberRefinementKeys_spec _).1 nextWords tailWords
        rawB rawA afterB afterA (by omega) (by omega) (by rw [len] at countFit; omega)
    have nonzero : BitVec.ofNat w (row :: rest).length ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      change (row :: rest).length % 2 ^ w = 0 at h
      rw [Nat.mod_eq_of_lt countFit, len] at h
      omega
    have exec : Exec tape sampledRefinementLoop σ cursor (headCost + 2 + tailCost) (.normal out cursor) :=
      Exec.loopNormal count nonzero body loop
    have swap (a b : ℕ) :
        (if rest.length % 2 = 0 then b else a) = (if (rest.length + 1) % 2 = 0 then a else b) := by
      have alt : (rest.length + 1) % 2 = 0 ↔ rest.length % 2 ≠ 0 := by omega
      by_cases even : rest.length % 2 = 0 <;> simp [alt, even]
    have endEq : bits + n + n * rest.length = bits + n * (row :: rest).length := by
      rw [len, Nat.mul_succ]
      omega
    refine ⟨out, headCost + 2 + tailCost, exec, ?_, zero, ?_, ?_, ?_, ?_⟩
    · simpa [Reaches] using exec.compile_correct sampledRefinementLoop.toProgram 0
        sampledRefinementLoop.contains_toProgram
    · simpa only [swap a b, swap b a, endEq, len] using finalState
    · simpa only [swap a b, len, refineMembershipRows, List.foldl_cons, next] using words
    · rw [len, Nat.mul_succ]
      omega
    · intro addr h20 h21 h22 h23 rawOutside aOutside bOutside tableOutside
      exact (tailFrame addr h20 h21 h22 h23 rawOutside bOutside aOutside tableOutside).trans
        (frame addr h20 h21 h22 h23 rawOutside bOutside tableOutside)

#print axioms refineMembershipRows_reverse
#print axioms sampledRefinementLoop_steps

end BaselineAudit
