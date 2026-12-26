module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

private theorem clog_two_succ_step {x : ℕ} (positive : 0 < x) :
    Nat.clog 2 (x + 1) = Nat.clog 2 (x / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < x + 1)]
  have h : (x + 1 + 2 - 1) / 2 = x / 2 + 1 := by omega
  rw [h]

@[expose] public def wordBitLengthLoop : Stmt :=
  .loop 0 (.seq (.prim (.wordBinary .shiftRight 0 0 5)) (.prim (.wordBinary .add 1 1 5)))

public theorem wordBitLengthLoop_exec {w x count : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (width : 1 < w) (inputFit : x < 2 ^ w)
    (outputFit : count + Nat.clog 2 (x + 1) < 2 ^ w)
    (input : σ.reg 0 = some (.word (BitVec.ofNat w x)))
    (acc : σ.reg 1 = some (.word (BitVec.ofNat w count)))
    (one : σ.reg 5 = some (.word 1)) :
    ∃ out : Store w,
      Exec tape wordBitLengthLoop σ cursor (4 * Nat.clog 2 (x + 1) + 1) (.normal out cursor) ∧
      out.reg 0 = some (.word 0) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (count + Nat.clog 2 (x + 1)))) ∧
      (∀ r : Register, r ≠ 0 → r ≠ 1 → out.reg r = σ.reg r) ∧ out.memory = σ.memory := by
  induction x using Nat.strong_induction_on generalizing σ count with
  | h x ih =>
    by_cases zero : x = 0
    · subst x
      simpa [Nat.clog_one_right] using
        (show ∃ out : Store w,
          Exec tape wordBitLengthLoop σ cursor 1 (.normal out cursor) ∧
          out.reg 0 = some (.word 0) ∧ out.reg 1 = some (.word (BitVec.ofNat w count)) ∧
          (∀ r : Register, r ≠ 0 → r ≠ 1 → out.reg r = σ.reg r) ∧ out.memory = σ.memory
          from ⟨σ, Exec.loopExit input, input, acc, fun _ _ _ ↦ rfl, rfl⟩)
    · let a := σ.writeWord 0 (BitVec.ofNat w (x / 2))
      let b := a.writeWord 1 (BitVec.ofNat w (count + 1))
      have cap : w < 2 ^ w := Nat.lt_two_pow_self
      have oneFit : 1 < 2 ^ w := by omega
      have halfFit : x / 2 < 2 ^ w := by omega
      have step : Exec tape (.prim (.wordBinary .shiftRight 0 0 5)) σ cursor 1 (.normal a cursor) := by
        apply Exec.wordBinary .shiftRight 0 0 5 input one
        simp only [evalWordBinary]
        have index : (1 : BitVec w).toNat = 1 := by simp [Nat.mod_eq_of_lt oneFit]
        rw [index, ite_eq_left width]
        congr 2
        apply BitVec.eq_of_toNat_eq
        simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt inputFit, Nat.mod_eq_of_lt halfFit]
      have inc : Exec tape (.prim (.wordBinary .add 1 1 5)) a cursor 1 (.normal b cursor) :=
        Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w count) (b := 1)
          (by simpa [a, Store.writeWord] using acc) (by simpa [a, Store.writeWord] using one)
          (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
      have recurrence := clog_two_succ_step (by omega : 0 < x)
      obtain ⟨out, rest, done, result, preserved, memory⟩ :=
        ih (x / 2) (by omega) (σ := b) (count := count + 1) halfFit
          (by omega : count + 1 + Nat.clog 2 (x / 2 + 1) < 2 ^ w)
          (by simp [b, a, Store.writeWord]) (by simp [b])
          (by simpa [b, a, Store.writeWord] using one)
      have nonzero : BitVec.ofNat w x ≠ 0 := by
        intro h
        exact zero (by simpa [Nat.mod_eq_of_lt inputFit] using congrArg BitVec.toNat h)
      refine ⟨out, ?_, done, ?_, ?_, memory⟩
      · rw [recurrence, show 4 * (Nat.clog 2 (x / 2 + 1) + 1) + 1 =
            (1 + 1) + 2 + (4 * Nat.clog 2 (x / 2 + 1) + 1) by omega]
        exact Exec.loopNormal input nonzero (Exec.seqNormal step inc) rest
      · simpa only [recurrence, ← Nat.add_assoc, Nat.add_right_comm count 1] using result
      · intro r h0 h1
        exact (preserved r h0 h1).trans (by simp [b, a, Store.writeWord, h0, h1])

@[expose] public def wordClogProgram : Stmt :=
  .seq (.prim (.wordBinary .sub 0 0 5)) (.seq (.prim (.wordConst 1 0)) wordBitLengthLoop)

public theorem wordClogProgram_exec {w n : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (width : 1 < w) (positive : 0 < n) (nFit : n < 2 ^ w)
    (input : σ.reg 0 = some (.word (BitVec.ofNat w n))) (one : σ.reg 5 = some (.word 1)) :
    ∃ out : Store w,
      Exec tape wordClogProgram σ cursor (4 * Nat.clog 2 n + 3) (.normal out cursor) ∧
      out.reg 0 = some (.word 0) ∧ out.reg 1 = some (.word (BitVec.ofNat w (Nat.clog 2 n))) ∧
      (∀ r : Register, r ≠ 0 → r ≠ 1 → out.reg r = σ.reg r) ∧ out.memory = σ.memory := by
  let a := σ.writeWord 0 (BitVec.ofNat w (n - 1))
  let b := a.writeWord 1 0
  have widthFit : w < 2 ^ w := Nat.lt_two_pow_self
  have oneFit : 1 < 2 ^ w := by omega
  have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) σ cursor 1 (.normal a cursor) := by
    apply Exec.wordBinary .sub 0 0 5 input one
    simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
    exact BitVec.ofNat_sub_ofNat_of_le n 1 oneFit (by omega)
  have init : Exec tape (.prim (.wordConst 1 0)) a cursor 1 (.normal b cursor) :=
    Exec.wordConst 1 (Nat.two_pow_pos w)
  have same : n - 1 + 1 = n := by omega
  have bound : Nat.clog 2 n ≤ w := Nat.clog_le_of_le_pow nFit.le
  obtain ⟨out, loop, done, result, frame, mem⟩ :=
    wordBitLengthLoop_exec (tape := tape) (cursor := cursor) (σ := b) (count := 0)
      width (show n - 1 < 2 ^ w by omega) (by rw [same]; omega)
      (by simp [b, a, Store.writeWord]) (by simp [b]) (by simpa [b, a, Store.writeWord] using one)
  rw [same] at loop result
  refine ⟨out, ?_, done, by simpa using result, ?_, mem⟩
  · rw [show 4 * Nat.clog 2 n + 3 = 1 + (1 + (4 * Nat.clog 2 n + 1)) by omega]
    exact Exec.seqNormal dec (Exec.seqNormal init loop)
  · intro r h0 h1
    exact (frame r h0 h1).trans (by simp [b, a, Store.writeWord, h0, h1])

public theorem wordClogProgram_steps {w n : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (width : 1 < w) (positive : 0 < n) (nFit : n < 2 ^ w)
    (input : σ.reg 0 = some (.word (BitVec.ofNat w n))) (one : σ.reg 5 = some (.word 1)) :
    ∃ out : Store w,
      Steps (machineStep wordClogProgram.toProgram) tape (σ.at 0) cursor
        (4 * Nat.clog 2 n + 3) (out.at wordClogProgram.size) cursor ∧
      out.reg 0 = some (.word 0) ∧ out.reg 1 = some (.word (BitVec.ofNat w (Nat.clog 2 n))) ∧
      (∀ r : Register, r ≠ 0 → r ≠ 1 → out.reg r = σ.reg r) ∧ out.memory = σ.memory := by
  obtain ⟨out, run, done, result, frame, mem⟩ := wordClogProgram_exec width positive nFit input one
  refine ⟨out, ?_, done, result, frame, mem⟩
  simpa [Reaches] using run.compile_correct wordClogProgram.toProgram 0 wordClogProgram.contains_toProgram

#print axioms wordBitLengthLoop_exec
#print axioms wordClogProgram_exec
#print axioms wordClogProgram_steps

end BaselineAudit
