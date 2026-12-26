module

public import Section74RefinementLoopAudit
import all IntervalRowRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def initializeSampledLabels : Stmt :=
  .seq (loadRowWord 0 18) (.seq (loadRowWord 1 21)
    (.seq (.prim (.wordConst 5 1)) (.seq (.prim (.wordConst 6 0)) clearDenseLabelTable)))

private theorem initializeSampledLabels_exec {w n a : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (headerFit : 21 < 2 ^ w) (fit : a + n < 2 ^ w)
    (size : σ.memory 18 = some (.word (BitVec.ofNat w n)))
    (base : σ.memory 21 = some (.word (BitVec.ofNat w a))) :
    ∃ out : Store w,
      Exec tape initializeSampledLabels σ cursor (5 * n + 7) (.normal out cursor) ∧
      PositionWords a ((List.finRange n).map (fun _ ↦ 0)) out.memory ∧
      (∀ addr, OutsidePositions a n addr → out.memory addr = σ.memory addr) := by
  let s := (σ.writeWord 7 (BitVec.ofNat w 18)).writeWord 0 (BitVec.ofNat w n)
  let t := (s.writeWord 7 (BitVec.ofNat w 21)).writeWord 1 (BitVec.ofNat w a)
  let u := t.writeWord 5 1
  let ready := u.writeWord 6 0
  have first : Exec tape (loadRowWord 0 18) σ cursor 2 (.normal s cursor) :=
    loadRowWord_exec 0 (by omega) size
  have second : Exec tape (loadRowWord 1 21) s cursor 2 (.normal t cursor) :=
    loadRowWord_exec 1 headerFit base
  have third : Exec tape (.prim (.wordConst 5 1)) t cursor 1 (.normal u cursor) :=
    Exec.wordConst 5 (by omega)
  have fourth : Exec tape (.prim (.wordConst 6 0)) u cursor 1 (.normal ready cursor) :=
    Exec.wordConst 6 (by omega)
  obtain ⟨out, clear, _, _, _, _, words, frame⟩ :=
    clearDenseLabelTable_steps (tape := tape) (cursor := cursor) (σ := ready)
      (by simp [ready, u, t, s, Store.writeWord]) (by simp [ready, u, t, Store.writeWord])
      (by simp [ready]) (by simp [ready, u, Store.writeWord]) fit
  have exec := Exec.seqNormal first (Exec.seqNormal second (Exec.seqNormal third
    (Exec.seqNormal fourth clear)))
  refine ⟨out, ?_, ?_, frame⟩
  · have time : 2 + (2 + (1 + (1 + (5 * n + 1)))) = 5 * n + 7 := by omega
    rw [← time]
    exact exec
  · intro j hj
    have lt : j < n := by simpa using hj
    simpa [DenseLabelState.empty, denseLabelWord] using words j lt

@[expose] public def sampledRefinementProgram : Stmt :=
  .seq initializeSampledLabels (.seq (loadRowWord 0 23) sampledRefinementLoop)

public theorem sampledRefinementProgram_steps {w n raw table a b bits : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (rows : List (Fin n → Bool))
    (state : SampledRefinementHeader n raw table a b bits rows.length σ.memory)
    (bitWords : SampledMembershipWords σ.memory bits rows)
    (header : 24 ≤ raw) (rawA : raw + n ≤ a) (rawB : raw + n ≤ b)
    (afterA : a + n ≤ table) (afterB : b + n ≤ table)
    (bitAfter : table + 2 * n ≤ bits) (bitFit : bits + n * rows.length < 2 ^ w)
    (countFit : rows.length < 2 ^ w) :
    let final := if rows.length % 2 = 0 then a else b
    let spare := if rows.length % 2 = 0 then b else a
    ∃ (out : Store w) (cost : ℕ),
      Exec tape sampledRefinementProgram σ cursor cost (.normal out cursor) ∧
      Steps (machineStep sampledRefinementProgram.toProgram) tape (σ.at 0) cursor cost
        (out.at sampledRefinementProgram.size) cursor ∧
      out.reg 0 = some (.word 0) ∧
      SampledRefinementHeader n raw table final spare (bits + n * rows.length) 0 out.memory ∧
      PositionWords final ((List.finRange n).map (refineMembershipRows (fun _ ↦ 0) rows))
        out.memory ∧
      cost ≤ (35 * n + 50) * rows.length + 5 * n + 10 ∧
      (∀ addr, addr ≠ 20 → addr ≠ 21 → addr ≠ 22 → addr ≠ 23 →
        OutsidePositions raw n addr → OutsidePositions a n addr → OutsidePositions b n addr →
        OutsidePositions table (2 * n) addr → out.memory addr = σ.memory addr) := by
  obtain ⟨mid, init, oldWords, initFrame⟩ :=
    initializeSampledLabels_exec (tape := tape) (cursor := cursor) (by omega) (by omega)
      state.columns state.oldBase
  have headerMem (j : ℕ) (hj : j ≤ 23) :
      mid.memory (BitVec.ofNat w j) = σ.memory (BitVec.ofNat w j) :=
    initFrame _ (Or.inl (by simp [Nat.mod_eq_of_lt (by omega : j < 2 ^ w)]; omega))
  let ready := (mid.writeWord 7 (BitVec.ofNat w 23)).writeWord 0 (BitVec.ofNat w rows.length)
  have read : Exec tape (loadRowWord 0 23) mid cursor 2 (.normal ready cursor) :=
    loadRowWord_exec 0 (by omega) ((headerMem 23 (by decide)).trans state.count)
  have nextState : SampledRefinementHeader n raw table a b bits rows.length ready.memory := by
    change SampledRefinementHeader n raw table a b bits rows.length mid.memory
    constructor
    · exact (headerMem 16 (by decide)).trans state.capacity
    · exact (headerMem 17 (by decide)).trans state.tableBase
    · exact (headerMem 18 (by decide)).trans state.columns
    · exact (headerMem 19 (by decide)).trans state.scratch
    · exact (headerMem 20 (by decide)).trans state.nextBase
    · exact (headerMem 21 (by decide)).trans state.oldBase
    · exact (headerMem 22 (by decide)).trans state.bitBase
    · exact (headerMem 23 (by decide)).trans state.count
  have nextBits : SampledMembershipWords ready.memory bits rows := by
    apply sampledMembershipWords_frame bitWords
    intro i lo hi
    exact initFrame _ (Or.inr (by simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ w)]; omega))
  obtain ⟨out, loopCost, loop, _, zero, finalState, words, bound, frame⟩ :=
    sampledRefinementLoop_steps rows (fun _ ↦ 0) nextState (by simp [ready])
      (fun v ↦ v.isLt.pos) oldWords nextBits header rawA rawB afterA afterB bitAfter bitFit countFit
  have run : Exec tape sampledRefinementProgram σ cursor (5 * n + 7 + (2 + loopCost))
      (.normal out cursor) := Exec.seqNormal init (Exec.seqNormal read loop)
  refine ⟨out, _, run, ?_, zero, finalState, words, by omega, ?_⟩
  · simpa [Reaches] using run.compile_correct sampledRefinementProgram.toProgram 0
      sampledRefinementProgram.contains_toProgram
  · intro addr h20 h21 h22 h23 rawOutside aOutside bOutside tableOutside
    exact (frame addr h20 h21 h22 h23 rawOutside aOutside bOutside tableOutside).trans
      (initFrame addr aOutside)

#print axioms sampledRefinementProgram_steps

end BaselineAudit
