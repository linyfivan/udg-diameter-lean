module

public import IntervalReconstructAudit
public import IntervalScatterRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def emitRunPair (start stop : Register) : Stmt :=
  .seq (.prim (.store 2 start))
    (.seq (.prim (.wordBinary .add 2 2 5))
      (.seq (.prim (.store 2 stop))
        (.seq (.prim (.wordBinary .add 2 2 5)) (.prim (.wordBinary .add 2 2 5)))))

public theorem emitRunPair_exec {w p lo hi : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (start stop : Register) (stopPreserved : stop ≠ 2)
    (ptr : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (startReg : σ.reg start = some (.word (BitVec.ofNat w lo)))
    (stopReg : σ.reg stop = some (.word (BitVec.ofNat w hi))) :
    let out := ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
      (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).writeWord 2 (BitVec.ofNat w (p + 3))
    Exec tape (emitRunPair start stop) σ cursor 5 (.normal out cursor) := by
  let a := σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)
  let b := a.writeWord 2 (BitVec.ofNat w (p + 1))
  let c := b.writeCellWord (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)
  let d := c.writeWord 2 (BitVec.ofNat w (p + 2))
  let out := d.writeWord 2 (BitVec.ofNat w (p + 3))
  have storeLo : Exec tape (.prim (.store 2 start)) σ cursor 1 (.normal a cursor) :=
    Exec.storeWord 2 start ptr startReg
  have advanceA : Exec tape (.prim (.wordBinary .add 2 2 5)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .add 2 2 5 ptr one (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have storeHi : Exec tape (.prim (.store 2 stop)) b cursor 1 (.normal c cursor) :=
    Exec.storeWord 2 stop (by simp [b])
      (by simpa [b, a, Store.writeWord, Store.writeCellWord, stopPreserved] using stopReg)
  have advanceB : Exec tape (.prim (.wordBinary .add 2 2 5)) c cursor 1 (.normal d cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w (p + 1)) (b := 1)
      (by simp [c, b, Store.writeCellWord])
      (by simpa [c, b, a, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have advanceC : Exec tape (.prim (.wordBinary .add 2 2 5)) d cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w (p + 2)) (b := 1)
      (by simp [d]) (by simpa [d, c, b, a, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have exec := Exec.seqNormal storeLo
    (Exec.seqNormal advanceA (Exec.seqNormal storeHi (Exec.seqNormal advanceB advanceC)))
  simpa +contextual [emitRunPair, out, d, c, b, a, Store.writeCellWord, Store.writeWord] using exec

@[expose] public def singletonRunBody : Stmt :=
  .seq (.prim (.load .word 6 1))
    (.seq (.prim (.wordBinary .add 7 6 5))
      (.seq (emitRunPair 6 7)
        (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .sub 0 0 5)))))

@[expose] public def singletonRunsProgram : Stmt := .loop 0 singletonRunBody

private theorem singletonRunBody_exec {w p a x remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (oneFit : 1 < 2 ^ w)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (entry : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w x))) :
    ∃ out : Store w, Exec tape singletonRunBody σ cursor 9 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3))) ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w x)).writeCellWord
        (BitVec.ofNat w (p + 1)) (BitVec.ofNat w (x + 1))).memory := by
  let s := σ.writeWord 6 (BitVec.ofNat w x)
  let t := s.writeWord 7 (BitVec.ofNat w (x + 1))
  let u := ((t.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w x)).writeCellWord
    (BitVec.ofNat w (p + 1)) (BitVec.ofNat w (x + 1))).writeWord 2 (BitVec.ofNat w (p + 3))
  let v := u.writeWord 1 (BitVec.ofNat w (a + 1))
  let out := v.writeWord 0 (BitVec.ofNat w remaining)
  have read : Exec tape (.prim (.load .word 6 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 6 1 input entry
  have next : Exec tape (.prim (.wordBinary .add 7 6 5)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .add 7 6 5 (a := BitVec.ofNat w x) (b := 1) (by simp [s])
      (by simpa [s, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have save : Exec tape (emitRunPair 6 7) t cursor 5 (.normal u cursor) :=
    emitRunPair_exec 6 7 (by decide) (by simpa [t, s, Store.writeWord] using output)
      (by simpa [t, s, Store.writeWord] using one) (by simp [t, s, Store.writeWord]) (by simp [t])
  have step : Exec tape (.prim (.wordBinary .add 1 1 5)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w a) (b := 1)
      (by simpa [u, t, s, Store.writeWord, Store.writeCellWord] using input)
      (by simpa [u, t, s, Store.writeWord, Store.writeCellWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) v cursor 1 (.normal out cursor) := by
    apply Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := 1)
    · simpa [v, u, t, s, Store.writeWord, Store.writeCellWord] using count
    · simpa [v, u, t, s, Store.writeWord, Store.writeCellWord] using one
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 oneFit (by omega)
  refine ⟨out, Exec.seqNormal read (Exec.seqNormal next (Exec.seqNormal save (Exec.seqNormal step dec))),
    ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, v, u, t, s, Store.writeCellWord, Store.writeWord]

@[expose] public def RunPairWords {w : ℕ} (memory : BitVec w → Option (Value w)) :
    ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | p, (lo, hi) :: tail =>
      lo < 2 ^ w ∧ hi < 2 ^ w ∧
      memory (BitVec.ofNat w p) = some (.word (BitVec.ofNat w lo)) ∧
      memory (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w hi)) ∧
      RunPairWords memory (p + 3) tail

private theorem positionAddress_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (ne : a ≠ b) : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

public theorem singletonRunsProgram_exec {w a p lo hi : ℕ} {marks : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w marks.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + marks.length < 2 ^ w) (outputFit : p + 3 * marks.length < 2 ^ w)
    (hiFit : hi < 2 ^ w) (inside : ∀ x ∈ marks, x < hi)
    (disjoint : a + marks.length ≤ p ∨ p + 3 * marks.length ≤ a)
    (entries : PositionWords a marks σ.memory) :
    ∃ out : Store w,
      Exec tape singletonRunsProgram σ cursor (11 * marks.length + 1) (.normal out cursor) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * marks.length))) ∧
      RunPairWords out.memory p (reconstructBlockRuns true lo hi marks) ∧
      (∀ addr, OutsidePositions p (3 * marks.length) addr → out.memory addr = σ.memory addr) := by
  induction marks generalizing σ a p lo with
  | nil =>
    exact ⟨σ, Exec.loopExit count, output, trivial, fun _ _ ↦ rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons, Nat.mul_succ] at inputFit outputFit disjoint
    have nFits : xs.length + 1 < 2 ^ w := by omega
    have oneFit : 1 < 2 ^ w := by omega
    have ⟨first, tail⟩ := positionWords_cons.mp entries
    obtain ⟨s, body, sc, si, so, sm, memory⟩ :=
      singletonRunBody_exec (tape := tape) (cursor := cursor) oneFit count input output one first
    have pFit : p < 2 ^ w := by omega
    have nextFit : p + 1 < 2 ^ w := by omega
    have pNat : (BitVec.ofNat w p).toNat = p := by simp [Nat.mod_eq_of_lt pFit]
    have nextNat : (BitVec.ofNat w (p + 1)).toNat = p + 1 := by simp [Nat.mod_eq_of_lt nextFit]
    have unchanged (addr : BitVec w) (first : addr ≠ BitVec.ofNat w p)
        (second : addr ≠ BitVec.ofNat w (p + 1)) : s.memory addr = σ.memory addr := by
      simp [memory, Store.writeCellWord, first, second]
    have nextEntries : PositionWords (a + 1) xs s.memory := by
      intro j hj
      exact (unchanged _ (positionAddress_ne (by omega) pFit (by omega))
        (positionAddress_ne (by omega) nextFit (by omega))).trans (tail j hj)
    obtain ⟨out, rest, endReg, words, frame⟩ :=
      ih (lo := x + 1) sc si so (sm.trans one) (by omega) (by omega)
        (fun y hy ↦ inside y (List.mem_cons_of_mem _ hy)) (by omega) nextEntries
    have nonzero : BitVec.ofNat w (xs.length + 1) ≠ 0 :=
      positionAddress_ne (b := 0) nFits (Nat.two_pow_pos _) (by omega)
    have endEq : p + 3 + 3 * xs.length = p + 3 * (xs.length + 1) := by rw [Nat.mul_succ]; omega
    refine ⟨out, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, show 11 * (xs.length + 1) + 1 = 9 + 2 + (11 * xs.length + 1) by omega]
      exact Exec.loopNormal count nonzero body rest
    · simpa only [List.length_cons, endEq] using endReg
    · have xhi := inside x (by simp)
      change x < 2 ^ w ∧ x + 1 < 2 ^ w ∧
        out.memory (BitVec.ofNat w p) = _ ∧ out.memory (BitVec.ofNat w (p + 1)) = _ ∧ _
      refine ⟨by omega, by omega, ?_, ?_, words⟩
      · rw [frame _ (Or.inl (by rw [pNat]; omega)), memory]
        simp [Store.writeCellWord, positionAddress_ne pFit nextFit (by omega)]
      · rw [frame _ (Or.inl (by rw [nextNat]; omega)), memory]
        simp [Store.writeCellWord]
    · intro addr outside
      unfold OutsidePositions at outside
      simp only [List.length_cons, Nat.mul_succ] at outside
      have neqA : addr ≠ BitVec.ofNat w p := by intro eq; rw [eq, pNat] at outside; omega
      have neqB : addr ≠ BitVec.ofNat w (p + 1) := by intro eq; rw [eq, nextNat] at outside; omega
      exact (frame addr (by unfold OutsidePositions; omega)).trans (unchanged _ neqA neqB)

public theorem singletonRunsProgram_steps {w a p lo hi : ℕ} {marks : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w marks.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + marks.length < 2 ^ w) (outputFit : p + 3 * marks.length < 2 ^ w)
    (hiFit : hi < 2 ^ w) (inside : ∀ x ∈ marks, x < hi)
    (disjoint : a + marks.length ≤ p ∨ p + 3 * marks.length ≤ a)
    (entries : PositionWords a marks σ.memory) :
    ∃ out : Store w,
      Steps (machineStep singletonRunsProgram.toProgram) tape (σ.at 0) cursor (11 * marks.length + 1)
        (out.at singletonRunsProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * marks.length))) ∧
      RunPairWords out.memory p (reconstructBlockRuns true lo hi marks) ∧
      (∀ addr, OutsidePositions p (3 * marks.length) addr → out.memory addr = σ.memory addr) := by
  obtain ⟨out, run, addr, words, frame⟩ :=
    singletonRunsProgram_exec (lo := lo) count input output one inputFit outputFit hiFit inside disjoint entries
  refine ⟨out, ?_, addr, words, frame⟩
  simpa [Reaches] using run.compile_correct singletonRunsProgram.toProgram 0
    singletonRunsProgram.contains_toProgram

#print axioms singletonRunsProgram_exec
#print axioms singletonRunsProgram_steps

@[expose] public def emitPositiveGap (stop : Register) : Stmt :=
  .seq (.prim (.wordBinary .lt 7 3 stop))
    (.ite 7 (.prim (.wordBinary .or 2 2 2)) (emitRunPair 3 stop))

public theorem emitPositiveGap_exec {w p lo hi : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (stop : Register) (stopNotPtr : stop ≠ 2) (stopNotTest : stop ≠ 7)
    (oneFit : 1 < 2 ^ w) (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w)
    (ptr : σ.reg 2 = some (.word (BitVec.ofNat w p))) (one : σ.reg 5 = some (.word 1))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg stop = some (.word (BitVec.ofNat w hi))) :
    let s := σ.writeWord 7 (if lo < hi then 1 else 0)
    let out := if lo < hi then
      ((s.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
        (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).writeWord 2 (BitVec.ofNat w (p + 3))
      else s.writeWord 2 (BitVec.ofNat w p)
    Exec tape (emitPositiveGap stop) σ cursor (if lo < hi then 7 else 4) (.normal out cursor) := by
  dsimp only
  let s := σ.writeWord 7 (if lo < hi then 1 else 0)
  have cmp : Exec tape (.prim (.wordBinary .lt 7 3 stop)) σ cursor 1 (.normal s cursor) :=
    Exec.wordBinary .lt 7 3 stop lower upper (by
      simp [evalWordBinary, comparisonWord, BitVec.ult_eq_decide, Nat.mod_eq_of_lt loFit,
        Nat.mod_eq_of_lt hiFit])
  have sp : s.reg 2 = some (.word (BitVec.ofNat w p)) := by simpa [s, Store.writeWord] using ptr
  by_cases positive : lo < hi
  · have test : s.reg 7 = some (.word 1) := by simp [s, positive]
    have nonzero : (1 : BitVec w) ≠ 0 := by
      intro eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFit] using congrArg BitVec.toNat eq
    have save := emitRunPair_exec (tape := tape) (cursor := cursor) 3 stop stopNotPtr sp
      (by simpa [s, Store.writeWord] using one)
      (by simpa [s, Store.writeWord] using lower)
      (by simpa [s, Store.writeWord, stopNotTest] using upper)
    simpa only [emitPositiveGap, positive, ite_true, s] using
      Exec.seqNormal cmp (Exec.iteNonzero (x := .prim (.wordBinary .or 2 2 2)) test nonzero save)
  · have test : s.reg 7 = some (.word 0) := by simp [s, positive]
    have same : Exec tape (.prim (.wordBinary .or 2 2 2)) s cursor 1
        (.normal (s.writeWord 2 (BitVec.ofNat w p)) cursor) :=
      Exec.wordBinary .or 2 2 2 sp sp (by simp [evalWordBinary])
    simpa only [emitPositiveGap, positive, ite_false, s] using
      Exec.seqNormal cmp (Exec.iteZeroNormal (y := emitRunPair 3 stop) test same)

#print axioms emitPositiveGap_exec

end BaselineAudit
