module

public import IntervalReconstructRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def gapRunBody : Stmt :=
  .seq (.prim (.load .word 6 1))
    (.seq (emitPositiveGap 6)
      (.seq (.prim (.wordBinary .add 3 6 5))
        (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .sub 0 0 5)))))

@[expose] public def gapRunLoop : Stmt := .loop 0 gapRunBody

@[expose] public def gapRunsProgram : Stmt := .seq gapRunLoop (emitPositiveGap 4)

private def writeGap {w : ℕ} (σ : Store w) (p lo hi : ℕ) :=
  ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
    (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).memory

private theorem gapRunBody_exec {w p a lo x n : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (oneFit : 1 < 2 ^ w) (loFit : lo < 2 ^ w) (xFit : x < 2 ^ w)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (n + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (one : σ.reg 5 = some (.word 1))
    (entry : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w x))) :
    ∃ out : Store w, Exec tape gapRunBody σ cursor (if lo < x then 11 else 8) (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w n)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (if lo < x then p + 3 else p))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (x + 1))) ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = if lo < x then writeGap σ p lo x else σ.memory := by
  let s := σ.writeWord 6 (BitVec.ofNat w x)
  let t := s.writeWord 7 (if lo < x then 1 else 0)
  let u := if lo < x then
    ((t.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
      (BitVec.ofNat w (p + 1)) (BitVec.ofNat w x)).writeWord 2 (BitVec.ofNat w (p + 3))
    else t.writeWord 2 (BitVec.ofNat w p)
  let v := u.writeWord 3 (BitVec.ofNat w (x + 1))
  let z := v.writeWord 1 (BitVec.ofNat w (a + 1))
  let out := z.writeWord 0 (BitVec.ofNat w n)
  have read : Exec tape (.prim (.load .word 6 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 6 1 input entry
  have gap : Exec tape (emitPositiveGap 6) s cursor (if lo < x then 7 else 4) (.normal u cursor) :=
    emitPositiveGap_exec 6 (by decide) (by decide) oneFit loFit xFit
      (by simpa [s, Store.writeWord] using output) (by simpa [s, Store.writeWord] using one)
      (by simpa [s, Store.writeWord] using lower) (by simp [s])
  have unchanged (r : Register) (h2 : r ≠ 2) (h7 : r ≠ 7) : u.reg r = s.reg r := by
    by_cases h : lo < x <;> simp [u, t, h, Store.writeWord, Store.writeCellWord, h2, h7]
  have mask : u.reg 5 = some (.word 1) :=
    (unchanged 5 (by decide) (by decide)).trans (by simpa [s, Store.writeWord] using one)
  have nextLo : Exec tape (.prim (.wordBinary .add 3 6 5)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .add 3 6 5 (a := BitVec.ofNat w x) (b := 1)
      ((unchanged 6 (by decide) (by decide)).trans (by simp [s])) mask
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have nextInput : Exec tape (.prim (.wordBinary .add 1 1 5)) v cursor 1 (.normal z cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w a) (b := 1)
      (by simpa [v, s, Store.writeWord, unchanged 1 (by decide) (by decide)] using input)
      (by simpa [v, Store.writeWord] using mask)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) z cursor 1 (.normal out cursor) := by
    apply Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (n + 1)) (b := 1)
    · simpa [z, v, s, Store.writeWord, unchanged 0 (by decide) (by decide)] using count
    · simpa [z, v, Store.writeWord] using mask
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (n + 1) 1 oneFit (by omega)
  refine ⟨out, ?_, by simp [out], by simp [out, z, Store.writeWord], ?_, ?_, ?_, ?_, ?_⟩
  · have k : (if lo < x then 11 else 8) = 1 + ((if lo < x then 7 else 4) + (1 + (1 + 1))) := by
      split <;> rfl
    rw [k]
    exact Exec.seqNormal read (Exec.seqNormal gap (Exec.seqNormal nextLo (Exec.seqNormal nextInput dec)))
  · by_cases h : lo < x <;> simp [out, z, v, u, h, Store.writeWord]
  · simp [out, z, v, Store.writeWord]
  · simpa [out, z, v, s, Store.writeWord] using unchanged 4 (by decide) (by decide)
  · simpa [out, z, v, s, Store.writeWord] using unchanged 5 (by decide) (by decide)
  · by_cases h : lo < x <;> simp [out, z, v, u, t, s, h, writeGap, Store.writeCellWord]

private theorem addressValue {w n : ℕ} (fit : n < 2 ^ w) : (BitVec.ofNat w n).toNat = n := by
  simp [Nat.mod_eq_of_lt fit]

private theorem writeGap_other {w p lo hi : ℕ} {σ : Store w} {addr : BitVec w}
    (hp : addr ≠ BitVec.ofNat w p) (hq : addr ≠ BitVec.ofNat w (p + 1)) :
    writeGap σ p lo hi addr = σ.memory addr := by simp [writeGap, Store.writeCellWord, hp, hq]

private theorem writeGap_start {w p lo hi : ℕ} {σ : Store w} (fit : p + 1 < 2 ^ w) :
    writeGap σ p lo hi (BitVec.ofNat w p) = some (.word (BitVec.ofNat w lo)) := by
  have ne : BitVec.ofNat w p ≠ BitVec.ofNat w (p + 1) := by
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addressValue (by omega : p < 2 ^ w), addressValue fit] at h
    omega
  simp [writeGap, Store.writeCellWord, ne]

@[simp] private theorem writeGap_stop {w p lo hi : ℕ} {σ : Store w} :
    writeGap σ p lo hi (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w hi)) := by
  simp [writeGap, Store.writeCellWord]

private theorem writeGap_frame {w p lo hi : ℕ} {σ : Store w} (fit : p + 1 < 2 ^ w)
    {addr : BitVec w} (outside : OutsidePositions p 3 addr) :
    writeGap σ p lo hi addr = σ.memory addr := by
  unfold OutsidePositions at outside
  apply writeGap_other
  · intro eq
    rw [eq, addressValue (by omega : p < 2 ^ w)] at outside
    omega
  · intro eq
    rw [eq, addressValue fit] at outside
    omega

private theorem gapRunWithFinal_exec {w a p lo hi : ℕ} {marks : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w marks.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + marks.length < 2 ^ w)
    (outputFit : p + 3 * (marks.length + 1) < 2 ^ w)
    (loLe : lo ≤ hi) (hiFit : hi < 2 ^ w) (inside : ∀ x ∈ marks, x < hi)
    (disjoint : a + marks.length ≤ p ∨ p + 3 * (marks.length + 1) ≤ a)
    (entries : PositionWords a marks σ.memory) :
    let runs := reconstructBlockRuns false lo hi marks
    ∃ (mid out : Store w) (scan last : ℕ),
      Exec tape gapRunLoop σ cursor scan (.normal mid cursor) ∧
      Exec tape (emitPositiveGap 4) mid cursor last (.normal out cursor) ∧
      scan + last = 10 * marks.length + 3 * runs.length + 5 ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) ∧
      RunPairWords out.memory p runs ∧
      (∀ addr, OutsidePositions p (3 * runs.length) addr → out.memory addr = σ.memory addr) := by
  induction marks generalizing a p lo σ with
  | nil =>
    have oneFit : 1 < 2 ^ w := by simp at outputFit; omega
    have loFit : lo < 2 ^ w := loLe.trans_lt hiFit
    have exec := emitPositiveGap_exec (tape := tape) (cursor := cursor)
      4 (by decide) (by decide) oneFit loFit hiFit output one lower upper
    by_cases positive : lo < hi
    · let s := σ.writeWord 7 (1 : BitVec w)
      let out := ((s.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
        (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).writeWord 2 (BitVec.ofNat w (p + 3))
      simp only [positive, ite_true] at exec
      simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false, emitInterval, positive,
        ite_true, List.length_cons, List.length_nil]
      have mem : out.memory = writeGap σ p lo hi := rfl
      refine ⟨σ, out, 1, 7, Exec.loopExit count, exec, rfl, by simp [out], ?_, ?_⟩
      · refine ⟨loFit, hiFit, ?_, ?_, trivial⟩
        · rw [mem]
          exact writeGap_start (by simp at outputFit; omega)
        · rw [mem]
          exact writeGap_stop
      · intro addr outside
        rw [mem]
        exact writeGap_frame (by simp at outputFit; omega) outside
    · let out := (σ.writeWord 7 (0 : BitVec w)).writeWord 2 (BitVec.ofNat w p)
      simp only [positive, ite_false] at exec
      simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false, emitInterval, positive,
        List.length_nil]
      exact ⟨σ, out, 1, 4, Exec.loopExit count, exec, rfl, by simp [out], trivial, fun _ _ ↦ rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons, Nat.mul_succ] at inputFit outputFit disjoint
    have countFit : xs.length + 1 < 2 ^ w := by omega
    have oneFit : 1 < 2 ^ w := by omega
    have loFit := loLe.trans_lt hiFit
    have xhi := inside x (by simp)
    have xFit := xhi.trans hiFit
    obtain ⟨first, tail⟩ := positionWords_cons.mp entries
    obtain ⟨s, body, sc, si, sp, sl, sh, sm, mem⟩ :=
      gapRunBody_exec (tape := tape) (cursor := cursor) oneFit loFit xFit
        count input output lower one first
    let q := if lo < x then p + 3 else p
    let prefixLength : ℕ := if lo < x then 1 else 0
    let tailRuns := reconstructBlockRuns false (x + 1) hi xs
    let runs := reconstructBlockRuns false lo hi (x :: xs)
    have qEq : q = p + 3 * prefixLength := by by_cases h : lo < x <;> simp [q, prefixLength, h]
    have qLo : p ≤ q := by rw [qEq]; omega
    have qHi : q ≤ p + 3 := by dsimp [q]; split <;> omega
    have lengthEq : runs.length = prefixLength + tailRuns.length := by
      by_cases h : lo < x <;>
        simp [runs, tailRuns, reconstructBlockRuns, emitInterval, prefixLength, h, Nat.add_comm 1]
    have pfit : p + 1 < 2 ^ w := by omega
    have bodyFrame (addr : BitVec w) (outside : OutsidePositions p (3 * prefixLength) addr) :
        s.memory addr = σ.memory addr := by
      by_cases positive : lo < x
      · rw [mem, ite_eq_left positive]
        apply writeGap_frame pfit
        simpa [prefixLength, positive] using outside
      · rw [mem, ite_eq_right positive]
    have nextEntries : PositionWords (a + 1) xs s.memory := by
      intro j hj
      have fit : a + 1 + j < 2 ^ w := by omega
      refine (bodyFrame _ ?_).trans (tail j hj)
      unfold OutsidePositions
      rw [addressValue fit]
      omega
    obtain ⟨mid, out, loopCost, lastCost, loopRun, lastRun, cost, endReg, result, frame⟩ :=
      ih (p := q) sc si sp sl (sh.trans upper) (sm.trans one) (by omega) (by omega)
        (by omega) (fun y hy ↦ inside y (List.mem_cons_of_mem _ hy)) (by omega) nextEntries
    have nonzero : BitVec.ofNat w (xs.length + 1) ≠ 0 := by
      intro eq
      simpa [Nat.mod_eq_of_lt countFit] using congrArg BitVec.toNat eq
    have bodyCost : (if lo < x then 11 else 8) = 8 + 3 * prefixLength := by
      by_cases h : lo < x <;> simp [prefixLength, h]
    change ∃ (mid out : Store w) (scan last : ℕ), _ ∧ _ ∧
      scan + last = 10 * (x :: xs).length + 3 * runs.length + 5 ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) ∧
      RunPairWords out.memory p runs ∧ _
    refine ⟨mid, out, _, lastCost, Exec.loopNormal count nonzero body loopRun, lastRun, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      rw [bodyCost, lengthEq]
      change loopCost + lastCost = 10 * xs.length + 3 * tailRuns.length + 5 at cost
      omega
    · have endEq : q + 3 * tailRuns.length = p + 3 * runs.length := by rw [qEq, lengthEq]; omega
      change out.reg 2 = some (.word (BitVec.ofNat w (q + 3 * tailRuns.length))) at endReg
      simpa only [endEq] using endReg
    · change RunPairWords out.memory q tailRuns at result
      by_cases positive : lo < x
      · have qThree : q = p + 3 := by simp [q, positive]
        change RunPairWords out.memory p (emitInterval lo x tailRuns)
        simp only [emitInterval, positive, ite_true]
        refine ⟨loFit, xFit, ?_, ?_, qThree ▸ result⟩
        · rw [frame _ (Or.inl (by rw [addressValue (by omega : p < 2 ^ w)]; omega)),
            mem, ite_eq_left positive]
          exact writeGap_start pfit
        · rw [frame _ (Or.inl (by rw [addressValue pfit]; omega)), mem, ite_eq_left positive]
          exact writeGap_stop
      · have same : q = p := by simp [q, positive]
        change RunPairWords out.memory p (emitInterval lo x tailRuns)
        simpa only [emitInterval, positive, ite_false, same] using result
    · intro addr outside
      unfold OutsidePositions at outside
      rw [lengthEq] at outside
      exact (frame addr (by change OutsidePositions q (3 * tailRuns.length) addr
                            unfold OutsidePositions; omega)).trans
        (bodyFrame addr (by unfold OutsidePositions; omega))

public theorem gapRunsProgram_steps {w a p lo hi : ℕ} {marks : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w marks.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + marks.length < 2 ^ w)
    (outputFit : p + 3 * (marks.length + 1) < 2 ^ w)
    (loLe : lo ≤ hi) (hiFit : hi < 2 ^ w) (inside : ∀ x ∈ marks, x < hi)
    (disjoint : a + marks.length ≤ p ∨ p + 3 * (marks.length + 1) ≤ a)
    (entries : PositionWords a marks σ.memory) :
    let runs := reconstructBlockRuns false lo hi marks
    ∃ out : Store w,
      Steps (machineStep gapRunsProgram.toProgram) tape (σ.at 0) cursor
        (10 * marks.length + 3 * runs.length + 5) (out.at gapRunsProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) ∧
      RunPairWords out.memory p runs ∧
      (∀ addr, OutsidePositions p (3 * runs.length) addr → out.memory addr = σ.memory addr) := by
  obtain ⟨mid, out, scan, last, scanRun, lastRun, cost, endReg, words, frame⟩ :=
    gapRunWithFinal_exec (tape := tape) (cursor := cursor) count input output lower upper one
      inputFit outputFit loLe hiFit inside disjoint entries
  refine ⟨out, ?_, endReg, words, frame⟩
  have exec : Exec tape gapRunsProgram σ cursor (10 * marks.length +
      3 * (reconstructBlockRuns false lo hi marks).length + 5) (.normal out cursor) :=
    cost ▸ Exec.seqNormal scanRun lastRun
  simpa [Reaches] using exec.compile_correct gapRunsProgram.toProgram 0 gapRunsProgram.contains_toProgram

#print axioms gapRunsProgram_steps

@[expose] public def reconstructBlockProgram : Stmt :=
  .ite 7 gapRunsProgram singletonRunsProgram

private theorem singletonRunCount (lo hi : ℕ) (marks : List ℕ) :
    (reconstructBlockRuns true lo hi marks).length = marks.length := by
  induction marks generalizing lo with
  | nil => rfl
  | cons x xs ih => simp [reconstructBlockRuns, ih]

public theorem reconstructBlockProgram_exec {w a p lo hi : ℕ} {marks : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (bit : Bool)
    (bitReg : σ.reg 7 = some (.word (if bit then 1 else 0)))
    (count : σ.reg 0 = some (.word (BitVec.ofNat w marks.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + marks.length < 2 ^ w)
    (outputFit : p + 3 * (marks.length + 1) < 2 ^ w)
    (loLe : lo ≤ hi) (hiFit : hi < 2 ^ w) (inside : ∀ x ∈ marks, x < hi)
    (disjoint : a + marks.length ≤ p ∨ p + 3 * (marks.length + 1) ≤ a)
    (entries : PositionWords a marks σ.memory) :
    let runs := reconstructBlockRuns bit lo hi marks
    ∃ (out : Store w) (steps : ℕ),
      Exec tape reconstructBlockProgram σ cursor steps (.normal out cursor) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) ∧
      RunPairWords out.memory p runs ∧ steps ≤ 13 * marks.length + 10 ∧
      (∀ addr, OutsidePositions p (3 * runs.length) addr → out.memory addr = σ.memory addr) := by
  have oneFit : 1 < 2 ^ w := by rw [Nat.mul_succ] at outputFit; omega
  cases bit with
  | false =>
    obtain ⟨mid, out, scan, last, scanRun, lastRun, cost, addr, words, frame⟩ :=
      gapRunWithFinal_exec (tape := tape) (cursor := cursor) count input output lower upper one
        inputFit outputFit loLe hiFit inside disjoint entries
    have exec : Exec tape reconstructBlockProgram σ cursor (scan + last + 2) (.normal out cursor) :=
      Exec.iteZeroNormal bitReg (Exec.seqNormal scanRun lastRun)
    refine ⟨out, scan + last + 2, exec, addr, words, ?_, frame⟩
    · have len := reconstructBlockRuns_length false lo hi marks
      omega
  | true =>
    have smaller : p + 3 * marks.length < 2 ^ w := by rw [Nat.mul_succ] at outputFit; omega
    have separated : a + marks.length ≤ p ∨ p + 3 * marks.length ≤ a := by
      rw [Nat.mul_succ] at disjoint
      omega
    obtain ⟨out, run, addr, words, frame⟩ :=
      singletonRunsProgram_exec (tape := tape) (cursor := cursor) (lo := lo) count input output one
        inputFit smaller hiFit inside separated entries
    have nonzero : (1 : BitVec w) ≠ 0 := by
      intro eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFit] using congrArg BitVec.toNat eq
    have exec : Exec tape reconstructBlockProgram σ cursor (11 * marks.length + 1 + 1)
        (.normal out cursor) :=
      Exec.iteNonzero bitReg nonzero run
    dsimp only
    rw [singletonRunCount]
    refine ⟨out, 11 * marks.length + 1 + 1, exec, addr, words, by omega, frame⟩

public theorem reconstructBlockProgram_steps {w a p lo hi : ℕ} {marks : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (bit : Bool)
    (bitReg : σ.reg 7 = some (.word (if bit then 1 else 0)))
    (count : σ.reg 0 = some (.word (BitVec.ofNat w marks.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + marks.length < 2 ^ w)
    (outputFit : p + 3 * (marks.length + 1) < 2 ^ w)
    (loLe : lo ≤ hi) (hiFit : hi < 2 ^ w) (inside : ∀ x ∈ marks, x < hi)
    (disjoint : a + marks.length ≤ p ∨ p + 3 * (marks.length + 1) ≤ a)
    (entries : PositionWords a marks σ.memory) :
    let runs := reconstructBlockRuns bit lo hi marks
    ∃ (out : Store w) (steps : ℕ),
      Steps (machineStep reconstructBlockProgram.toProgram) tape (σ.at 0) cursor steps
        (out.at reconstructBlockProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) ∧
      RunPairWords out.memory p runs ∧ steps ≤ 13 * marks.length + 10 ∧
      (∀ addr, OutsidePositions p (3 * runs.length) addr → out.memory addr = σ.memory addr) := by
  obtain ⟨out, steps, run, outputReg, words, bound, frame⟩ :=
    reconstructBlockProgram_exec (tape := tape) (cursor := cursor) bit bitReg count input output
      lower upper one inputFit outputFit loLe hiFit inside disjoint entries
  refine ⟨out, steps, ?_, outputReg, words, bound, frame⟩
  simpa [Reaches] using run.compile_correct reconstructBlockProgram.toProgram 0
    reconstructBlockProgram.contains_toProgram

#print axioms reconstructBlockProgram_exec
#print axioms reconstructBlockProgram_steps

end BaselineAudit
