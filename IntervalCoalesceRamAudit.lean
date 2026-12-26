module

public import IntervalAssemblyAudit
public import IntervalRankSetupAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def readCoalesceRecord : Stmt :=
  .seq (.prim (.load .word 6 1))
    (.seq (.prim (.wordBinary .add 1 1 5))
      (.seq (.prim (.load .word 7 1))
        (.seq (.prim (.wordBinary .add 1 1 5))
          (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .sub 0 0 5))))))

public theorem readCoalesceRecord_exec {w a lo hi remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (oneFit : 1 < 2 ^ w)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (one : σ.reg 5 = some (.word 1))
    (start : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w lo)))
    (stop : σ.memory (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w hi))) :
    ∃ out : Store w, Exec tape readCoalesceRecord σ cursor 6 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 3))) ∧
      out.reg 6 = some (.word (BitVec.ofNat w lo)) ∧
      out.reg 7 = some (.word (BitVec.ofNat w hi)) ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧ out.memory = σ.memory := by
  let s := σ.writeWord 6 (BitVec.ofNat w lo)
  let t := s.writeWord 1 (BitVec.ofNat w (a + 1))
  let u := t.writeWord 7 (BitVec.ofNat w hi)
  let v := u.writeWord 1 (BitVec.ofNat w (a + 2))
  let z := v.writeWord 1 (BitVec.ofNat w (a + 3))
  let out := z.writeWord 0 (BitVec.ofNat w remaining)
  have readLo : Exec tape (.prim (.load .word 6 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 6 1 input start
  have nextLo : Exec tape (.prim (.wordBinary .add 1 1 5)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w a) (b := 1)
      (by simpa [s, Store.writeWord] using input)
      (by simpa [s, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have readHi : Exec tape (.prim (.load .word 7 1)) t cursor 1 (.normal u cursor) :=
    Exec.loadWord 7 1 (addr := BitVec.ofNat w (a + 1)) (by simp [t])
      (by simpa [t, s, Store.writeWord] using stop)
  have nextHi : Exec tape (.prim (.wordBinary .add 1 1 5)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w (a + 1)) (b := 1)
      (by simp [u, t, Store.writeWord])
      (by simpa [u, t, s, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have nextRecord : Exec tape (.prim (.wordBinary .add 1 1 5)) v cursor 1 (.normal z cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w (a + 2)) (b := 1)
      (by simp [v]) (by simpa [v, u, t, s, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have decrement : Exec tape (.prim (.wordBinary .sub 0 0 5)) z cursor 1 (.normal out cursor) := by
    apply Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := 1)
    · simpa [z, v, u, t, s, Store.writeWord] using count
    · simpa [z, v, u, t, s, Store.writeWord] using one
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 oneFit (by omega)
  refine ⟨out, Exec.seqNormal readLo (Exec.seqNormal nextLo (Exec.seqNormal readHi
    (Exec.seqNormal nextHi (Exec.seqNormal nextRecord decrement)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, z, v, u, t, s, Store.writeWord]

@[expose] public def adoptCoalesceStop : Stmt := .prim (.wordBinary .or 4 7 7)

@[expose] public def mergeCoalesceRecord : Stmt :=
  .seq (.prim (.wordBinary .xor 6 6 4))
    (.ite 6 adoptCoalesceStop
      (.seq (emitRunPair 3 4)
        (.seq (.prim (.wordBinary .xor 3 6 4)) adoptCoalesceStop)))

public theorem mergeCoalesceRecord_exec {w p lo hi nextLo nextHi : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (hiFit : hi < 2 ^ w) (nextFit : nextLo < 2 ^ w)
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (nextLower : σ.reg 6 = some (.word (BitVec.ofNat w nextLo)))
    (nextUpper : σ.reg 7 = some (.word (BitVec.ofNat w nextHi))) :
    ∃ out : Store w,
      Exec tape mergeCoalesceRecord σ cursor (if hi = nextLo then 4 else 9) (.normal out cursor) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧ out.reg 5 = σ.reg 5 ∧
      out.reg 2 = some (.word (BitVec.ofNat w (if hi = nextLo then p else p + 3))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (if hi = nextLo then lo else nextLo))) ∧
      out.reg 4 = some (.word (BitVec.ofNat w nextHi)) ∧
      out.memory = if hi = nextLo then σ.memory else
        ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
          (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).memory := by
  let test := BitVec.ofNat w nextLo ^^^ BitVec.ofNat w hi
  let tested := σ.writeWord 6 test
  have compare : Exec tape (.prim (.wordBinary .xor 6 6 4)) σ cursor 1 (.normal tested cursor) :=
    Exec.wordBinary .xor 6 6 4 nextLower upper (by simp [test, evalWordBinary])
  have copyStop (s : Store w) (reg : s.reg 7 = some (.word (BitVec.ofNat w nextHi))) :
      Exec tape adoptCoalesceStop s cursor 1
        (.normal (s.writeWord 4 (BitVec.ofNat w nextHi)) cursor) :=
    Exec.wordBinary .or 4 7 7 reg reg (by simp [evalWordBinary])
  by_cases touch : hi = nextLo
  · let out := tested.writeWord 4 (BitVec.ofNat w nextHi)
    have testZero : tested.reg 6 = some (.word 0) := by simp [tested, test, touch]
    have saveStop : Exec tape adoptCoalesceStop tested cursor 1 (.normal out cursor) :=
      copyStop tested (by simpa [tested, Store.writeWord] using nextUpper)
    have exec : Exec tape mergeCoalesceRecord σ cursor 4 (.normal out cursor) :=
      Exec.seqNormal compare (Exec.iteZeroNormal testZero saveStop)
    refine ⟨out, by simpa only [touch, ite_true] using exec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [out, tested, touch, Store.writeWord, output, lower]
  · have testNotZero : test ≠ 0 := by
      intro zero
      have eq := BitVec.xor_eq_zero_iff.mp zero
      have values := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFit, Nat.mod_eq_of_lt nextFit] at values
      exact touch values.symm
    let emitted := ((tested.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
      (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).writeWord 2 (BitVec.ofNat w (p + 3))
    let recovered := emitted.writeWord 3 (BitVec.ofNat w nextLo)
    let out := recovered.writeWord 4 (BitVec.ofNat w nextHi)
    have emit : Exec tape (emitRunPair 3 4) tested cursor 5 (.normal emitted cursor) :=
      emitRunPair_exec 3 4 (by decide)
        (by simpa [tested, Store.writeWord] using output) (by simpa [tested, Store.writeWord] using one)
        (by simpa [tested, Store.writeWord] using lower) (by simpa [tested, Store.writeWord] using upper)
    have recover : Exec tape (.prim (.wordBinary .xor 3 6 4)) emitted cursor 1 (.normal recovered cursor) :=
      Exec.wordBinary .xor 3 6 4 (a := test) (b := BitVec.ofNat w hi)
        (by simp [emitted, tested, Store.writeWord, Store.writeCellWord])
        (by simpa [emitted, tested, Store.writeWord, Store.writeCellWord] using upper)
        (by simp [evalWordBinary, test])
    have saveStop : Exec tape adoptCoalesceStop recovered cursor 1 (.normal out cursor) :=
      copyStop recovered (by simpa [recovered, emitted, tested, Store.writeWord, Store.writeCellWord]
        using nextUpper)
    have branch := Exec.iteNonzero (x := adoptCoalesceStop)
      (show tested.reg 6 = some (.word test) by simp [tested]) testNotZero
      (Exec.seqNormal emit (Exec.seqNormal recover saveStop))
    have exec : Exec tape mergeCoalesceRecord σ cursor 9 (.normal out cursor) := Exec.seqNormal compare branch
    refine ⟨out, by simpa only [touch, ite_false] using exec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [out, recovered, emitted, tested, touch, Store.writeWord, Store.writeCellWord]

@[expose] public def coalesceScanStep : Stmt := .seq readCoalesceRecord mergeCoalesceRecord

public theorem coalesceScanStep_exec {w a p lo hi nextLo nextHi remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (oneFit : 1 < 2 ^ w) (hiFit : hi < 2 ^ w) (nextFit : nextLo < 2 ^ w)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (one : σ.reg 5 = some (.word 1))
    (nextStart : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w nextLo)))
    (nextStop : σ.memory (BitVec.ofNat w (a + 1)) = some (.word (BitVec.ofNat w nextHi))) :
    ∃ out : Store w,
      Exec tape coalesceScanStep σ cursor (if hi = nextLo then 10 else 15) (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 3))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (if hi = nextLo then p else p + 3))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (if hi = nextLo then lo else nextLo))) ∧
      out.reg 4 = some (.word (BitVec.ofNat w nextHi)) ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = if hi = nextLo then σ.memory else
        ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
          (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).memory := by
  obtain ⟨mid, read, midCount, midInput, midNextLo, midNextHi, midOutput, midLo, midHi, midOne, midMem⟩ :=
    readCoalesceRecord_exec (tape := tape) (cursor := cursor) oneFit count input one nextStart nextStop
  obtain ⟨out, merge, outCount, outInput, outOne, outOutput, outLo, outHi, outMem⟩ :=
    mergeCoalesceRecord_exec (tape := tape) (cursor := cursor) hiFit nextFit
      (midOutput.trans output) (midOne.trans one) (midLo.trans lower) (midHi.trans upper)
      midNextLo midNextHi
  refine ⟨out, ?_, outCount.trans midCount, outInput.trans midInput, outOutput, outLo,
    outHi, outOne.trans midOne, ?_⟩
  · by_cases touch : hi = nextLo <;>
      simpa [coalesceScanStep, touch] using Exec.seqNormal read merge
  · simpa only [Store.writeCellWord, midMem] using outMem

@[expose] public def coalesceScanLoop : Stmt := .loop 0 coalesceScanStep

@[expose] public def coalescePendingProgram : Stmt := .seq coalesceScanLoop (emitRunPair 3 4)

private def coalesceWriteMemory {w : ℕ} (σ : Store w) (p lo hi : ℕ) :=
  ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
    (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).memory

private theorem coalesceAddrValue {w x : ℕ} (fit : x < 2 ^ w) : (BitVec.ofNat w x).toNat = x := by
  simp [Nat.mod_eq_of_lt fit]

private theorem coalesceWrite_start {w p lo hi : ℕ} {σ : Store w} (fit : p + 1 < 2 ^ w) :
    coalesceWriteMemory σ p lo hi (BitVec.ofNat w p) = some (.word (BitVec.ofNat w lo)) := by
  have different : BitVec.ofNat w p ≠ BitVec.ofNat w (p + 1) := by
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [coalesceAddrValue (by omega : p < 2 ^ w), coalesceAddrValue fit] at h
    omega
  simp [coalesceWriteMemory, Store.writeCellWord, different]

private theorem coalesceWrite_stop {w p lo hi : ℕ} {σ : Store w} :
    coalesceWriteMemory σ p lo hi (BitVec.ofNat w (p + 1)) =
      some (.word (BitVec.ofNat w hi)) := by
  simp [coalesceWriteMemory, Store.writeCellWord]

private theorem coalesceWrite_frame {w p lo hi : ℕ} {σ : Store w} (fit : p + 1 < 2 ^ w)
    {addr : BitVec w} (outside : OutsidePositions p 3 addr) :
    coalesceWriteMemory σ p lo hi addr = σ.memory addr := by
  unfold OutsidePositions at outside
  have first : addr ≠ BitVec.ofNat w p := by
    intro eq
    rw [eq, coalesceAddrValue (by omega : p < 2 ^ w)] at outside
    omega
  have second : addr ≠ BitVec.ofNat w (p + 1) := by
    intro eq
    rw [eq, coalesceAddrValue fit] at outside
    omega
  simp [coalesceWriteMemory, Store.writeCellWord, first, second]

private theorem runPairWords_preservedOnRange {w a : ℕ} {runs : List (ℕ × ℕ)}
    {before after : BitVec w → Option (Value w)}
    (entries : RunPairWords before a runs) (fit : a + 3 * runs.length < 2 ^ w)
    (agree : ∀ addr : BitVec w, a ≤ addr.toNat → addr.toNat < a + 3 * runs.length →
      after addr = before addr) : RunPairWords after a runs := by
  induction runs generalizing a with
  | nil => trivial
  | cons pair rest ih =>
    obtain ⟨lo, hi⟩ := pair
    obtain ⟨loFit, hiFit, first, second, tail⟩ := entries
    simp only [List.length_cons, Nat.mul_succ] at fit agree
    have addr0 : (BitVec.ofNat w a).toNat = a := coalesceAddrValue (by omega)
    have addr1 : (BitVec.ofNat w (a + 1)).toNat = a + 1 := coalesceAddrValue (by omega)
    refine ⟨loFit, hiFit, ?_, ?_, ih tail (by omega) ?_⟩
    · rw [agree _ (by omega) (by omega), first]
    · rw [agree _ (by omega) (by omega), second]
    · intro addr lower upper
      exact agree addr (by omega) (by omega)

public theorem coalescePendingProgram_exec {w a p lo hi : ℕ}
    {rest : List (ℕ × ℕ)} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w rest.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (lower : σ.reg 3 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 4 = some (.word (BitVec.ofNat w hi)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + 3 * rest.length < 2 ^ w)
    (outputFit : p + 3 * (rest.length + 1) < 2 ^ w)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w)
    (disjoint : a + 3 * rest.length ≤ p ∨ p + 3 * (rest.length + 1) ≤ a)
    (entries : RunPairWords σ.memory a rest) :
    let runs := coalesceFrom (lo, hi) rest
    ∃ (mid out : Store w) (scan : ℕ),
      Exec tape coalesceScanLoop σ cursor scan (.normal mid cursor) ∧
      Exec tape (emitRunPair 3 4) mid cursor 5 (.normal out cursor) ∧
      scan + 5 = 12 * rest.length + 5 * runs.length + 1 ∧
      out.reg 0 = some (.word 0) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 3 * rest.length))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) ∧
      RunPairWords out.memory p runs ∧
      (∀ addr, OutsidePositions p (3 * runs.length) addr → out.memory addr = σ.memory addr) := by
  induction rest generalizing a p lo hi σ with
  | nil =>
    let out := ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
      (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).writeWord 2 (BitVec.ofNat w (p + 3))
    have final : Exec tape (emitRunPair 3 4) σ cursor 5 (.normal out cursor) :=
      emitRunPair_exec 3 4 (by decide) output one lower upper
    have zero : σ.reg 0 = some (.word 0) := by simpa using count
    have fit : p + 1 < 2 ^ w := by simp at outputFit; omega
    refine ⟨σ, out, 1, Exec.loopExit zero, final, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [out, Store.writeWord, Store.writeCellWord] using zero
    · simpa [out, Store.writeWord, Store.writeCellWord] using input
    · simp [out, coalesceFrom]
    · exact ⟨loFit, hiFit, coalesceWrite_start fit, coalesceWrite_stop, trivial⟩
    · exact fun _ h ↦ coalesceWrite_frame fit h
  | cons next xs ih =>
    obtain ⟨x, y⟩ := next
    obtain ⟨xFit, yFit, first, second, tail⟩ := entries
    simp only [List.length_cons, Nat.mul_succ] at inputFit outputFit disjoint
    have oneFit : 1 < 2 ^ w := by omega
    have countFit : xs.length + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (xs.length + 1) ≠ 0 := by
      intro h
      have eq := congrArg BitVec.toNat h
      simp [coalesceAddrValue countFit] at eq
    obtain ⟨s, body, sc, si, sp, slo, shi, sone, mem⟩ :=
      coalesceScanStep_exec (tape := tape) (cursor := cursor) oneFit hiFit xFit
        count input output lower upper one first second
    let added : List (ℕ × ℕ) := if hi = x then [] else [(lo, hi)]
    let q := if hi = x then p else p + 3
    let nextLower := if hi = x then lo else x
    let restRuns := coalesceFrom (nextLower, y) xs
    let runs := coalesceFrom (lo, hi) ((x, y) :: xs)
    have runEq : runs = added ++ restRuns := by
      by_cases touch : hi = x <;> simp [runs, added, restRuns, nextLower, coalesceFrom, touch]
    have qEq : q = p + 3 * added.length := by by_cases touch : hi = x <;> simp [q, added, touch]
    have addedLe : added.length ≤ 1 := by by_cases touch : hi = x <;> simp [added, touch]
    have qLower : p ≤ q := by rw [qEq]; omega
    have qUpper : q ≤ p + 3 := by rw [qEq]; omega
    have nextLowFit : nextLower < 2 ^ w := by by_cases touch : hi = x <;> simp [nextLower, *]
    have fit : p + 1 < 2 ^ w := by omega
    have bodyFrame (addr : BitVec w) (outside : OutsidePositions p (3 * added.length) addr) :
        s.memory addr = σ.memory addr := by
      by_cases touch : hi = x
      · rw [mem, ite_eq_left touch]
      · rw [mem, ite_eq_right touch]
        exact coalesceWrite_frame fit (by simpa [added, touch] using outside)
    have nextEntries : RunPairWords s.memory (a + 3) xs := by
      apply runPairWords_preservedOnRange tail (by omega)
      intro addr lower high
      apply bodyFrame
      unfold OutsidePositions
      omega
    obtain ⟨mid, out, scan, loop, final, cost, zero, finishA, finishP, written, frame⟩ :=
      ih (a := a + 3) (p := q) (lo := nextLower) (hi := y) sc si sp slo shi (sone.trans one)
        (by omega) (by omega) nextLowFit yFit (by omega) nextEntries
    have lengthEq : runs.length = added.length + restRuns.length := by rw [runEq, List.length_append]
    have bodyCost : (if hi = x then 10 else 15) = 10 + 5 * added.length := by
      by_cases touch : hi = x <;> simp [added, touch]
    change ∃ (mid out : Store w) (scan : ℕ), _ ∧ _ ∧
      scan + 5 = 12 * ((x, y) :: xs).length + 5 * runs.length + 1 ∧ _ ∧ _ ∧ _ ∧
      RunPairWords out.memory p runs ∧ _
    refine ⟨mid, out, _, Exec.loopNormal count nonzero body loop, final, ?_, zero, ?_, ?_, ?_, ?_⟩
    · change scan + 5 = 12 * xs.length + 5 * restRuns.length + 1 at cost
      simp only [List.length_cons]
      rw [lengthEq, bodyCost]
      omega
    · simpa only [List.length_cons, Nat.mul_succ, Nat.add_right_comm a 3, Nat.add_assoc] using finishA
    · have endEq : q + 3 * restRuns.length = p + 3 * runs.length := by rw [qEq, lengthEq]; omega
      change out.reg 2 = some (.word (BitVec.ofNat w (q + 3 * restRuns.length))) at finishP
      change out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length)))
      simpa only [endEq] using finishP
    · change RunPairWords out.memory q restRuns at written
      rw [runEq]
      apply runPairWords_append ?_ (qEq ▸ written)
      by_cases touch : hi = x
      · simp [added, touch, RunPairWords]
      · have qNext : q = p + 3 := by simp [q, touch]
        simp only [added, touch, ite_false]
        refine ⟨loFit, hiFit, ?_, ?_, trivial⟩
        · have outside : OutsidePositions q (3 * restRuns.length) (BitVec.ofNat w p) :=
            Or.inl (by rw [coalesceAddrValue (by omega : p < 2 ^ w), qNext]; omega)
          rw [frame _ outside, mem, ite_eq_right touch]
          exact coalesceWrite_start fit
        · have outside : OutsidePositions q (3 * restRuns.length) (BitVec.ofNat w (p + 1)) :=
            Or.inl (by rw [coalesceAddrValue fit, qNext]; omega)
          rw [frame _ outside, mem, ite_eq_right touch]
          exact coalesceWrite_stop
    · intro addr outside
      unfold OutsidePositions at outside
      rw [lengthEq] at outside
      exact (frame addr (by change OutsidePositions q (3 * restRuns.length) addr
                            unfold OutsidePositions; omega)).trans
        (bodyFrame addr (by unfold OutsidePositions; omega))

@[expose] public def coalesceRunsProgram : Stmt :=
  .ite 0 (.prim (.wordBinary .or 2 2 2))
    (.seq readCoalesceRecord
      (.seq (.prim (.wordBinary .or 3 6 6)) (.seq adoptCoalesceStop coalescePendingProgram)))

@[expose] public def coalesceRunsSteps (runs : List (ℕ × ℕ)) : ℕ :=
  if runs.isEmpty then 3 else 12 * (runs.length - 1) + 5 * (coalesceRuns runs).length + 10

public theorem coalesceRunsProgram_exec {w a p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + 3 * runs.length < 2 ^ w)
    (outputFit : p + 3 * runs.length < 2 ^ w)
    (disjoint : a + 3 * runs.length ≤ p ∨ p + 3 * runs.length ≤ a)
    (entries : RunPairWords σ.memory a runs) :
    ∃ out : Store w, Exec tape coalesceRunsProgram σ cursor (coalesceRunsSteps runs) (.normal out cursor) ∧
      out.reg 0 = some (.word 0) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 3 * runs.length))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * (coalesceRuns runs).length))) ∧
      RunPairWords out.memory p (coalesceRuns runs) ∧
      (∀ addr, OutsidePositions p (3 * (coalesceRuns runs).length) addr →
        out.memory addr = σ.memory addr) := by
  cases runs with
  | nil =>
    let out := σ.writeWord 2 (BitVec.ofNat w p)
    have keep : Exec tape (.prim (.wordBinary .or 2 2 2)) σ cursor 1 (.normal out cursor) :=
      Exec.wordBinary .or 2 2 2 output output (by simp [evalWordBinary])
    have zero : σ.reg 0 = some (.word 0) := by simpa using count
    refine ⟨out, Exec.iteZeroNormal zero keep, ?_, ?_, ?_, trivial, fun _ _ ↦ rfl⟩
    · simpa [out, Store.writeWord] using zero
    · simpa [out, Store.writeWord] using input
    · simp [out, coalesceRuns]
  | cons run rest =>
    obtain ⟨lo, hi⟩ := run
    obtain ⟨loFit, hiFit, start, stop, tail⟩ := entries
    simp only [List.length_cons, Nat.mul_succ] at inputFit outputFit disjoint
    have countFit : rest.length + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (rest.length + 1) ≠ 0 := by
      intro h
      have eq := congrArg BitVec.toNat h
      simp [coalesceAddrValue countFit] at eq
    obtain ⟨s, read, sc, si, slo, shi, sp, _, _, sone, smem⟩ :=
      readCoalesceRecord_exec (tape := tape) (cursor := cursor) (by omega : 1 < 2 ^ w)
        count input one start stop
    let t := s.writeWord 3 (BitVec.ofNat w lo)
    let init := t.writeWord 4 (BitVec.ofNat w hi)
    have copyLo : Exec tape (.prim (.wordBinary .or 3 6 6)) s cursor 1 (.normal t cursor) :=
      Exec.wordBinary .or 3 6 6 slo slo (by simp [evalWordBinary])
    have tHi : t.reg 7 = some (.word (BitVec.ofNat w hi)) := by simpa [t, Store.writeWord] using shi
    have copyHi : Exec tape adoptCoalesceStop t cursor 1 (.normal init cursor) :=
      Exec.wordBinary .or 4 7 7 tHi tHi (by simp [evalWordBinary])
    have initMem : init.memory = σ.memory := smem
    obtain ⟨mid, out, scan, loop, final, cost, zero, endA, endP, encoded, frame⟩ :=
      coalescePendingProgram_exec (tape := tape) (cursor := cursor) (σ := init)
        (by simpa [init, t, Store.writeWord] using sc)
        (by simpa [init, t, Store.writeWord] using si)
        (by simpa [init, t, Store.writeWord] using sp.trans output)
        (by simp [init, t, Store.writeWord]) (by simp [init])
        (by simpa [init, t, Store.writeWord] using sone.trans one)
        (by omega) (by omega) loFit hiFit (by omega) (by simpa only [initMem] using tail)
    have pending : Exec tape coalescePendingProgram init cursor (scan + 5) (.normal out cursor) :=
      Exec.seqNormal loop final
    refine ⟨out, ?_, zero, ?_, endP, encoded, fun addr outside ↦ (frame addr outside).trans ?_⟩
    · have entire := Exec.iteNonzero (x := .prim (.wordBinary .or 2 2 2)) count nonzero
        (Exec.seqNormal read (Exec.seqNormal copyLo (Exec.seqNormal copyHi pending)))
      have steps : 6 + (1 + (1 + (scan + 5))) + 1 = coalesceRunsSteps ((lo, hi) :: rest) := by
        simp only [coalesceRunsSteps, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          List.length_cons, Nat.add_sub_cancel, coalesceRuns]
        omega
      simpa only [steps, coalesceRunsProgram] using entire
    · simpa only [List.length_cons, Nat.mul_succ, Nat.add_right_comm a 3, Nat.add_assoc] using endA
    · exact congrFun initMem addr

public theorem coalesceRunsProgram_steps {w a p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1))
    (inputFit : a + 3 * runs.length < 2 ^ w)
    (outputFit : p + 3 * runs.length < 2 ^ w)
    (disjoint : a + 3 * runs.length ≤ p ∨ p + 3 * runs.length ≤ a)
    (entries : RunPairWords σ.memory a runs) :
    ∃ out : Store w, Steps (machineStep coalesceRunsProgram.toProgram) tape
      (σ.at 0) cursor (coalesceRunsSteps runs) (out.at coalesceRunsProgram.size) cursor ∧
      out.reg 0 = some (.word 0) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 3 * runs.length))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * (coalesceRuns runs).length))) ∧
      RunPairWords out.memory p (coalesceRuns runs) ∧
      (∀ addr, OutsidePositions p (3 * (coalesceRuns runs).length) addr →
        out.memory addr = σ.memory addr) := by
  obtain ⟨out, exec, zero, endA, endP, encoded, frame⟩ :=
    coalesceRunsProgram_exec count input output one inputFit outputFit disjoint entries
  refine ⟨out, ?_, zero, endA, endP, encoded, frame⟩
  simpa [Reaches] using exec.compile_correct coalesceRunsProgram.toProgram 0
    coalesceRunsProgram.contains_toProgram

@[expose] public def saveCoalesceOutputBase : Stmt :=
  .seq (.prim (.wordConst 3 3))
    (.seq (.prim (.wordBinary .mul 3 3 0))
      (.seq (.prim (.wordBinary .add 3 1 3)) (.prim (.store 3 2))))

private theorem saveCoalesceOutputBase_exec {w a p n : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (threeFit : 3 < 2 ^ w)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w n)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p))) :
    let saved := (σ.writeWord 3 (BitVec.ofNat w (a + 3 * n))).writeCellWord
      (BitVec.ofNat w (a + 3 * n)) (BitVec.ofNat w p)
    Exec tape saveCoalesceOutputBase σ cursor 4 (.normal saved cursor) := by
  let s := σ.writeWord 3 (BitVec.ofNat w 3)
  let t := s.writeWord 3 (BitVec.ofNat w (3 * n))
  let u := t.writeWord 3 (BitVec.ofNat w (a + 3 * n))
  have first : Exec tape (.prim (.wordConst 3 3)) σ cursor 1 (.normal s cursor) :=
    Exec.wordConst 3 threeFit
  have offset : Exec tape (.prim (.wordBinary .mul 3 3 0)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .mul 3 3 0 (a := BitVec.ofNat w 3) (b := BitVec.ofNat w n)
      (by simp [s]) (by simpa [s, Store.writeWord] using count)
      (by simp [evalWordBinary, BitVec.ofNat_mul_ofNat])
  have address : Exec tape (.prim (.wordBinary .add 3 1 3)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .add 3 1 3 (a := BitVec.ofNat w a) (b := BitVec.ofNat w (3 * n))
      (by simpa [t, s, Store.writeWord] using input)
      (by simp [t]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have write : Exec tape (.prim (.store 3 2)) u cursor 1
      (.normal (u.writeCellWord (BitVec.ofNat w (a + 3 * n)) (BitVec.ofNat w p)) cursor) :=
    Exec.storeWord 3 2 (by simp [u]) (by simpa [u, t, s, Store.writeWord] using output)
  simpa +contextual [saveCoalesceOutputBase, u, t, s, Store.writeWord] using
    Exec.seqNormal first (Exec.seqNormal offset (Exec.seqNormal address write))

@[expose] public def coalesceRankProgram : Stmt :=
  .seq saveCoalesceOutputBase (.seq coalesceRunsProgram
    (.seq (.prim (.load .word 3 1)) (.seq prepareRankFromCursor fillRankProgram)))

@[expose] public def coalesceRankSteps (runs : List (ℕ × ℕ)) : ℕ :=
  coalesceRunsSteps runs + 12 * (coalesceRuns runs).length + 11

public theorem coalesceRankSteps_le (runs : List (ℕ × ℕ)) :
    coalesceRankSteps runs ≤ 29 * runs.length + 14 := by
  have mergedLength := coalesceRuns_length runs
  cases runs with
  | nil => decide
  | cons head tail =>
    simp only [coalesceRankSteps, coalesceRunsSteps, List.isEmpty_cons, Bool.false_eq_true,
      ite_false, List.length_cons, Nat.add_sub_cancel] at *
    omega

private theorem coalesceRankProgram_exec {w a p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1)) (threeFit : 3 < 2 ^ w)
    (inputFit : a + 3 * runs.length < 2 ^ w)
    (outputFit : p + 3 * runs.length < 2 ^ w)
    (disjoint : a + 3 * runs.length < p ∨ p + 3 * runs.length ≤ a)
    (entries : RunPairWords σ.memory a runs)
    (positive : ∀ r ∈ runs, r.1 < r.2) (ordered : runs.Pairwise (fun x y ↦ x.2 ≤ y.1)) :
    let merged := coalesceRuns runs
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    let scratch := BitVec.ofNat w (a + 3 * runs.length)
    ∃ out : Store w, Exec tape coalesceRankProgram σ cursor (coalesceRankSteps runs) (.normal out cursor) ∧
      RankedRunMemory model p out.memory ∧
      out.memory scratch = some (.word (BitVec.ofNat w p)) ∧
      (∀ addr, addr ≠ scratch → OutsidePositions p (3 * merged.length) addr →
        out.memory addr = σ.memory addr) := by
  let scratch := BitVec.ofNat w (a + 3 * runs.length)
  let saved := (σ.writeWord 3 scratch).writeCellWord scratch (BitVec.ofNat w p)
  have save : Exec tape saveCoalesceOutputBase σ cursor 4 (.normal saved cursor) :=
    saveCoalesceOutputBase_exec threeFit count input output
  have scratchVal : scratch.toNat = a + 3 * runs.length := coalesceAddrValue inputFit
  have savedAt : saved.memory scratch = some (.word (BitVec.ofNat w p)) := by
    simp [saved, Store.writeCellWord]
  have savedFrame (addr : BitVec w) (notScratch : addr ≠ scratch) :
      saved.memory addr = σ.memory addr := by
    simp [saved, Store.writeCellWord, notScratch]
  have entriesSaved : RunPairWords saved.memory a runs := by
    apply runPairWords_preservedOnRange entries inputFit
    intro addr _ before
    apply savedFrame
    intro eq
    rw [eq, scratchVal] at before
    omega
  obtain ⟨middle, merge, _, finishA, finishP, mergedWords, mergeFrame⟩ :=
    coalesceRunsProgram_exec (tape := tape) (cursor := cursor) (σ := saved)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using count)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using input)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using output)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using one)
      inputFit outputFit (by omega) entriesSaved
  let merged := coalesceRuns runs
  have mergedLength : merged.length ≤ runs.length := coalesceRuns_length runs
  have mergedFit : p + 3 * merged.length < 2 ^ w := by omega
  have scratchOutside : OutsidePositions p (3 * merged.length) scratch := by
    unfold OutsidePositions
    rw [scratchVal]
    omega
  have scratchMem : middle.memory scratch = some (.word (BitVec.ofNat w p)) :=
    (mergeFrame scratch scratchOutside).trans savedAt
  let loaded := middle.writeWord 3 (BitVec.ofNat w p)
  have load : Exec tape (.prim (.load .word 3 1)) middle cursor 1 (.normal loaded cursor) :=
    Exec.loadWord 3 1 finishA scratchMem
  obtain ⟨ready, setup, zero, len, base, sameMem⟩ :=
    prepareRankFromCursor_exec (tape := tape) (cursor := cursor) (σ := loaded) mergedFit threeFit
      (by simpa [loaded, Store.writeWord] using finishP) (by simp [loaded])
  have readyMem : ready.memory = middle.memory := sameMem
  obtain ⟨pos, separated, _⟩ := coalesceRuns_correct positive ordered
  obtain ⟨out, rank, encoded, rankFrame⟩ := rankRunPairWords_exec (tape := tape) (cursor := cursor)
    (show RunPairWords ready.memory p merged by rw [readyMem]; exact mergedWords) mergedFit pos
    (separated.imp (fun h ↦ h.le)) zero len base
  have final : Exec tape coalesceRankProgram σ cursor (coalesceRankSteps runs) (.normal out cursor) := by
    have steps := Exec.seqNormal save (Exec.seqNormal merge
      (Exec.seqNormal load (Exec.seqNormal setup rank)))
    have cost : 4 + (coalesceRunsSteps runs + (1 + (5 + (12 * merged.length + 1)))) =
        coalesceRankSteps runs := by change _ = coalesceRunsSteps runs + 12 * merged.length + 11; omega
    simpa only [cost, coalesceRankProgram] using steps
  have rankUnchanged (addr : BitVec w) (outside : OutsidePositions p (3 * merged.length) addr) :
      out.memory addr = ready.memory addr := by
    apply rankFrame
    intro i hi eq
    have legal : p + 3 * i + 2 < 2 ^ w := by omega
    unfold OutsidePositions at outside
    rw [eq, coalesceAddrValue legal] at outside
    omega
  refine ⟨out, final, encoded, ?_, ?_⟩
  · rw [rankUnchanged _ scratchOutside, readyMem]
    exact scratchMem
  · intro addr notScratch outside
    rw [rankUnchanged _ outside, readyMem, mergeFrame _ outside]
    exact savedFrame _ notScratch

public theorem coalesceRankProgram_steps {w a p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1)) (threeFit : 3 < 2 ^ w)
    (inputFit : a + 3 * runs.length < 2 ^ w)
    (outputFit : p + 3 * runs.length < 2 ^ w)
    (disjoint : a + 3 * runs.length < p ∨ p + 3 * runs.length ≤ a)
    (entries : RunPairWords σ.memory a runs)
    (positive : ∀ r ∈ runs, r.1 < r.2) (ordered : runs.Pairwise (fun x y ↦ x.2 ≤ y.1)) :
    let merged := coalesceRuns runs
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    let scratch := BitVec.ofNat w (a + 3 * runs.length)
    ∃ out : Store w, Steps (machineStep coalesceRankProgram.toProgram) tape
      (σ.at 0) cursor (coalesceRankSteps runs) (out.at coalesceRankProgram.size) cursor ∧
      RankedRunMemory model p out.memory ∧
      out.memory scratch = some (.word (BitVec.ofNat w p)) ∧
      (∀ addr, addr ≠ scratch → OutsidePositions p (3 * merged.length) addr →
        out.memory addr = σ.memory addr) := by
  obtain ⟨out, exec, encoded, saved, frame⟩ := coalesceRankProgram_exec count input output one
    threeFit inputFit outputFit disjoint entries positive ordered
  refine ⟨out, ?_, encoded, saved, frame⟩
  simpa [Reaches] using exec.compile_correct coalesceRankProgram.toProgram 0
    coalesceRankProgram.contains_toProgram

#print axioms readCoalesceRecord_exec
#print axioms mergeCoalesceRecord_exec
#print axioms coalesceScanStep_exec
#print axioms coalescePendingProgram_exec
#print axioms coalesceRunsProgram_exec
#print axioms coalesceRunsProgram_steps
#print axioms coalesceRankSteps_le
#print axioms coalesceRankProgram_steps

end BaselineAudit
