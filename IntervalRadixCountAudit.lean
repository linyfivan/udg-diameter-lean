module

public import IntervalScatterRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def radixCountZerosBody : Stmt :=
  .seq (.prim (.load .word 6 1)) (.seq radixDigitProgram
    (.seq (.prim (.wordBinary .sub 7 5 7))
      (.seq (.prim (.wordBinary .add 3 3 7))
        (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .sub 0 0 5))))))

private theorem radixCountZerosBody_exec {w i x input cut remaining : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (cutReg : σ.reg 3 = some (.word (BitVec.ofNat w cut)))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i))) (maskReg : σ.reg 5 = some (.word 1))
    (entry : σ.memory (BitVec.ofNat w input) = some (.word (BitVec.ofNat w x))) :
    ∃ out : Store w, Exec tape radixCountZerosBody σ cursor 7 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (input + 1))) ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = some (.word (BitVec.ofNat w (cut + (if radixDigit i x = 0 then 1 else 0)))) ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧ out.memory = σ.memory := by
  let d := radixDigit i x
  have dSmall : d < 2 := Nat.mod_lt _ (by decide)
  have cap := Nat.lt_two_pow_self (n := w)
  have oneFit : 1 < 2 ^ w := by omega
  have incEq : 1 - d = if d = 0 then 1 else 0 := by split <;> omega
  let a := σ.writeWord 6 (BitVec.ofNat w x)
  let b := a.writeWord 7 (BitVec.ofNat w d)
  let c := b.writeWord 7 (BitVec.ofNat w (1 - d))
  let e := c.writeWord 3 (BitVec.ofNat w (cut + (1 - d)))
  let f := e.writeWord 1 (BitVec.ofNat w (input + 1))
  let out := f.writeWord 0 (BitVec.ofNat w remaining)
  have read : Exec tape (.prim (.load .word 6 1)) σ cursor 1 (.normal a cursor) :=
    Exec.loadWord 6 1 inputReg entry
  have digit : Exec tape radixDigitProgram a cursor 2 (.normal b cursor) :=
    radixDigitProgram_exec shift fits (by simpa [a, Store.writeWord] using shiftReg)
      (by simpa [a, Store.writeWord] using maskReg) (by simp [a])
  have complement : Exec tape (.prim (.wordBinary .sub 7 5 7)) b cursor 1 (.normal c cursor) := by
    apply Exec.wordBinary .sub 7 5 7 (a := BitVec.ofNat w 1) (b := BitVec.ofNat w d)
    · simpa [b, a, Store.writeWord] using maskReg
    · simp [b]
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      exact BitVec.ofNat_sub_ofNat_of_le 1 d (by omega) (by omega)
  have accumulate : Exec tape (.prim (.wordBinary .add 3 3 7)) c cursor 1 (.normal e cursor) :=
    Exec.wordBinary .add 3 3 7 (a := BitVec.ofNat w cut) (b := BitVec.ofNat w (1 - d))
      (by simpa [c, b, a, Store.writeWord] using cutReg) (by simp [c])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have advance : Exec tape (.prim (.wordBinary .add 1 1 5)) e cursor 1 (.normal f cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w input) (b := 1)
      (by simpa [e, c, b, a, Store.writeWord] using inputReg)
      (by simpa [e, c, b, a, Store.writeWord] using maskReg)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) f cursor 1 (.normal out cursor) := by
    apply Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := 1)
    · simpa [f, e, c, b, a, Store.writeWord] using countReg
    · simpa [f, e, c, b, a, Store.writeWord] using maskReg
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 oneFit (by omega)
  refine ⟨out, Exec.seqNormal read (Exec.seqNormal digit (Exec.seqNormal complement
    (Exec.seqNormal accumulate (Exec.seqNormal advance dec)))), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, f, e, c, b, a, incEq, d, Store.writeWord]

@[expose] public def radixCountZerosProgram : Stmt := .loop 0 radixCountZerosBody

public theorem radixCountZerosProgram_exec {w i input cut : ℕ}
    {xs : List ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : ∀ x ∈ xs, x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w xs.length)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (cutReg : σ.reg 3 = some (.word (BitVec.ofNat w cut)))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i))) (maskReg : σ.reg 5 = some (.word 1))
    (inputFit : input + xs.length < 2 ^ w)
    (cutFit : cut + (zeroPositions i xs).length < 2 ^ w)
    (entries : PositionWords input xs σ.memory) :
    ∃ out : Store w,
      Exec tape radixCountZerosProgram σ cursor (9 * xs.length + 1) (.normal out cursor) ∧
      out.reg 0 = some (.word 0) ∧ out.reg 1 = some (.word (BitVec.ofNat w (input + xs.length))) ∧
      out.reg 2 = σ.reg 2 ∧
      out.reg 3 = some (.word (BitVec.ofNat w (cut + (zeroPositions i xs).length))) ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧ out.memory = σ.memory := by
  induction xs generalizing input cut σ with
  | nil =>
    exact ⟨σ, Exec.loopExit countReg, countReg, inputReg, rfl, cutReg, rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := positionWords_cons.mp entries
    obtain ⟨s, body, sc, si, sr, sz, sd, sm, memory⟩ :=
      radixCountZerosBody_exec (tape := tape) (cursor := cursor)
        shift (fits x (by simp)) countReg inputReg cutReg shiftReg maskReg first
    let inc : ℕ := if radixDigit i x = 0 then 1 else 0
    have zeroLength : (zeroPositions i (x :: xs)).length = inc + (zeroPositions i xs).length := by
      by_cases zero : radixDigit i x = 0 <;>
        simp [zeroPositions, inc, zero, Nat.add_comm 1]
    rw [zeroLength] at cutFit
    have tailFit : ∀ y ∈ xs, y < 2 ^ w := fun y hy ↦ fits y (List.mem_cons_of_mem _ hy)
    obtain ⟨out, rest, oc, oi, or, oz, od, om, outMemory⟩ :=
      ih tailFit sc si sz (sd.trans shiftReg) (sm.trans maskReg)
        (by simp only [List.length_cons] at inputFit; omega) (by omega) (by rwa [memory])
    have sizeFit : xs.length + 1 < 2 ^ w := by simp only [List.length_cons] at inputFit; omega
    have nonzero : BitVec.ofNat w (xs.length + 1) ≠ 0 := by
      intro eq
      simpa [Nat.mod_eq_of_lt sizeFit] using congrArg BitVec.toNat eq
    refine ⟨out, ?_, oc, ?_, or.trans sr, ?_, od.trans sd, om.trans sm, outMemory.trans memory⟩
    · rw [List.length_cons, show 9 * (xs.length + 1) + 1 = 7 + 2 + (9 * xs.length + 1) by omega]
      exact Exec.loopNormal countReg nonzero body rest
    · simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm input 1 xs.length] using oi
    · simpa only [zeroLength, ← Nat.add_assoc] using oz

@[expose] public def radixPassPrepare : Stmt :=
  .seq (.prim (.wordBinary .sub 7 2 5))
    (.seq (.prim (.store 7 0)) (.prim (.wordBinary .or 3 2 2)))

@[expose] public def radixPassRewind : Stmt :=
  .seq (.prim (.wordBinary .sub 7 2 5))
    (.seq (.prim (.load .word 0 7)) (.prim (.wordBinary .sub 1 1 0)))

@[expose] public def radixPassProgram : Stmt :=
  .seq radixPassPrepare (.seq radixCountZerosProgram (.seq radixPassRewind radixScatterProgram))

private theorem radixPassPrepare_exec {w output count : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (outputPos : 0 < output) (oneFit : 1 < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w count)))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w output)))
    (maskReg : σ.reg 5 = some (.word 1)) :
    let scratch := BitVec.ofNat w (output - 1)
    let saved := (σ.writeCellWord scratch (BitVec.ofNat w count)).writeWord 7 scratch
    Exec tape radixPassPrepare σ cursor 3
      (.normal (saved.writeWord 3 (BitVec.ofNat w output)) cursor) := by
  dsimp only
  let scratch := BitVec.ofNat w (output - 1)
  let a := σ.writeWord 7 scratch
  let b := a.writeCellWord scratch (BitVec.ofNat w count)
  have addr : Exec tape (.prim (.wordBinary .sub 7 2 5)) σ cursor 1 (.normal a cursor) := by
    apply Exec.wordBinary .sub 7 2 5 outputReg maskReg
    simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
    exact BitVec.ofNat_sub_ofNat_of_le output 1 oneFit (by omega)
  have save : Exec tape (.prim (.store 7 0)) a cursor 1 (.normal b cursor) :=
    Exec.storeWord 7 0 (by simp [a]) (by simpa [a, Store.writeWord] using countReg)
  have copy : Exec tape (.prim (.wordBinary .or 3 2 2)) b cursor 1
      (.normal (b.writeWord 3 (BitVec.ofNat w output)) cursor) := by
    have ptr : b.reg 2 = some (.word (BitVec.ofNat w output)) := by
      simpa [b, a, Store.writeWord, Store.writeCellWord] using outputReg
    apply Exec.wordBinary .or 3 2 2 ptr ptr
    simp [evalWordBinary]
  exact Exec.seqNormal addr (Exec.seqNormal save copy)

private theorem radixPassRewind_exec {w output input count : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (outputPos : 0 < output) (oneFit : 1 < 2 ^ w) (countFit : count < 2 ^ w)
    (pastEnd : σ.reg 1 = some (.word (BitVec.ofNat w (input + count))))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w output)))
    (maskReg : σ.reg 5 = some (.word 1))
    (saved : σ.memory (BitVec.ofNat w (output - 1)) = some (.word (BitVec.ofNat w count))) :
    let scratch := BitVec.ofNat w (output - 1)
    let out := ((σ.writeWord 7 scratch).writeWord 0 (BitVec.ofNat w count)).writeWord 1
      (BitVec.ofNat w input)
    Exec tape radixPassRewind σ cursor 3 (.normal out cursor) := by
  dsimp only
  let a := σ.writeWord 7 (BitVec.ofNat w (output - 1))
  let b := a.writeWord 0 (BitVec.ofNat w count)
  have addr : Exec tape (.prim (.wordBinary .sub 7 2 5)) σ cursor 1 (.normal a cursor) := by
    apply Exec.wordBinary .sub 7 2 5 outputReg maskReg
    simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
    exact BitVec.ofNat_sub_ofNat_of_le output 1 oneFit (by omega)
  have load : Exec tape (.prim (.load .word 0 7)) a cursor 1 (.normal b cursor) :=
    Exec.loadWord 0 7 (addr := BitVec.ofNat w (output - 1)) (by simp [a]) saved
  have rewind : Exec tape (.prim (.wordBinary .sub 1 1 0)) b cursor 1
      (.normal (b.writeWord 1 (BitVec.ofNat w input)) cursor) := by
    apply Exec.wordBinary .sub 1 1 0 (a := BitVec.ofNat w (input + count)) (b := BitVec.ofNat w count)
    · simpa [b, a, Store.writeWord] using pastEnd
    · simp [b]
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (input + count) count countFit (by omega)
  exact Exec.seqNormal addr (Exec.seqNormal load rewind)

public theorem radixPassProgram_exec {w i input output : ℕ}
    {xs : List ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : ∀ x ∈ xs, x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w xs.length)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w output)))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i))) (maskReg : σ.reg 5 = some (.word 1))
    (outputPos : 0 < output)
    (inputFit : input + xs.length < 2 ^ w) (outputFit : output + xs.length < 2 ^ w)
    (disjoint : input + xs.length < output ∨ output + xs.length ≤ input)
    (entries : PositionWords input xs σ.memory) :
    ∃ out : Store w,
      Exec tape radixPassProgram σ cursor
        (19 * xs.length + (zeroPositions i xs).length + 8) (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (input + xs.length))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (output + xs.length))) ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧
      PositionWords output (radixPass i xs) out.memory ∧
      (∀ addr, OutsidePositions (output - 1) (xs.length + 1) addr →
        out.memory addr = σ.memory addr) := by
  let count := xs.length
  let scratch := BitVec.ofNat w (output - 1)
  let s := ((σ.writeCellWord scratch (BitVec.ofNat w count)).writeWord 7 scratch).writeWord 3
    (BitVec.ofNat w output)
  have cap := Nat.lt_two_pow_self (n := w)
  have oneFit : 1 < 2 ^ w := by omega
  have countFit : count < 2 ^ w := by dsimp [count]; omega
  have scratchFit : output - 1 < 2 ^ w := by omega
  have scratchAddr : scratch.toNat = output - 1 := by simp [scratch, Nat.mod_eq_of_lt scratchFit]
  have prep : Exec tape radixPassPrepare σ cursor 3 (.normal s cursor) :=
    radixPassPrepare_exec outputPos oneFit countReg outputReg maskReg
  have preFrame (addr : BitVec w) (ne : addr ≠ scratch) : s.memory addr = σ.memory addr := by
    simp [s, Store.writeCellWord, ne]
  have copied : PositionWords input xs s.memory := by
    intro j hj
    have fit : input + j < 2 ^ w := by omega
    have ne : BitVec.ofNat w (input + j) ≠ scratch := by
      intro eq
      have eqNat := congrArg BitVec.toNat eq
      simp only [scratchAddr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at eqNat
      omega
    exact (preFrame _ ne).trans (entries j hj)
  have zerosLe : (zeroPositions i xs).length ≤ xs.length := List.length_filter_le ..
  obtain ⟨t, scan, _, ti, outBase, split, td, tm, memory⟩ :=
    radixCountZerosProgram_exec (σ := s) (cut := output) (tape := tape) (cursor := cursor) shift fits
      (by simpa [s, Store.writeCellWord, Store.writeWord] using countReg)
      (by simpa [s, Store.writeCellWord, Store.writeWord] using inputReg)
      (by simp [s]) (by simpa [s, Store.writeCellWord, Store.writeWord] using shiftReg)
      (by simpa [s, Store.writeCellWord, Store.writeWord] using maskReg)
      inputFit (by omega) copied
  have low : t.reg 2 = some (.word (BitVec.ofNat w output)) := outBase.trans
    (by simpa [s, Store.writeCellWord, Store.writeWord] using outputReg)
  have mask : t.reg 5 = some (.word 1) := tm.trans
    (by simpa [s, Store.writeCellWord, Store.writeWord] using maskReg)
  have saved : t.memory scratch = some (.word (BitVec.ofNat w count)) := by
    rw [memory]
    simp [s, Store.writeCellWord]
  let u := ((t.writeWord 7 scratch).writeWord 0 (BitVec.ofNat w count)).writeWord 1
    (BitVec.ofNat w input)
  have rewind : Exec tape radixPassRewind t cursor 3 (.normal u cursor) :=
    radixPassRewind_exec outputPos oneFit countFit ti low mask saved
  obtain ⟨out, scatter, ri, ro, rd, rm, values, frame⟩ :=
    radixScatterProgram_exec (σ := u) (tape := tape) (cursor := cursor) shift fits
      (by simp [u, count, Store.writeWord]) (by simp [u]) (by simpa [u, Store.writeWord] using low)
      (by simpa [u, Store.writeWord] using split)
      (by simpa [u, s, Store.writeCellWord, Store.writeWord, td] using shiftReg)
      (by simpa [u, Store.writeWord] using mask)
      inputFit outputFit (by omega) (by change PositionWords input xs t.memory; rwa [memory])
  refine ⟨out, ?_, ri, ro, ?_, ?_, values, ?_⟩
  · have cost : 19 * xs.length + (zeroPositions i xs).length + 8 =
        3 + ((9 * xs.length + 1) + (3 + (10 * xs.length + (zeroPositions i xs).length + 1))) := by
      omega
    rw [cost]
    exact Exec.seqNormal prep (Exec.seqNormal scan (Exec.seqNormal rewind scatter))
  · exact rd.trans (by simpa [u, s, Store.writeCellWord, Store.writeWord] using td)
  · exact rm.trans (by simpa [u, s, Store.writeCellWord, Store.writeWord] using tm)
  · intro addr outside
    unfold OutsidePositions at outside
    have ne : addr ≠ scratch := by
      intro eq
      rw [eq, scratchAddr] at outside
      omega
    exact (frame addr (by unfold OutsidePositions; omega)).trans
      ((congrFun memory addr).trans (preFrame addr ne))

public theorem radixPassProgram_steps {w i input output : ℕ}
    {xs : List ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : ∀ x ∈ xs, x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w xs.length)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w output)))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i))) (maskReg : σ.reg 5 = some (.word 1))
    (outputPos : 0 < output)
    (inputFit : input + xs.length < 2 ^ w) (outputFit : output + xs.length < 2 ^ w)
    (disjoint : input + xs.length < output ∨ output + xs.length ≤ input)
    (entries : PositionWords input xs σ.memory) :
    ∃ out : Store w,
      Steps (machineStep radixPassProgram.toProgram) tape (σ.at 0) cursor
        (19 * xs.length + (zeroPositions i xs).length + 8) (out.at radixPassProgram.size) cursor ∧
      PositionWords output (radixPass i xs) out.memory ∧
      (∀ addr, OutsidePositions (output - 1) (xs.length + 1) addr →
        out.memory addr = σ.memory addr) := by
  obtain ⟨out, run, _, _, _, _, values, frame⟩ := radixPassProgram_exec shift fits countReg inputReg outputReg
    shiftReg maskReg outputPos inputFit outputFit disjoint entries
  refine ⟨out, ?_, values, frame⟩
  simpa [Reaches] using run.compile_correct radixPassProgram.toProgram 0
    radixPassProgram.contains_toProgram

#print axioms radixCountZerosProgram_exec
#print axioms radixPassProgram_exec
#print axioms radixPassProgram_steps

end BaselineAudit
