module

public import IntervalRadixCountAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def radixRoundSave : Stmt :=
  .seq (.prim (.wordBinary .add 6 1 3))
    (.seq (.prim (.store 6 3))
      (.seq (.prim (.wordBinary .add 6 6 5))
        (.seq (.prim (.store 6 0)) (.prim (.wordBinary .or 0 3 3)))))

@[expose] public def radixRoundSwap : Stmt :=
  .seq (.prim (.load .word 6 1))
    (.seq (.prim (.wordBinary .add 7 1 5))
      (.seq (.prim (.load .word 0 7))
        (.seq (.prim (.wordBinary .sub 0 0 5))
          (.seq (.prim (.wordBinary .sub 2 1 6))
            (.seq (.prim (.wordBinary .sub 1 3 6))
              (.seq (.prim (.wordBinary .or 3 6 6)) (.prim (.wordBinary .add 4 4 5))))))))

@[expose] public def radixRound : Stmt :=
  .seq radixRoundSave (.seq radixPassProgram radixRoundSwap)

@[expose] public def radixLoop : Stmt := .loop 0 radixRound

private theorem radixRoundSave_exec {w a k remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (remainingReg : σ.reg 0 = some (.word (BitVec.ofNat w remaining)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (countReg : σ.reg 3 = some (.word (BitVec.ofNat w k)))
    (maskReg : σ.reg 5 = some (.word 1)) :
    let endWord := BitVec.ofNat w (a + k)
    let nextWord := BitVec.ofNat w (a + k + 1)
    let out := (((σ.writeCellWord endWord (BitVec.ofNat w k)).writeCellWord nextWord
      (BitVec.ofNat w remaining)).writeWord 6 nextWord).writeWord 0 (BitVec.ofNat w k)
    Exec tape radixRoundSave σ cursor 5 (.normal out cursor) := by
  let p := BitVec.ofNat w (a + k)
  let q := BitVec.ofNat w (a + k + 1)
  let s := σ.writeWord 6 p
  let t := s.writeCellWord p (BitVec.ofNat w k)
  let u := t.writeWord 6 q
  let v := u.writeCellWord q (BitVec.ofNat w remaining)
  have step1 : Exec tape (.prim (.wordBinary .add 6 1 3)) σ cursor 1 (.normal s cursor) :=
    Exec.wordBinary .add 6 1 3 inputReg countReg
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, p])
  have step2 : Exec tape (.prim (.store 6 3)) s cursor 1 (.normal t cursor) :=
    Exec.storeWord 6 3 (by simp [s]) (by simpa [s, Store.writeWord] using countReg)
  have step3 : Exec tape (.prim (.wordBinary .add 6 6 5)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .add 6 6 5 (a := p) (b := 1) (by simp [t, s, Store.writeCellWord])
      (by simpa [t, s, Store.writeCellWord, Store.writeWord] using maskReg)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, p, q])
  have step4 : Exec tape (.prim (.store 6 0)) u cursor 1 (.normal v cursor) :=
    Exec.storeWord 6 0 (by simp [u])
      (by simpa [u, t, s, Store.writeCellWord, Store.writeWord] using remainingReg)
  have r3 : v.reg 3 = some (.word (BitVec.ofNat w k)) := by
    simpa [v, u, t, s, Store.writeCellWord, Store.writeWord] using countReg
  have step5 : Exec tape (.prim (.wordBinary .or 0 3 3)) v cursor 1
      (.normal (v.writeWord 0 (BitVec.ofNat w k)) cursor) :=
    Exec.wordBinary .or 0 3 3 r3 r3 (by simp [evalWordBinary])
  have run := Exec.seqNormal step1
    (Exec.seqNormal step2 (Exec.seqNormal step3 (Exec.seqNormal step4 step5)))
  simpa +contextual [radixRoundSave, v, u, t, s, p, q, Store.writeCellWord, Store.writeWord] using run

private theorem radixRoundSwap_exec {w a b k d remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (maskFit : 1 < 2 ^ w) (countFit : k < 2 ^ w) (positive : 0 < remaining)
    (inputEnd : σ.reg 1 = some (.word (BitVec.ofNat w (a + k))))
    (outputEnd : σ.reg 3 = some (.word (BitVec.ofNat w (b + k))))
    (digit : σ.reg 4 = some (.word (BitVec.ofNat w d))) (mask : σ.reg 5 = some (.word 1))
    (countCell : σ.memory (BitVec.ofNat w (a + k)) = some (.word (BitVec.ofNat w k)))
    (remainingCell : σ.memory (BitVec.ofNat w (a + k + 1)) = some (.word (BitVec.ofNat w remaining))) :
    ∃ out : Store w, Exec tape radixRoundSwap σ cursor 8 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w (remaining - 1))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w b)) ∧ out.reg 2 = some (.word (BitVec.ofNat w a)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w k)) ∧
      out.reg 4 = some (.word (BitVec.ofNat w (d + 1))) ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = σ.memory := by
  let s := σ.writeWord 6 (BitVec.ofNat w k)
  let t := s.writeWord 7 (BitVec.ofNat w (a + k + 1))
  let u := t.writeWord 0 (BitVec.ofNat w remaining)
  let v := u.writeWord 0 (BitVec.ofNat w (remaining - 1))
  let x := v.writeWord 2 (BitVec.ofNat w a)
  let y := x.writeWord 1 (BitVec.ofNat w b)
  let z := y.writeWord 3 (BitVec.ofNat w k)
  let out := z.writeWord 4 (BitVec.ofNat w (d + 1))
  have step1 : Exec tape (.prim (.load .word 6 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 6 1 inputEnd countCell
  have step2 : Exec tape (.prim (.wordBinary .add 7 1 5)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .add 7 1 5 (a := BitVec.ofNat w (a + k)) (b := 1)
      (by simpa [s, Store.writeWord] using inputEnd) (by simpa [s, Store.writeWord] using mask)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have step3 : Exec tape (.prim (.load .word 0 7)) t cursor 1 (.normal u cursor) :=
    Exec.loadWord 0 7 (addr := BitVec.ofNat w (a + k + 1)) (by simp [t]) remainingCell
  have step4 : Exec tape (.prim (.wordBinary .sub 0 0 5)) u cursor 1 (.normal v cursor) := by
    apply Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w remaining) (b := 1)
    · simp [u]
    · simpa [u, t, s, Store.writeWord] using mask
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      exact BitVec.ofNat_sub_ofNat_of_le remaining 1 maskFit (by omega)
  have subLength (p : ℕ) :
      evalWordBinary .sub (.word (BitVec.ofNat w (p + k))) (.word (BitVec.ofNat w k)) =
        some (.word (BitVec.ofNat w p)) := by
    simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
    simpa using BitVec.ofNat_sub_ofNat_of_le (p + k) k countFit (by omega)
  have step5 : Exec tape (.prim (.wordBinary .sub 2 1 6)) v cursor 1 (.normal x cursor) :=
    Exec.wordBinary .sub 2 1 6
      (by simpa [v, u, t, s, Store.writeWord] using inputEnd)
      (by simp [v, u, t, s, Store.writeWord]) (subLength a)
  have step6 : Exec tape (.prim (.wordBinary .sub 1 3 6)) x cursor 1 (.normal y cursor) :=
    Exec.wordBinary .sub 1 3 6
      (by simpa [x, v, u, t, s, Store.writeWord] using outputEnd)
      (by simp [x, v, u, t, s, Store.writeWord]) (subLength b)
  have kReg : y.reg 6 = some (.word (BitVec.ofNat w k)) := by
    simp [y, x, v, u, t, s, Store.writeWord]
  have step7 : Exec tape (.prim (.wordBinary .or 3 6 6)) y cursor 1 (.normal z cursor) :=
    Exec.wordBinary .or 3 6 6 kReg kReg (by simp [evalWordBinary])
  have step8 : Exec tape (.prim (.wordBinary .add 4 4 5)) z cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 4 4 5 (a := BitVec.ofNat w d) (b := 1)
      (by simpa [z, y, x, v, u, t, s, Store.writeWord] using digit)
      (by simpa [z, y, x, v, u, t, s, Store.writeWord] using mask)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  refine ⟨out, Exec.seqNormal step1 (Exec.seqNormal step2 (Exec.seqNormal step3
    (Exec.seqNormal step4 (Exec.seqNormal step5 (Exec.seqNormal step6
      (Exec.seqNormal step7 step8)))))), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, z, y, x, v, u, t, s, Store.writeWord]

public structure RadixBuffers (w a b k : ℕ) : Prop where
  firstPositive : 0 < a
  secondPositive : 0 < b
  firstFit : a + k + 1 < 2 ^ w
  secondFit : b + k + 1 < 2 ^ w
  separate : a + k + 2 < b ∨ b + k + 2 < a

public theorem RadixBuffers.swap {w a b k : ℕ} (layout : RadixBuffers w a b k) :
    RadixBuffers w b a k :=
  ⟨layout.secondPositive, layout.firstPositive, layout.secondFit, layout.firstFit,
    layout.separate.symm⟩

public structure RadixRegisters {w : ℕ} (a b k d remaining : ℕ) (σ : Store w) : Prop where
  remainingWord : σ.reg 0 = some (.word (BitVec.ofNat w remaining))
  inputWord : σ.reg 1 = some (.word (BitVec.ofNat w a))
  outputWord : σ.reg 2 = some (.word (BitVec.ofNat w b))
  countWord : σ.reg 3 = some (.word (BitVec.ofNat w k))
  digitWord : σ.reg 4 = some (.word (BitVec.ofNat w d))
  oneWord : σ.reg 5 = some (.word 1)

public theorem radixRound_exec {w a b d remaining : ℕ} {xs : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (digitFits : d < w) (positive : 0 < remaining)
    (fits : ∀ x ∈ xs, x < 2 ^ w) (layout : RadixBuffers w a b xs.length)
    (registers : RadixRegisters a b xs.length d remaining σ)
    (data : PositionWords a xs σ.memory) :
    ∃ out : Store w,
      Exec tape radixRound σ cursor
        (19 * xs.length + (zeroPositions d xs).length + 21) (.normal out cursor) ∧
      RadixRegisters b a xs.length (d + 1) (remaining - 1) out ∧
      PositionWords b (radixPass d xs) out.memory ∧
      (∀ addr, OutsidePositions (a - 1) (xs.length + 3) addr →
        OutsidePositions (b - 1) (xs.length + 3) addr → out.memory addr = σ.memory addr) := by
  let k := xs.length
  let p := BitVec.ofNat w (a + k)
  let q := BitVec.ofNat w (a + k + 1)
  let s := (((σ.writeCellWord p (BitVec.ofNat w k)).writeCellWord q
    (BitVec.ofNat w remaining)).writeWord 6 q).writeWord 0 (BitVec.ofNat w k)
  obtain ⟨ap, bp, af, bf, sep⟩ := layout
  have afit : a + k < 2 ^ w := by dsimp [k]; omega
  have bfit : b + k < 2 ^ w := by dsimp [k]; omega
  have qfit : a + k + 1 < 2 ^ w := af
  have pn : p.toNat = a + k := by simp [p, Nat.mod_eq_of_lt afit]
  have qn : q.toNat = a + k + 1 := by simp [q, Nat.mod_eq_of_lt qfit]
  have pq : p ≠ q := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [pn, qn] at this
    omega
  have save : Exec tape radixRoundSave σ cursor 5 (.normal s cursor) :=
    radixRoundSave_exec registers.remainingWord registers.inputWord registers.countWord registers.oneWord
  have same (addr : BitVec w) (hp : addr ≠ p) (hq : addr ≠ q) :
      s.memory addr = σ.memory addr := by simp [s, Store.writeCellWord, hp, hq]
  have entries : PositionWords a xs s.memory := by
    intro j hj
    have fit : a + j < 2 ^ w := by dsimp [k] at afit; omega
    have address : (BitVec.ofNat w (a + j)).toNat = a + j := by simp [Nat.mod_eq_of_lt fit]
    have neP : BitVec.ofNat w (a + j) ≠ p := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [address, pn] at h
      dsimp [k] at h
      omega
    have neQ : BitVec.ofNat w (a + j) ≠ q := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [address, qn] at h
      dsimp [k] at h
      omega
    exact (same _ neP neQ).trans (data j hj)
  have digit : s.reg 4 = some (.word (BitVec.ofNat w d)) := by
    simpa [s, Store.writeCellWord, Store.writeWord] using registers.digitWord
  have mask : s.reg 5 = some (.word 1) := by
    simpa [s, Store.writeCellWord, Store.writeWord] using registers.oneWord
  obtain ⟨t, pass, aEnd, bEnd, td, tm, result, passFrame⟩ :=
    radixPassProgram_exec (σ := s) (tape := tape) (cursor := cursor) digitFits fits
      (by simp [s, k]) (by simpa [s, Store.writeCellWord, Store.writeWord] using registers.inputWord)
      (by simpa [s, Store.writeCellWord, Store.writeWord] using registers.outputWord)
      digit mask bp afit bfit (by omega) entries
  have pOutside : OutsidePositions (b - 1) (xs.length + 1) p := by
    unfold OutsidePositions
    rw [pn]
    dsimp [k]
    omega
  have qOutside : OutsidePositions (b - 1) (xs.length + 1) q := by
    unfold OutsidePositions
    rw [qn]
    dsimp [k]
    omega
  have countCell : t.memory p = some (.word (BitVec.ofNat w k)) := by
    rw [passFrame p pOutside]
    simp [s, Store.writeCellWord, pq]
  have remainingCell : t.memory q = some (.word (BitVec.ofNat w remaining)) := by
    rw [passFrame q qOutside]
    simp [s, Store.writeCellWord]
  have maskFit : 1 < 2 ^ w := by have h := Nat.lt_two_pow_self (n := w); omega
  have countFit : k < 2 ^ w := by omega
  obtain ⟨out, swap, or0, or1, or2, or3, or4, or5, memory⟩ :=
    radixRoundSwap_exec (tape := tape) (cursor := cursor) maskFit countFit positive aEnd bEnd
      (td.trans digit) (tm.trans mask) countCell remainingCell
  refine ⟨out, ?_, ⟨or0, or1, or2, or3, or4, or5.trans (tm.trans mask)⟩, ?_, ?_⟩
  · have cost : 19 * xs.length + (zeroPositions d xs).length + 21 =
        5 + ((19 * xs.length + (zeroPositions d xs).length + 8) + 8) := by omega
    rw [cost]
    exact Exec.seqNormal save (Exec.seqNormal pass swap)
  · rwa [memory]
  · intro addr fa fb
    unfold OutsidePositions at fa fb
    have np : addr ≠ p := by
      intro eq
      rw [eq, pn] at fa
      dsimp [k] at fa
      omega
    have nq : addr ≠ q := by
      intro eq
      rw [eq, qn] at fa
      dsimp [k] at fa
      omega
    exact (congrFun memory addr).trans
      ((passFrame addr (by unfold OutsidePositions; omega)).trans (same addr np nq))

@[expose] public def radixPassesFrom (d : ℕ) : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | remaining + 1, xs => radixPassesFrom (d + 1) remaining (radixPass d xs)

public theorem radixPassesFrom_eq (d remaining : ℕ) (xs : List ℕ) :
    radixPassesFrom d remaining (radixSortPositions d xs) = radixSortPositions (d + remaining) xs := by
  induction remaining generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [radixPassesFrom]
    change radixPassesFrom (d + 1) n (radixSortPositions (d + 1) xs) =
      radixSortPositions (d + (n + 1)) xs
    rw [ih, Nat.add_right_comm d 1 n, Nat.add_assoc]

private theorem radixBuffer_swap_parity (a b n : ℕ) :
    (if n % 2 = 0 then b else a) = (if (n + 1) % 2 = 0 then a else b) := by
  have alt : (n + 1) % 2 = 0 ↔ n % 2 ≠ 0 := by omega
  by_cases even : n % 2 = 0 <;> simp [alt, even]

public theorem radixLoop_exec {w a b d remaining : ℕ} {xs : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (digits : d + remaining ≤ w) (fits : ∀ x ∈ xs, x < 2 ^ w)
    (layout : RadixBuffers w a b xs.length)
    (registers : RadixRegisters a b xs.length d remaining σ)
    (data : PositionWords a xs σ.memory) :
    let finalBase := if remaining % 2 = 0 then a else b
    ∃ (out : Store w) (steps : ℕ), Exec tape radixLoop σ cursor steps (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w finalBase)) ∧
      PositionWords finalBase (radixPassesFrom d remaining xs) out.memory ∧
      steps ≤ (20 * xs.length + 23) * remaining + 1 ∧
      (∀ addr, OutsidePositions (a - 1) (xs.length + 3) addr →
        OutsidePositions (b - 1) (xs.length + 3) addr → out.memory addr = σ.memory addr) := by
  induction remaining generalizing a b d xs σ with
  | zero =>
    exact ⟨σ, 1, Exec.loopExit registers.remainingWord, registers.inputWord, data, le_rfl, fun _ _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨s, round, after, nextData, roundFrame⟩ :=
      radixRound_exec (tape := tape) (cursor := cursor) (by omega) (Nat.succ_pos _)
        fits layout registers data
    have perm := radixPass_perm d xs
    have sameLength := perm.length_eq
    have nextFits : ∀ x ∈ radixPass d xs, x < 2 ^ w :=
      fun x hx ↦ fits x (perm.mem_iff.mp hx)
    have nextRegisters : RadixRegisters b a (radixPass d xs).length (d + 1) n s := by
      simpa only [sameLength, Nat.succ_sub_one] using after
    obtain ⟨out, restCost, rest, base, vals, cost, frame⟩ :=
      ih (by omega) nextFits (by simpa only [sameLength] using layout.swap) nextRegisters nextData
    have remainingFit : n + 1 < 2 ^ w := by have h := Nat.lt_two_pow_self (n := w); omega
    have nonzero : BitVec.ofNat w (n + 1) ≠ 0 := by
      intro eq
      simpa [Nat.mod_eq_of_lt remainingFit] using congrArg BitVec.toNat eq
    dsimp only
    have addr := radixBuffer_swap_parity a b n
    have bound : (zeroPositions d xs).length ≤ xs.length := List.length_filter_le ..
    refine ⟨out, _, Exec.loopNormal registers.remainingWord nonzero round rest, ?_, ?_, ?_, ?_⟩
    · simpa only [addr] using base
    · simpa only [addr, radixPassesFrom] using vals
    · rw [sameLength] at cost
      rw [Nat.mul_succ]
      omega
    · intro cell fa fb
      rw [sameLength] at frame
      exact (frame cell fb fa).trans (roundFrame cell fa fb)

public theorem radixSortProgram_steps {w a b : ℕ} {xs : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (fits : ∀ x ∈ xs, x < 2 ^ w) (distinct : xs.Nodup)
    (layout : RadixBuffers w a b xs.length)
    (registers : RadixRegisters a b xs.length 0 w σ)
    (data : PositionWords a xs σ.memory) :
    let finalBase := if w % 2 = 0 then a else b
    ∃ (out : Store w) (steps : ℕ),
      Steps (machineStep radixLoop.toProgram) tape (σ.at 0) cursor steps (out.at radixLoop.size) cursor ∧
      out.reg 1 = some (.word (BitVec.ofNat w finalBase)) ∧
      PositionWords finalBase (radixSortPositions w xs) out.memory ∧
      (radixSortPositions w xs).Perm xs ∧ (radixSortPositions w xs).Pairwise (· < ·) ∧
      steps ≤ (20 * xs.length + 23) * w + 1 ∧
      (∀ addr, OutsidePositions (a - 1) (xs.length + 3) addr →
        OutsidePositions (b - 1) (xs.length + 3) addr → out.memory addr = σ.memory addr) := by
  obtain ⟨out, steps, run, base, words, cost, frame⟩ :=
    radixLoop_exec (tape := tape) (cursor := cursor) (Nat.zero_add w).le fits layout registers data
  obtain ⟨perm, sorted⟩ := radixSortPositions_correct w fits distinct
  have eq : radixPassesFrom 0 w xs = radixSortPositions w xs := by
    simpa only [radixSortPositions, Nat.zero_add] using radixPassesFrom_eq 0 w xs
  refine ⟨out, steps, ?_, base, ?_, perm, sorted, cost, frame⟩
  · simpa [Reaches] using run.compile_correct radixLoop.toProgram 0 radixLoop.contains_toProgram
  · simpa only [eq] using words

#print axioms radixRound_exec
#print axioms radixLoop_exec
#print axioms radixSortProgram_steps

end BaselineAudit
