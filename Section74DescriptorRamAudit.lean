module

public import Section74DescriptorAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def copyDescriptorWord (src : Register) : Stmt :=
  .seq (.prim (.load .word 7 src)) (.seq (.prim (.store 2 7))
    (.seq (.prim (.wordBinary .add src src 5)) (.prim (.wordBinary .add 2 2 5))))

private theorem copyDescriptorWord_exec {w a p v : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (src : Register) (n₂ : src ≠ 2) (n₅ : src ≠ 5) (n₇ : src ≠ 7)
    (input : σ.reg src = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p))) (one : σ.reg 5 = some (.word 1))
    (cell : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w v))) :
    let out := (((σ.writeWord 7 (BitVec.ofNat w v)).writeCellWord (BitVec.ofNat w p)
      (BitVec.ofNat w v)).writeWord src (BitVec.ofNat w (a + 1))).writeWord 2 (BitVec.ofNat w (p + 1))
    Exec tape (copyDescriptorWord src) σ cursor 4 (.normal out cursor) := by
  let s := σ.writeWord 7 (BitVec.ofNat w v)
  let t := s.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w v)
  let u := t.writeWord src (BitVec.ofNat w (a + 1))
  have load : Exec tape (.prim (.load .word 7 src)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 7 src input cell
  have save : Exec tape (.prim (.store 2 7)) s cursor 1 (.normal t cursor) :=
    Exec.storeWord 2 7 (by simpa [s, Store.writeWord] using output) (by simp [s])
  have readNext : Exec tape (.prim (.wordBinary .add src src 5)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .add src src 5 (a := BitVec.ofNat w a) (b := 1)
      (by simpa [t, s, Store.writeCellWord, Store.writeWord, n₇] using input)
      (by simpa [t, s, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have writeNext : Exec tape (.prim (.wordBinary .add 2 2 5)) u cursor 1
      (.normal (u.writeWord 2 (BitVec.ofNat w (p + 1))) cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w p) (b := 1)
      (by simpa [u, t, s, Store.writeCellWord, Store.writeWord, Ne.symm n₂] using output)
      (by simpa [u, t, s, Store.writeCellWord, Store.writeWord, Ne.symm n₅] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  exact Exec.seqNormal load (Exec.seqNormal save (Exec.seqNormal readNext writeNext))

@[expose] public def emitDescriptor : Stmt :=
  .seq (.prim (.load .word 4 1)) (.seq (.prim (.wordBinary .add 1 1 5))
    (.seq (.prim (.wordBinary .add 6 4 4)) (.seq (.prim (.wordBinary .add 6 3 6))
      (.seq (copyDescriptorWord 6) (.seq (copyDescriptorWord 6)
        (.seq (copyDescriptorWord 1) (.seq (copyDescriptorWord 1)
          (.prim (.wordBinary .sub 0 0 5)))))))))

private theorem descriptorAddr_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (ne : a ≠ b) : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

public theorem emitDescriptor_exec {w i p table key left : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (b : RowBlock)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (left + 1))))
    (source : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (iw : i + 3 < 2 ^ w) (pw : p + 4 < 2 ^ w) (tw : table + 2 * key + 1 < 2 ^ w)
    (disjointInput : i + 3 ≤ p ∨ p + 4 ≤ i)
    (disjointTable : table + 2 * key + 2 ≤ p ∨ p + 4 ≤ table)
    (idCell : σ.memory (BitVec.ofNat w i) = some (.word (BitVec.ofNat w key)))
    (sl : σ.memory (BitVec.ofNat w (table + 2 * key)) = some (.word (BitVec.ofNat w b.sourceLo)))
    (sh : σ.memory (BitVec.ofNat w (table + 2 * key + 1)) = some (.word (BitVec.ofNat w b.sourceHi)))
    (tl : σ.memory (BitVec.ofNat w (i + 1)) = some (.word (BitVec.ofNat w b.destLo)))
    (th : σ.memory (BitVec.ofNat w (i + 2)) = some (.word (BitVec.ofNat w b.destHi))) :
    ∃ out : Store w, Exec tape emitDescriptor σ cursor 21 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w left)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (i + 3))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 4))) ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 5 = σ.reg 5 ∧
      RowDescriptorWords out.memory p [b] ∧
      (∀ addr, OutsidePositions p 4 addr → out.memory addr = σ.memory addr) := by
  let a := table + 2 * key
  let s := σ.writeWord 4 (BitVec.ofNat w key)
  let t := s.writeWord 1 (BitVec.ofNat w (i + 1))
  let u := t.writeWord 6 (BitVec.ofNat w (2 * key))
  let v := u.writeWord 6 (BitVec.ofNat w a)
  let copied (q : Store w) (r : Register) (sourceAddr destAddr value : ℕ) :=
    (((q.writeWord 7 (BitVec.ofNat w value)).writeCellWord (BitVec.ofNat w destAddr)
      (BitVec.ofNat w value)).writeWord r (BitVec.ofNat w (sourceAddr + 1))).writeWord 2 (BitVec.ofNat w (destAddr + 1))
  let w₁ := copied v 6 a p b.sourceLo
  let w₂ := copied w₁ 6 (a + 1) (p + 1) b.sourceHi
  let w₃ := copied w₂ 1 (i + 1) (p + 2) b.destLo
  let w₄ := copied w₃ 1 (i + 2) (p + 3) b.destHi
  let out := w₄.writeWord 0 (BitVec.ofNat w left)
  have h₁ : Exec tape (.prim (.load .word 4 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 4 1 source idCell
  have h₂ : Exec tape (.prim (.wordBinary .add 1 1 5)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w i) (b := 1)
      (by simpa [s, Store.writeWord] using source) (by simpa [s, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have keyReg : t.reg 4 = some (.word (BitVec.ofNat w key)) := by simp [t, s, Store.writeWord]
  have h₃ : Exec tape (.prim (.wordBinary .add 6 4 4)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .add 6 4 4 keyReg keyReg (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul])
  have h₄ : Exec tape (.prim (.wordBinary .add 6 3 6)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .add 6 3 6 (a := BitVec.ofNat w table) (b := BitVec.ofNat w (2 * key))
      (by simpa [u, t, s, Store.writeWord] using base) (by simp [u])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, a])
  have addrFit (j : ℕ) (hj : j < 4) : p + j < 2 ^ w := by omega
  have sourceApart (j k : ℕ) (hj : j < 4) (hk : k < 3) :
      BitVec.ofNat w (i + k) ≠ BitVec.ofNat w (p + j) :=
    descriptorAddr_ne (by omega) (addrFit j hj) (by omega)
  have tableApart : BitVec.ofNat w (a + 1) ≠ BitVec.ofNat w p :=
    descriptorAddr_ne tw (by omega) (by dsimp [a]; omega)
  have memory : v.memory = σ.memory := rfl
  have pApart (k : ℕ) (hk : k < 3) : BitVec.ofNat w (i + k) ≠ BitVec.ofNat w p := by
    simpa only [Nat.add_zero] using sourceApart 0 k (by decide) hk
  have h₅ : Exec tape (copyDescriptorWord 6) v cursor 4 (.normal w₁ cursor) :=
    copyDescriptorWord_exec 6 (by decide) (by decide) (by decide) (by simp [v])
      (by simpa [v, u, t, s, Store.writeWord] using output)
      (by simpa [v, u, t, s, Store.writeWord] using one) sl
  have h₆ : Exec tape (copyDescriptorWord 6) w₁ cursor 4 (.normal w₂ cursor) :=
    copyDescriptorWord_exec 6 (by decide) (by decide) (by decide)
      (by simp [w₁, copied, Store.writeWord]) (by simp [w₁, copied])
      (by simpa [w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord] using one)
      (by simpa [w₁, copied, Store.writeCellWord, tableApart, memory, a] using sh)
  have h₇ : Exec tape (copyDescriptorWord 1) w₂ cursor 4 (.normal w₃ cursor) :=
    copyDescriptorWord_exec 1 (by decide) (by decide) (by decide)
      (by simp [w₂, w₁, copied, v, u, t, Store.writeCellWord, Store.writeWord])
      (by simp [w₂, copied])
      (by simpa [w₂, w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord] using one)
      (by simpa [w₂, w₁, copied, Store.writeCellWord, memory, pApart 1 (by decide),
        sourceApart 1 1 (by decide) (by decide)] using tl)
  have h₈ : Exec tape (copyDescriptorWord 1) w₃ cursor 4 (.normal w₄ cursor) :=
    copyDescriptorWord_exec 1 (by decide) (by decide) (by decide)
      (by simp [w₃, copied, Store.writeWord]) (by simp [w₃, copied])
      (by simpa [w₃, w₂, w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord] using one)
      (by simpa [w₃, w₂, w₁, copied, Store.writeCellWord, memory, pApart 2 (by decide),
        sourceApart 1 2 (by decide) (by decide), sourceApart 2 2 (by decide) (by decide)] using th)
  have h₉ : Exec tape (.prim (.wordBinary .sub 0 0 5)) w₄ cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (left + 1)) (b := BitVec.ofNat w 1)
      (by simpa [w₄, w₃, w₂, w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord] using count)
      (by simpa [w₄, w₃, w₂, w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord] using one)
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (left + 1) 1 (by omega) (by omega))
  have run := Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄
    (Exec.seqNormal h₅ (Exec.seqNormal h₆ (Exec.seqNormal h₇ (Exec.seqNormal h₈ h₉)))))))
  have apart (j k : ℕ) (hj : j < 4) (hk : k < 4) (ne : j ≠ k) :
      BitVec.ofNat w (p + j) ≠ BitVec.ofNat w (p + k) :=
    descriptorAddr_ne (addrFit j hj) (addrFit k hk) (by omega)
  have firstApart (k : ℕ) (hk : k < 4) (pos : 0 < k) :
      BitVec.ofNat w p ≠ BitVec.ofNat w (p + k) := by
    simpa only [Nat.add_zero] using apart 0 k (by decide) hk (by omega)
  refine ⟨out, run, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [out]
  · simp [out, w₄, copied, Store.writeWord]
  · simp [out, w₄, copied, Store.writeWord]
  · simp [out, w₄, w₃, w₂, w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord]
  · simp [out, w₄, w₃, w₂, w₁, copied, v, u, t, s, Store.writeCellWord, Store.writeWord]
  · simp [RowDescriptorWords, out, w₄, w₃, w₂, w₁, copied, Store.writeCellWord,
      firstApart 3 (by decide) (by decide), firstApart 2 (by decide) (by decide),
      firstApart 1 (by decide) (by decide), apart 1 3 (by decide) (by decide) (by decide),
      apart 1 2 (by decide) (by decide) (by decide), apart 2 3 (by decide) (by decide) (by decide)]
  · intro addr exterior
    have outside (j : ℕ) (hj : j < 4) : addr ≠ BitVec.ofNat w (p + j) := by
      intro eq
      rw [eq] at exterior
      unfold OutsidePositions at exterior
      simp [Nat.mod_eq_of_lt (addrFit j hj)] at exterior
      omega
    have first : addr ≠ BitVec.ofNat w p := by
      simpa only [Nat.add_zero] using outside 0 (by decide)
    simp [out, w₄, w₃, w₂, w₁, copied, Store.writeCellWord, memory, first,
      outside 1 (by decide), outside 2 (by decide), outside 3 (by decide)]

@[expose] public def TargetRunWords {w : ℕ} (mem : BitVec w → Option (Value w)) :
    ℕ → List (ℕ × RowBlock) → Prop
  | _, [] => True
  | i, (key, b) :: tail =>
    mem (BitVec.ofNat w i) = some (.word (BitVec.ofNat w key)) ∧
    mem (BitVec.ofNat w (i + 1)) = some (.word (BitVec.ofNat w b.destLo)) ∧
    mem (BitVec.ofNat w (i + 2)) = some (.word (BitVec.ofNat w b.destHi)) ∧
    TargetRunWords mem (i + 3) tail

private theorem targetRunWords_frame {w i : ℕ} {runs : List (ℕ × RowBlock)}
    {before after : BitVec w → Option (Value w)} (words : TargetRunWords before i runs)
    (frame : ∀ a, i ≤ a → a < i + 3 * runs.length →
      after (BitVec.ofNat w a) = before (BitVec.ofNat w a)) :
    TargetRunWords after i runs := by
  induction runs generalizing i with
  | nil => trivial
  | cons hd rest ih =>
    obtain ⟨id, lo, hi, tail⟩ := words
    have size : (hd :: rest).length = rest.length + 1 := rfl
    exact ⟨(frame i le_rfl (by omega)).trans id, (frame (i + 1) (by omega) (by omega)).trans lo,
      (frame (i + 2) (by omega) (by omega)).trans hi,
      ih tail (fun a lo hi ↦ frame a (by omega) (by omega))⟩

@[expose] public def emitDescriptorsProgram : Stmt := .loop 0 emitDescriptor

public theorem emitDescriptorsProgram_steps {w i p table classes : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (runs : List (ℕ × RowBlock))
    (input : TargetRunWords σ.memory i runs)
    (source : ∀ key b, (key, b) ∈ runs → key < classes ∧
      σ.memory (BitVec.ofNat w (table + 2 * key)) = some (.word (BitVec.ofNat w b.sourceLo)) ∧
      σ.memory (BitVec.ofNat w (table + 2 * key + 1)) = some (.word (BitVec.ofNat w b.sourceHi)))
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (iw : i + 3 * runs.length < 2 ^ w) (pw : p + 4 * runs.length < 2 ^ w)
    (tw : table + 2 * classes ≤ 2 ^ w)
    (disjointInput : i + 3 * runs.length ≤ p ∨ p + 4 * runs.length ≤ i)
    (disjointTable : table + 2 * classes ≤ p ∨ p + 4 * runs.length ≤ table) :
    ∃ out : Store w,
      Exec tape emitDescriptorsProgram σ cursor (23 * runs.length + 1) (.normal out cursor) ∧
      Steps (machineStep emitDescriptorsProgram.toProgram) tape (σ.at 0) cursor (23 * runs.length + 1)
        (out.at emitDescriptorsProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 4 * runs.length))) ∧
      RowDescriptorWords out.memory p (runs.map Prod.snd) ∧
      (∀ addr, OutsidePositions p (4 * runs.length) addr → out.memory addr = σ.memory addr) := by
  induction runs generalizing i p σ with
  | nil =>
    have exec : Exec tape emitDescriptorsProgram σ cursor 1 (.normal σ cursor) :=
      Exec.loopExit count
    refine ⟨σ, exec, ?_, by simpa using output, trivial, fun _ _ ↦ rfl⟩
    simpa [Reaches] using exec.compile_correct emitDescriptorsProgram.toProgram 0
      emitDescriptorsProgram.contains_toProgram
  | cons pair tail ih =>
    rcases pair with ⟨key, b⟩
    have len : ((key, b) :: tail).length = tail.length + 1 := rfl
    rw [len] at iw pw disjointInput disjointTable
    obtain ⟨keyWord, lo, hi, rest⟩ := input
    obtain ⟨keyBound, sl, sh⟩ := source key b (by simp)
    obtain ⟨mid, head, nextCount, nextInput, nextOutput, nextBase, nextOne, headWords, frame⟩ :=
      emitDescriptor_exec (tape := tape) (cursor := cursor) b count inputReg output base one
        (by omega) (by omega) (by omega) (by omega) (by omega) keyWord sl sh lo hi
    have keep (a : ℕ) (fit : a < 2 ^ w) (outside : a < p ∨ p + 4 ≤ a) :
        mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
      apply frame
      simpa [OutsidePositions, Nat.mod_eq_of_lt fit] using outside
    have tailInput : TargetRunWords mid.memory (i + 3) tail :=
      targetRunWords_frame rest (fun a lo hi ↦ keep a (by omega) (by omega))
    have tailSource (key : ℕ) (b : RowBlock) (mem : (key, b) ∈ tail) :
        key < classes ∧
          mid.memory (BitVec.ofNat w (table + 2 * key)) = some (.word (BitVec.ofNat w b.sourceLo)) ∧
          mid.memory (BitVec.ofNat w (table + 2 * key + 1)) = some (.word (BitVec.ofNat w b.sourceHi)) := by
      obtain ⟨bound, low, high⟩ := source key b (by simp [mem])
      exact ⟨bound, (keep _ (by omega) (by omega)).trans low,
        (keep _ (by omega) (by omega)).trans high⟩
    obtain ⟨out, loop, _, final, tailWords, nextFrame⟩ := ih tailInput tailSource nextCount
      nextInput nextOutput (nextBase.trans base) (nextOne.trans one) (by omega) (by omega)
      (by omega) (by omega)
    have countFit : tail.length + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w ((key, b) :: tail).length ≠ 0 := by
      intro eq
      simpa [len, Nat.mod_eq_of_lt countFit] using congrArg BitVec.toNat eq
    have exec : Exec tape emitDescriptorsProgram σ cursor (23 * ((key, b) :: tail).length + 1)
        (.normal out cursor) := by
      rw [len, show 23 * (tail.length + 1) + 1 = 21 + 2 + (23 * tail.length + 1) by omega]
      exact Exec.loopNormal count nonzero head loop
    have preserveHead (off : ℕ) (ho : off < 4) :
        out.memory (BitVec.ofNat w (p + off)) = mid.memory (BitVec.ofNat w (p + off)) := by
      apply nextFrame
      have fit : p + off < 2 ^ w := by omega
      exact Or.inl (by simp [Nat.mod_eq_of_lt fit]; omega)
    obtain ⟨c0, c1, c2, c3, _⟩ := headWords
    refine ⟨out, exec, ?_, ?_, ?_, ?_⟩
    · simpa [Reaches] using exec.compile_correct emitDescriptorsProgram.toProgram 0
        emitDescriptorsProgram.contains_toProgram
    · simpa only [len, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using final
    · exact ⟨(preserveHead 0 (by decide)).trans c0, (preserveHead 1 (by decide)).trans c1,
        (preserveHead 2 (by decide)).trans c2, (preserveHead 3 (by decide)).trans c3, tailWords⟩
    · intro addr outside
      rw [len] at outside
      have h : OutsidePositions p 4 addr := outside.imp id (fun a ↦ by omega)
      have t : OutsidePositions (p + 4) (4 * tail.length) addr :=
        outside.imp (fun a ↦ by omega) (fun a ↦ by omega)
      exact (nextFrame addr t).trans (frame addr h)

#print axioms emitDescriptor_exec
#print axioms emitDescriptorsProgram_steps

end BaselineAudit
