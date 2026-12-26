module

public import Section74SignatureLabelsAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def denseLabelWord (label : Option ℕ) : ℕ :=
  match label with
  | none => 0
  | some c => c + 1

@[expose] public def DenseLabelWords {w : ℕ} (table capacity : ℕ) (s : DenseLabelState)
    (memory : BitVec w → Option (Value w)) : Prop :=
  ∀ k < capacity, memory (BitVec.ofNat w (table + k)) =
    some (.word (BitVec.ofNat w (denseLabelWord (s.labels k))))

@[expose] public def resolveDenseLabel : Stmt :=
  .seq (.prim (.wordBinary .add 4 3 4)) (.seq (.prim (.load .word 7 4))
    (.ite 7 (.seq (.prim (.wordBinary .or 7 6 6)) (.seq (.prim (.wordBinary .add 6 6 5))
      (.prim (.store 4 6)))) (.prim (.wordBinary .sub 7 7 5))))

private theorem labelAddress_ne {w a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (neq : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact neq (by simpa [Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq)

public theorem resolveDenseLabel_exec {w table capacity k : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (s : DenseLabelState)
    (valid : s.Valid) (entries : DenseLabelWords table capacity s σ.memory)
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table)))
    (key : σ.reg 4 = some (.word (BitVec.ofNat w k))) (one : σ.reg 5 = some (.word 1))
    (next : σ.reg 6 = some (.word (BitVec.ofNat w s.next)))
    (keyFit : k < capacity) (tableFit : table + capacity ≤ 2 ^ w) (nextFit : s.next + 1 < 2 ^ w) :
    ∃ (out : Store w) (label : ℕ),
      Exec tape resolveDenseLabel σ cursor (if s.labels k = none then 7 else 4) (.normal out cursor) ∧
      (s.insert k).labels k = some label ∧
      out.reg 7 = some (.word (BitVec.ofNat w label)) ∧
      out.reg 6 = some (.word (BitVec.ofNat w (s.insert k).next)) ∧
      (∀ reg, reg ≠ 4 → reg ≠ 6 → reg ≠ 7 → out.reg reg = σ.reg reg) ∧
      DenseLabelWords table capacity (s.insert k) out.memory ∧
      (∀ addr, s.labels k ≠ none ∨ addr ≠ BitVec.ofNat w (table + k) →
        out.memory addr = σ.memory addr) := by
  let p := BitVec.ofNat w (table + k)
  let addressed := σ.writeWord 4 p
  let code := BitVec.ofNat w (denseLabelWord (s.labels k))
  let read := addressed.writeWord 7 code
  have addrFit : table + k < 2 ^ w := by omega
  have oneFit : 1 < 2 ^ w := by omega
  have address : Exec tape (.prim (.wordBinary .add 4 3 4)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordBinary .add 4 3 4 base key (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, p])
  have load : Exec tape (.prim (.load .word 7 4)) addressed cursor 1 (.normal read cursor) :=
    Exec.loadWord 7 4 (addr := p) (v := code) (by simp [addressed]) (entries k keyFit)
  cases found : s.labels k with
  | none =>
    let label := BitVec.ofNat w s.next
    let shifted := BitVec.ofNat w (s.next + 1)
    let sent := read.writeWord 7 label
    let inc := sent.writeWord 6 shifted
    let out := inc.writeCellWord p shifted
    have empty : read.reg 7 = some (.word 0) := by
      simp [read, code, found, denseLabelWord]
    have rNext : read.reg 6 = some (.word label) := by
      simpa [read, addressed, label, Store.writeWord] using next
    have copy : Exec tape (.prim (.wordBinary .or 7 6 6)) read cursor 1 (.normal sent cursor) :=
      Exec.wordBinary .or 7 6 6 rNext rNext (by simp [evalWordBinary])
    have increment : Exec tape (.prim (.wordBinary .add 6 6 5)) sent cursor 1 (.normal inc cursor) :=
      Exec.wordBinary .add 6 6 5 (a := label) (b := 1)
        (by simpa [sent, Store.writeWord] using rNext)
        (by simpa [sent, read, addressed, Store.writeWord] using one)
        (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, label, shifted])
    have save : Exec tape (.prim (.store 4 6)) inc cursor 1 (.normal out cursor) :=
      Exec.storeWord 4 6 (by simp [inc, sent, read, addressed, Store.writeWord]) (by simp [inc])
    have run : Exec tape resolveDenseLabel σ cursor 7 (.normal out cursor) :=
      Exec.seqNormal address (Exec.seqNormal load
        (Exec.iteZeroNormal empty (Exec.seqNormal copy (Exec.seqNormal increment save))))
    refine ⟨out, s.next, run, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [DenseLabelState.insert, found]
    · simp [out, inc, sent, label, Store.writeCellWord, Store.writeWord]
    · simp [out, inc, DenseLabelState.insert, found, shifted, Store.writeCellWord]
    · intro reg ne4 ne6 ne7
      simp [out, inc, sent, read, addressed, Store.writeCellWord, Store.writeWord, ne4, ne6, ne7]
    · intro j hj
      by_cases same : j = k
      · subst j
        simp [out, p, shifted, inc, sent, read, addressed, Store.writeCellWord,
          DenseLabelState.insert, found, denseLabelWord]
      · have diff : BitVec.ofNat w (table + j) ≠ p :=
          labelAddress_ne (by omega) addrFit (by omega)
        have old := entries j hj
        simpa [out, inc, sent, read, addressed, Store.writeCellWord, diff,
          DenseLabelState.insert, found, Function.update_of_ne same] using old
    · intro addr outside
      have ne : addr ≠ p := outside.resolve_left (by simp)
      simp [out, inc, sent, read, addressed, Store.writeCellWord, ne]
  | some c =>
    let out := read.writeWord 7 (BitVec.ofNat w c)
    have cf : c < s.next := valid.bound k c found
    have encodedFit : c + 1 < 2 ^ w := by omega
    have nz : code ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      simp [code, found, denseLabelWord, Nat.mod_eq_of_lt encodedFit] at h
    have decode : Exec tape (.prim (.wordBinary .sub 7 7 5)) read cursor 1 (.normal out cursor) :=
      Exec.wordBinary .sub 7 7 5 (a := code) (b := BitVec.ofNat w 1) (by simp [read])
        (by simpa [read, addressed, Store.writeWord] using one) (by
          simp only [evalWordBinary, Option.some.injEq, Value.word.injEq, code, found, denseLabelWord]
          simpa using BitVec.ofNat_sub_ofNat_of_le (c + 1) 1 oneFit (by omega))
    have run : Exec tape resolveDenseLabel σ cursor 4 (.normal out cursor) :=
      Exec.seqNormal address (Exec.seqNormal load
        (Exec.iteNonzero (by simp [read]) nz decode))
    refine ⟨out, c, run, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
    · simp only [DenseLabelState.insert, found]
    · simp [out]
    · simpa [out, read, addressed, Store.writeWord, DenseLabelState.insert, found] using next
    · intro reg ne4 _ ne7
      simp [out, read, addressed, Store.writeWord, ne4, ne7]
    · simpa only [DenseLabelState.insert, found, out, read, addressed, Store.writeWord_memory] using entries

@[expose] public def numberDenseKey : Stmt :=
  .seq (.prim (.load .word 4 1)) (.seq resolveDenseLabel
    (.seq (.prim (.store 2 7)) (.seq (.prim (.wordBinary .add 1 1 5))
      (.seq (.prim (.wordBinary .add 2 2 5)) (.prim (.wordBinary .sub 0 0 5))))))

public theorem numberDenseKey_exec {w table capacity k input outBase left : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (s : DenseLabelState)
    (valid : s.Valid) (entries : DenseLabelWords table capacity s σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (left + 1))))
    (inReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (outReg : σ.reg 2 = some (.word (BitVec.ofNat w outBase)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (next : σ.reg 6 = some (.word (BitVec.ofNat w s.next)))
    (cell : σ.memory (BitVec.ofNat w input) = some (.word (BitVec.ofNat w k)))
    (keyFit : k < capacity) (tableFit : table + capacity ≤ 2 ^ w) (nextFit : s.next + 1 < 2 ^ w)
    (outFit : outBase < 2 ^ w) (separate : outBase < table ∨ table + capacity ≤ outBase) :
    ∃ (out : Store w) (label : ℕ),
      Exec tape numberDenseKey σ cursor (if s.labels k = none then 12 else 9) (.normal out cursor) ∧
      (s.insert k).labels k = some label ∧
      out.reg 0 = some (.word (BitVec.ofNat w left)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (input + 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (outBase + 1))) ∧
      out.reg 3 = σ.reg 3 ∧ out.reg 5 = σ.reg 5 ∧
      out.reg 6 = some (.word (BitVec.ofNat w (s.insert k).next)) ∧
      out.memory (BitVec.ofNat w outBase) = some (.word (BitVec.ofNat w label)) ∧
      DenseLabelWords table capacity (s.insert k) out.memory ∧
      (∀ addr, addr ≠ BitVec.ofNat w outBase →
        (s.labels k ≠ none ∨ addr ≠ BitVec.ofNat w (table + k)) → out.memory addr = σ.memory addr) := by
  let read := σ.writeWord 4 (BitVec.ofNat w k)
  have load : Exec tape (.prim (.load .word 4 1)) σ cursor 1 (.normal read cursor) :=
    Exec.loadWord 4 1 inReg cell
  obtain ⟨mid, label, resolve, assigned, labelReg, nextReg, registers, tableWords, frame⟩ :=
    resolveDenseLabel_exec (σ := read) (tape := tape) (cursor := cursor) s valid entries
      (by simpa [read, Store.writeWord] using base) (by simp [read])
      (by simpa [read, Store.writeWord] using one) (by simpa [read, Store.writeWord] using next)
      keyFit tableFit nextFit
  have keep (reg : Register) (hr : reg ≠ 4) (h6 : reg ≠ 6) (h7 : reg ≠ 7) :
      mid.reg reg = σ.reg reg := by
    simpa [read, Store.writeWord, hr] using registers reg hr h6 h7
  let written := mid.writeCellWord (BitVec.ofNat w outBase) (BitVec.ofNat w label)
  let advanceIn := written.writeWord 1 (BitVec.ofNat w (input + 1))
  let advanceOut := advanceIn.writeWord 2 (BitVec.ofNat w (outBase + 1))
  let out := advanceOut.writeWord 0 (BitVec.ofNat w left)
  have write : Exec tape (.prim (.store 2 7)) mid cursor 1 (.normal written cursor) :=
    Exec.storeWord 2 7 ((keep 2 (by decide) (by decide) (by decide)).trans outReg) labelReg
  have advance₁ : Exec tape (.prim (.wordBinary .add 1 1 5)) written cursor 1 (.normal advanceIn cursor) :=
    Exec.wordBinary .add 1 1 5
      ((keep 1 (by decide) (by decide) (by decide)).trans inReg)
      ((keep 5 (by decide) (by decide) (by decide)).trans one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have advance₂ : Exec tape (.prim (.wordBinary .add 2 2 5)) advanceIn cursor 1 (.normal advanceOut cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w outBase) (b := 1)
      (by simpa [advanceIn, written, Store.writeWord, Store.writeCellWord] using
        (keep 2 (by decide) (by decide) (by decide)).trans outReg)
      (by simpa [advanceIn, written, Store.writeWord, Store.writeCellWord] using
        (keep 5 (by decide) (by decide) (by decide)).trans one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) advanceOut cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (left + 1)) (b := BitVec.ofNat w 1)
      (by simpa [advanceOut, advanceIn, written, Store.writeWord, Store.writeCellWord] using
        (keep 0 (by decide) (by decide) (by decide)).trans count)
      (by simpa [advanceOut, advanceIn, written, Store.writeWord, Store.writeCellWord] using
        (keep 5 (by decide) (by decide) (by decide)).trans one) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (left + 1) 1 (by omega) (by omega))
  have run := Exec.seqNormal load (Exec.seqNormal resolve
    (Exec.seqNormal write (Exec.seqNormal advance₁ (Exec.seqNormal advance₂ dec))))
  have exactCost : 1 + ((if s.labels k = none then 7 else 4) + (1 + (1 + (1 + 1)))) =
      (if s.labels k = none then 12 else 9) := by split <;> simp_all
  refine ⟨out, label, exactCost ▸ run, assigned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [out]
  · simp [out, advanceOut, advanceIn, Store.writeWord]
  · simp [out, advanceOut, Store.writeWord]
  · simpa [out, advanceOut, advanceIn, written, Store.writeCellWord, Store.writeWord] using
      keep 3 (by decide) (by decide) (by decide)
  · simpa [out, advanceOut, advanceIn, written, Store.writeCellWord, Store.writeWord] using
      keep 5 (by decide) (by decide) (by decide)
  · simpa [out, advanceOut, advanceIn, written, Store.writeCellWord, Store.writeWord] using nextReg
  · simp [out, advanceOut, advanceIn, written, Store.writeCellWord]
  · intro j hj
    have ne : BitVec.ofNat w (table + j) ≠ BitVec.ofNat w outBase :=
      labelAddress_ne (by omega) outFit (by omega)
    simpa [out, advanceOut, advanceIn, written, Store.writeCellWord, ne] using tableWords j hj
  · intro addr outside unchanged
    simpa [out, advanceOut, advanceIn, written, read, Store.writeCellWord, outside] using
      frame addr unchanged

#print axioms resolveDenseLabel_exec
#print axioms numberDenseKey_exec

end BaselineAudit
