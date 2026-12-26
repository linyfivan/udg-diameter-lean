module

public import Section74SignatureLoopAudit
import all Section74DescriptorRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def scatterSignaturePair : Stmt :=
  .seq (.prim (.load .word 4 1)) (.seq (.prim (.wordBinary .add 1 1 5))
    (.seq (.prim (.wordBinary .add 2 4 4)) (.seq (.prim (.wordBinary .add 2 3 2))
      (.seq (copyDescriptorWord 1) (.seq (copyDescriptorWord 1)
        (.prim (.wordBinary .sub 0 0 5)))))))

private theorem scatterAddress_ne {w a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (ne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq)

public theorem scatterSignaturePair_exec {w i table remaining : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (r : SignatureRun)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (inputFit : i + 3 < 2 ^ w) (pairFit : table + 2 * r.key + 1 < 2 ^ w)
    (apart : i + 3 ≤ table + 2 * r.key ∨ table + 2 * r.key + 2 ≤ i)
    (key : σ.memory (BitVec.ofNat w i) = some (.word (BitVec.ofNat w r.key)))
    (start : σ.memory (BitVec.ofNat w (i + 1)) = some (.word (BitVec.ofNat w r.start)))
    (stop : σ.memory (BitVec.ofNat w (i + 2)) = some (.word (BitVec.ofNat w r.stop))) :
    let p := table + 2 * r.key
    ∃ out : Store w,
      Exec tape scatterSignaturePair σ cursor 13 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (i + 3))) ∧ out.reg 3 = σ.reg 3 ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w r.start)).writeCellWord
        (BitVec.ofNat w (p + 1)) (BitVec.ofNat w r.stop)).memory := by
  let p := table + 2 * r.key
  let a := σ.writeWord 4 (BitVec.ofNat w r.key)
  let b := a.writeWord 1 (BitVec.ofNat w (i + 1))
  let c := b.writeWord 2 (BitVec.ofNat w (2 * r.key))
  let d := c.writeWord 2 (BitVec.ofNat w p)
  let copy (s : Store w) (src dst v : ℕ) :=
    let written := (s.writeWord 7 (BitVec.ofNat w v)).writeCellWord
      (BitVec.ofNat w dst) (BitVec.ofNat w v)
    (written.writeWord 1 (BitVec.ofNat w (src + 1))).writeWord 2 (BitVec.ofNat w (dst + 1))
  let e := copy d (i + 1) p r.start
  let f := copy e (i + 2) (p + 1) r.stop
  let out := f.writeWord 0 (BitVec.ofNat w remaining)
  have h₁ : Exec tape (.prim (.load .word 4 1)) σ cursor 1 (.normal a cursor) :=
    Exec.loadWord 4 1 input key
  have h₂ : Exec tape (.prim (.wordBinary .add 1 1 5)) a cursor 1 (.normal b cursor) :=
    Exec.wordBinary .add 1 1 5 input (by simpa [a, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have idReg : b.reg 4 = some (.word (BitVec.ofNat w r.key)) := by simp [b, a, Store.writeWord]
  have h₃ : Exec tape (.prim (.wordBinary .add 2 4 4)) b cursor 1 (.normal c cursor) :=
    Exec.wordBinary .add 2 4 4 idReg idReg (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul])
  have h₄ : Exec tape (.prim (.wordBinary .add 2 3 2)) c cursor 1 (.normal d cursor) :=
    Exec.wordBinary .add 2 3 2 (a := BitVec.ofNat w table) (b := BitVec.ofNat w (2 * r.key))
      (by simpa [c, b, a, Store.writeWord] using base) (by simp [c])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, p])
  have h₅ : Exec tape (copyDescriptorWord 1) d cursor 4 (.normal e cursor) :=
    copyDescriptorWord_exec 1 (by decide) (by decide) (by decide) (by simp [d, c, b, Store.writeWord])
      (by simp [d]) (by simpa [d, c, b, a, Store.writeWord] using one) start
  have different : BitVec.ofNat w (i + 2) ≠ BitVec.ofNat w p :=
    scatterAddress_ne (by omega) (by dsimp [p]; omega) (by dsimp [p]; omega)
  have original : d.memory = σ.memory := rfl
  have h₆ : Exec tape (copyDescriptorWord 1) e cursor 4 (.normal f cursor) :=
    copyDescriptorWord_exec 1 (by decide) (by decide) (by decide) (by simp [e, copy, Store.writeWord])
      (by simp [e, copy]) (by simpa [e, copy, d, c, b, a, Store.writeWord, Store.writeCellWord] using one)
      (by simpa [e, copy, Store.writeCellWord, different, original] using stop)
  have h₇ : Exec tape (.prim (.wordBinary .sub 0 0 5)) f cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := BitVec.ofNat w 1)
      (by simpa [f, e, copy, d, c, b, a, Store.writeWord, Store.writeCellWord] using count)
      (by simpa [f, e, copy, d, c, b, a, Store.writeWord, Store.writeCellWord] using one) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 (by omega) (by omega))
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄
    (Exec.seqNormal h₅ (Exec.seqNormal h₆ h₇))))), ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, f, e, copy, d, c, b, a, Store.writeWord, Store.writeCellWord]

@[expose] public def scatterSignaturePairs : Stmt := .loop 0 scatterSignaturePair

private theorem signatureRunWords_of_agreement {w i : ℕ} {runs : List SignatureRun}
    {mem after : BitVec w → Option (Value w)} (words : SignatureRunWords mem i runs)
    (agree : ∀ a, i ≤ a → a < i + 3 * runs.length →
      after (BitVec.ofNat w a) = mem (BitVec.ofNat w a)) :
    SignatureRunWords after i runs := by
  induction runs generalizing i with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨key, lo, hi, tail⟩ := words
    have length : (r :: rs).length = rs.length + 1 := rfl
    exact ⟨(agree i le_rfl (by omega)).trans key, (agree (i + 1) (by omega) (by omega)).trans lo,
      (agree (i + 2) (by omega) (by omega)).trans hi,
      ih tail (fun _ _ _ ↦ agree _ (by omega) (by omega))⟩

public theorem scatterSignaturePairs_steps {w i table classes : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (runs : List SignatureRun)
    (entries : SignatureRunWords σ.memory i runs)
    (unique : (runs.map SignatureRun.key).Nodup) (keysFit : ∀ r ∈ runs, r.key < classes)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (inputFit : i + 3 * runs.length < 2 ^ w) (tableFit : table + 2 * classes ≤ 2 ^ w)
    (apart : i + 3 * runs.length ≤ table ∨ table + 2 * classes ≤ i) :
    ∃ out : Store w,
      Exec tape scatterSignaturePairs σ cursor (15 * runs.length + 1) (.normal out cursor) ∧
      Steps (machineStep scatterSignaturePairs.toProgram) tape (σ.at 0) cursor (15 * runs.length + 1)
        (out.at scatterSignaturePairs.size) cursor ∧
      out.reg 1 = some (.word (BitVec.ofNat w (i + 3 * runs.length))) ∧
      (∀ r ∈ runs,
        out.memory (BitVec.ofNat w (table + 2 * r.key)) = some (.word (BitVec.ofNat w r.start)) ∧
        out.memory (BitVec.ofNat w (table + 2 * r.key + 1)) = some (.word (BitVec.ofNat w r.stop))) ∧
      (∀ addr, (∀ r ∈ runs, addr ≠ BitVec.ofNat w (table + 2 * r.key) ∧
        addr ≠ BitVec.ofNat w (table + 2 * r.key + 1)) → out.memory addr = σ.memory addr) := by
  induction runs generalizing i σ with
  | nil =>
    have exec : Exec tape scatterSignaturePairs σ cursor 1 (.normal σ cursor) := Exec.loopExit count
    refine ⟨σ, exec, ?_, by simpa using input, by simp, fun _ _ ↦ rfl⟩
    simpa [Reaches] using exec.compile_correct scatterSignaturePairs.toProgram 0
      scatterSignaturePairs.contains_toProgram
  | cons r rs ih =>
    have len : (r :: rs).length = rs.length + 1 := rfl
    rw [len] at inputFit apart
    have rk := keysFit r (by simp)
    have fit : table + 2 * r.key + 1 < 2 ^ w := by omega
    obtain ⟨key, start, stop, rest⟩ := entries
    obtain ⟨mid, step, countReg, inputReg, baseReg, unit, writes⟩ :=
      scatterSignaturePair_exec (tape := tape) (cursor := cursor) r count input base one
        (by omega) fit (by omega) key start stop
    let p := table + 2 * r.key
    have writePair : mid.memory = ((σ.writeCellWord (BitVec.ofNat w p)
        (BitVec.ofNat w r.start)).writeCellWord (BitVec.ofNat w (p + 1))
        (BitVec.ofNat w r.stop)).memory := writes
    have frame (addr : BitVec w) (left : addr ≠ BitVec.ofNat w p)
        (right : addr ≠ BitVec.ofNat w (p + 1)) : mid.memory addr = σ.memory addr := by
      rw [writePair]
      simp [Store.writeCellWord, left, right]
    have tailEntries : SignatureRunWords mid.memory (i + 3) rs := by
      apply signatureRunWords_of_agreement rest
      intro a lo hi
      have af : a < 2 ^ w := by omega
      exact frame _ (scatterAddress_ne af (by dsimp [p]; omega) (by dsimp [p]; omega))
        (scatterAddress_ne af fit (by dsimp [p]; omega))
    have un := List.nodup_cons.mp (show (r.key :: rs.map SignatureRun.key).Nodup from unique)
    obtain ⟨out, loop, _, finalInput, tailWrites, tailFrame⟩ :=
      ih tailEntries un.2 (fun s hs ↦ keysFit s (by simp [hs])) countReg inputReg
        (baseReg.trans base) (unit.trans one) (by omega) (by omega)
    have countFit : rs.length + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (r :: rs).length ≠ 0 := by
      intro eq
      simpa [len, Nat.mod_eq_of_lt countFit] using congrArg BitVec.toNat eq
    have exec : Exec tape scatterSignaturePairs σ cursor (15 * (r :: rs).length + 1)
        (.normal out cursor) := by
      rw [len, show 15 * (rs.length + 1) + 1 = 13 + 2 + (15 * rs.length + 1) by omega]
      exact Exec.loopNormal count nonzero step loop
    have headFrame (off : ℕ) (bound : off ≤ 1) :
        out.memory (BitVec.ofNat w (p + off)) = mid.memory (BitVec.ofNat w (p + off)) := by
      apply tailFrame
      intro s hs
      have sk := keysFit s (by simp [hs])
      have diff : r.key ≠ s.key := fun eq ↦ un.1 (List.mem_map.mpr ⟨s, hs, eq.symm⟩)
      have addrFit : p + off < 2 ^ w := by dsimp [p]; omega
      exact ⟨scatterAddress_ne addrFit (by omega) (by dsimp [p]; omega),
        scatterAddress_ne addrFit (by omega) (by dsimp [p]; omega)⟩
    have distinct : BitVec.ofNat w p ≠ BitVec.ofNat w (p + 1) :=
      scatterAddress_ne (by dsimp [p]; omega) fit (by omega)
    refine ⟨out, exec, ?_, ?_, ?_, ?_⟩
    · simpa [Reaches] using exec.compile_correct scatterSignaturePairs.toProgram 0
        scatterSignaturePairs.contains_toProgram
    · rw [len, show i + 3 * (rs.length + 1) = i + 3 + 3 * rs.length by omega]
      exact finalInput
    · intro s hs
      rcases List.mem_cons.mp hs with same | hs
      · rw [same]
        constructor
        · change out.memory (BitVec.ofNat w p) = _
          rw [show out.memory (BitVec.ofNat w p) = mid.memory (BitVec.ofNat w p) from
            headFrame 0 (by decide), writePair]
          simp [Store.writeCellWord, distinct]
        · change out.memory (BitVec.ofNat w (p + 1)) = _
          rw [headFrame 1 (by decide), writePair]
          simp [Store.writeCellWord]
      · exact tailWrites s hs
    · intro addr outside
      obtain ⟨first, second⟩ := outside r (by simp)
      exact (tailFrame addr (fun s hs ↦ outside s (by simp [hs]))).trans (frame addr first second)

#print axioms scatterSignaturePair_exec
#print axioms scatterSignaturePairs_steps

end BaselineAudit
