module

public import Section74DenseLabelLoopAudit
import all IntervalRowRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def formRefinementKey : Stmt :=
  .seq (.prim (.load .word 4 1)) (.seq (.prim (.load .word 6 2))
    (.seq (.prim (.wordBinary .add 4 4 4)) (.seq (.prim (.wordBinary .add 4 4 6))
      (.seq (.prim (.store 3 4)) (.seq (.prim (.wordBinary .add 1 1 5))
        (.seq (.prim (.wordBinary .add 2 2 5)) (.seq (.prim (.wordBinary .add 3 3 5))
          (.prim (.wordBinary .sub 0 0 5)))))))))

public theorem formRefinementKey_exec {w a b p old remaining : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (bit : Bool)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (oldReg : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (bitReg : σ.reg 2 = some (.word (BitVec.ofNat w b)))
    (output : σ.reg 3 = some (.word (BitVec.ofNat w p))) (one : σ.reg 5 = some (.word 1))
    (oneFit : 1 < 2 ^ w)
    (oldCell : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w old)))
    (bitCell : σ.memory (BitVec.ofNat w b) = some (.word (BitVec.ofNat w bit.toNat))) :
    ∃ out : Store w, Exec tape formRefinementKey σ cursor 9 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (b + 1))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (p + 1))) ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = (σ.writeCellWord (BitVec.ofNat w p)
        (BitVec.ofNat w (signatureRefinementKey old bit))).memory := by
  let loaded := σ.writeWord 4 (BitVec.ofNat w old)
  let both := loaded.writeWord 6 (BitVec.ofNat w bit.toNat)
  let doubled := both.writeWord 4 (BitVec.ofNat w (2 * old))
  let combined := doubled.writeWord 4 (BitVec.ofNat w (signatureRefinementKey old bit))
  let written := combined.writeCellWord (BitVec.ofNat w p)
    (BitVec.ofNat w (signatureRefinementKey old bit))
  let oldNext := written.writeWord 1 (BitVec.ofNat w (a + 1))
  let bitNext := oldNext.writeWord 2 (BitVec.ofNat w (b + 1))
  let destNext := bitNext.writeWord 3 (BitVec.ofNat w (p + 1))
  let out := destNext.writeWord 0 (BitVec.ofNat w remaining)
  have h₁ : Exec tape (.prim (.load .word 4 1)) σ cursor 1 (.normal loaded cursor) :=
    Exec.loadWord 4 1 oldReg oldCell
  have h₂ : Exec tape (.prim (.load .word 6 2)) loaded cursor 1 (.normal both cursor) :=
    Exec.loadWord 6 2 (by simpa [loaded, Store.writeWord] using bitReg) bitCell
  have oldWord : both.reg 4 = some (.word (BitVec.ofNat w old)) := by
    simp [both, loaded, Store.writeWord]
  have h₃ : Exec tape (.prim (.wordBinary .add 4 4 4)) both cursor 1 (.normal doubled cursor) :=
    Exec.wordBinary .add 4 4 4 oldWord oldWord (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul])
  have h₄ : Exec tape (.prim (.wordBinary .add 4 4 6)) doubled cursor 1 (.normal combined cursor) :=
    Exec.wordBinary .add 4 4 6 (a := BitVec.ofNat w (2 * old)) (b := BitVec.ofNat w bit.toNat)
      (by simp [doubled]) (by simp [doubled, both, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, signatureRefinementKey])
  have h₅ : Exec tape (.prim (.store 3 4)) combined cursor 1 (.normal written cursor) :=
    Exec.storeWord 3 4 (by simpa [combined, doubled, both, loaded, Store.writeWord] using output)
      (by simp [combined])
  have h₆ : Exec tape (.prim (.wordBinary .add 1 1 5)) written cursor 1 (.normal oldNext cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w a) (b := 1)
      (by simpa [written, combined, doubled, both, loaded, Store.writeCellWord, Store.writeWord] using oldReg)
      (by simpa [written, combined, doubled, both, loaded, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₇ : Exec tape (.prim (.wordBinary .add 2 2 5)) oldNext cursor 1 (.normal bitNext cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w b) (b := 1)
      (by simpa [oldNext, written, combined, doubled, both, loaded, Store.writeCellWord, Store.writeWord]
        using bitReg)
      (by simpa [oldNext, written, combined, doubled, both, loaded, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₈ : Exec tape (.prim (.wordBinary .add 3 3 5)) bitNext cursor 1 (.normal destNext cursor) :=
    Exec.wordBinary .add 3 3 5 (a := BitVec.ofNat w p) (b := 1)
      (by simpa [bitNext, oldNext, written, combined, doubled, both, loaded, Store.writeCellWord, Store.writeWord]
        using output)
      (by simpa [bitNext, oldNext, written, combined, doubled, both, loaded, Store.writeCellWord, Store.writeWord]
        using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₉ : Exec tape (.prim (.wordBinary .sub 0 0 5)) destNext cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := 1)
      (by simpa [destNext, bitNext, oldNext, written, combined, doubled, both, loaded, Store.writeCellWord,
        Store.writeWord] using count)
      (by simpa [destNext, bitNext, oldNext, written, combined, doubled, both, loaded, Store.writeCellWord,
        Store.writeWord] using one) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 oneFit (by omega))
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄
    (Exec.seqNormal h₅ (Exec.seqNormal h₆ (Exec.seqNormal h₇ (Exec.seqNormal h₈ h₉))))))),
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, destNext, bitNext, oldNext, written, combined, doubled, both, loaded,
    Store.writeCellWord, Store.writeWord]

@[expose] public def formRefinementKeys : Stmt := .loop 0 formRefinementKey

private theorem refinementAddress_ne {w a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (ne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq)

public theorem formRefinementKeys_steps {w a b p : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (old : List ℕ) (bits : List Bool)
    (sameLength : bits.length = old.length)
    (oldWords : PositionWords a old σ.memory)
    (bitWords : PositionWords b (bits.map Bool.toNat) σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w old.length)))
    (oldReg : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (bitReg : σ.reg 2 = some (.word (BitVec.ofNat w b)))
    (output : σ.reg 3 = some (.word (BitVec.ofNat w p))) (one : σ.reg 5 = some (.word 1))
    (oldApart : a + old.length ≤ p ∨ p + old.length ≤ a)
    (bitApart : b + old.length ≤ p ∨ p + old.length ≤ b)
    (oldFit : a + old.length < 2 ^ w) (bitFit : b + old.length < 2 ^ w)
    (outputFit : p + old.length < 2 ^ w) :
    ∃ out : Store w,
      Exec tape formRefinementKeys σ cursor (11 * old.length + 1) (.normal out cursor) ∧
      Steps (machineStep formRefinementKeys.toProgram) tape (σ.at 0) cursor (11 * old.length + 1)
        (out.at formRefinementKeys.size) cursor ∧
      out.reg 3 = some (.word (BitVec.ofNat w (p + old.length))) ∧
      PositionWords p (List.zipWith signatureRefinementKey old bits) out.memory ∧
      (∀ addr, OutsidePositions p old.length addr → out.memory addr = σ.memory addr) := by
  induction old generalizing bits a b p σ with
  | nil =>
    have exec : Exec tape formRefinementKeys σ cursor 1 (.normal σ cursor) := Exec.loopExit count
    refine ⟨σ, exec, ?_, by simpa using output, ?_, fun _ _ ↦ rfl⟩
    · simpa [Reaches] using exec.compile_correct formRefinementKeys.toProgram 0
        formRefinementKeys.contains_toProgram
    · intro k hk
      simp at hk
  | cons label tail ih =>
    cases bits with
    | nil => simp at sameLength
    | cons bit rest =>
      have len : (label :: tail).length = tail.length + 1 := rfl
      have restLength : rest.length = tail.length := by simpa using sameLength
      rw [len] at oldApart bitApart oldFit bitFit outputFit
      obtain ⟨oldCell, oldTail⟩ := positionWords_cons.mp oldWords
      obtain ⟨bitCell, bitTail⟩ := positionWords_cons.mp
        (show PositionWords b (bit.toNat :: rest.map Bool.toNat) σ.memory from bitWords)
      obtain ⟨mid, step, ct, ol, bt, dest, unit, writes⟩ :=
        formRefinementKey_exec (tape := tape) (cursor := cursor) bit count oldReg bitReg output one
          (by omega) oldCell bitCell
      have keep {addr : ℕ} (fit : addr < 2 ^ w) (different : addr ≠ p) :
          mid.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) := by
        rw [writes]
        simp [Store.writeCellWord, refinementAddress_ne fit (by omega) different]
      have oldTail' : PositionWords (a + 1) tail mid.memory := by
        intro k hk
        rw [keep (by omega) (by omega)]
        exact oldTail k hk
      have bitTail' : PositionWords (b + 1) (rest.map Bool.toNat) mid.memory := by
        intro k hk
        have hk' : k < tail.length := by simpa [restLength] using hk
        rw [keep (by omega) (by omega)]
        exact bitTail k hk
      obtain ⟨out, loop, _, final, tailWords, frame⟩ := ih rest restLength oldTail' bitTail'
        ct ol bt dest (unit.trans one) (by omega) (by omega) (by omega) (by omega) (by omega)
      have sizeFit : tail.length + 1 < 2 ^ w := by omega
      have nonzero : BitVec.ofNat w (label :: tail).length ≠ 0 := by
        intro eq
        simpa [len, Nat.mod_eq_of_lt sizeFit] using congrArg BitVec.toNat eq
      have exec : Exec tape formRefinementKeys σ cursor (11 * (label :: tail).length + 1)
          (.normal out cursor) := by
        rw [len, show 11 * (tail.length + 1) + 1 = 9 + 2 + (11 * tail.length + 1) by omega]
        exact Exec.loopNormal count nonzero step loop
      refine ⟨out, exec, ?_, ?_, ?_, ?_⟩
      · simpa [Reaches] using exec.compile_correct formRefinementKeys.toProgram 0
          formRefinementKeys.contains_toProgram
      · rw [len, show p + (tail.length + 1) = p + 1 + tail.length by omega]
        exact final
      · apply positionWords_cons.mpr
        refine ⟨?_, tailWords⟩
        rw [frame, writes]
        · simp [Store.writeCellWord]
        · exact Or.inl (by simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ w)])
      · intro addr outside
        rw [len] at outside
        have tailOutside : OutsidePositions (p + 1) tail.length addr :=
          outside.imp (fun h ↦ by omega) (fun h ↦ by omega)
        have ne : addr ≠ BitVec.ofNat w p := by
          intro eq
          rw [eq] at outside
          unfold OutsidePositions at outside
          simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ w)] at outside
        rw [frame addr tailOutside, writes]
        simp [Store.writeCellWord, ne]

public theorem refinementKeys_finRange {n : ℕ} (old : Fin n → ℕ) (bit : Fin n → Bool) :
    List.zipWith signatureRefinementKey ((List.finRange n).map old) ((List.finRange n).map bit) =
      (List.finRange n).map (fun x ↦ signatureRefinementKey (old x) (bit x)) := by
  rw [List.zipWith_map, List.zipWith_self]

@[expose] public def prepareRefinementClear : Stmt :=
  .seq (loadRowWord 0 16) (.seq (loadRowWord 1 17)
    (.seq (.prim (.wordConst 6 0)) (.prim (.wordConst 5 1))))

private theorem prepareRefinementClear_exec {w table capacity : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fit : 17 < 2 ^ w)
    (count : σ.memory 16 = some (.word (BitVec.ofNat w capacity)))
    (pointer : σ.memory 17 = some (.word (BitVec.ofNat w table))) :
    ∃ out : Store w, Exec tape prepareRefinementClear σ cursor 6 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w capacity)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w table)) ∧ out.reg 6 = some (.word 0) ∧
      out.reg 5 = some (.word 1) ∧ out.memory = σ.memory := by
  let a := (σ.writeWord 7 (BitVec.ofNat w 16)).writeWord 0 (BitVec.ofNat w capacity)
  let b := (a.writeWord 7 (BitVec.ofNat w 17)).writeWord 1 (BitVec.ofNat w table)
  let c := b.writeWord 6 0
  let out := c.writeWord 5 1
  have h₁ : Exec tape (loadRowWord 0 16) σ cursor 2 (.normal a cursor) :=
    loadRowWord_exec 0 (by omega) count
  have h₂ : Exec tape (loadRowWord 1 17) a cursor 2 (.normal b cursor) :=
    loadRowWord_exec 1 fit pointer
  have h₃ : Exec tape (.prim (.wordConst 6 0)) b cursor 1 (.normal c cursor) :=
    Exec.wordConst 6 (Nat.two_pow_pos w)
  have h₄ : Exec tape (.prim (.wordConst 5 1)) c cursor 1 (.normal out cursor) :=
    Exec.wordConst 5 (by omega)
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ h₄)), ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, c, b, a, Store.writeWord]

@[expose] public def prepareRefinementNumbering : Stmt :=
  .seq (loadRowWord 0 18) (.seq (loadRowWord 1 19) (.seq (loadRowWord 2 20)
    (.seq (loadRowWord 3 17) (.seq (.prim (.wordConst 5 1)) (.prim (.wordConst 6 0))))))

private theorem prepareRefinementNumbering_exec {w table n raw p : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fit : 20 < 2 ^ w)
    (tableCell : σ.memory 17 = some (.word (BitVec.ofNat w table)))
    (countCell : σ.memory 18 = some (.word (BitVec.ofNat w n)))
    (keyCell : σ.memory 19 = some (.word (BitVec.ofNat w raw)))
    (outputCell : σ.memory 20 = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape prepareRefinementNumbering σ cursor 10 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w n)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w raw)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w p)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w table)) ∧ out.reg 5 = some (.word 1) ∧
      out.reg 6 = some (.word 0) ∧ out.memory = σ.memory := by
  let a := (σ.writeWord 7 (BitVec.ofNat w 18)).writeWord 0 (BitVec.ofNat w n)
  let b := (a.writeWord 7 (BitVec.ofNat w 19)).writeWord 1 (BitVec.ofNat w raw)
  let c := (b.writeWord 7 (BitVec.ofNat w 20)).writeWord 2 (BitVec.ofNat w p)
  let d := (c.writeWord 7 (BitVec.ofNat w 17)).writeWord 3 (BitVec.ofNat w table)
  let e := d.writeWord 5 1
  let out := e.writeWord 6 0
  have h₁ : Exec tape (loadRowWord 0 18) σ cursor 2 (.normal a cursor) :=
    loadRowWord_exec 0 (by omega) countCell
  have h₂ : Exec tape (loadRowWord 1 19) a cursor 2 (.normal b cursor) :=
    loadRowWord_exec 1 (by omega) keyCell
  have h₃ : Exec tape (loadRowWord 2 20) b cursor 2 (.normal c cursor) :=
    loadRowWord_exec 2 fit outputCell
  have h₄ : Exec tape (loadRowWord 3 17) c cursor 2 (.normal d cursor) :=
    loadRowWord_exec 3 (by omega) tableCell
  have h₅ : Exec tape (.prim (.wordConst 5 1)) d cursor 1 (.normal e cursor) :=
    Exec.wordConst 5 (by omega)
  have h₆ : Exec tape (.prim (.wordConst 6 0)) e cursor 1 (.normal out cursor) :=
    Exec.wordConst 6 (Nat.two_pow_pos w)
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃
    (Exec.seqNormal h₄ (Exec.seqNormal h₅ h₆)))), ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, e, d, c, b, a, Store.writeWord]

@[expose] public def refineSignatureLabelsProgram : Stmt :=
  .seq formRefinementKeys (.seq prepareRefinementClear
    (.seq clearDenseLabelTable (.seq prepareRefinementNumbering numberDenseKeys)))

public theorem refineSignatureLabelsProgram_steps {w n a b raw p table : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (old : Fin n → ℕ) (bit : Fin n → Bool)
    (oldFit : ∀ x, old x < n)
    (oldWords : PositionWords a ((List.finRange n).map old) σ.memory)
    (bitWords : PositionWords b ((List.finRange n).map (fun x ↦ (bit x).toNat)) σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w n)))
    (oldReg : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (bitReg : σ.reg 2 = some (.word (BitVec.ofNat w b)))
    (rawReg : σ.reg 3 = some (.word (BitVec.ofNat w raw))) (one : σ.reg 5 = some (.word 1))
    (capacityWord : σ.memory 16 = some (.word (BitVec.ofNat w (2 * n))))
    (tableWord : σ.memory 17 = some (.word (BitVec.ofNat w table)))
    (countWord : σ.memory 18 = some (.word (BitVec.ofNat w n)))
    (keyWord : σ.memory 19 = some (.word (BitVec.ofNat w raw)))
    (outputWord : σ.memory 20 = some (.word (BitVec.ofNat w p)))
    (header : 21 ≤ raw) (oldApart : a + n ≤ raw ∨ raw + n ≤ a)
    (bitApart : b + n ≤ raw ∨ raw + n ≤ b)
    (oldAddressFit : a + n < 2 ^ w) (bitAddressFit : b + n < 2 ^ w)
    (rawBefore : raw + n ≤ p) (outputBefore : p + n ≤ table)
    (fit : table + 2 * n < 2 ^ w) :
    let key := fun x ↦ signatureRefinementKey (old x) (bit x)
    let labels := (List.finRange n).map (numberRefinementKeys key)
    ∃ (out : Store w) (k : ℕ),
      Exec tape refineSignatureLabelsProgram σ cursor k (.normal out cursor) ∧
      Steps (machineStep refineSignatureLabelsProgram.toProgram) tape (σ.at 0) cursor k
        (out.at refineSignatureLabelsProgram.size) cursor ∧
      PositionWords p labels out.memory ∧ k ≤ 35 * n + 19 ∧
      (∀ addr, OutsidePositions raw n addr → OutsidePositions p n addr →
        OutsidePositions table (2 * n) addr → out.memory addr = σ.memory addr) := by
  let order := List.finRange n
  let key (x : Fin n) := signatureRefinementKey (old x) (bit x)
  let keys := order.map key
  have len : keys.length = n := by simp [keys, order]
  obtain ⟨formed, form, _, _, rawWords, rawFrame⟩ :=
    formRefinementKeys_steps (tape := tape) (cursor := cursor) (order.map old) (order.map bit)
      (by simp) oldWords (by simpa only [List.map_map, Function.comp_def] using bitWords)
      (by simpa [order] using count) oldReg bitReg rawReg one
      (by simpa [order] using oldApart) (by simpa [order] using bitApart)
      (by simpa [order] using oldAddressFit) (by simpa [order] using bitAddressFit)
      (by simp only [List.length_map, order, List.length_finRange]; omega)
  have formedKeys : PositionWords raw keys formed.memory := by
    simpa only [order, refinementKeys_finRange] using rawWords
  have chooseHeader (i : ℕ) (small : i ≤ 20) :
      formed.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) :=
    rawFrame _ (Or.inl (by simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ w)]; omega))
  obtain ⟨ready, setup, cc, cp, zero, unit, readyMem⟩ :=
    prepareRefinementClear_exec (tape := tape) (cursor := cursor) (by omega)
      ((chooseHeader 16 (by decide)).trans capacityWord) ((chooseHeader 17 (by decide)).trans tableWord)
  obtain ⟨cleared, clear, _, _, _, _, empty, clearFrame⟩ :=
    clearDenseLabelTable_steps (tape := tape) (cursor := cursor) cc cp zero unit fit
  have clearKeep (i : ℕ) (low : i < table) :
      cleared.memory (BitVec.ofNat w i) = formed.memory (BitVec.ofNat w i) := by
    rw [clearFrame, readyMem]
    exact Or.inl (by simp [Nat.mod_eq_of_lt (by omega : i < 2 ^ w), low])
  have headers (i : ℕ) (small : i ≤ 20) :
      cleared.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) :=
    (clearKeep i (by omega)).trans (chooseHeader i small)
  obtain ⟨state, reenter, ct, input, output, base, one, counter, mem⟩ :=
    prepareRefinementNumbering_exec (tape := tape) (cursor := cursor) (by omega)
      ((headers 17 (by decide)).trans tableWord) ((headers 18 (by decide)).trans countWord)
      ((headers 19 (by decide)).trans keyWord) ((headers 20 (by decide)).trans outputWord)
  have inputWords : PositionWords raw keys state.memory := by
    intro i hi
    rw [mem, clearKeep _ (by rw [len] at hi; omega)]
    exact formedKeys i hi
  have valid : DenseLabelState.empty.Valid := by
    constructor <;> simp [DenseLabelState.empty]
  have keyFit (x : ℕ) (hx : x ∈ keys) : x < 2 * n := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact signatureRefinementKey_lt (oldFit v) (bit v)
  obtain ⟨out, number, _, _, _, _, _, words, frame⟩ :=
    numberDenseKeys_steps (tape := tape) (cursor := cursor) DenseLabelState.empty keys valid
      (by rw [mem]; exact empty) inputWords (by rw [len]; exact ct) input output base one counter
      keyFit fit.le (by rw [len]; omega) (by rw [len]; change 0 + n < 2 ^ w; omega)
      (by rw [len]; exact rawBefore) (by rw [len]; exact outputBefore)
  have exec := Exec.seqNormal form (Exec.seqNormal setup
    (Exec.seqNormal clear (Exec.seqNormal reenter number)))
  have bound := numberDenseKeysSteps_le DenseLabelState.empty keys
  rw [len] at bound
  refine ⟨out, _, exec, ?_, ?_, ?_, ?_⟩
  · simpa [Reaches, refineSignatureLabelsProgram] using exec.compile_correct refineSignatureLabelsProgram.toProgram 0
      refineSignatureLabelsProgram.contains_toProgram
  · simpa only [numberRefinementKeys, keys, order, List.map_map, Function.comp_def] using words
  · simp only [List.length_map, order, List.length_finRange]
    omega
  · intro addr rawOutside outOutside tableOutside
    rw [frame addr (by rwa [len]) tableOutside, mem, clearFrame addr tableOutside, readyMem]
    apply rawFrame
    simpa [order] using rawOutside

#print axioms formRefinementKey_exec
#print axioms formRefinementKeys_steps
#print axioms refineSignatureLabelsProgram_steps

end BaselineAudit
