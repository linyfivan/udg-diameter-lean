module

public import IntervalBlockSortAudit
public import IntervalGapRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def loadBlockWord (src dst : Register) (offset : ℕ) : Stmt :=
  .seq (.prim (.wordConst 6 offset))
    (.seq (.prim (.wordBinary .sub 6 src 6)) (.prim (.load .word dst 6)))

private theorem loadBlockWord_exec {w base offset : ℕ} {src dst : Register}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} {value : BitVec w}
    (scratch : src ≠ 6) (baseReg : σ.reg src = some (.word (BitVec.ofNat w base)))
    (within : offset ≤ base) (baseFit : base < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w (base - offset)) = some (.word value)) :
    Exec tape (loadBlockWord src dst offset) σ cursor 3
      (.normal ((σ.writeWord 6 (BitVec.ofNat w (base - offset))).writeWord dst value) cursor) := by
  let s := σ.writeWord 6 (BitVec.ofNat w offset)
  let t := σ.writeWord 6 (BitVec.ofNat w (base - offset))
  have offsetFit := within.trans_lt baseFit
  have a : Exec tape (.prim (.wordConst 6 offset)) σ cursor 1 (.normal s cursor) :=
    Exec.wordConst 6 offsetFit
  have b : Exec tape (.prim (.wordBinary .sub 6 src 6)) s cursor 1 (.normal t cursor) := by
    have run := Exec.wordBinary (tape := tape) (cursor := cursor) .sub 6 src 6
      (σ := s) (a := BitVec.ofNat w base) (b := BitVec.ofNat w offset)
      (by simpa [s, Store.writeWord, scratch] using baseReg) (by simp [s])
      (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        exact BitVec.ofNat_sub_ofNat_of_le base offset offsetFit within)
    have overwrite : s.writeWord 6 (BitVec.ofNat w (base - offset)) = t := by
      simp only [s, t, Store.writeWord]
      congr 1
      funext reg
      by_cases isScratch : reg = 6 <;> simp [isScratch]
    rwa [overwrite] at run
  have c : Exec tape (.prim (.load .word dst 6)) t cursor 1
      (.normal (t.writeWord dst value) cursor) :=
    Exec.loadWord dst 6 (by simp [t]) cell
  exact Exec.seqNormal a (Exec.seqNormal b c)

@[expose] public def prepareBlockReconstruct : Stmt :=
  .seq (loadBlockWord 1 3 2) (.seq (loadBlockWord 3 0 14)
    (.seq (loadBlockWord 3 2 18) (.seq (loadBlockWord 3 4 20)
      (.seq (loadBlockWord 3 7 12) (.seq (loadBlockWord 3 3 19) (.prim (.wordConst 5 1)))))))

private theorem prepareBlockReconstruct_exec {w a base count p lo hi : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (bit : Bool)
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (inputLower : 2 ≤ a) (inputFit : a < 2 ^ w)
    (reserved : 20 ≤ base) (baseFit : base < 2 ^ w)
    (pointer : σ.memory (BitVec.ofNat w (a - 2)) = some (.word (BitVec.ofNat w base)))
    (countCell : σ.memory (BitVec.ofNat w (base - 14)) = some (.word (BitVec.ofNat w count)))
    (outputCell : σ.memory (BitVec.ofNat w (base - 18)) = some (.word (BitVec.ofNat w p)))
    (hiCell : σ.memory (BitVec.ofNat w (base - 20)) = some (.word (BitVec.ofNat w hi)))
    (bitCell : σ.memory (BitVec.ofNat w (base - 12)) = some (.word (if bit then 1 else 0)))
    (loCell : σ.memory (BitVec.ofNat w (base - 19)) = some (.word (BitVec.ofNat w lo))) :
    ∃ out : Store w, Exec tape prepareBlockReconstruct σ cursor 19 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧ out.reg 1 = σ.reg 1 ∧
      out.reg 2 = some (.word (BitVec.ofNat w p)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w lo)) ∧ out.reg 4 = some (.word (BitVec.ofNat w hi)) ∧
      out.reg 5 = some (.word 1) ∧ out.reg 7 = some (.word (if bit then 1 else 0)) ∧
      out.memory = σ.memory := by
  let s := (σ.writeWord 6 (BitVec.ofNat w (a - 2))).writeWord 3 (BitVec.ofNat w base)
  let t := (s.writeWord 6 (BitVec.ofNat w (base - 14))).writeWord 0 (BitVec.ofNat w count)
  let u := (t.writeWord 6 (BitVec.ofNat w (base - 18))).writeWord 2 (BitVec.ofNat w p)
  let v := (u.writeWord 6 (BitVec.ofNat w (base - 20))).writeWord 4 (BitVec.ofNat w hi)
  let r := (v.writeWord 6 (BitVec.ofNat w (base - 12))).writeWord 7 (if bit then 1 else 0)
  let q := (r.writeWord 6 (BitVec.ofNat w (base - 19))).writeWord 3 (BitVec.ofNat w lo)
  let out := q.writeWord 5 1
  have h1 : Exec tape (loadBlockWord 1 3 2) σ cursor 3 (.normal s cursor) :=
    loadBlockWord_exec (by decide) inputReg inputLower inputFit pointer
  have h2 : Exec tape (loadBlockWord 3 0 14) s cursor 3 (.normal t cursor) :=
    loadBlockWord_exec (by decide) (by simp [s]) (by omega) baseFit countCell
  have h3 : Exec tape (loadBlockWord 3 2 18) t cursor 3 (.normal u cursor) :=
    loadBlockWord_exec (by decide) (by simp [t, s, Store.writeWord]) (by omega) baseFit outputCell
  have h4 : Exec tape (loadBlockWord 3 4 20) u cursor 3 (.normal v cursor) :=
    loadBlockWord_exec (by decide) (by simp [u, t, s, Store.writeWord]) reserved baseFit hiCell
  have h5 : Exec tape (loadBlockWord 3 7 12) v cursor 3 (.normal r cursor) :=
    loadBlockWord_exec (by decide) (by simp [v, u, t, s, Store.writeWord]) (by omega) baseFit bitCell
  have h6 : Exec tape (loadBlockWord 3 3 19) r cursor 3 (.normal q cursor) :=
    loadBlockWord_exec (by decide) (by simp [r, v, u, t, s, Store.writeWord]) (by omega) baseFit loCell
  have h7 : Exec tape (.prim (.wordConst 5 1)) q cursor 1 (.normal out cursor) := by
    have oneFit : 1 < 2 ^ w := by omega
    simpa [out] using (Exec.wordConst (tape := tape) (cursor := cursor) (σ := q) 5 oneFit)
  refine ⟨out, Exec.seqNormal h1 (Exec.seqNormal h2 (Exec.seqNormal h3
    (Exec.seqNormal h4 (Exec.seqNormal h5 (Exec.seqNormal h6 h7))))), ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, q, r, v, u, t, s, Store.writeWord]

@[expose] public def convertBlockProgram : Stmt :=
  .seq enumerateSortBlockProgram (.seq prepareBlockReconstruct reconstructBlockProgram)

public theorem convertBlockProgram_steps {w : ℕ} {runs : Array RankedRun}
    {base lo hi data alternate table domain innerDigits outerDigits p destLo destHi : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dest : ℕ → ℕ)
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (sizeReg : σ.reg 0 = some (.word (BitVec.ofNat w runs.size)))
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (dataReg : σ.reg 5 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 6 = some (.word (BitVec.ofNat w table)))
    (reserved : 20 ≤ base) (ordered : lo ≤ hi) (limit : hi + 1 < 2 ^ w) (within : hi ≤ domain)
    (buffers : RadixBuffers w data alternate (enumerateRunMinority runs lo hi).length)
    (aboveData : base + 3 * runs.size ≤ data - 2)
    (aboveAlternate : base + 3 * runs.size ≤ alternate - 2)
    (headersApart : data + (enumerateRunMinority runs lo hi).length + 4 ≤ alternate ∨
      alternate + (enumerateRunMinority runs lo hi).length + 4 ≤ data)
    (tableFit : table + domain ≤ 2 ^ w)
    (separateTable : table + domain ≤ base - 15 ∨ base ≤ table)
    (separateData : data + (enumerateRunMinority runs lo hi).length ≤ table ∨ table + domain ≤ data)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (widthCell : σ.memory (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w)))
    (alternateCell : σ.memory (BitVec.ofNat w (base - 16)) =
      some (.word (BitVec.ofNat w alternate)))
    (firstHeader : σ.memory (BitVec.ofNat w (data - 2)) = some (.word (BitVec.ofNat w base)))
    (secondHeader : σ.memory (BitVec.ofNat w (alternate - 2)) = some (.word (BitVec.ofNat w base)))
    (outputCell : σ.memory (BitVec.ofNat w (base - 18)) = some (.word (BitVec.ofNat w p)))
    (destLoCell : σ.memory (BitVec.ofNat w (base - 19)) = some (.word (BitVec.ofNat w destLo)))
    (destHiCell : σ.memory (BitVec.ofNat w (base - 20)) = some (.word (BitVec.ofNat w destHi)))
    (distinct : ((enumerateRunMinority runs lo hi).map dest).Nodup)
    (destOrdered : destLo ≤ destHi) (destHiFit : destHi < 2 ^ w)
    (destInside : ∀ j, lo ≤ j → j < hi → destLo ≤ dest j ∧ dest j < destHi)
    (outputFit : p + 3 * ((enumerateRunMinority runs lo hi).length + 1) < 2 ^ w)
    (afterData : data + (enumerateRunMinority runs lo hi).length + 2 ≤ p)
    (afterAlternate : alternate + (enumerateRunMinority runs lo hi).length + 2 ≤ p)
    (inner : runs.size < 2 ^ innerDigits) (outer : hi - lo < 2 ^ outerDigits) :
    let positions := enumerateRunMinority runs lo hi
    let bit := minorityRunBit runs lo hi
    let fragments := reconstructBlockRuns bit destLo destHi (radixSortPositions w (positions.map dest))
    ∃ (k : ℕ) (out : Store w),
      Exec tape convertBlockProgram σ cursor k (.normal out cursor) ∧
      Steps (machineStep convertBlockProgram.toProgram) tape (σ.at 0) cursor k
        (out.at convertBlockProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * fragments.length))) ∧
      RunPairWords out.memory p fragments ∧
      fragments.length ≤ positions.length + 1 ∧
      (∀ r ∈ fragments, destLo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ destHi) ∧
      fragments.Pairwise (fun a b ↦ a.2 ≤ b.1) ∧
      (∀ x, (∃ r ∈ fragments, r.1 ≤ x ∧ x < r.2) ↔
        destLo ≤ x ∧ x < destHi ∧ (if bit then x ∈ positions.map dest else x ∉ positions.map dest)) ∧
      (∀ addr, (∀ off, 1 ≤ off → off ≤ 15 → addr ≠ BitVec.ofNat w (base - off)) →
        OutsidePositions (data - 1) (positions.length + 3) addr →
        OutsidePositions (alternate - 1) (positions.length + 3) addr →
        OutsidePositions p (3 * fragments.length) addr → out.memory addr = σ.memory addr) ∧
      k ≤ 30 * innerDigits + 153 +
        (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 114) * positions.length +
        (20 * positions.length + 23) * w := by
  let positions := enumerateRunMinority runs lo hi
  let bit := minorityRunBit runs lo hi
  let marks := radixSortPositions w (positions.map dest)
  let input := if w % 2 = 0 then data else alternate
  let fragments := reconstructBlockRuns bit destLo destHi marks
  obtain ⟨sortCost, listed, sort, inputWord, marksWords, perm, strict, count, bitWord, sortFrame, bound⟩ :=
    enumerateSortBlockProgram_exec (tape := tape) (cursor := cursor) dest array valid
      sizeReg loReg hiReg baseReg dataReg tableReg (by omega) ordered limit within buffers
      (by omega) (by omega) tableFit separateTable separateData tableWords widthCell alternateCell
      distinct inner outer
  have length : marks.length = positions.length := perm.length_eq.trans (List.length_map dest)
  have baseFit : base < 2 ^ w := by have cap := array.capacity; omega
  have dataFit := buffers.firstFit
  have alternateFit := buffers.secondFit
  have inputLower : 2 ≤ input := by dsimp [input]; split <;> omega
  have inputSize : input + marks.length < 2 ^ w := by
    rw [length]
    dsimp only [input]
    split
    · change data + positions.length + 1 < 2 ^ w at dataFit
      omega
    · change alternate + positions.length + 1 < 2 ^ w at alternateFit
      omega
  have untouchedSlot (off : ℕ) (lower : 15 < off) (upper : off ≤ base) :
      listed.memory (BitVec.ofNat w (base - off)) = σ.memory (BitVec.ofNat w (base - off)) := by
    apply sortFrame
    · intro j jpos jbound eq
      have equal := congrArg BitVec.toNat eq
      have h₁ := (Nat.sub_le base off).trans_lt baseFit
      have h₂ := (Nat.sub_le base j).trans_lt baseFit
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at equal
      omega
    · left
      have fit := (Nat.sub_le base off).trans_lt baseFit
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
      omega
    · left
      have fit := (Nat.sub_le base off).trans_lt baseFit
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
      omega
  have inputHeader :
      listed.memory (BitVec.ofNat w (input - 2)) = some (.word (BitVec.ofNat w base)) := by
    have headerFloor : base ≤ input - 2 := by dsimp [input]; split <;> omega
    have headerFit : input - 2 < 2 ^ w := by omega
    rw [sortFrame]
    · dsimp only [input]
      split
      · exact firstHeader
      · exact secondHeader
    · intro off offPos _ eq
      have eqNat := congrArg BitVec.toNat eq
      have fit := (Nat.sub_le base off).trans_lt baseFit
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt headerFit, Nat.mod_eq_of_lt fit] at eqNat
      omega
    · unfold OutsidePositions
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt headerFit]
      dsimp only [input]
      split <;> omega
    · unfold OutsidePositions
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt headerFit]
      dsimp only [input]
      split <;> omega
  obtain ⟨ready, setup, countReg, readyInput, outputReg, lowerReg, upperReg, oneReg, bitReg, readyMem⟩ :=
    prepareBlockReconstruct_exec (tape := tape) (cursor := cursor) (count := marks.length)
      bit inputWord inputLower (by omega)
      reserved baseFit inputHeader (by rw [length]; exact count)
      ((untouchedSlot 18 (by decide) (by omega)).trans outputCell)
      ((untouchedSlot 20 (by decide) reserved).trans destHiCell) bitWord
      ((untouchedSlot 19 (by decide) (by omega)).trans destLoCell)
  have marksInside (x : ℕ) (hx : x ∈ marks) : destLo ≤ x ∧ x < destHi := by
    have mapped := perm.mem_iff.mp hx
    obtain ⟨j, member, rfl⟩ := List.mem_map.mp mapped
    have inBlock := (mem_enumerateBlockBit_iff runs valid _ ordered j).mp member
    have bounds := Finset.mem_Ico.mp (Finset.mem_filter.mp inBlock).1
    exact destInside j bounds.1 bounds.2
  have outputSize : p + 3 * (marks.length + 1) < 2 ^ w := by rw [length]; exact outputFit
  have separate : input + marks.length ≤ p ∨ p + 3 * (marks.length + 1) ≤ input := by
    left
    rw [length]
    dsimp only [input]
    change data + positions.length + 2 ≤ p at afterData
    change alternate + positions.length + 2 ≤ p at afterAlternate
    split <;> omega
  obtain ⟨out, recCost, reconstruct, finalReg, output, recBound, recFrame⟩ :=
    reconstructBlockProgram_exec (tape := tape) (cursor := cursor) bit bitReg countReg
      (readyInput.trans inputWord) outputReg lowerReg upperReg oneReg inputSize outputSize
      destOrdered destHiFit (fun x hx ↦ (marksInside x hx).2) separate (by rw [readyMem]; exact marksWords)
  obtain ⟨positive, nonoverlap⟩ := reconstructBlockRuns_ordered bit destOrdered strict marksInside
  have size : fragments.length ≤ positions.length + 1 := by
    simpa only [length] using reconstructBlockRuns_length bit destLo destHi marks
  have run : Exec tape convertBlockProgram σ cursor (sortCost + (19 + recCost)) (.normal out cursor) :=
    Exec.seqNormal sort (Exec.seqNormal setup reconstruct)
  refine ⟨_, out, run, ?_, finalReg, output, size, positive, nonoverlap, ?_, ?_, ?_⟩
  · simpa [Reaches] using
      run.compile_correct convertBlockProgram.toProgram 0 convertBlockProgram.contains_toProgram
  · intro x
    rw [reconstructBlockRuns_mem bit strict marksInside, perm.mem_iff]
  · intro addr scratch first second destFrame
    rw [recFrame addr destFrame, readyMem, sortFrame addr scratch first second]
  · rw [length] at recBound
    dsimp only [positions] at recBound
    rw [show 15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 114 =
      (15 * innerDigits + (15 * innerDigits + 73) * outerDigits + 101) + 13 by omega, Nat.add_mul]
    omega

#print axioms convertBlockProgram_steps

end BaselineAudit
