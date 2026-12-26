module

public import IntervalRowRamAudit

namespace BaselineAudit

open UDG.Ram

public structure RowBlock where
  sourceLo : ℕ
  sourceHi : ℕ
  destLo : ℕ
  destHi : ℕ

@[expose] public def RowBlock.minority (block : RowBlock) (runs : Array RankedRun) : List ℕ :=
  enumerateRunMinority runs block.sourceLo block.sourceHi

@[expose] public def RowBlock.fragments (block : RowBlock) (w : ℕ) (runs : Array RankedRun)
    (dest : ℕ → ℕ) : List (ℕ × ℕ) :=
  reconstructBlockRuns (minorityRunBit runs block.sourceLo block.sourceHi)
    block.destLo block.destHi (radixSortPositions w ((block.minority runs).map dest))

@[expose] public def rowBlockSteps (w s : ℕ) : ℕ :=
  30 * w + 194 + (15 * w + (15 * w + 73) * w + 114) * s + (20 * s + 23) * w

@[expose] public def rowConversionBody : Stmt :=
  .seq prepareRowBlock (.seq convertBlockProgram advanceRowBlock)

@[expose] public def OutsideRowBlock {w : ℕ} (base data alternate s p fragments : ℕ)
    (addr : BitVec w) : Prop :=
  addr ≠ 0 ∧ addr ≠ 1 ∧
  (∀ off, (1 ≤ off ∧ off ≤ 15) ∨ (18 ≤ off ∧ off ≤ 20) →
    addr ≠ BitVec.ofNat w (base - off)) ∧
  OutsidePositions (data - 1) (s + 3) addr ∧
  OutsidePositions (alternate - 1) (s + 3) addr ∧
  OutsidePositions p (3 * fragments) addr

private theorem rowAddr_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact h (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

public theorem runPairWords_of_frame {w p : ℕ} {runs : List (ℕ × ℕ)}
    {before after : BitVec w → Option (Value w)} (words : RunPairWords before p runs)
    (frame : ∀ a, p ≤ a → a < p + 3 * runs.length →
      after (BitVec.ofNat w a) = before (BitVec.ofNat w a)) :
    RunPairWords after p runs := by
  induction runs generalizing p with
  | nil => trivial
  | cons r tail ih =>
    obtain ⟨loFit, hiFit, lo, hi, rest⟩ := words
    have size : (r :: tail).length = tail.length + 1 := rfl
    exact ⟨loFit, hiFit,
      (frame p le_rfl (by omega)).trans lo,
      (frame (p + 1) (by omega) (by omega)).trans hi,
      ih rest (fun a lower upper ↦ frame a (by omega) (by omega))⟩

public theorem rowConversionBody_exec {w desc base data alternate table domain p remaining : ℕ}
    {runs : Array RankedRun} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (block : RowBlock) (dest : ℕ → ℕ)
    (array : RankedRunMemory runs base σ.memory) (valid : RankedRunsValid runs)
    (header : RowBlockInput desc base runs.size data table block.sourceLo block.sourceHi
      block.destLo block.destHi σ.memory)
    (count : σ.memory 1 = some (.word (BitVec.ofNat w (remaining + 1))))
    (countFit : remaining + 1 < 2 ^ w)
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (reserved : 26 ≤ base) (descAfter : base ≤ desc) (descFit : desc + 4 < 2 ^ w)
    (ordered : block.sourceLo ≤ block.sourceHi)
    (limit : block.sourceHi + 1 < 2 ^ w) (within : block.sourceHi ≤ domain)
    (buffers : RadixBuffers w data alternate (block.minority runs).length)
    (aboveData : base + 3 * runs.size ≤ data - 2)
    (aboveAlternate : base + 3 * runs.size ≤ alternate - 2)
    (headersApart : data + (block.minority runs).length + 4 ≤ alternate ∨
      alternate + (block.minority runs).length + 4 ≤ data)
    (tableBefore : table + domain ≤ base - 20)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (widthCell : σ.memory (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w)))
    (alternateCell : σ.memory (BitVec.ofNat w (base - 16)) = some (.word (BitVec.ofNat w alternate)))
    (firstHeader : σ.memory (BitVec.ofNat w (data - 2)) = some (.word (BitVec.ofNat w base)))
    (secondHeader : σ.memory (BitVec.ofNat w (alternate - 2)) = some (.word (BitVec.ofNat w base)))
    (distinct : ((block.minority runs).map dest).Nodup)
    (destOrdered : block.destLo ≤ block.destHi) (destHiFit : block.destHi < 2 ^ w)
    (destInside : ∀ j, block.sourceLo ≤ j → j < block.sourceHi →
      block.destLo ≤ dest j ∧ dest j < block.destHi)
    (outputFit : p + 3 * ((block.minority runs).length + 1) < 2 ^ w)
    (afterData : data + (block.minority runs).length + 2 ≤ p)
    (afterAlternate : alternate + (block.minority runs).length + 2 ≤ p) :
    let s := (block.minority runs).length
    let fragments := block.fragments w runs dest
    ∃ (k : ℕ) (out : Store w),
      Exec tape rowConversionBody σ cursor k (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * fragments.length))) ∧
      out.memory 0 = some (.word (BitVec.ofNat w (desc + 4))) ∧
      out.memory 1 = some (.word (BitVec.ofNat w remaining)) ∧
      RunPairWords out.memory p fragments ∧ fragments.length ≤ s + 1 ∧
      (∀ r ∈ fragments, block.destLo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ block.destHi) ∧
      fragments.Pairwise (fun a b ↦ a.2 ≤ b.1) ∧
      (∀ addr, OutsideRowBlock base data alternate s p fragments.length addr →
        out.memory addr = σ.memory addr) ∧
      k ≤ rowBlockSteps w s := by
  let s := (block.minority runs).length
  let fragments := block.fragments w runs dest
  have cap := array.capacity
  have baseFit : base < 2 ^ w := by omega
  have dp : base ≤ data - 2 := by omega
  have ap : base ≤ alternate - 2 := by omega
  have df : data - 2 < 2 ^ w := by
    have h := buffers.firstFit
    omega
  have af : alternate - 2 < 2 ^ w := by
    have h := buffers.secondFit
    omega
  obtain ⟨ready, setup, sizeReg, loReg, hiReg, baseReg, dataReg, tableReg, pWord, loWord, hiWord,
    setupFrame⟩ := prepareRowBlock_exec (tape := tape) (cursor := cursor)
      reserved baseFit descAfter (by omega) header output
  have slotsFit (off : ℕ) : base - off < 2 ^ w :=
    (Nat.sub_le base off).trans_lt baseFit
  have readyWord {addr : ℕ} (fit : addr < 2 ^ w)
      (away : ∀ off, 18 ≤ off → off ≤ 20 → addr ≠ base - off) :
      ready.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) :=
    setupFrame _ (rowAddr_ne fit (slotsFit 18) (away 18 (by decide) (by decide)))
      (rowAddr_ne fit (slotsFit 19) (away 19 (by decide) (by decide)))
      (rowAddr_ne fit (slotsFit 20) (away 20 (by decide) (by decide)))
  have aboveWord {addr : ℕ} (fit : addr < 2 ^ w) (above : base ≤ addr) :
      ready.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) :=
    readyWord fit (fun _ _ _ ↦ by omega)
  have readyArray : RankedRunMemory runs base ready.memory := by
    refine ⟨cap, array.valuesFit, ?_⟩
    intro i hi field
    rw [aboveWord (array.address_lt hi field) (by omega)]
    exact array.cells i hi field
  have readyTable (x : ℕ) (hx : x < domain) :
      dest x < 2 ^ w ∧ ready.memory (BitVec.ofNat w (table + x)) =
        some (.word (BitVec.ofNat w (dest x))) := by
    rw [readyWord (by omega) (fun _ _ _ ↦ by omega)]
    exact tableWords x hx
  obtain ⟨cost, converted, conv, _, nextOutput, words, len, positive, disj, _, convertFrame, convBound⟩ :=
    convertBlockProgram_steps (tape := tape) (cursor := cursor)
      (innerDigits := w) (outerDigits := w) dest readyArray valid sizeReg loReg hiReg baseReg dataReg
      tableReg (by omega) ordered limit within buffers aboveData aboveAlternate headersApart
      (by omega) (Or.inl (by omega)) (Or.inr (by omega)) readyTable
      ((readyWord (slotsFit 17) (fun _ _ _ ↦ by omega)).trans widthCell)
      ((readyWord (slotsFit 16) (fun _ _ _ ↦ by omega)).trans alternateCell)
      ((aboveWord df dp).trans firstHeader) ((aboveWord af ap).trans secondHeader)
      pWord loWord hiWord distinct destOrdered destHiFit destInside outputFit afterData afterAlternate
      (by omega) (by omega)
  have headerFrame (i : ℕ) (low : i ≤ 1) :
      converted.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
    have fit : i < 2 ^ w := by omega
    have natural : (BitVec.ofNat w i).toNat = i := by simp [Nat.mod_eq_of_lt fit]
    rw [convertFrame]
    · exact readyWord fit (fun _ _ _ ↦ by omega)
    · intro off pos bounded
      exact rowAddr_ne fit (slotsFit off) (by omega)
    · exact Or.inl (by rw [natural]; omega)
    · exact Or.inl (by rw [natural]; omega)
    · exact Or.inl (by rw [natural]; have h := afterData; omega)
  obtain ⟨out, advance, remainingReg, outReg, descWord, countWord, tailFrame⟩ :=
    advanceRowBlock_exec (tape := tape) (cursor := cursor) descFit countFit
      ((headerFrame 0 (by decide)).trans header.pointer) ((headerFrame 1 (by decide)).trans count)
  have hwords : RunPairWords out.memory p fragments := by
    apply runPairWords_of_frame words
    intro addr low high
    have endFit : p + 3 * fragments.length < 2 ^ w := by
      change fragments.length ≤ s + 1 at len
      change p + 3 * (s + 1) < 2 ^ w at outputFit
      omega
    change addr < p + 3 * fragments.length at high
    have fit : addr < 2 ^ w := high.trans endFit
    have above : 1 < addr := by omega
    exact tailFrame _ (rowAddr_ne (b := 0) fit (Nat.two_pow_pos _) (by omega))
      (rowAddr_ne (b := 1) fit (above.trans fit) (by omega))
  refine ⟨31 + (cost + 10), out, Exec.seqNormal setup (Exec.seqNormal conv advance),
    remainingReg, outReg.trans nextOutput, descWord, countWord, hwords, len, positive, disj, ?_, ?_⟩
  · rintro addr ⟨zero, one, scratch, left, right, destFrame⟩
    rw [tailFrame addr zero one, convertFrame addr (fun off lo hi ↦ scratch off (Or.inl ⟨lo, hi⟩))
      left right destFrame]
    exact setupFrame addr (scratch 18 (Or.inr (by decide)))
      (scratch 19 (Or.inr (by decide))) (scratch 20 (Or.inr (by decide)))
  · unfold rowBlockSteps
    change cost ≤ 30 * w + 153 + (15 * w + (15 * w + 73) * w + 114) * s +
      (20 * s + 23) * w at convBound
    change _ ≤ 30 * w + 194 + (15 * w + (15 * w + 73) * w + 114) * s + (20 * s + 23) * w
    omega

#print axioms rowConversionBody_exec

end BaselineAudit
