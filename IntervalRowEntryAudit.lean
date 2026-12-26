module

public import IntervalRowLoopAudit
import all IntervalRowLoopAudit
import all IntervalRowRamAudit
import all IntervalSelectLoopAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def initializeRowConversion : Stmt :=
  .seq (loadRowWord 3 2) (.seq (loadRowWord 0 7) (.seq (storeProbeSlot 0 17)
    (.seq (loadRowWord 0 6) (.seq (storeProbeSlot 0 16) (.seq (loadRowWord 5 4)
      (.seq (.prim (.wordConst 4 2)) (.seq (.prim (.wordBinary .sub 5 5 4))
        (.seq (.prim (.store 5 3)) (.seq (.prim (.wordBinary .sub 0 0 4))
          (.seq (.prim (.store 0 3)) (loadRowWord 0 1)))))))))))

public structure RowConversionHeader {w : ℕ} (d base size data alt table count : ℕ)
    (mem : BitVec w → Option (Value w)) : Prop where
  descWord : mem 0 = some (.word (BitVec.ofNat w d))
  countWord : mem 1 = some (.word (BitVec.ofNat w count))
  baseWord : mem 2 = some (.word (BitVec.ofNat w base))
  sizeWord : mem 3 = some (.word (BitVec.ofNat w size))
  dataWord : mem 4 = some (.word (BitVec.ofNat w data))
  tableWord : mem 5 = some (.word (BitVec.ofNat w table))
  altWord : mem 6 = some (.word (BitVec.ofNat w alt))
  widthWord : mem 7 = some (.word (BitVec.ofNat w w))

@[expose] public def OutsideRowInitialization {w : ℕ} (base data alt : ℕ) (addr : BitVec w) : Prop :=
  addr ≠ BitVec.ofNat w (base - 17) ∧ addr ≠ BitVec.ofNat w (base - 16) ∧
  addr ≠ BitVec.ofNat w (data - 2) ∧ addr ≠ BitVec.ofNat w (alt - 2)

private theorem rowInitAddr_ne {w a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (ne : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq)

private theorem outsideRowInitialization_ofNat {w base data alt a : ℕ}
    (baseFit : base < 2 ^ w) (dataFit : data < 2 ^ w) (altFit : alt < 2 ^ w) (fit : a < 2 ^ w)
    (first : a ≠ base - 17) (second : a ≠ base - 16) (third : a ≠ data - 2)
    (fourth : a ≠ alt - 2) :
    OutsideRowInitialization base data alt (BitVec.ofNat w a) :=
  ⟨rowInitAddr_ne fit ((Nat.sub_le _ _).trans_lt baseFit) first,
    rowInitAddr_ne fit ((Nat.sub_le _ _).trans_lt baseFit) second,
    rowInitAddr_ne fit ((Nat.sub_le _ _).trans_lt dataFit) third,
    rowInitAddr_ne fit ((Nat.sub_le _ _).trans_lt altFit) fourth⟩

public theorem initializeRowConversion_exec {w d base size data alt table count : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (header : RowConversionHeader d base size data alt table count σ.memory)
    (reserved : 26 ≤ base) (afterBase : base ≤ data - 2) (afterData : data + 4 ≤ alt)
    (altFit : alt < 2 ^ w) :
    ∃ out : Store w, Exec tape initializeRowConversion σ cursor 21 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧ out.reg 2 = σ.reg 2 ∧
      out.memory (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w)) ∧
      out.memory (BitVec.ofNat w (base - 16)) = some (.word (BitVec.ofNat w alt)) ∧
      out.memory (BitVec.ofNat w (data - 2)) = some (.word (BitVec.ofNat w base)) ∧
      out.memory (BitVec.ofNat w (alt - 2)) = some (.word (BitVec.ofNat w base)) ∧
      (∀ addr, OutsideRowInitialization base data alt addr → out.memory addr = σ.memory addr) := by
  let a := BitVec.ofNat w (base - 17)
  let b := BitVec.ofNat w (base - 16)
  let c := BitVec.ofNat w (data - 2)
  let e := BitVec.ofNat w (alt - 2)
  let baseWord := BitVec.ofNat w base
  let headerLoad (s : Store w) (dst : Register) (slot value : ℕ) :=
    (s.writeWord 7 (BitVec.ofNat w slot)).writeWord dst (BitVec.ofNat w value)
  let save (s : Store w) (offset value : ℕ) :=
    ((s.writeWord 4 (BitVec.ofNat w offset)).writeWord 7 (BitVec.ofNat w (base - offset))).writeCellWord
      (BitVec.ofNat w (base - offset)) (BitVec.ofNat w value)
  let s₁ := headerLoad σ 3 2 base
  let s₂ := headerLoad s₁ 0 7 w
  let s₃ := save s₂ 17 w
  let s₄ := headerLoad s₃ 0 6 alt
  let s₅ := save s₄ 16 alt
  let s₆ := headerLoad s₅ 5 4 data
  let s₇ := s₆.writeWord 4 (BitVec.ofNat w 2)
  let s₈ := s₇.writeWord 5 c
  let s₉ := s₈.writeCellWord c baseWord
  let s₁₀ := s₉.writeWord 0 e
  let s₁₁ := s₁₀.writeCellWord e baseWord
  let out := headerLoad s₁₁ 0 1 count
  have baseFit : base < 2 ^ w := by omega
  have dataFit : data < 2 ^ w := by omega
  have headerOutside (i : ℕ) (small : i ≤ 7) :
      OutsideRowInitialization base data alt (BitVec.ofNat w i) :=
    outsideRowInitialization_ofNat baseFit dataFit altFit (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have step₁ : Exec tape (loadRowWord 3 2) σ cursor 2 (.normal s₁ cursor) :=
    loadRowWord_exec 3 (by omega) header.baseWord
  have step₂ : Exec tape (loadRowWord 0 7) s₁ cursor 2 (.normal s₂ cursor) :=
    loadRowWord_exec 0 (by omega) header.widthWord
  have step₃ : Exec tape (storeProbeSlot 0 17) s₂ cursor 3 (.normal s₃ cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide)
      (by simp [s₂, s₁, headerLoad, Store.writeWord]) (by simp [s₂, headerLoad]) (by omega) baseFit
  have memory₃ {addr : BitVec w} (avoid : addr ≠ a) : s₃.memory addr = σ.memory addr := by
    simp only [s₃, s₂, s₁, headerLoad, save, Store.writeCellWord, Store.writeWord_memory]
    change (if addr = a then _ else _) = _
    rw [ite_eq_right avoid]
  have step₄ : Exec tape (loadRowWord 0 6) s₃ cursor 2 (.normal s₄ cursor) :=
    loadRowWord_exec 0 (by omega) ((memory₃ (headerOutside 6 (by decide)).1).trans header.altWord)
  have step₅ : Exec tape (storeProbeSlot 0 16) s₄ cursor 3 (.normal s₅ cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide)
      (by simp [s₄, s₃, s₂, s₁, headerLoad, save, Store.writeCellWord, Store.writeWord])
      (by simp [s₄, headerLoad]) (by omega) baseFit
  have memory₅ {addr : BitVec w} (avoid : addr ≠ b) : s₅.memory addr = s₃.memory addr := by
    simp only [s₅, s₄, headerLoad, save, Store.writeCellWord, Store.writeWord_memory]
    change (if addr = b then _ else _) = _
    rw [ite_eq_right avoid]
  have step₆ : Exec tape (loadRowWord 5 4) s₅ cursor 2 (.normal s₆ cursor) := by
    have h := headerOutside 4 (by decide)
    exact loadRowWord_exec 5 (by omega) ((memory₅ h.2.1).trans ((memory₃ h.1).trans header.dataWord))
  have twoFit : 2 < 2 ^ w := by omega
  have step₇ : Exec tape (.prim (.wordConst 4 2)) s₆ cursor 1 (.normal s₇ cursor) :=
    Exec.wordConst 4 twoFit
  have step₈ : Exec tape (.prim (.wordBinary .sub 5 5 4)) s₇ cursor 1 (.normal s₈ cursor) :=
    Exec.wordBinary .sub 5 5 4 (a := BitVec.ofNat w data) (b := BitVec.ofNat w 2)
      (by simp [s₇, s₆, headerLoad, Store.writeWord]) (by simp [s₇]) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq, c]
        exact BitVec.ofNat_sub_ofNat_of_le data 2 twoFit (by omega))
  have keepBase : s₈.reg 3 = some (.word baseWord) := by
    simp [s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, headerLoad, save,
      Store.writeCellWord, Store.writeWord, baseWord]
  have step₉ : Exec tape (.prim (.store 5 3)) s₈ cursor 1 (.normal s₉ cursor) :=
    Exec.storeWord 5 3 (by simp [s₈]) keepBase
  have step₁₀ : Exec tape (.prim (.wordBinary .sub 0 0 4)) s₉ cursor 1 (.normal s₁₀ cursor) :=
    Exec.wordBinary .sub 0 0 4 (a := BitVec.ofNat w alt) (b := BitVec.ofNat w 2)
      (by simp [s₉, s₈, s₇, s₆, s₅, s₄, headerLoad, save, Store.writeCellWord, Store.writeWord])
      (by simp [s₉, s₈, s₇, Store.writeCellWord, Store.writeWord]) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq, e]
        exact BitVec.ofNat_sub_ofNat_of_le alt 2 twoFit (by omega))
  have step₁₁ : Exec tape (.prim (.store 0 3)) s₁₀ cursor 1 (.normal s₁₁ cursor) :=
    Exec.storeWord 0 3 (by simp [s₁₀])
      (by simpa [s₁₀, s₉, Store.writeCellWord, Store.writeWord] using keepBase)
  have memory₉ {addr : BitVec w} (avoid : addr ≠ c) : s₉.memory addr = s₅.memory addr := by
    simp only [s₉, s₈, s₇, s₆, headerLoad, Store.writeCellWord, Store.writeWord_memory, ite_eq_right avoid]
  have memory₁₁ {addr : BitVec w} (avoid : addr ≠ e) : s₁₁.memory addr = s₉.memory addr := by
    simp only [s₁₁, s₁₀, Store.writeCellWord, Store.writeWord_memory, ite_eq_right avoid]
  have frame (addr : BitVec w) (outside : OutsideRowInitialization base data alt addr) :
      out.memory addr = σ.memory addr :=
    (memory₁₁ outside.2.2.2).trans ((memory₉ outside.2.2.1).trans
      ((memory₅ outside.2.1).trans (memory₃ outside.1)))
  have step₁₂ : Exec tape (loadRowWord 0 1) s₁₁ cursor 2 (.normal out cursor) :=
    loadRowWord_exec 0 (by omega) ((frame _ (headerOutside 1 (by decide))).trans header.countWord)
  have ab : a ≠ b := rowInitAddr_ne ((Nat.sub_le _ _).trans_lt baseFit)
    ((Nat.sub_le _ _).trans_lt baseFit) (by omega)
  have ac : a ≠ c := rowInitAddr_ne ((Nat.sub_le _ _).trans_lt baseFit)
    ((Nat.sub_le _ _).trans_lt dataFit) (by omega)
  have ae : a ≠ e := rowInitAddr_ne ((Nat.sub_le _ _).trans_lt baseFit)
    ((Nat.sub_le _ _).trans_lt altFit) (by omega)
  have bc : b ≠ c := rowInitAddr_ne ((Nat.sub_le _ _).trans_lt baseFit)
    ((Nat.sub_le _ _).trans_lt dataFit) (by omega)
  have be : b ≠ e := rowInitAddr_ne ((Nat.sub_le _ _).trans_lt baseFit)
    ((Nat.sub_le _ _).trans_lt altFit) (by omega)
  have ce : c ≠ e := rowInitAddr_ne ((Nat.sub_le _ _).trans_lt dataFit)
    ((Nat.sub_le _ _).trans_lt altFit) (by omega)
  have run := Exec.seqNormal step₁ (Exec.seqNormal step₂ (Exec.seqNormal step₃
    (Exec.seqNormal step₄ (Exec.seqNormal step₅ (Exec.seqNormal step₆ (Exec.seqNormal step₇
      (Exec.seqNormal step₈ (Exec.seqNormal step₉ (Exec.seqNormal step₁₀ (Exec.seqNormal step₁₁ step₁₂))))))))))
  refine ⟨out, run, ?_, ?_, ?_, ?_, ?_, ?_, frame⟩
  · simp [out, headerLoad]
  · simp [out, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, headerLoad, save,
      Store.writeCellWord, Store.writeWord]
  · change s₁₁.memory a = _
    rw [memory₁₁ ae, memory₉ ac, memory₅ ab]
    simp [s₃, save, Store.writeCellWord, a]
  · change s₁₁.memory b = _
    rw [memory₁₁ be, memory₉ bc]
    simp [s₅, save, Store.writeCellWord, b]
  · change s₁₁.memory c = _
    rw [memory₁₁ ce]
    simp [s₉, Store.writeCellWord, baseWord]
  · change s₁₁.memory e = _
    simp [s₁₁, Store.writeCellWord, baseWord]

@[expose] public def initializedRowConversionProgram : Stmt :=
  .seq initializeRowConversion rowConversionLoop

public theorem initializedRowConversionProgram_steps {w d base data alt table domain p : ℕ}
    {runs : Array RankedRun} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (blocks : List RowBlock) (dest : ℕ → ℕ) (valid : RankedRunsValid runs)
    (ready : ∀ b ∈ blocks, b.Ready w domain runs dest)
    (ranked : RankedRunMemory runs base σ.memory)
    (header : RowConversionHeader d base runs.size data alt table blocks.length σ.memory)
    (descs : RowDescriptorWords σ.memory d blocks)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (reserved : 26 ≤ base) (tableStart : 6 ≤ table) (tableEnd : table + domain ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + domain + 4 ≤ alt) (after : alt + domain + 2 ≤ p)
    (space : p + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    ∃ (out : Store w) (k : ℕ),
      Exec tape initializedRowConversionProgram σ cursor k (.normal out cursor) ∧
      Steps (machineStep initializedRowConversionProgram.toProgram) tape (σ.at 0) cursor k
        (out.at initializedRowConversionProgram.size) cursor ∧
      out.reg 0 = some (.word 0) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * fragments.length))) ∧
      RunPairWords out.memory p fragments ∧
      fragments.length ≤ rowFragmentCapacity runs blocks ∧ k ≤ 21 + rowLoopSteps w runs blocks ∧
      (∀ addr, OutsideRowInitialization base data alt addr →
        OutsideRowBlock base data alt domain p fragments.length addr →
        out.memory addr = σ.memory addr) := by
  have baseFit : base < 2 ^ w := by have h := ranked.capacity; omega
  have dataFit : data < 2 ^ w := by omega
  have altFit : alt < 2 ^ w := by omega
  obtain ⟨mid, init, countReg, midOut, widthWord, altWord, dataHeader, altHeader, frame⟩ :=
    initializeRowConversion_exec (tape := tape) (cursor := cursor) header reserved (by omega)
      (by omega) altFit
  have keep {a : ℕ} (fit : a < 2 ^ w)
      (first : a ≠ base - 17) (second : a ≠ base - 16) (third : a ≠ data - 2)
      (fourth : a ≠ alt - 2) : mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
    frame _ (outsideRowInitialization_ofNat baseFit dataFit altFit fit first second third fourth)
  have low {a : ℕ} (h : a < base - 20) :
      mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
    keep (by omega) (by omega) (by omega) (by omega) (by omega)
  have middle {a : ℕ} (lower : base ≤ a) (upper : a < data - 2) :
      mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
    keep (by omega) (by omega) (by omega) (by omega) (by omega)
  have rankMid : RankedRunMemory runs base mid.memory := by
    refine ⟨ranked.capacity, ranked.valuesFit, ?_⟩
    intro i hi field
    have hf := field.isLt
    rw [middle (by omega) (by omega)]
    exact ranked.cells i hi field
  have tableMid (x : ℕ) (hx : x < domain) :
      dest x < 2 ^ w ∧ mid.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))) := by
    rw [low (by omega)]
    exact tableWords x hx
  have consts : RowLoopConstants runs base data alt table domain dest mid.memory :=
    ⟨rankMid, (low (a := 2) (by omega)).trans header.baseWord,
      (low (a := 3) (by omega)).trans header.sizeWord, (low (a := 4) (by omega)).trans header.dataWord,
      (low (a := 5) (by omega)).trans header.tableWord, tableMid,
      widthWord, altWord, dataHeader, altHeader⟩
  have descsMid : RowDescriptorWords mid.memory d blocks :=
    rowDescriptorWords_frame descs (fun _ _ _ ↦ middle (by omega) (by omega))
  obtain ⟨out, k, loop, _, zero, final, words, length, bound, loopFrame⟩ :=
    rowConversionLoop_steps (tape := tape) (cursor := cursor) blocks dest valid ready consts descsMid
      ((low (a := 0) (by omega)).trans header.descWord) ((low (a := 1) (by omega)).trans header.countWord)
      countReg (midOut.trans outputReg) reserved tableStart tableEnd descStart descEnd apart after space
  have exec : Exec tape initializedRowConversionProgram σ cursor (21 + k) (.normal out cursor) :=
    Exec.seqNormal init loop
  refine ⟨out, 21 + k, exec, ?_, zero, final, words, length,
    Nat.add_le_add_left bound 21, fun addr initOutside loopOutside ↦
      (loopFrame addr loopOutside).trans (frame addr initOutside)⟩
  simpa [Reaches] using exec.compile_correct initializedRowConversionProgram.toProgram 0
    initializedRowConversionProgram.contains_toProgram

#print axioms initializeRowConversion_exec
#print axioms initializedRowConversionProgram_steps

end BaselineAudit
