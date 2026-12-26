module

public import IntervalRowBodyAudit
public import IntervalAssemblyAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def RowDescriptorWords {w : ℕ} (memory : BitVec w → Option (Value w)) :
    ℕ → List RowBlock → Prop
  | _, [] => True
  | d, b :: bs =>
    memory (BitVec.ofNat w d) = some (.word (BitVec.ofNat w b.sourceLo)) ∧
    memory (BitVec.ofNat w (d + 1)) = some (.word (BitVec.ofNat w b.sourceHi)) ∧
    memory (BitVec.ofNat w (d + 2)) = some (.word (BitVec.ofNat w b.destLo)) ∧
    memory (BitVec.ofNat w (d + 3)) = some (.word (BitVec.ofNat w b.destHi)) ∧
    RowDescriptorWords memory (d + 4) bs

private theorem rowDescriptorWords_frame {w d : ℕ} {blocks : List RowBlock}
    {before after : BitVec w → Option (Value w)} (words : RowDescriptorWords before d blocks)
    (frame : ∀ a, d ≤ a → a < d + 4 * blocks.length →
      after (BitVec.ofNat w a) = before (BitVec.ofNat w a)) :
    RowDescriptorWords after d blocks := by
  induction blocks generalizing d with
  | nil => trivial
  | cons b bs ih =>
    obtain ⟨sl, sh, dl, dh, tail⟩ := words
    have size : (b :: bs).length = bs.length + 1 := rfl
    exact ⟨(frame d le_rfl (by omega)).trans sl, (frame (d + 1) (by omega) (by omega)).trans sh,
      (frame (d + 2) (by omega) (by omega)).trans dl, (frame (d + 3) (by omega) (by omega)).trans dh,
      ih tail (fun a lower upper ↦ frame a (by omega) (by omega))⟩

public structure RowLoopConstants {w : ℕ} (runs : Array RankedRun)
    (base data alt table domain : ℕ) (dest : ℕ → ℕ)
    (mem : BitVec w → Option (Value w)) : Prop where
  ranked : RankedRunMemory runs base mem
  baseWord : mem 2 = some (.word (BitVec.ofNat w base))
  sizeWord : mem 3 = some (.word (BitVec.ofNat w runs.size))
  dataWord : mem 4 = some (.word (BitVec.ofNat w data))
  tableWord : mem 5 = some (.word (BitVec.ofNat w table))
  tableWords : ∀ x < domain, dest x < 2 ^ w ∧
    mem (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x)))
  widthWord : mem (BitVec.ofNat w (base - 17)) = some (.word (BitVec.ofNat w w))
  altWord : mem (BitVec.ofNat w (base - 16)) = some (.word (BitVec.ofNat w alt))
  dataHeader : mem (BitVec.ofNat w (data - 2)) = some (.word (BitVec.ofNat w base))
  altHeader : mem (BitVec.ofNat w (alt - 2)) = some (.word (BitVec.ofNat w base))

public structure RowBlock.Ready (b : RowBlock) (w domain : ℕ) (runs : Array RankedRun)
    (dest : ℕ → ℕ) : Prop where
  sourceOrdered : b.sourceLo ≤ b.sourceHi
  inDomain : b.sourceHi ≤ domain
  destOrdered : b.destLo ≤ b.destHi
  destFit : b.destHi < 2 ^ w
  inside : ∀ j, b.sourceLo ≤ j → j < b.sourceHi → b.destLo ≤ dest j ∧ dest j < b.destHi
  distinct : ((b.minority runs).map dest).Nodup

@[expose] public def rowConversionLoop : Stmt := .loop 0 rowConversionBody

@[expose] public def rowLoopSteps (w : ℕ) (runs : Array RankedRun) (blocks : List RowBlock) : ℕ :=
  1 + (blocks.map fun b ↦ rowBlockSteps w (b.minority runs).length + 2).sum

@[expose] public def rowFragmentCapacity (runs : Array RankedRun) (blocks : List RowBlock) : ℕ :=
  (blocks.map fun b ↦ (b.minority runs).length + 1).sum

private theorem rowAddress_outside {w base data alt s p count a : ℕ}
    (fit : a < 2 ^ w) (baseFit : base < 2 ^ w) (low : 1 < a)
    (work : ∀ off, (1 ≤ off ∧ off ≤ 15) ∨ (18 ≤ off ∧ off ≤ 20) → a ≠ base - off)
    (first : a < data - 1 ∨ data - 1 + (s + 3) ≤ a)
    (second : a < alt - 1 ∨ alt - 1 + (s + 3) ≤ a)
    (output : a < p ∨ p + 3 * count ≤ a) :
    OutsideRowBlock base data alt s p count (BitVec.ofNat w a) := by
  have toNat : (BitVec.ofNat w a).toNat = a := by simp [Nat.mod_eq_of_lt fit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [toNat] at h
    have z : (0 : BitVec w).toNat = 0 := by simp
    rw [z] at h
    omega
  · intro eq
    have h := congrArg BitVec.toNat eq
    have oneFit := low.trans fit
    rw [toNat] at h
    have one : (1 : BitVec w).toNat = 1 := by
      change 1 % (2 ^ w) = 1
      exact Nat.mod_eq_of_lt oneFit
    rw [one] at h
    omega
  · intro off writes eq
    have h := congrArg BitVec.toNat eq
    rw [toNat] at h
    exact work off writes (by simpa [Nat.mod_eq_of_lt ((Nat.sub_le base off).trans_lt baseFit)] using h)
  · simpa only [OutsidePositions, toNat] using first
  · simpa only [OutsidePositions, toNat] using second
  · simpa only [OutsidePositions, toNat] using output

private theorem outsidePositions_shrink {w start small large : ℕ} {addr : BitVec w}
    (size : small ≤ large) (outside : OutsidePositions start large addr) :
    OutsidePositions start small addr :=
  outside.imp id (fun h ↦ (Nat.add_le_add_left size start).trans h)

private theorem minority_within_domain {w domain : ℕ} {runs : Array RankedRun}
    {b : RowBlock} {dest : ℕ → ℕ} (valid : RankedRunsValid runs)
    (ready : b.Ready w domain runs dest) : (b.minority runs).length ≤ domain := by
  change (enumerateRunMinority runs b.sourceLo b.sourceHi).length ≤ domain
  rw [enumerateRunMinority_length]
  refine (min_le_left _ _).trans ?_
  rw [blockBitCount_eq_card runs valid true ready.sourceOrdered]
  have card := Finset.card_filter_le (Finset.Ico b.sourceLo b.sourceHi)
    (fun p ↦ decide (p ∈ representedOnes runs) = true)
  change _ ≤ (Finset.Ico b.sourceLo b.sourceHi).card at card
  rw [Nat.card_Ico] at card
  exact card.trans ((Nat.sub_le _ _).trans ready.inDomain)

public theorem rowConversionLoop_steps {w d base data alt table domain p : ℕ}
    {runs : Array RankedRun} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (blocks : List RowBlock) (dest : ℕ → ℕ) (valid : RankedRunsValid runs)
    (ready : ∀ b ∈ blocks, b.Ready w domain runs dest)
    (consts : RowLoopConstants runs base data alt table domain dest σ.memory)
    (descs : RowDescriptorWords σ.memory d blocks)
    (descWord : σ.memory 0 = some (.word (BitVec.ofNat w d)))
    (countWord : σ.memory 1 = some (.word (BitVec.ofNat w blocks.length)))
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w blocks.length)))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (reserved : 26 ≤ base) (tableStart : 6 ≤ table) (tableEnd : table + domain ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + domain + 4 ≤ alt) (after : alt + domain + 2 ≤ p)
    (space : p + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    ∃ (out : Store w) (k : ℕ),
      Exec tape rowConversionLoop σ cursor k (.normal out cursor) ∧
      Steps (machineStep rowConversionLoop.toProgram) tape (σ.at 0) cursor k
        (out.at rowConversionLoop.size) cursor ∧
      out.reg 0 = some (.word 0) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * fragments.length))) ∧
      RunPairWords out.memory p fragments ∧
      fragments.length ≤ rowFragmentCapacity runs blocks ∧ k ≤ rowLoopSteps w runs blocks ∧
      (∀ addr, OutsideRowBlock base data alt domain p fragments.length addr →
        out.memory addr = σ.memory addr) := by
  induction blocks generalizing σ d p with
  | nil =>
    have exec : Exec tape rowConversionLoop σ cursor 1 (.normal σ cursor) :=
      Exec.loopExit countReg
    refine ⟨σ, 1, exec, ?_, countReg, ?_, trivial, by simp [rowFragmentCapacity],
      by simp [rowLoopSteps], fun _ _ ↦ rfl⟩
    · simpa [Reaches] using exec.compile_correct rowConversionLoop.toProgram 0
        rowConversionLoop.contains_toProgram
    · simpa using outputReg
  | cons b bs ih =>
    let s := (b.minority runs).length
    let chunk := b.fragments w runs dest
    let p' := p + 3 * chunk.length
    let tail := bs.flatMap (fun b ↦ b.fragments w runs dest)
    have hb := ready b (by simp)
    have sz : (b :: bs).length = bs.length + 1 := rfl
    have cap : rowFragmentCapacity runs (b :: bs) =
        s + 1 + rowFragmentCapacity runs bs := rfl
    rw [cap] at space
    have sDomain : s ≤ domain := minority_within_domain valid hb
    have baseFit : base < 2 ^ w := by have h := consts.ranked.capacity; omega
    have countFit : bs.length + 1 < 2 ^ w := by rw [sz] at descEnd; omega
    have dFit : d + 4 < 2 ^ w := by rw [sz] at descEnd; omega
    have limit : b.sourceHi + 1 < 2 ^ w := by have h := hb.inDomain; omega
    have buffers : RadixBuffers w data alt s :=
      ⟨by omega, by omega, by omega, by omega, Or.inl (by omega)⟩
    obtain ⟨sl, sh, dl, dh, restDescs⟩ := descs
    have header : RowBlockInput d base runs.size data table b.sourceLo b.sourceHi
        b.destLo b.destHi σ.memory :=
      ⟨descWord, consts.baseWord, consts.sizeWord, consts.dataWord, consts.tableWord, sl, sh, dl, dh⟩
    obtain ⟨first, mid, body, nextReg, nextOutput, nextDesc, nextCount, chunkWords, chunkSize,
      _, _, frame, firstBound⟩ :=
      rowConversionBody_exec (tape := tape) (cursor := cursor) b dest consts.ranked valid header
        countWord countFit outputReg reserved (by omega) dFit hb.sourceOrdered limit hb.inDomain buffers
        (by omega) (by omega) (Or.inl (by omega)) tableEnd consts.tableWords consts.widthWord
        consts.altWord consts.dataHeader consts.altHeader hb.distinct hb.destOrdered hb.destFit
        hb.inside (by change p + 3 * (s + 1) < 2 ^ w; omega)
        (by change data + s + 2 ≤ p; omega) (by change alt + s + 2 ≤ p; omega)
    change chunk.length ≤ s + 1 at chunkSize
    have keep {a : ℕ} (low : 1 < a) (high : a < p)
        (work : ∀ off, (1 ≤ off ∧ off ≤ 15) ∨ (18 ≤ off ∧ off ≤ 20) → a ≠ base - off)
        (left : a < data - 1 ∨ data - 1 + (s + 3) ≤ a)
        (right : a < alt - 1 ∨ alt - 1 + (s + 3) ≤ a) :
        mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
      frame _ (rowAddress_outside (by omega) baseFit low work left right (Or.inl high))
    have keepBefore {a : ℕ} (lo : 1 < a) (hi : a < data - 1)
        (work : ∀ off, (1 ≤ off ∧ off ≤ 15) ∨ (18 ≤ off ∧ off ≤ 20) → a ≠ base - off) :
        mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
      keep lo (by omega) work (Or.inl hi) (Or.inl (by omega))
    have keepLow {a : ℕ} (lo : 1 < a) (hi : a < base - 20) :
        mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
      keepBefore lo (by omega) (fun off written ↦ by rcases written with h | h <;> omega)
    have keepAbove {a : ℕ} (lo : base ≤ a) (hi : a < data - 1) :
        mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
      keepBefore (by omega) hi (fun off written ↦ by rcases written with h | h <;> omega)
    have rankMid : RankedRunMemory runs base mid.memory := by
      refine ⟨consts.ranked.capacity, consts.ranked.valuesFit, ?_⟩
      intro i hi field
      have hf := field.isLt
      rw [keepAbove (by omega) (by omega)]
      exact consts.ranked.cells i hi field
    have tableMid (x : ℕ) (hx : x < domain) :
        dest x < 2 ^ w ∧ mid.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))) := by
      rw [keepLow (by omega) (by omega)]
      exact consts.tableWords x hx
    have stableSlot (off : ℕ) (slot : off = 16 ∨ off = 17) :
        mid.memory (BitVec.ofNat w (base - off)) = σ.memory (BitVec.ofNat w (base - off)) := by
      apply keepBefore
      · omega
      · omega
      · intro k written
        rcases written with h | h <;> omega
    have constsMid : RowLoopConstants runs base data alt table domain dest mid.memory :=
      ⟨rankMid, (keepLow (a := 2) (by decide) (by omega)).trans consts.baseWord,
        (keepLow (a := 3) (by decide) (by omega)).trans consts.sizeWord,
        (keepLow (a := 4) (by decide) (by omega)).trans consts.dataWord,
        (keepLow (a := 5) (by decide) (by omega)).trans consts.tableWord, tableMid,
        (stableSlot 17 (Or.inr rfl)).trans consts.widthWord, (stableSlot 16 (Or.inl rfl)).trans consts.altWord,
        (keepAbove (by omega) (by omega)).trans consts.dataHeader,
        (keep (by omega) (by omega)
          (fun off written ↦ by rcases written with h | h <;> omega)
          (Or.inr (by omega)) (Or.inl (by omega))).trans consts.altHeader⟩
    have descsMid : RowDescriptorWords mid.memory (d + 4) bs := by
      apply rowDescriptorWords_frame restDescs
      intro a low high
      rw [sz] at descEnd
      exact keepAbove (by omega) (by omega)
    have tailSpace : p' + 3 * rowFragmentCapacity runs bs < 2 ^ w := by
      dsimp only [p']
      omega
    obtain ⟨out, later, loop, _, zero, final, tailWords, tailSize, tailBound, tailFrame⟩ :=
      ih (fun b hb ↦ ready b (by simp [hb])) constsMid descsMid nextDesc nextCount nextReg nextOutput
        (by omega) (by rw [sz] at descEnd; omega) (by omega) tailSpace
    have nonzero : BitVec.ofNat w (b :: bs).length ≠ 0 := by
      intro eq
      have eqNat := congrArg BitVec.toNat eq
      simp [sz, Nat.mod_eq_of_lt countFit] at eqNat
    have exec : Exec tape rowConversionLoop σ cursor (first + 2 + later) (.normal out cursor) :=
      Exec.loopNormal countReg nonzero body loop
    have headWords : RunPairWords out.memory p chunk := by
      apply runPairWords_of_frame chunkWords
      intro a low high
      change a < p' at high
      have hfit : a < 2 ^ w := by omega
      apply tailFrame
      apply rowAddress_outside hfit baseFit (by omega)
      · intro off written
        rcases written with h | h <;> omega
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl high
    have aggWords : RunPairWords out.memory p (chunk ++ tail) :=
      runPairWords_append headWords tailWords
    have endEq : p' + 3 * tail.length = p + 3 * (chunk ++ tail).length := by
      simp only [p', List.length_append, Nat.mul_add]
      omega
    have allSize : (chunk ++ tail).length ≤ rowFragmentCapacity runs (b :: bs) := by
      rw [cap, List.length_append]
      change tail.length ≤ rowFragmentCapacity runs bs at tailSize
      omega
    refine ⟨out, first + 2 + later, exec, ?_, zero, ?_, aggWords, allSize, ?_, ?_⟩
    · simpa [Reaches] using exec.compile_correct rowConversionLoop.toProgram 0
        rowConversionLoop.contains_toProgram
    · change out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * (chunk ++ tail).length)))
      rw [← endEq]
      exact final
    · change first + 2 + later ≤ 1 + ((rowBlockSteps w s + 2) +
        (bs.map fun b ↦ rowBlockSteps w (b.minority runs).length + 2).sum)
      unfold rowLoopSteps at tailBound
      change first ≤ rowBlockSteps w s at firstBound
      omega
    · intro addr outside
      obtain ⟨not0, not1, scratch, fa, fb, fo⟩ := outside
      change OutsidePositions p (3 * (chunk ++ tail).length) addr at fo
      have headOut : OutsidePositions p (3 * chunk.length) addr :=
        outsidePositions_shrink (by rw [List.length_append]; omega) fo
      have tailOut : OutsidePositions p' (3 * tail.length) addr := by
        rcases fo with low | high
        · exact Or.inl (by dsimp only [p']; omega)
        · exact Or.inr (by rwa [endEq])
      have fa' := outsidePositions_shrink (Nat.add_le_add_right sDomain 3) fa
      have fb' := outsidePositions_shrink (Nat.add_le_add_right sDomain 3) fb
      exact (tailFrame addr ⟨not0, not1, scratch, fa, fb, tailOut⟩).trans
        (frame addr ⟨not0, not1, scratch, fa', fb', headOut⟩)

#print axioms rowConversionLoop_steps

end BaselineAudit
