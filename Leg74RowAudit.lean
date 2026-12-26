module

public import IntervalRowSemanticsAudit
public import Layout74Audit
import all IntervalRankBuildAudit
import all IntervalRankBridgeAudit
import all IntervalCoalesceRamAudit
import all IntervalRowLoopAudit
import all IntervalRowEntryAudit
import all IntervalRowRankAudit

namespace BaselineAudit
open UDG.Ram

private theorem rankRunPairWords_exec_end {w p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (words : RunPairWords σ.memory p runs) (capacity : p + 3 * runs.length < 2 ^ w)
    (positive : ∀ r ∈ runs, r.1 < r.2)
    (ordered : runs.Pairwise (fun a b ↦ a.2 ≤ b.1))
    (acc : σ.reg 0 = some (.word 0))
    (len : σ.reg 1 = some (.word (BitVec.ofNat w runs.length)))
    (ptr : σ.reg 2 = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w,
      Exec tape fillRankProgram σ cursor (12 * runs.length + 1) (.normal out cursor) ∧
      RankedRunMemory (rankedEndpointModel runs.length
        (fun i ↦ (runPairAt runs i).1) (fun i ↦ (runPairAt runs i).2)) p out.memory ∧
      preservesNonCumulative p runs.length σ.memory out.memory ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * runs.length))) := by
  let count := runs.length
  let start : ℕ → ℕ := fun i ↦ (runPairAt runs i).1
  let stop : ℕ → ℕ := fun i ↦ (runPairAt runs i).2
  let model := rankedEndpointModel count start stop
  have sz : model.size = count := rankedEndpointModel_size count start stop
  have reading {i : ℕ} (h : i < count) := rankedRunAt_endpointModel start stop h
  have positive' : ∀ i < count, start i < stop i := by
    intro i hi
    simp only [start, stop]
    rw [runPairAt_eq hi]
    exact positive _ (List.getElem_mem hi)
  have ordered' : ∀ i j, i < j → j < count → stop i ≤ start j := by
    intro i j hij hj
    have hi := hij.trans hj
    simp only [start, stop]
    rw [runPairAt_eq hi, runPairAt_eq hj]
    exact List.pairwise_iff_getElem.mp ordered i j hi hj hij
  have input : RunEndpointMemory model p σ.memory := by
    refine ⟨by simpa only [sz] using capacity, ?_, ?_, ?_⟩
    · intro i hi
      have h : i < count := by simpa only [sz] using hi
      simpa only [show rankedRunAt model i = _ from reading h] using (runPairWords_at words h).1
    · intro i hi
      have h : i < count := by simpa only [sz] using hi
      simpa only [show rankedRunAt model i = _ from reading h] using (runPairWords_at words h).2.1
    · intro i hi
      have h : i < count := by simpa only [sz] using hi
      simpa only [show rankedRunAt model i = _ from reading h] using (runPairWords_at words h).2.2
  have reg : RankBuildRegisters σ model p 0 := by
    refine ⟨?_, ?_, ?_⟩
    · simpa [cumulativeRunLength] using acc
    · simpa [sz] using len
    · simpa using ptr
  obtain ⟨out, run, ranked, final, frame⟩ :=
    fillRankProgram_exec (tape := tape) (cursor := cursor)
      (rankedEndpointModel_valid start stop positive' ordered') input reg
  have final' := final.address
  rw [sz] at run frame final'
  exact ⟨out, run, ranked, frame, final'⟩

private theorem coalesceRankProgram_exec_end {w a p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w runs.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (one : σ.reg 5 = some (.word 1)) (threeFit : 3 < 2 ^ w)
    (inputFit : a + 3 * runs.length < 2 ^ w)
    (outputFit : p + 3 * runs.length < 2 ^ w)
    (disjoint : a + 3 * runs.length < p ∨ p + 3 * runs.length ≤ a)
    (entries : RunPairWords σ.memory a runs)
    (positive : ∀ r ∈ runs, r.1 < r.2) (ordered : runs.Pairwise (fun x y ↦ x.2 ≤ y.1)) :
    let merged := coalesceRuns runs
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    let scratch := BitVec.ofNat w (a + 3 * runs.length)
    ∃ out : Store w, Exec tape coalesceRankProgram σ cursor (coalesceRankSteps runs) (.normal out cursor) ∧
      RankedRunMemory model p out.memory ∧
      out.memory scratch = some (.word (BitVec.ofNat w p)) ∧
      (∀ addr, addr ≠ scratch → OutsidePositions p (3 * merged.length) addr →
        out.memory addr = σ.memory addr) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * merged.length))) := by
  let scratch := BitVec.ofNat w (a + 3 * runs.length)
  let saved := (σ.writeWord 3 scratch).writeCellWord scratch (BitVec.ofNat w p)
  have save : Exec tape saveCoalesceOutputBase σ cursor 4 (.normal saved cursor) :=
    saveCoalesceOutputBase_exec threeFit count input output
  have scratchVal : scratch.toNat = a + 3 * runs.length := coalesceAddrValue inputFit
  have savedAt : saved.memory scratch = some (.word (BitVec.ofNat w p)) := by
    simp [saved, Store.writeCellWord]
  have savedFrame (addr : BitVec w) (notScratch : addr ≠ scratch) :
      saved.memory addr = σ.memory addr := by
    simp [saved, Store.writeCellWord, notScratch]
  have entriesSaved : RunPairWords saved.memory a runs := by
    apply runPairWords_preservedOnRange entries inputFit
    intro addr _ before
    apply savedFrame
    intro eq
    rw [eq, scratchVal] at before
    omega
  obtain ⟨middle, merge, _, finishA, finishP, mergedWords, mergeFrame⟩ :=
    coalesceRunsProgram_exec (tape := tape) (cursor := cursor) (σ := saved)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using count)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using input)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using output)
      (by simpa [saved, Store.writeWord, Store.writeCellWord] using one)
      inputFit outputFit (by omega) entriesSaved
  let merged := coalesceRuns runs
  have mergedLength : merged.length ≤ runs.length := coalesceRuns_length runs
  have mergedFit : p + 3 * merged.length < 2 ^ w := by omega
  have scratchOutside : OutsidePositions p (3 * merged.length) scratch := by
    unfold OutsidePositions
    rw [scratchVal]
    omega
  have scratchMem : middle.memory scratch = some (.word (BitVec.ofNat w p)) :=
    (mergeFrame scratch scratchOutside).trans savedAt
  let loaded := middle.writeWord 3 (BitVec.ofNat w p)
  have load : Exec tape (.prim (.load .word 3 1)) middle cursor 1 (.normal loaded cursor) :=
    Exec.loadWord 3 1 finishA scratchMem
  obtain ⟨ready, setup, zero, len, base, sameMem⟩ :=
    prepareRankFromCursor_exec (tape := tape) (cursor := cursor) (σ := loaded) mergedFit threeFit
      (by simpa [loaded, Store.writeWord] using finishP) (by simp [loaded])
  have readyMem : ready.memory = middle.memory := sameMem
  obtain ⟨pos, separated, _⟩ := coalesceRuns_correct positive ordered
  obtain ⟨out, rank, encoded, rankFrame, endReg⟩ := rankRunPairWords_exec_end (tape := tape)
    (cursor := cursor)
    (show RunPairWords ready.memory p merged by rw [readyMem]; exact mergedWords) mergedFit pos
    (separated.imp (fun h ↦ h.le)) zero len base
  have final : Exec tape coalesceRankProgram σ cursor (coalesceRankSteps runs) (.normal out cursor) := by
    have steps := Exec.seqNormal save (Exec.seqNormal merge
      (Exec.seqNormal load (Exec.seqNormal setup rank)))
    have cost : 4 + (coalesceRunsSteps runs + (1 + (5 + (12 * merged.length + 1)))) =
        coalesceRankSteps runs := by change _ = coalesceRunsSteps runs + 12 * merged.length + 11; omega
    simpa only [cost, coalesceRankProgram] using steps
  have rankUnchanged (addr : BitVec w) (outside : OutsidePositions p (3 * merged.length) addr) :
      out.memory addr = ready.memory addr := by
    apply rankFrame
    intro i hi eq
    have legal : p + 3 * i + 2 < 2 ^ w := by omega
    unfold OutsidePositions at outside
    rw [eq, coalesceAddrValue legal] at outside
    omega
  refine ⟨out, final, encoded, ?_, ?_, endReg⟩
  · rw [rankUnchanged _ scratchOutside, readyMem]
    exact scratchMem
  · intro addr notScratch outside
    rw [rankUnchanged _ outside, readyMem, mergeFrame _ outside]
    exact savedFrame _ notScratch

public theorem convertRankedRowProgram_exec_end {w d base data alt table domain p q : ℕ}
    {runs : Array RankedRun} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (blocks : List RowBlock) (dest : ℕ → ℕ) (valid : RankedRunsValid runs)
    (ready : ∀ b ∈ blocks, b.Ready w domain runs dest)
    (ordered : blocks.Pairwise (fun a b ↦ a.destHi ≤ b.destLo))
    (ranked : RankedRunMemory runs base σ.memory)
    (header : RowConversionHeader d base runs.size data alt table blocks.length σ.memory)
    (descs : RowDescriptorWords σ.memory d blocks)
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (sourceCell : σ.memory 8 = some (.word (BitVec.ofNat w p)))
    (destCell : σ.memory 9 = some (.word (BitVec.ofNat w q)))
    (reserved : 26 ≤ base) (tableStart : 10 ≤ table) (tableEnd : table + domain ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + domain + 4 ≤ alt) (after : alt + domain + 2 ≤ p)
    (gap : p + 3 * rowFragmentCapacity runs blocks < q)
    (space : q + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    let merged := coalesceRuns fragments
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    ∃ (out : Store w) (k : ℕ),
      Exec tape convertRankedRowProgram σ cursor k (.normal out cursor) ∧
      RankedRunMemory model q out.memory ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, x ∈ representedOnes model ↔ ∃ r ∈ fragments, r.1 ≤ x ∧ x < r.2) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      fragments.length ≤ rowFragmentCapacity runs blocks ∧
      k ≤ 43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks ∧
      (∀ addr, OutsideRowInitialization base data alt addr →
        OutsideRowBlock base data alt domain p fragments.length addr →
        addr ≠ BitVec.ofNat w (p + 3 * fragments.length) →
        OutsidePositions q (3 * merged.length) addr → out.memory addr = σ.memory addr) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (q + 3 * merged.length))) := by
  let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
  let merged := coalesceRuns fragments
  have cap := ranked.capacity
  have inputSpace : p + 3 * rowFragmentCapacity runs blocks < 2 ^ w := by omega
  obtain ⟨mid, rowCost, converted, _, _, endReg, words, length, rowBound, rowFrame⟩ :=
    initializedRowConversionProgram_steps (tape := tape) (cursor := cursor) blocks dest valid ready
      ranked header descs tableWords outputReg reserved (by omega) tableEnd descStart descEnd apart
      after inputSpace
  change fragments.length ≤ rowFragmentCapacity runs blocks at length
  have kept (a : ℕ) (lower : 2 ≤ a) (upper : a ≤ 9) :
      mid.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
    have fit : a < 2 ^ w := by omega
    have addrVal : (BitVec.ofNat w a).toNat = a := by simp [Nat.mod_eq_of_lt fit]
    have smallAddr (i : ℕ) (bound : i ≤ 1) : BitVec.ofNat w a ≠ BitVec.ofNat w i := by
      intro eq
      have eqNat := congrArg BitVec.toNat eq
      have ifit : i < 2 ^ w := by omega
      simp only [addrVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ifit] at eqNat
      omega
    have below : a < base - 20 := by omega
    apply rowFrame
    · apply outsideRowInitialization_ofNat (by omega) (by omega) (by omega) fit <;> omega
    · refine ⟨smallAddr 0 (by decide), smallAddr 1 (by decide), ?_, ?_, ?_, ?_⟩
      · intro off write eq
        have eqNat := congrArg BitVec.toNat eq
        have slotFit : base - off < 2 ^ w := (Nat.sub_le _ _).trans_lt (by omega)
        simp only [addrVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt slotFit] at eqNat
        rcases write with h | h <;> omega
      · exact Or.inl (by rw [addrVal]; omega)
      · exact Or.inl (by rw [addrVal]; omega)
      · exact Or.inl (by rw [addrVal]; omega)
  have inputFit : p + 3 * fragments.length < 2 ^ w := by omega
  have outputFit : q + 3 * fragments.length < 2 ^ w := by omega
  obtain ⟨state, setup, countReg, srcReg, dstReg, oneReg, mem⟩ :=
    prepareRowCoalesce_exec (tape := tape) (cursor := cursor) (by omega) inputFit endReg
      ((kept 8 (by decide) (by decide)).trans sourceCell)
      ((kept 9 (by decide) (by decide)).trans destCell)
  obtain ⟨positive, sorted⟩ := rowFragments_ordered (w := w) valid ready ordered
  obtain ⟨out, rank, array, _, rankFrame, outEnd⟩ :=
    coalesceRankProgram_exec_end (tape := tape) (cursor := cursor) countReg srcReg dstReg oneReg
      (by omega) inputFit outputFit (Or.inl (by omega)) (by rw [mem]; exact words) positive sorted
  obtain ⟨mergedPositive, mergedSorted, coverage⟩ := coalesceRuns_correct positive sorted
  have mergedLen : merged.length ≤ fragments.length := coalesceRuns_length fragments
  have modelValid : RankedRunsValid (rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)) := by
    apply rankedEndpointModel_valid
    · intro i hi
      simpa only [runPairAt, List.getElem?_eq_getElem hi, Option.getD_some] using
        mergedPositive _ (List.getElem_mem hi)
    · intro i j hij hj
      have hi := hij.trans hj
      simpa only [runPairAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
        Option.getD_some] using (List.pairwise_iff_getElem.mp mergedSorted i j hi hj hij).le
  have exec : Exec tape convertRankedRowProgram σ cursor (rowCost + (8 + coalesceRankSteps fragments))
      (.normal out cursor) := Exec.seqNormal converted (Exec.seqNormal setup rank)
  refine ⟨out, _, exec, array, modelValid, mergedSorted, ?_, mergedLen.trans length, length, ?_, ?_,
    outEnd⟩
  · intro x
    exact (rankedRunPairModel_mem merged x).trans (coverage x)
  · have bound := coalesceRankSteps_le fragments
    omega
  · intro addr initOutside loopOutside scratchOutside rankOutside
    rw [rankFrame addr scratchOutside rankOutside, mem, rowFrame addr initOutside loopOutside]

public theorem transportRankedRowProgram_exec_end {X : Type*} {n w d base data alt table p q : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    {runs : Array RankedRun} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (partition : RowBlockPartition source target blocks members) (wordFit : n < 2 ^ w)
    (row : X → Bool) (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x)
    (ranked : RankedRunMemory runs base σ.memory)
    (header : RowConversionHeader d base runs.size data alt table blocks.length σ.memory)
    (descs : RowDescriptorWords σ.memory d blocks)
    (tableWords : ∀ x < n, σ.memory (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition source target x))))
    (outputReg : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (sourceCell : σ.memory 8 = some (.word (BitVec.ofNat w p)))
    (destCell : σ.memory 9 = some (.word (BitVec.ofNat w q)))
    (reserved : 26 ≤ base) (tableStart : 10 ≤ table) (tableEnd : table + n ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + n + 4 ≤ alt) (after : alt + n + 2 ≤ p)
    (gap : p + 3 * rowFragmentCapacity runs blocks < q)
    (space : q + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let dest := translateRunPosition source target
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    let merged := coalesceRuns fragments
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    ∃ (out : Store w) (k : ℕ),
      Exec tape convertRankedRowProgram σ cursor k (.normal out cursor) ∧
      RankedRunMemory model q out.memory ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, decide ((target x).val ∈ representedOnes model) = row x) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      fragments.length ≤ rowFragmentCapacity runs blocks ∧
      k ≤ 43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks ∧
      (∀ addr, OutsideRowInitialization base data alt addr →
        OutsideRowBlock base data alt n p fragments.length addr →
        addr ≠ BitVec.ofNat w (p + 3 * fragments.length) →
        OutsidePositions q (3 * merged.length) addr → out.memory addr = σ.memory addr) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (q + 3 * merged.length))) := by
  have words (x : ℕ) (hx : x < n) : translateRunPosition source target x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) =
        some (.word (BitVec.ofNat w (translateRunPosition source target x))) := by
    refine ⟨?_, tableWords x hx⟩
    simp only [translateRunPosition, dite_eq_left hx]
    exact (target (source.symm ⟨x, hx⟩)).isLt.trans wordFit
  obtain ⟨out, cost, exec, memory, validOut, canonical, coverage, length, fragLength, bound, frame,
      endReg⟩ :=
    convertRankedRowProgram_exec_end (tape := tape) (cursor := cursor)
      blocks (translateRunPosition source target) valid (partition.ready wordFit valid) partition.ordered
      ranked header descs words outputReg sourceCell destCell reserved tableStart tableEnd descStart
      descEnd apart after gap space
  refine ⟨out, cost, exec, memory, validOut, canonical, ?_, length, fragLength, bound, frame, endReg⟩
  intro x
  have same := (coverage (target x).val).trans
    (partition.fragments_iff (w := w) wordFit row valid represented x)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using same

@[expose] public def rankedRunWord (w : ℕ) (runs : Array RankedRun) (j : ℕ) : BitVec w :=
  BitVec.ofNat w ((rankedRunAt runs (j / 3)).field ⟨j % 3, Nat.mod_lt _ (by decide)⟩)

public theorem RankedRunMemory.word {w base : ℕ} {runs : Array RankedRun} {mem : Mem w}
    (h : RankedRunMemory runs base mem) {j : ℕ} (hj : j < 3 * runs.size) :
    mem (BitVec.ofNat w (base + j)) = some (.word (rankedRunWord w runs j)) := by
  have cell := h.cells (j / 3) (by omega) ⟨j % 3, Nat.mod_lt _ (by decide)⟩
  have e : base + 3 * (j / 3) + j % 3 = base + j := by omega
  simp only [e] at cell
  exact cell

public theorem RankedRunMemory.of_words {w base base' : ℕ} {runs : Array RankedRun}
    {mem mem' : Mem w} (h : RankedRunMemory runs base mem)
    (capacity : base' + 3 * runs.size < 2 ^ w)
    (words : ∀ j, j < 3 * runs.size →
      mem' (BitVec.ofNat w (base' + j)) = some (.word (rankedRunWord w runs j))) :
    RankedRunMemory runs base' mem' := by
  refine ⟨capacity, h.valuesFit, fun i hi f ↦ ?_⟩
  have cell := words (3 * i + f.val) (by have := f.isLt; omega)
  have e1 : (3 * i + f.val) / 3 = i := by have := f.isLt; omega
  have e2 : (⟨(3 * i + f.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = f :=
    Fin.ext (by have := f.isLt; simp only; omega)
  simp only [rankedRunWord, e1, e2] at cell
  rw [← Nat.add_assoc] at cell
  exact cell

public theorem moveWordsDown_spec_apart {w C src dst len : ℕ} {v : ℕ → BitVec w} {m : Mem w}
    (ctrl : C + 4 ≤ src) (apart : src + len ≤ dst) (fits : dst + len < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w len)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (vals : ∀ j, j < len → m (BitVec.ofNat w (src + j)) = some (.word (v j))) :
    MemSpec (moveWordsDown C) m fun k m' ↦
      (∀ j, j < len → m' (BitVec.ofNat w (dst + j)) = some (.word (v j))) ∧
      Keeps (C + 4) dst (dst + len) m m' ∧ Same 0 C m m' ∧ k ≤ 36 * len + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 32)
    (fun i m' ↦ i ≤ len ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + (len - i)))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + (len - i)))) ∧
      (∀ j, j < len - i → m' (BitVec.ofNat w (dst + j)) = some (.word (v j))) ∧
      Keeps (C + 4) dst (dst + (len - i)) m m' ∧ Same 0 C m m') (by omega) ?_ ?_ (N := len) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have rd : m₁ (BitVec.ofNat w (src + (len - (i + 1)) + 0)) =
        some (.word (v (len - (i + 1)))) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (Or.inl (by omega))]
      exact vals _ (by omega)
    unfold moveDownBody
    mstep derefWordCell_spec hs rd
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show src + (len - (i + 1)) + 1 = src + (len - i) by omega]
    · cell_read [show dst + (len - (i + 1)) + 1 = dst + (len - i) by omega]
    · intro j hj
      by_cases hjd : j = len - (i + 1)
      · subst hjd; cell_read
      · have := done j (by omega)
        cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f.mono le_rfl le_rfl (by omega)
    · refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      refine Same.update ?_ (by omega) (by omega)
      exact same
  · refine ⟨le_rfl, lenCell, by simpa using srcCell, by simpa using dstCell,
      fun j hj ↦ by omega, ?_, Same.refl _ _ _⟩
    simpa using Keeps.refl (C + 4) dst dst m
  · rintro k m' ⟨⟨-, -, -, -, done, f, same⟩, hk⟩
    exact ⟨fun j hj ↦ done j (by omega), by simpa using f, same, by omega⟩

@[expose] public def leg74Load (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 8) 0) (.seq (copyWordCell (C + 9) 1) (.seq (copyWordCell (C + 10) 2)
  (.seq (copyWordCell (C + 6) 3) (.seq (copyWordCell (C + 11) 4) (.seq (copyWordCell (C + 12) 5)
  (.seq (copyWordCell (C + 13) 6) (.seq (copyWordCell (C + 14) 7) (.seq (copyWordCell (C + 15) 8)
  (.seq (copyWordCell (C + 16) 9)
  (.seq (bumpCell C (C + 6) (C + 6) 2) (.seq (copyWordCell (C + 5) (C + 1))
  (.seq (copyWordCell (C + 10) (C + 2)) (moveWordsDown C)))))))))))))

@[expose] public def leg74Convert (C : ℕ) : Stmt :=
  .seq (loadRankArcControl 2 7 8) (.seq convertRankedRowProgram
    (.seq (storeRankArcControl 2 7 (C + 4)) (subCells (C + 4) (C + 4) 9)))

@[expose] public def leg74CopyOut (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 4) C) (.seq (copyWordCell 9 (C + 1))
    (.seq (copyWordCell (C + 7) (C + 2)) (moveWordsDown C)))

@[expose] public def leg74Row (C : ℕ) : Stmt :=
  .seq (leg74Load C) (.seq (leg74Convert C) (leg74CopyOut C))

public theorem leg74Load_spec {w C src d count base data table alt p q : ℕ}
    {runs : Array RankedRun} {m : Mem w}
    (ranked : RankedRunMemory runs src m)
    (srcCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w src)))
    (sizeCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w runs.size)))
    (dCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w d)))
    (countCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w count)))
    (baseCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w base)))
    (dataCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w data)))
    (tableCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w table)))
    (altCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w alt)))
    (widthCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w w)))
    (pCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w p)))
    (qCell : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w q)))
    (ctrlLow : 10 ≤ C) (ctrlBelow : C + 17 ≤ src) (rowBelow : src + 3 * runs.size ≤ base)
    (fits : base + 3 * runs.size < 2 ^ w) :
    MemSpec (leg74Load C) m fun k m' ↦
      RowConversionHeader d base runs.size data alt table count m' ∧
      m' (BitVec.ofNat w 8) = some (.word (BitVec.ofNat w p)) ∧
      m' (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w q)) ∧
      RankedRunMemory runs base m' ∧
      Keeps (C + 5) base (base + 3 * runs.size) m m' ∧ Same 10 C m m' ∧
      k ≤ 108 * runs.size + 60 := by
  have room : C + 17 < 2 ^ w := by omega
  unfold leg74Load
  mstep copyWordCell_spec dCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 2) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (moveWordsDown_spec_apart (len := 3 * runs.size) (src := src) (dst := base)
    (v := rankedRunWord w runs) (by omega) rowBelow fits
    (by cell_read [show runs.size + 2 * runs.size = 3 * runs.size by omega])
    (by cell_read) (by cell_read) ?_) ?_
  · intro j hj
    have := ranked.word hj
    cell_read
  · rintro k m' ⟨vals, f, same, hk⟩
    have rd : ∀ i, i < C → m' (BitVec.ofNat w i) = _ := fun i hi ↦
      same.read (i := i) (by omega) (Nat.zero_le _) hi
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, RankedRunMemory.of_words ranked fits vals,
      ?_, ?_, by omega⟩
    · show m' (BitVec.ofNat w 0) = _
      rw [rd 0 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 1) = _
      rw [rd 1 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 2) = _
      rw [rd 2 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 3) = _
      rw [rd 3 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 4) = _
      rw [rd 4 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 5) = _
      rw [rd 5 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 6) = _
      rw [rd 6 (by omega)]; cell_read
    · show m' (BitVec.ofNat w 7) = _
      rw [rd 7 (by omega)]; cell_read
    · rw [rd 8 (by omega)]; cell_read
    · rw [rd 9 (by omega)]; cell_read
    · refine Keeps.trans ?_ (f.mono (by omega) le_rfl le_rfl)
      repeat' refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ _
    · refine Same.trans ?_ (same.mono (Nat.zero_le _) le_rfl)
      repeat' refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ _

private theorem rowFrame_read {w n base data alt p q frag merged i : ℕ} {mem mem' : Mem w}
    (frame : ∀ addr, OutsideRowInitialization base data alt addr →
      OutsideRowBlock base data alt n p frag addr →
      addr ≠ BitVec.ofNat w (p + 3 * frag) →
      OutsidePositions q (3 * merged) addr → mem' addr = mem addr)
    (reserved : 26 ≤ base) (dataLow : base + 2 ≤ data) (apart : data + n + 4 ≤ alt)
    (after : alt + n + 2 ≤ p) (gap : p + 3 * frag < q) (qFit : q < 2 ^ w)
    (fi : i < 2 ^ w) (two : 2 ≤ i)
    (place : i < base - 20 ∨ (base ≤ i ∧ i + 2 < data) ∨ q + 3 * merged ≤ i) :
    mem' (BitVec.ofNat w i) = mem (BitVec.ofNat w i) := by
  have toNat : (BitVec.ofNat w i).toNat = i := by simp [Nat.mod_eq_of_lt fi]
  have baseFit : base < 2 ^ w := by omega
  apply frame
  · apply outsideRowInitialization_ofNat baseFit (by omega) (by omega) fi <;> omega
  · apply rowAddress_outside fi baseFit (by omega)
    · intro off h
      omega
    · omega
    · omega
    · omega
  · intro eq
    have h := congrArg BitVec.toNat eq
    rw [toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · unfold OutsidePositions
    rw [toNat]
    omega

public theorem leg74Convert_spec {X : Type*} {n w C d base data alt table p q : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    {runs : Array RankedRun} {m : Mem w}
    (partition : RowBlockPartition source target blocks members) (wordFit : n < 2 ^ w)
    (row : X → Bool) (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x)
    (ranked : RankedRunMemory runs base m)
    (header : RowConversionHeader d base runs.size data alt table blocks.length m)
    (descs : RowDescriptorWords m d blocks)
    (tableWords : ∀ x < n, m (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition source target x))))
    (sourceCell : m (BitVec.ofNat w 8) = some (.word (BitVec.ofNat w p)))
    (destCell : m (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w q)))
    (ctrlLow : 10 ≤ C) (ctrlBelow : C + 5 ≤ table) (tableEnd : table + n ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + n + 4 ≤ alt) (after : alt + n + 2 ≤ p)
    (gap : p + 3 * rowFragmentCapacity runs blocks < q)
    (space : q + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let dest := translateRunPosition source target
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    let merged := coalesceRuns fragments
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    MemSpec (leg74Convert C) m fun k m' ↦
      RankedRunMemory model q m' ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, decide ((target x).val ∈ representedOnes model) = row x) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (3 * merged.length))) ∧
      k ≤ 54 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks ∧
      Keeps (C + 5) (base - 20) (q + 3 * rowFragmentCapacity runs blocks) m m' ∧
      Same 2 C m m' ∧ Same base (data - 2) m m' := by
  dsimp only
  intro tape cursor σ hσ
  subst hσ
  have cap := ranked.capacity
  have qFit : q < 2 ^ w := by omega
  obtain ⟨s1, e1, r2, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 2 7 (by omega : 8 < 2 ^ w) sourceCell
  obtain ⟨out, k, exec, array, modelValid, sorted, coverage, mergedLen, fragLen, bound, frame,
      endReg⟩ :=
    transportRankedRowProgram_exec_end (tape := tape) (cursor := cursor) (σ := s1) partition
      wordFit row valid represented (by rw [m1]; exact ranked) (by rw [m1]; exact header)
      (by rw [m1]; exact descs) (by rw [m1]; exact tableWords) r2 (by rw [m1]; exact sourceCell)
      (by rw [m1]; exact destCell) (by omega) (by omega) tableEnd descStart descEnd apart after
      gap space
  have keepConv : ∀ i, i < 2 ^ w → 2 ≤ i → (i < base - 20 ∨ (base ≤ i ∧ i + 2 < data) ∨
      q + 3 * rowFragmentCapacity runs blocks ≤ i) →
      out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
    intro i fi two place
    rw [← m1]
    exact rowFrame_read frame (by omega) (by omega) apart after (by omega) qFit fi two
      (by omega)
  obtain ⟨s3, e3, m3, -⟩ := storeRankArcControl_exec (σ := out) (slot := C + 4) (tape := tape)
    (cursor := cursor) 2 7 (by decide) (by omega) endReg
  have m3' : s3.memory = cellUpdate out.memory (C + 4)
      (.word (BitVec.ofNat w (q + 3 * (coalesceRuns (blocks.flatMap
        (fun b ↦ b.fragments w runs (translateRunPosition source target)))).length))) := m3
  obtain ⟨s4, e4, m4⟩ := subCells_exec (σ := s3) (tape := tape) (cursor := cursor)
    (dst := C + 4) (aSlot := C + 4) (bSlot := 9) (by omega) (by omega) (by omega) qFit
    (Nat.le_add_right _ _) (by rw [m3']; exact cellUpdate_same _ _ _)
    (by rw [m3', cellUpdate_other _ _ (by omega) (by omega) (by omega),
      keepConv 9 (by omega) (by omega) (by omega)]; exact destCell)
  refine ⟨2 + (k + (2 + 7)), s4, Exec.seqNormal e1 (Exec.seqNormal exec (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4, m3']
  refine ⟨?_, modelValid, sorted, coverage, mergedLen, ?_, by omega, ?_, ?_, ?_⟩
  · refine RankedRunMemory.of_words array (by rw [rankedEndpointModel_size]; omega) ?_
    intro j hj
    rw [rankedEndpointModel_size] at hj
    have := array.word (by rw [rankedEndpointModel_size]; exact hj)
    cell_read
  · cell_read [Nat.add_sub_cancel_left]
  · intro i fi ci wi
    simp (disch := omega) only [cellUpdate_other]
    exact keepConv i fi (by omega) (by omega)
  · intro i fi li ui
    simp (disch := omega) only [cellUpdate_other]
    exact keepConv i fi (by omega) (by omega)
  · intro i fi li ui
    simp (disch := omega) only [cellUpdate_other]
    exact keepConv i fi (by omega) (by omega)

public theorem leg74CopyOut_spec {w C q dst : ℕ} {runs : Array RankedRun} {m : Mem w}
    (out : RankedRunMemory runs q m)
    (lenCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (3 * runs.size))))
    (qCell : m (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w q)))
    (dstCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w dst)))
    (ctrlLow : 10 ≤ C) (ctrlBelow : C + 8 ≤ q) (outBelow : q + 3 * runs.size ≤ dst)
    (fits : dst + 3 * runs.size < 2 ^ w) :
    MemSpec (leg74CopyOut C) m fun k m' ↦
      RankedRunMemory runs dst m' ∧ Keeps (C + 4) dst (dst + 3 * runs.size) m m' ∧
      Same 0 C m m' ∧ k ≤ 108 * runs.size + 15 := by
  unfold leg74CopyOut
  mstep copyWordCell_spec lenCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (moveWordsDown_spec_apart (len := 3 * runs.size) (src := q) (dst := dst)
    (v := rankedRunWord w runs) (by omega) outBelow fits (by cell_read) (by cell_read)
    (by cell_read) ?_) ?_
  · intro j hj
    have := out.word hj
    cell_read
  · rintro k m' ⟨vals, f, same, hk⟩
    refine ⟨RankedRunMemory.of_words out fits vals, ?_, ?_, by omega⟩
    · refine Keeps.trans ?_ f
      repeat' refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ _
    · refine Same.trans ?_ same
      repeat' refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ _

public theorem leg74CopyOut_spec_below {w C q dst : ℕ} {runs : Array RankedRun} {m : Mem w}
    (out : RankedRunMemory runs q m)
    (lenCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (3 * runs.size))))
    (qCell : m (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w q)))
    (dstCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w dst)))
    (ctrlLow : 10 ≤ C) (ctrlBelow : C + 8 ≤ dst) (outAbove : dst ≤ q) :
    MemSpec (leg74CopyOut C) m fun k m' ↦
      RankedRunMemory runs dst m' ∧ Keeps (C + 4) dst (dst + 3 * runs.size) m m' ∧
      Same 0 C m m' ∧ k ≤ 108 * runs.size + 15 := by
  have fits := out.capacity
  unfold leg74CopyOut
  mstep copyWordCell_spec lenCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (moveWordsDown_spec (len := 3 * runs.size) (src := q) (dst := dst)
    (v := rankedRunWord w runs) (by omega) outAbove (by omega) (by cell_read) (by cell_read)
    (by cell_read) ?_) ?_
  · intro j hj
    have := out.word hj
    cell_read
  · rintro k m' ⟨vals, f, same, hk⟩
    refine ⟨RankedRunMemory.of_words out (by omega) vals, ?_, ?_, by omega⟩
    · refine Keeps.trans ?_ f
      repeat' refine Keeps.update ?_ (by omega) (by omega)
      exact Keeps.refl _ _ _ _
    · refine Same.trans ?_ same
      repeat' refine Same.update ?_ (by omega) (by omega)
      exact Same.refl _ _ _

public theorem leg74Row_spec {X : Type*} {n w C src dst stageHi d base data alt table p q : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    {runs : Array RankedRun} {m : Mem w}
    (partition : RowBlockPartition source target blocks members) (wordFit : n < 2 ^ w)
    (row : X → Bool) (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x)
    (ranked : RankedRunMemory runs src m)
    (descs : RowDescriptorWords m d blocks)
    (tableWords : ∀ x < n, m (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition source target x))))
    (srcCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w src)))
    (sizeCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w runs.size)))
    (dstCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w dst)))
    (dCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w d)))
    (countCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w blocks.length)))
    (baseCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w base)))
    (dataCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w data)))
    (tableCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w table)))
    (altCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w alt)))
    (widthCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w w)))
    (pCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w p)))
    (qCell : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w q)))
    (ctrlLow : 10 ≤ C) (ctrlBelow : C + 17 ≤ src) (rowBelow : src + 3 * runs.size ≤ table)
    (tableEnd : table + n ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + n + 4 ≤ alt) (after : alt + n + 2 ≤ p)
    (gap : p + 3 * rowFragmentCapacity runs blocks < q)
    (stageEnd : q + 3 * rowFragmentCapacity runs blocks ≤ stageHi) (destAbove : stageHi ≤ dst)
    (space : dst + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let dest := translateRunPosition source target
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    let merged := coalesceRuns fragments
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    MemSpec (leg74Row C) m fun k m' ↦
      RankedRunMemory model dst m' ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, decide ((target x).val ∈ representedOnes model) = row x) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (3 * merged.length))) ∧
      k ≤ (43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks) +
        (108 * runs.size + 108 * merged.length + 86) ∧
      Keeps (C + 5) (base - 20) (dst + 3 * merged.length) m m' ∧
      Same 10 C m m' ∧ Same d (d + 4 * blocks.length) m m' ∧ Same stageHi dst m m' := by
  dsimp only
  unfold leg74Row
  refine MemSpec.bind (leg74Load_spec (count := blocks.length) ranked srcCell sizeCell dCell
    countCell baseCell dataCell tableCell altCell widthCell pCell qCell ctrlLow ctrlBelow
    (by omega) (by omega)) ?_
  rintro k₁ m₁ ⟨header1, p1, q1, ranked1, keep1, same1, cost1⟩
  have descs1 : RowDescriptorWords m₁ d blocks := rowDescriptorWords_frame descs
    (fun a lo hi ↦ keep1.read (by omega) (by omega) (Or.inr (by omega)))
  have table1 : ∀ x < n, m₁ (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition source target x))) := fun x hx ↦
    (keep1.read (by omega) (by omega) (Or.inl (by omega))).trans (tableWords x hx)
  refine MemSpec.bind (leg74Convert_spec (C := C) partition wordFit row valid represented ranked1
    header1 descs1 table1 p1 q1 ctrlLow (by omega) tableEnd descStart descEnd apart after gap
    (by omega)) ?_
  rintro k₂ m₂ ⟨array, modelValid, sorted, coverage, mergedLen, lenCell, cost2, keep2, same2,
    sameMid⟩
  have q2 : m₂ (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w q)) :=
    (same2.read (by omega) (by omega) (by omega)).trans q1
  have dst2 : m₂ (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w dst)) :=
    (keep2.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((keep1.read (by omega) (by omega) (Or.inl (by omega))).trans dstCell)
  refine MemSpec.mono (leg74CopyOut_spec array (by rw [rankedEndpointModel_size]; exact lenCell)
    q2 dst2 ctrlLow (by omega) (by rw [rankedEndpointModel_size]; omega)
    (by rw [rankedEndpointModel_size]; omega)) ?_
  rintro k₃ m₃ ⟨out, keep3, same3, cost3⟩
  rw [rankedEndpointModel_size] at keep3 cost3
  refine ⟨out, modelValid, sorted, coverage, mergedLen, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [keep3.read (by omega) le_rfl (Or.inl (by omega))]
    exact lenCell
  · exact ((keep1.mono (by omega) (by omega) (by omega)).trans
      (keep2.mono le_rfl le_rfl (by omega))).trans (keep3.mono (by omega) (by omega) le_rfl)
  · exact (same1.trans (same2.mono (by omega) le_rfl)).trans (same3.mono (Nat.zero_le _) le_rfl)
  · exact ((keep1.same (by omega) (Or.inr (by omega))).trans
      (sameMid.mono (by omega) (by omega))).trans (keep3.same (by omega) (Or.inl (by omega)))
  · exact ((keep1.same (by omega) (Or.inr (by omega))).trans
      (keep2.same (by omega) (Or.inr (by omega)))).trans (keep3.same (by omega) (Or.inl le_rfl))

public theorem leg74Row_spec_below {X : Type*} {n w C src dst d base data alt table p q : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    {runs : Array RankedRun} {m : Mem w}
    (partition : RowBlockPartition source target blocks members) (wordFit : n < 2 ^ w)
    (row : X → Bool) (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x)
    (ranked : RankedRunMemory runs src m)
    (descs : RowDescriptorWords m d blocks)
    (tableWords : ∀ x < n, m (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition source target x))))
    (srcCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w src)))
    (sizeCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w runs.size)))
    (dstCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w dst)))
    (dCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w d)))
    (countCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w blocks.length)))
    (baseCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w base)))
    (dataCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w data)))
    (tableCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w table)))
    (altCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w alt)))
    (widthCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w w)))
    (pCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w p)))
    (qCell : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w q)))
    (ctrlLow : 10 ≤ C) (ctrlBelow : C + 17 ≤ src) (rowBelow : src + 3 * runs.size ≤ table)
    (destLow : C + 17 ≤ dst) (destBelow : dst + 3 * rowFragmentCapacity runs blocks ≤ table)
    (tableEnd : table + n ≤ base - 20)
    (descStart : base + 3 * runs.size ≤ d) (descEnd : d + 4 * blocks.length ≤ data - 2)
    (apart : data + n + 4 ≤ alt) (after : alt + n + 2 ≤ p)
    (gap : p + 3 * rowFragmentCapacity runs blocks < q)
    (space : q + 3 * rowFragmentCapacity runs blocks < 2 ^ w) :
    let dest := translateRunPosition source target
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    let merged := coalesceRuns fragments
    let model := rankedEndpointModel merged.length
      (fun i ↦ (runPairAt merged i).1) (fun i ↦ (runPairAt merged i).2)
    MemSpec (leg74Row C) m fun k m' ↦
      RankedRunMemory model dst m' ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, decide ((target x).val ∈ representedOnes model) = row x) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (3 * merged.length))) ∧
      k ≤ (43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks) +
        (108 * runs.size + 108 * merged.length + 86) ∧
      Keeps (C + 5) dst (q + 3 * rowFragmentCapacity runs blocks) m m' ∧
      Same 10 C m m' ∧ Same d (d + 4 * blocks.length) m m' ∧
      Same (dst + 3 * merged.length) (base - 20) m m' := by
  dsimp only
  unfold leg74Row
  refine MemSpec.bind (leg74Load_spec (count := blocks.length) ranked srcCell sizeCell dCell
    countCell baseCell dataCell tableCell altCell widthCell pCell qCell ctrlLow ctrlBelow
    (by omega) (by omega)) ?_
  rintro k₁ m₁ ⟨header1, p1, q1, ranked1, keep1, same1, cost1⟩
  have descs1 : RowDescriptorWords m₁ d blocks := rowDescriptorWords_frame descs
    (fun a lo hi ↦ keep1.read (by omega) (by omega) (Or.inr (by omega)))
  have table1 : ∀ x < n, m₁ (BitVec.ofNat w (table + x)) =
      some (.word (BitVec.ofNat w (translateRunPosition source target x))) := fun x hx ↦
    (keep1.read (by omega) (by omega) (Or.inl (by omega))).trans (tableWords x hx)
  refine MemSpec.bind (leg74Convert_spec (C := C) partition wordFit row valid represented ranked1
    header1 descs1 table1 p1 q1 ctrlLow (by omega) tableEnd descStart descEnd apart after gap
    space) ?_
  rintro k₂ m₂ ⟨array, modelValid, sorted, coverage, mergedLen, lenCell, cost2, keep2, same2,
    sameMid⟩
  have q2 : m₂ (BitVec.ofNat w 9) = some (.word (BitVec.ofNat w q)) :=
    (same2.read (by omega) (by omega) (by omega)).trans q1
  have dst2 : m₂ (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w dst)) :=
    (keep2.read (by omega) (by omega) (Or.inl (by omega))).trans
      ((keep1.read (by omega) (by omega) (Or.inl (by omega))).trans dstCell)
  refine MemSpec.mono (leg74CopyOut_spec_below array
    (by rw [rankedEndpointModel_size]; exact lenCell) q2 dst2 ctrlLow (by omega) (by omega)) ?_
  rintro k₃ m₃ ⟨out, keep3, same3, cost3⟩
  rw [rankedEndpointModel_size] at keep3 cost3
  refine ⟨out, modelValid, sorted, coverage, mergedLen, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · rw [keep3.read (by omega) le_rfl (Or.inl (by omega))]
    exact lenCell
  · exact ((keep1.mono (by omega) (by omega) (by omega)).trans
      (keep2.mono le_rfl (by omega) le_rfl)).trans (keep3.mono (by omega) le_rfl (by omega))
  · exact (same1.trans (same2.mono (by omega) le_rfl)).trans (same3.mono (Nat.zero_le _) le_rfl)
  · exact ((keep1.same (by omega) (Or.inr (by omega))).trans
      (sameMid.mono (by omega) (by omega))).trans (keep3.same (by omega) (Or.inr (by omega)))
  · exact ((keep1.same (by omega) (Or.inl (by omega))).trans
      (keep2.same (by omega) (Or.inl le_rfl))).trans (keep3.same (by omega) (Or.inr le_rfl))

public theorem leg74_control_v1 (n : ℕ) :
    10 ≤ low74Control ∧ low74Control + 17 ≤ low74Dir ∧ low74Dir < regionBase n .rows := by
  have := low_le_seg n
  refine ⟨by decide, by decide, ?_⟩
  unfold regionBase segBase Region74.index low74Dir
  nlinarith

#print axioms rankRunPairWords_exec_end
#print axioms coalesceRankProgram_exec_end
#print axioms convertRankedRowProgram_exec_end
#print axioms transportRankedRowProgram_exec_end
#print axioms RankedRunMemory.word
#print axioms RankedRunMemory.of_words
#print axioms moveWordsDown_spec_apart
#print axioms leg74Load_spec
#print axioms rowFrame_read
#print axioms leg74Convert_spec
#print axioms leg74CopyOut_spec
#print axioms leg74CopyOut_spec_below
#print axioms leg74Row_spec
#print axioms leg74Row_spec_below
#print axioms leg74_control_v1

end BaselineAudit
