module

public import IntervalRowEntryAudit
import all IntervalRowEntryAudit
public import IntervalCoalesceRamAudit
import all IntervalRowRamAudit
import all IntervalCoalesceRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareRowCoalesce : Stmt :=
  .seq (loadRowWord 1 8) (.seq (.prim (.wordConst 4 3))
    (.seq (.prim (.wordBinary .sub 0 2 1)) (.seq (.prim (.wordBinary .div 0 0 4))
      (.seq (loadRowWord 2 9) (.prim (.wordConst 5 1))))))

private theorem prepareRowCoalesce_exec {w p q count : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (nineFit : 9 < 2 ^ w) (fit : p + 3 * count < 2 ^ w)
    (endReg : σ.reg 2 = some (.word (BitVec.ofNat w (p + 3 * count))))
    (sourceCell : σ.memory 8 = some (.word (BitVec.ofNat w p)))
    (destCell : σ.memory 9 = some (.word (BitVec.ofNat w q))) :
    ∃ out : Store w, Exec tape prepareRowCoalesce σ cursor 8 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w p)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w q)) ∧
      out.reg 5 = some (.word 1) ∧ out.memory = σ.memory := by
  let s := (σ.writeWord 7 (BitVec.ofNat w 8)).writeWord 1 (BitVec.ofNat w p)
  let t := s.writeWord 4 (BitVec.ofNat w 3)
  let u := t.writeWord 0 (BitVec.ofNat w (3 * count))
  let v := u.writeWord 0 (BitVec.ofNat w count)
  let a := (v.writeWord 7 (BitVec.ofNat w 9)).writeWord 2 (BitVec.ofNat w q)
  let out := a.writeWord 5 1
  have threeFit : 3 < 2 ^ w := by omega
  have h₁ : Exec tape (loadRowWord 1 8) σ cursor 2 (.normal s cursor) :=
    loadRowWord_exec 1 (by omega) sourceCell
  have h₂ : Exec tape (.prim (.wordConst 4 3)) s cursor 1 (.normal t cursor) :=
    Exec.wordConst 4 threeFit
  have h₃ : Exec tape (.prim (.wordBinary .sub 0 2 1)) t cursor 1 (.normal u cursor) := by
    apply Exec.wordBinary .sub 0 2 1 (a := BitVec.ofNat w (p + 3 * count)) (b := BitVec.ofNat w p)
    · simpa [t, s, Store.writeWord] using endReg
    · simp [t, s, Store.writeWord]
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (p + 3 * count) p (by omega) (by omega)
  have division : evalWordBinary .div (.word (BitVec.ofNat w (3 * count)))
      (.word (BitVec.ofNat w 3)) = some (.word (BitVec.ofNat w count)) := by
    have nz : BitVec.ofNat w 3 ≠ 0 := by
      intro h
      simpa [Nat.mod_eq_of_lt threeFit] using congrArg BitVec.toNat h
    have mulFit : 3 * count < 2 ^ w := by omega
    have countFit : count < 2 ^ w := by omega
    simp only [evalWordBinary, nz, ite_false, Option.some.injEq, Value.word.injEq]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat w (3 * count) / BitVec.ofNat w 3).toNat = (BitVec.ofNat w count).toNat
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mulFit,
      Nat.mod_eq_of_lt threeFit, Nat.mod_eq_of_lt countFit]
    exact Nat.mul_div_cancel_left count (by decide : 0 < (3 : ℕ))
  have h₄ : Exec tape (.prim (.wordBinary .div 0 0 4)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .div 0 0 4 (by simp [u]) (by simp [u, t, Store.writeWord]) division
  have h₅ : Exec tape (loadRowWord 2 9) v cursor 2 (.normal a cursor) :=
    loadRowWord_exec 2 nineFit destCell
  have h₆ : Exec tape (.prim (.wordConst 5 1)) a cursor 1 (.normal out cursor) :=
    Exec.wordConst 5 (by omega)
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄
    (Exec.seqNormal h₅ h₆)))), ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, a, v, u, t, s, Store.writeWord]

public theorem rowFragments_ordered {w domain : ℕ} {runs : Array RankedRun}
    {blocks : List RowBlock} {dest : ℕ → ℕ} (valid : RankedRunsValid runs)
    (ready : ∀ b ∈ blocks, b.Ready w domain runs dest)
    (ordered : blocks.Pairwise (fun a b ↦ a.destHi ≤ b.destLo)) :
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs dest)
    (∀ r ∈ fragments, r.1 < r.2) ∧ fragments.Pairwise (fun a b ↦ a.2 ≤ b.1) := by
  have localRuns (b : RowBlock) (hb : b ∈ blocks) :
      (∀ r ∈ b.fragments w runs dest, b.destLo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ b.destHi) ∧
      (b.fragments w runs dest).Pairwise (fun a b ↦ a.2 ≤ b.1) := by
    have h := ready b hb
    let xs := (b.minority runs).map dest
    have inside (x : ℕ) (hx : x ∈ xs) : b.destLo ≤ x ∧ x < b.destHi := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have mem := (mem_enumerateBlockBit_iff runs valid _ h.sourceOrdered j).mp hj
      have bounds := Finset.mem_Ico.mp (Finset.mem_filter.mp mem).1
      exact h.inside j bounds.1 bounds.2
    obtain ⟨perm, strict⟩ := radixSortPositions_correct w
      (fun x hx ↦ (inside x hx).2.trans h.destFit) h.distinct
    exact reconstructBlockRuns_ordered _ h.destOrdered strict (fun x hx ↦ inside x (perm.mem_iff.mp hx))
  constructor
  · intro r hr
    obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hr
    exact ((localRuns b hb).1 r hm).2.1
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun b hb ↦ (localRuns b hb).2, ?_⟩
    apply ordered.imp_of_mem
    intro a b ha hb endpoint r hr s hs
    exact (((localRuns a ha).1 r hr).2.2.trans endpoint).trans ((localRuns b hb).1 s hs).1

@[expose] public def convertRankedRowProgram : Stmt :=
  .seq initializedRowConversionProgram (.seq prepareRowCoalesce coalesceRankProgram)

public theorem convertRankedRowProgram_steps {w d base data alt table domain p q : ℕ}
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
      Steps (machineStep convertRankedRowProgram.toProgram) tape (σ.at 0) cursor k
        (out.at convertRankedRowProgram.size) cursor ∧
      RankedRunMemory model q out.memory ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, x ∈ representedOnes model ↔ ∃ r ∈ fragments, r.1 ≤ x ∧ x < r.2) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      k ≤ 43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks ∧
      (∀ addr, OutsideRowInitialization base data alt addr →
        OutsideRowBlock base data alt domain p fragments.length addr →
        addr ≠ BitVec.ofNat w (p + 3 * fragments.length) →
        OutsidePositions q (3 * merged.length) addr → out.memory addr = σ.memory addr) := by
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
  obtain ⟨out, rank, array, _, rankFrame⟩ :=
    coalesceRankProgram_exec (tape := tape) (cursor := cursor) countReg srcReg dstReg oneReg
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
  refine ⟨out, _, exec, ?_, array, modelValid, mergedSorted, ?_, mergedLen.trans length, ?_, ?_⟩
  · simpa [Reaches] using exec.compile_correct convertRankedRowProgram.toProgram 0
      convertRankedRowProgram.contains_toProgram
  · intro x
    exact (rankedRunPairModel_mem merged x).trans (coverage x)
  · have bound := coalesceRankSteps_le fragments
    omega
  · intro addr initOutside loopOutside scratchOutside rankOutside
    rw [rankFrame addr scratchOutside rankOutside, mem, rowFrame addr initOutside loopOutside]

#print axioms rowFragments_ordered
#print axioms convertRankedRowProgram_steps

end BaselineAudit
