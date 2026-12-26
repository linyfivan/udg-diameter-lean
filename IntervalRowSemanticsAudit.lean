module

public import IntervalRowRankAudit
public import IntervalTransportAudit

namespace BaselineAudit

open UDG.Ram

public structure RowBlockPartition {X : Type*} {n : ℕ} (source target : X ≃ Fin n)
    (blocks : List RowBlock) (members : RowBlock → Finset X) : Prop where
  sourceOrder : ∀ b ∈ blocks, b.sourceLo ≤ b.sourceHi
  sourceEnd : ∀ b ∈ blocks, b.sourceHi ≤ n
  targetOrder : ∀ b ∈ blocks, b.destLo ≤ b.destHi
  targetEnd : ∀ b ∈ blocks, b.destHi ≤ n
  sourceBlock : ∀ b ∈ blocks, ∀ x, x ∈ members b ↔
    b.sourceLo ≤ (source x).val ∧ (source x).val < b.sourceHi
  targetBlock : ∀ b ∈ blocks, ∀ x, x ∈ members b ↔
    b.destLo ≤ (target x).val ∧ (target x).val < b.destHi
  ordered : blocks.Pairwise (fun a b ↦ a.destHi ≤ b.destLo)
  covers : ∀ x, ∃ b ∈ blocks, x ∈ members b

private theorem translateRunPosition_injOn {X : Type*} {n a b : ℕ} (source target : X ≃ Fin n)
    (ha : a < n) (hb : b < n)
    (eq : translateRunPosition source target a = translateRunPosition source target b) : a = b := by
  have same : target (source.symm ⟨a, ha⟩) = target (source.symm ⟨b, hb⟩) := by
    apply Fin.ext
    simpa only [translateRunPosition, dite_eq_left ha, dite_eq_left hb] using eq
  exact congrArg Fin.val (source.symm.injective (target.injective same))

public theorem RowBlockPartition.ready {X : Type*} {n w : ℕ} {source target : X ≃ Fin n}
    {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members) (wordFit : n < 2 ^ w)
    {runs : Array RankedRun} (valid : RankedRunsValid runs) :
    ∀ b ∈ blocks, b.Ready w n runs (translateRunPosition source target) := by
  intro b hb
  have ordered := partition.sourceOrder b hb
  have upper := partition.sourceEnd b hb
  have sourceFit (j : ℕ) (hj : j ∈ b.minority runs) : j < n := by
    have inBlock := (mem_enumerateBlockBit_iff runs valid _ ordered j).mp hj
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp inBlock).1).2.trans_le upper
  refine ⟨ordered, upper, partition.targetOrder b hb, (partition.targetEnd b hb).trans_lt wordFit, ?_, ?_⟩
  · intro j lower higher
    have jFit := higher.trans_le upper
    let x := source.symm ⟨j, jFit⟩
    have sourcePos : (source x).val = j := by simp [x]
    have belongs := (partition.sourceBlock b hb x).2 (by simpa only [sourcePos] using And.intro lower higher)
    simpa only [← sourcePos, translateRunPosition_source] using (partition.targetBlock b hb x).1 belongs
  · apply List.Nodup.map_on _ (enumerateBlockBit_nodup runs valid _ ordered)
    intro a ha c hc eq
    exact translateRunPosition_injOn source target (sourceFit a ha) (sourceFit c hc) eq

public theorem RowBlockPartition.fragments_iff {X : Type*} {n w : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members) (wordFit : n < 2 ^ w)
    (row : X → Bool) {runs : Array RankedRun} (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x) (x : X) :
    let fragments := blocks.flatMap (fun b ↦ b.fragments w runs (translateRunPosition source target))
    (∃ r ∈ fragments, r.1 ≤ (target x).val ∧ (target x).val < r.2) ↔ row x = true := by
  have blockCoverage (b : RowBlock) (hb : b ∈ blocks) :
      (∃ r ∈ b.fragments w runs (translateRunPosition source target),
        r.1 ≤ (target x).val ∧ (target x).val < r.2) ↔ x ∈ members b ∧ row x = true :=
    (transportMinority_sorted source target (members b) row runs valid (partition.sourceOrder b hb)
      (partition.sourceEnd b hb) wordFit.le (partition.sourceBlock b hb) (partition.targetBlock b hb)
      (fun x _ ↦ represented x)).2.2.2 x
  constructor
  · rintro ⟨r, hr, bounds⟩
    obtain ⟨b, hb, member⟩ := List.mem_flatMap.mp hr
    exact ((blockCoverage b hb).mp ⟨r, member, bounds⟩).2
  · intro value
    obtain ⟨b, hb, hx⟩ := partition.covers x
    obtain ⟨r, member, bounds⟩ := (blockCoverage b hb).mpr ⟨hx, value⟩
    exact ⟨r, List.mem_flatMap.mpr ⟨b, hb, member⟩, bounds⟩

public theorem RowBlockPartition.capacity_eq {X : Type*} {n : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members)
    (row : X → Bool) {runs : Array RankedRun} (valid : RankedRunsValid runs)
    (represented : ∀ x, decide ((source x).val ∈ representedOnes runs) = row x) :
    rowFragmentCapacity runs blocks = blocks.length +
      (blocks.map fun b ↦ (blockExceptions (members b) row (blockMajority (members b) row)).card).sum := by
  have same (b : RowBlock) (hb : b ∈ blocks) :
      (b.minority runs).length = (blockExceptions (members b) row (blockMajority (members b) row)).card :=
    (sourceMinority_charge source (members b) row runs valid (partition.sourceOrder b hb)
      (partition.sourceEnd b hb) (partition.sourceBlock b hb) (fun x _ ↦ represented x)).2
  unfold rowFragmentCapacity
  rw [List.map_congr_left (fun b hb ↦ congrArg (· + 1) (same b hb))]
  let exceptions (b : RowBlock) := (blockExceptions (members b) row (blockMajority (members b) row)).card
  have sum (bs : List RowBlock) :
      (bs.map fun b ↦ exceptions b + 1).sum = bs.length + (bs.map exceptions).sum := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact sum blocks

public theorem transportRankedRowProgram_steps {X : Type*} {n w d base data alt table p q : ℕ}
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
      Steps (machineStep convertRankedRowProgram.toProgram) tape (σ.at 0) cursor k
        (out.at convertRankedRowProgram.size) cursor ∧
      RankedRunMemory model q out.memory ∧ RankedRunsValid model ∧
      merged.Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, decide ((target x).val ∈ representedOnes model) = row x) ∧
      merged.length ≤ rowFragmentCapacity runs blocks ∧
      k ≤ 43 + rowLoopSteps w runs blocks + 29 * rowFragmentCapacity runs blocks ∧
      (∀ addr, OutsideRowInitialization base data alt addr →
        OutsideRowBlock base data alt n p fragments.length addr →
        addr ≠ BitVec.ofNat w (p + 3 * fragments.length) →
        OutsidePositions q (3 * merged.length) addr → out.memory addr = σ.memory addr) := by
  have words (x : ℕ) (hx : x < n) : translateRunPosition source target x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) =
        some (.word (BitVec.ofNat w (translateRunPosition source target x))) := by
    refine ⟨?_, tableWords x hx⟩
    simp only [translateRunPosition, dite_eq_left hx]
    exact (target (source.symm ⟨x, hx⟩)).isLt.trans wordFit
  obtain ⟨out, cost, exec, compiled, memory, validOut, canonical, coverage, length, bound, frame⟩ :=
    convertRankedRowProgram_steps (tape := tape) (cursor := cursor)
      blocks (translateRunPosition source target) valid (partition.ready wordFit valid) partition.ordered
      ranked header descs words outputReg sourceCell destCell reserved tableStart tableEnd descStart
      descEnd apart after gap space
  refine ⟨out, cost, exec, compiled, memory, validOut, canonical, ?_, length, bound, frame⟩
  intro x
  have same := (coverage (target x).val).trans (partition.fragments_iff (w := w) wordFit row valid represented x)
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using same

#print axioms RowBlockPartition.ready
#print axioms RowBlockPartition.fragments_iff
#print axioms RowBlockPartition.capacity_eq
#print axioms transportRankedRowProgram_steps

end BaselineAudit
