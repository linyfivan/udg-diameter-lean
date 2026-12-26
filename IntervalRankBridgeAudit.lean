module

public import IntervalReconstructRamAudit
public import IntervalRankBuildAudit
public import IntervalSelectAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def runPairAt (runs : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ :=
  runs[i]?.getD (0, 0)

private theorem runPairAt_eq {runs : List (ℕ × ℕ)} {i : ℕ} (h : i < runs.length) :
    runPairAt runs i = runs[i] := by simp [runPairAt, List.getElem?_eq_getElem h]

public theorem runPairWords_at {w p : ℕ} {runs : List (ℕ × ℕ)}
    {mem : BitVec w → Option (Value w)} (words : RunPairWords mem p runs)
    {i : ℕ} (h : i < runs.length) :
    (runPairAt runs i).2 < 2 ^ w ∧
    mem (BitVec.ofNat w (p + 3 * i)) = some (.word (BitVec.ofNat w (runPairAt runs i).1)) ∧
    mem (BitVec.ofNat w (p + 3 * i + 1)) = some (.word (BitVec.ofNat w (runPairAt runs i).2)) := by
  induction runs generalizing p i with
  | nil => simp at h
  | cons r rs ih =>
    obtain ⟨loFit, hiFit, start, stop, tail⟩ := words
    cases i with
    | zero => exact ⟨hiFit, start, stop⟩
    | succ j =>
      have next := ih tail (Nat.lt_of_succ_lt_succ h)
      have address : p + 3 * (j + 1) = p + 3 + 3 * j := by rw [Nat.mul_succ]; omega
      simpa only [runPairAt, List.getElem?_cons_succ, address] using next

public theorem rankRunPairWords_exec {w p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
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
      preservesNonCumulative p runs.length σ.memory out.memory := by
  apply fillRankProgram_from_endpoints_exec _ _ capacity
  · intro i hi
    rw [runPairAt_eq hi]
    exact positive _ (List.getElem_mem hi)
  · intro i j hij hj
    have hi := hij.trans hj
    rw [runPairAt_eq hi, runPairAt_eq hj]
    exact List.pairwise_iff_getElem.mp ordered i j hi hj hij
  · exact fun _ hi ↦ (runPairWords_at words hi).1
  · exact fun _ hi ↦ (runPairWords_at words hi).2.1
  · exact fun _ hi ↦ (runPairWords_at words hi).2.2
  · exact acc
  · exact len
  · exact ptr

public theorem rankRunPairWords_steps {w p : ℕ} {runs : List (ℕ × ℕ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (words : RunPairWords σ.memory p runs) (capacity : p + 3 * runs.length < 2 ^ w)
    (positive : ∀ r ∈ runs, r.1 < r.2)
    (ordered : runs.Pairwise (fun a b ↦ a.2 ≤ b.1))
    (acc : σ.reg 0 = some (.word 0))
    (len : σ.reg 1 = some (.word (BitVec.ofNat w runs.length)))
    (ptr : σ.reg 2 = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w,
      Steps (machineStep fillRankProgram.toProgram) tape (σ.at 0) cursor (12 * runs.length + 1)
        (out.at fillRankProgram.size) cursor ∧
      RankedRunMemory (rankedEndpointModel runs.length
        (fun i ↦ (runPairAt runs i).1) (fun i ↦ (runPairAt runs i).2)) p out.memory ∧
      preservesNonCumulative p runs.length σ.memory out.memory := by
  obtain ⟨out, exec, encoded, frame⟩ :=
    rankRunPairWords_exec words capacity positive ordered acc len ptr
  refine ⟨out, ?_, encoded, frame⟩
  simpa [Reaches] using exec.compile_correct fillRankProgram.toProgram 0
    fillRankProgram.contains_toProgram

public theorem rankedRunPairModel_mem (runs : List (ℕ × ℕ)) (x : ℕ) :
    x ∈ representedOnes (rankedEndpointModel runs.length
      (fun i ↦ (runPairAt runs i).1) (fun i ↦ (runPairAt runs i).2)) ↔
      ∃ r ∈ runs, r.1 ≤ x ∧ x < r.2 := by
  simp only [representedOnes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico,
    rankedEndpointModel_size]
  constructor
  · rintro ⟨i, hi, lo, up⟩
    simp [rankedEndpointModel, rankedRunAt, hi, runPairAt_eq hi] at lo up
    exact ⟨runs[i], List.getElem_mem hi, lo, up⟩
  · rintro ⟨r, mem, lo, up⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    refine ⟨i, hi, ?_, ?_⟩
    · simpa [rankedEndpointModel, rankedRunAt, hi, runPairAt_eq hi] using lo
    · simpa [rankedEndpointModel, rankedRunAt, hi, runPairAt_eq hi] using up

#print axioms runPairWords_at
#print axioms rankRunPairWords_steps
#print axioms rankedRunPairModel_mem

end BaselineAudit
