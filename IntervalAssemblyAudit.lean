module

public import IntervalRankBridgeAudit

namespace BaselineAudit

open UDG.Ram

public structure BlockMarks where
  lower : ℕ
  upper : ℕ
  bit : Bool
  marks : List ℕ

@[expose] public def BlockMarks.runs (block : BlockMarks) : List (ℕ × ℕ) :=
  reconstructBlockRuns block.bit block.lower block.upper block.marks

public structure BlockMarks.Valid (block : BlockMarks) : Prop where
  ordered : block.lower ≤ block.upper
  sorted : block.marks.Pairwise (· < ·)
  inside : ∀ x ∈ block.marks, block.lower ≤ x ∧ x < block.upper

@[expose] public def assembleBlockRuns (blocks : List BlockMarks) : List (ℕ × ℕ) :=
  blocks.flatMap BlockMarks.runs

public theorem assembleBlockRuns_ordered {blocks : List BlockMarks}
    (valid : ∀ b ∈ blocks, b.Valid)
    (ordered : blocks.Pairwise (fun a b ↦ a.upper ≤ b.lower)) :
    (∀ r ∈ assembleBlockRuns blocks, r.1 < r.2) ∧
      (assembleBlockRuns blocks).Pairwise (fun a b ↦ a.2 ≤ b.1) := by
  have localRuns (b : BlockMarks) (hb : b ∈ blocks) :=
    reconstructBlockRuns_ordered b.bit (valid b hb).ordered (valid b hb).sorted (valid b hb).inside
  constructor
  · intro r hr
    obtain ⟨b, hb, member⟩ := List.mem_flatMap.mp hr
    exact ((localRuns b hb).1 r member).2.1
  · unfold assembleBlockRuns
    apply List.pairwise_flatMap.mpr
    refine ⟨fun b hb ↦ (localRuns b hb).2, ?_⟩
    apply ordered.imp_of_mem
    intro a b ha hb ab r hr s hs
    exact (((localRuns a ha).1 r hr).2.2.trans ab).trans ((localRuns b hb).1 s hs).1

public theorem assembleBlockRuns_length (blocks : List BlockMarks) :
    (assembleBlockRuns blocks).length ≤ blocks.length + (blocks.map (·.marks.length)).sum := by
  induction blocks with
  | nil => simp [assembleBlockRuns]
  | cons b bs ih =>
    have bound := reconstructBlockRuns_length b.bit b.lower b.upper b.marks
    change b.runs.length ≤ b.marks.length + 1 at bound
    simp only [assembleBlockRuns, List.flatMap_cons, List.length_append, List.length_cons,
      List.map_cons, List.sum_cons]
    change (bs.flatMap BlockMarks.runs).length ≤ _ at ih
    omega

public theorem assembleBlockRuns_mem {blocks : List BlockMarks} {x : ℕ}
    (valid : ∀ b ∈ blocks, b.Valid) :
    (∃ r ∈ assembleBlockRuns blocks, r.1 ≤ x ∧ x < r.2) ↔
      ∃ b ∈ blocks, b.lower ≤ x ∧ x < b.upper ∧
        (if b.bit then x ∈ b.marks else x ∉ b.marks) := by
  constructor
  · rintro ⟨r, hr, covered⟩
    obtain ⟨b, hb, member⟩ := List.mem_flatMap.mp hr
    exact ⟨b, hb, (reconstructBlockRuns_mem b.bit (valid b hb).sorted (valid b hb).inside).mp
      ⟨r, member, covered⟩⟩
  · rintro ⟨b, hb, properties⟩
    obtain ⟨r, hr, covers⟩ :=
      (reconstructBlockRuns_mem b.bit (valid b hb).sorted (valid b hb).inside).mpr properties
    exact ⟨r, List.mem_flatMap_of_mem hb hr, covers⟩

public theorem runPairWords_append {w p : ℕ} {left right : List (ℕ × ℕ)}
    {mem : BitVec w → Option (Value w)}
    (hl : RunPairWords mem p left) (hr : RunPairWords mem (p + 3 * left.length) right) :
    RunPairWords mem p (left ++ right) := by
  induction left generalizing p with
  | nil => simpa using hr
  | cons r rs ih =>
    obtain ⟨lf, hf, lw, hw, tail⟩ := hl
    refine ⟨lf, hf, lw, hw, ih tail ?_⟩
    have same : p + 3 * (r :: rs).length = p + 3 + 3 * rs.length := by
      simp only [List.length_cons, Nat.mul_succ]
      omega
    simpa only [same] using hr

public theorem runPairWords_assemble {w p : ℕ} {blocks : List BlockMarks}
    {mem : BitVec w → Option (Value w)}
    (written : ∀ (i : ℕ) (h : i < blocks.length),
      RunPairWords mem (p + 3 * (assembleBlockRuns (blocks.take i)).length) blocks[i].runs) :
    RunPairWords mem p (assembleBlockRuns blocks) := by
  induction blocks generalizing p with
  | nil => trivial
  | cons b bs ih =>
    have head : RunPairWords mem p b.runs := written 0 (by simp)
    have tail : RunPairWords mem (p + 3 * b.runs.length) (assembleBlockRuns bs) := by
      apply ih
      intro i hi
      have entry := written (i + 1) (by simpa using hi)
      change RunPairWords mem (p + 3 * (assembleBlockRuns ((b :: bs).take (i + 1))).length)
        bs[i].runs at entry
      simpa [List.take_succ_cons, assembleBlockRuns, List.flatMap_cons, List.length_append,
        Nat.mul_add, Nat.add_assoc] using entry
    exact runPairWords_append head tail

#print axioms assembleBlockRuns_ordered
#print axioms assembleBlockRuns_length
#print axioms assembleBlockRuns_mem
#print axioms runPairWords_assemble

@[expose] public def coalesceFrom (run : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [run]
  | next :: rest =>
    if run.2 = next.1 then coalesceFrom (run.1, next.2) rest
    else run :: coalesceFrom next rest

@[expose] public def coalesceRuns : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | run :: rest => coalesceFrom run rest

private theorem coalesceFrom_length (run : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    (coalesceFrom run rest).length ≤ rest.length + 1 := by
  induction rest generalizing run with
  | nil => simp [coalesceFrom]
  | cons next rest ih =>
    rw [coalesceFrom]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · simpa only [List.length_cons, Nat.add_le_add_iff_right] using ih next

public theorem coalesceRuns_length (runs : List (ℕ × ℕ)) :
    (coalesceRuns runs).length ≤ runs.length := by
  cases runs
  · rfl
  · exact coalesceFrom_length _ _

private theorem coalesceFrom_correct {run : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (positive : ∀ r ∈ run :: rest, r.1 < r.2)
    (ordered : (run :: rest).Pairwise (fun a b ↦ a.2 ≤ b.1)) :
    (∀ r ∈ coalesceFrom run rest, run.1 ≤ r.1 ∧ r.1 < r.2) ∧
      (coalesceFrom run rest).Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, (∃ r ∈ coalesceFrom run rest, r.1 ≤ x ∧ x < r.2) ↔
        ∃ r ∈ run :: rest, r.1 ≤ x ∧ x < r.2) := by
  induction rest generalizing run with
  | nil => simpa [coalesceFrom] using positive run (by simp)
  | cons next rest ih =>
    obtain ⟨separated, tailOrdered⟩ := List.pairwise_cons.mp ordered
    have runPos := positive run (by simp)
    have nextPos := positive next (by simp)
    have nextLower := separated next (by simp)
    by_cases adj : run.2 = next.1
    · let merged : ℕ × ℕ := (run.1, next.2)
      obtain ⟨bounds, strict, same⟩ := ih (run := merged) (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact runPos.trans (adj ▸ nextPos)
        · exact positive r (by simp [hr])) (by
        apply List.pairwise_cons.mpr
        exact ⟨(List.pairwise_cons.mp tailOrdered).1, (List.pairwise_cons.mp tailOrdered).2⟩)
      have step : coalesceFrom run (next :: rest) = coalesceFrom merged rest := by
        simp [coalesceFrom, merged, adj]
      refine ⟨by simpa only [step] using bounds, by simpa only [step] using strict, ?_⟩
      intro x
      rw [step, same]
      constructor
      · rintro ⟨r, hr, covers⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · change run.1 ≤ x ∧ x < next.2 at covers
          by_cases before : x < run.2
          · exact ⟨run, by simp, covers.1, before⟩
          · exact ⟨next, by simp, by omega, covers.2⟩
        · exact ⟨r, by simp [hr], covers⟩
      · rintro ⟨r, hr, covers⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨merged, by simp, covers.1, by dsimp [merged]; omega⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨merged, by simp, by dsimp [merged]; omega, covers.2⟩
        · exact ⟨r, by simp [hr], covers⟩
    · have gap := lt_of_le_of_ne nextLower adj
      obtain ⟨bounds, strict, same⟩ :=
        ih (run := next) (fun r hr ↦ positive r (List.mem_cons_of_mem _ hr)) tailOrdered
      have step : coalesceFrom run (next :: rest) = run :: coalesceFrom next rest := by
        simp [coalesceFrom, adj]
      rw [step]
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun r hr ↦ gap.trans_le (bounds r hr).1, strict⟩, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨le_rfl, runPos⟩
        · exact ⟨runPos.le.trans (nextLower.trans (bounds r hr).1), (bounds r hr).2⟩
      · intro x
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left] at same ⊢
        rw [same x]

public theorem coalesceRuns_correct {runs : List (ℕ × ℕ)}
    (positive : ∀ r ∈ runs, r.1 < r.2)
    (ordered : runs.Pairwise (fun a b ↦ a.2 ≤ b.1)) :
    (∀ r ∈ coalesceRuns runs, r.1 < r.2) ∧
      (coalesceRuns runs).Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, (∃ r ∈ coalesceRuns runs, r.1 ≤ x ∧ x < r.2) ↔
        ∃ r ∈ runs, r.1 ≤ x ∧ x < r.2) := by
  cases runs with
  | nil => simp [coalesceRuns]
  | cons run rest =>
    obtain ⟨bounds, strict, same⟩ := coalesceFrom_correct positive ordered
    exact ⟨fun r hr ↦ (bounds r hr).2, strict, same⟩

#print axioms coalesceRuns_length
#print axioms coalesceRuns_correct

end BaselineAudit
