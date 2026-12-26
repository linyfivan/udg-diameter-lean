module

public import GlobalRestrictionAudit

namespace BaselineAudit

@[expose] public def emitInterval (lo hi : ℕ) (tail : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if lo < hi then (lo, hi) :: tail else tail

@[expose] public def reconstructBlockRuns (bit : Bool) (lo hi : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => if bit then [] else emitInterval lo hi []
  | x :: xs =>
    let tail := reconstructBlockRuns bit (x + 1) hi xs
    if bit then (x, x + 1) :: tail else emitInterval lo x tail

private theorem mem_emitInterval {lo hi : ℕ} {tail : List (ℕ × ℕ)} {p : ℕ} :
    (∃ r ∈ emitInterval lo hi tail, r.1 ≤ p ∧ p < r.2) ↔
      (lo ≤ p ∧ p < hi) ∨ ∃ r ∈ tail, r.1 ≤ p ∧ p < r.2 := by
  unfold emitInterval
  split
  · simp
  · rename_i empty
    simp [show ¬ (lo ≤ p ∧ p < hi) by omega]

public theorem reconstructBlockRuns_length (bit : Bool) (lo hi : ℕ) (marks : List ℕ) :
    (reconstructBlockRuns bit lo hi marks).length ≤ marks.length + 1 := by
  induction marks generalizing lo with
  | nil =>
    cases bit
    · simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false, emitInterval,
        List.length_nil]
      split <;> simp
    · simp [reconstructBlockRuns]
  | cons x xs ih =>
    have bound := ih (x + 1)
    cases bit <;> simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false,
      ite_true, List.length_cons] at *
    · unfold emitInterval
      split
      · simp only [List.length_cons]
        omega
      · omega
    · omega

public theorem reconstructBlockRuns_ordered (bit : Bool) {lo hi : ℕ} {marks : List ℕ}
    (ordered : lo ≤ hi) (sorted : marks.Pairwise (· < ·))
    (inside : ∀ x ∈ marks, lo ≤ x ∧ x < hi) :
    (∀ r ∈ reconstructBlockRuns bit lo hi marks, lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi) ∧
    (reconstructBlockRuns bit lo hi marks).Pairwise (fun a b ↦ a.2 ≤ b.1) := by
  induction marks generalizing lo with
  | nil =>
    cases bit <;> simp [reconstructBlockRuns, emitInterval]
    split <;> simp_all
  | cons x xs ih =>
    obtain ⟨headLo, headHi⟩ := inside x (by simp)
    obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp sorted
    have tailInside (y : ℕ) (hy : y ∈ xs) : x + 1 ≤ y ∧ y < hi :=
      ⟨headOrder y hy, (inside y (List.mem_cons_of_mem x hy)).2⟩
    obtain ⟨tailBounds, tailSorted⟩ := ih (by omega) tailOrder tailInside
    have bounds : ∀ r ∈ reconstructBlockRuns bit (x + 1) hi xs,
        lo ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ hi := by
      intro r hr
      obtain ⟨lower, positive, upper⟩ := tailBounds r hr
      exact ⟨by omega, positive, upper⟩
    cases bit
    · simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false, emitInterval] at *
      split
      · rename_i positive
        refine ⟨?_, List.pairwise_cons.mpr ⟨?_, tailSorted⟩⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | tail
          · exact ⟨le_rfl, positive, headHi.le⟩
          · exact bounds r tail
        · intro r hr
          exact (Nat.le_succ x).trans (tailBounds r hr).1
      · exact ⟨bounds, tailSorted⟩
    · simp only [reconstructBlockRuns, ite_true] at *
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun r hr ↦ (tailBounds r hr).1, tailSorted⟩⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl | tail
      · exact ⟨headLo, Nat.lt_succ_self x, headHi⟩
      · exact bounds r tail

public theorem reconstructBlockRuns_mem (bit : Bool) {lo hi p : ℕ} {marks : List ℕ}
    (sorted : marks.Pairwise (· < ·)) (inside : ∀ x ∈ marks, lo ≤ x ∧ x < hi) :
    (∃ r ∈ reconstructBlockRuns bit lo hi marks, r.1 ≤ p ∧ p < r.2) ↔
      lo ≤ p ∧ p < hi ∧ (if bit then p ∈ marks else p ∉ marks) := by
  induction marks generalizing lo with
  | nil =>
    cases bit
    · simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false, mem_emitInterval]
      simp
    · simp [reconstructBlockRuns]
  | cons x xs ih =>
    obtain ⟨headLo, headHi⟩ := inside x (by simp)
    obtain ⟨headOrder, tailOrder⟩ := List.pairwise_cons.mp sorted
    have tailInside (y : ℕ) (hy : y ∈ xs) : x + 1 ≤ y ∧ y < hi :=
      ⟨headOrder y hy, (inside y (List.mem_cons_of_mem x hy)).2⟩
    cases bit
    · simp only [reconstructBlockRuns, Bool.false_eq_true, ite_false, mem_emitInterval,
        List.mem_cons, not_or]
      rw [ih tailOrder tailInside]
      simp only [Bool.false_eq_true, ite_false]
      by_cases h : p ∈ xs
      · have greater := headOrder p h
        simp [h, show ¬ p < x by omega]
      · simp only [h, not_false_eq_true, and_true]
        omega
    · simp only [reconstructBlockRuns, ite_true]
      rw [show (∃ r ∈ (x, x + 1) :: reconstructBlockRuns true (x + 1) hi xs, r.1 ≤ p ∧ p < r.2) ↔
          (x ≤ p ∧ p < x + 1) ∨
            (∃ r ∈ reconstructBlockRuns true (x + 1) hi xs, r.1 ≤ p ∧ p < r.2) by simp]
      rw [ih tailOrder tailInside]
      simp only [ite_true, List.mem_cons]
      by_cases h : p ∈ xs
      · have greater := headOrder p h
        have pHi := (tailInside p h).2
        simp only [h, or_true, and_true]
        omega
      · simp only [h, or_false, and_false]
        omega

public theorem reconstructBlockRuns_permuted {X : Type*} {n lo hi : ℕ} {marks : List ℕ}
    (block : Finset X) (row : X → Bool) (bit : Bool) (order : X ≃ Fin n)
    (sorted : marks.Pairwise (· < ·)) (inside : ∀ p ∈ marks, lo ≤ p ∧ p < hi)
    (blockBounds : ∀ x ∈ block, lo ≤ (order x).val ∧ (order x).val < hi)
    (marksExact : ∀ x ∈ block, (order x).val ∈ marks ↔
      order x ∈ (blockExceptions block row (!bit)).map order.toEmbedding)
    {x : X} (hx : x ∈ block) :
    (∃ r ∈ reconstructBlockRuns bit lo hi marks,
        r.1 ≤ (order x).val ∧ (order x).val < r.2) ↔ row x = true := by
  obtain ⟨lower, upper⟩ := blockBounds x hx
  rw [reconstructBlockRuns_mem bit sorted inside]
  simp only [lower, upper, true_and]
  have preserved := reconstruct_permuted_block block row (!bit) order hx
  rw [← preserved]
  by_cases present : order x ∈ (blockExceptions block row (!bit)).map order.toEmbedding
  · have marked := (marksExact x hx).mpr present
    cases bit <;> simp_all
  · have unmarked := fun h ↦ present ((marksExact x hx).mp h)
    cases bit <;> simp_all

#print axioms reconstructBlockRuns_length
#print axioms reconstructBlockRuns_ordered
#print axioms reconstructBlockRuns_mem
#print axioms reconstructBlockRuns_permuted

end BaselineAudit
