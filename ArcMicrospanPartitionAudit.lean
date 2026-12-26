module

public import ArcBucketBreakpointsAudit
import all LowerEnvelopeMergeAudit

namespace BaselineAudit

open Set

public theorem microspan_inside_cutAtom (cut : ℕ → ℝ)
    {lo hi : ℕ} {a b : ℝ} (indices : lo < hi)
    (left : cut lo ≤ a) (right : b ≤ cut hi)
    (noCut : ∀ i, lo ≤ i → i ≤ hi → cut i ∉ Ioo a b) :
    ∃ k, lo ≤ k ∧ k < hi ∧ cut k ≤ a ∧ b ≤ cut (k + 1) := by
  induction hi generalizing lo with
  | zero => omega
  | succ hi ih =>
    by_cases wide : lo < hi
    · by_cases early : b ≤ cut hi
      · obtain ⟨k, kLo, kHi, before, after⟩ := ih wide left early
          (fun i h t ↦ noCut i h (t.trans (Nat.le_succ _)))
        exact ⟨k, kLo, kHi.trans (Nat.lt_succ_self _), before, after⟩
      · have late : cut hi ≤ a := le_of_not_gt
          (fun h ↦ noCut hi wide.le (Nat.le_succ _) ⟨h, lt_of_not_ge early⟩)
        exact ⟨hi, wide.le, Nat.lt_succ_self _, late, right⟩
    · have eq : lo = hi := by omega
      subst lo
      exact ⟨hi, le_rfl, Nat.lt_succ_self _, left, right⟩

@[expose] public noncomputable def microspanStops (cuts : Finset ℝ) (a b : ℝ) : List ℝ :=
  (cuts.filter (fun x ↦ x ∈ Ioo a b)).sort ++ [b]

public theorem microspanStops_length (cuts : Finset ℝ) (a b : ℝ) :
    (microspanStops cuts a b).length ≤ cuts.card + 1 := by
  simp only [microspanStops, List.length_append, Finset.length_sort, List.length_singleton]
  exact Nat.add_le_add_right (Finset.card_filter_le _ _) 1

public theorem microspanStops_length_le_pred (cuts : Finset ℝ) {a b : ℝ}
    (positive : a < b) (left : a ∈ cuts) (right : b ∈ cuts) :
    (microspanStops cuts a b).length + 1 ≤ cuts.card := by
  let inner := cuts.filter (fun x ↦ x ∈ Ioo a b)
  have aOut : a ∉ inner := by simp [inner]
  have bOut : b ∉ inner := by simp [inner]
  have apart : a ∉ insert b inner := by simp [aOut, positive.ne]
  have subset : insert a (insert b inner) ⊆ cuts := by
    intro x mem
    simp only [Finset.mem_insert] at mem
    rcases mem with eq | eq | interior
    · simpa [eq] using left
    · simpa [eq] using right
    · exact (Finset.mem_filter.mp interior).1
  have bound := Finset.card_le_card subset
  rw [Finset.card_insert_of_notMem apart, Finset.card_insert_of_notMem bOut] at bound
  simpa only [microspanStops, List.length_append, Finset.length_sort, List.length_singleton, inner] using bound

@[expose] public def microspanStopsValid (cuts : Finset ℝ) : ℝ → ℝ → List ℝ → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, stop :: tail => lo < stop ∧ stop ≤ hi ∧
    (∀ z ∈ cuts, z ∉ Ioo lo stop) ∧ microspanStopsValid cuts stop hi tail

private theorem sortedInterior_microspanStopsValid (cuts : Finset ℝ) (lo hi : ℝ)
    (interior : List ℝ) (positive : lo < hi) (sorted : interior.Pairwise (· < ·))
    (bounds : ∀ z ∈ interior, z ∈ Ioo lo hi)
    (complete : ∀ z ∈ cuts, z ∈ Ioo lo hi → z ∈ interior) :
    microspanStopsValid cuts lo hi (interior ++ [hi]) := by
  induction interior generalizing lo with
  | nil =>
    exact ⟨positive, le_rfl, fun z mem inside ↦ List.not_mem_nil (complete z mem inside), rfl⟩
  | cons first tail ih =>
    have order := List.pairwise_cons.mp sorted
    have firstBound := bounds first List.mem_cons_self
    refine ⟨firstBound.1, firstBound.2.le, ?_, ?_⟩
    · intro z member inside
      have mem := complete z member ⟨inside.1, inside.2.trans firstBound.2⟩
      rcases List.mem_cons.mp mem with eq | tailMem
      · exact inside.2.ne eq
      · exact inside.2.not_ge (order.1 _ tailMem).le
    · apply ih first firstBound.2 order.2
      · intro z mem
        exact ⟨order.1 z mem, (bounds z (List.mem_cons_of_mem _ mem)).2⟩
      · intro z member inside
        have mem := complete z member ⟨firstBound.1.trans inside.1, inside.2⟩
        exact (List.mem_cons.mp mem).resolve_left inside.1.ne'

public theorem microspanStops_valid (cuts : Finset ℝ) {lo hi : ℝ} (positive : lo < hi) :
    microspanStopsValid cuts lo hi (microspanStops cuts lo hi) := by
  unfold microspanStops
  apply sortedInterior_microspanStopsValid cuts lo hi _ positive
    (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _))
  · intro z mem
    simp only [Finset.mem_sort] at mem
    exact (Finset.mem_filter.mp mem).2
  · intro z mem interior
    simpa only [Finset.mem_sort] using
      (Finset.mem_filter.mpr ⟨mem, interior⟩ : z ∈ cuts.filter (fun x ↦ x ∈ Ioo lo hi))

@[expose] public def assembleMicrospanEnds {A : Type*}
    (build : ℝ → ℝ → List (ℝ × A)) : ℝ → List ℝ → List (ℝ × A)
  | _, [] => []
  | lo, stop :: tail => build lo stop ++ assembleMicrospanEnds build stop tail

private theorem assembleMicrospanEnds_from_valid {A : Type*} (cuts : Finset ℝ)
    {rootLo lo hi : ℝ} (meaning : A → ℝ → Prop) (budget : ℕ)
    (build : ℝ → ℝ → List (ℝ × A)) (within : rootLo ≤ lo) (stops : List ℝ)
    (partition : microspanStopsValid cuts lo hi stops)
    (pieces : ∀ a b, rootLo ≤ a → b ≤ hi → a < b →
      (∀ z ∈ cuts, z ∉ Ioo a b) →
      arcEndListValid meaning a b (build a b) ∧ (build a b).length ≤ budget) :
    arcEndListValid meaning lo hi (assembleMicrospanEnds build lo stops) ∧
      (assembleMicrospanEnds build lo stops).length ≤ stops.length * budget := by
  induction stops generalizing lo with
  | nil => exact ⟨partition, Nat.zero_le _⟩
  | cons stop tail ih =>
    obtain ⟨span, spanLen⟩ := pieces lo stop within partition.2.1 partition.1 partition.2.2.1
    obtain ⟨suffix, suffixLen⟩ := ih (within.trans partition.1.le) partition.2.2.2
    refine ⟨arcEndListValid_append span suffix, ?_⟩
    simp only [assembleMicrospanEnds, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add spanLen suffixLen).trans_eq (Nat.add_comm _ _)

public theorem assembleMicrospanEnds_spec {A : Type*} (cuts : Finset ℝ) {lo hi : ℝ}
    (positive : lo < hi) (loMem : lo ∈ cuts) (hiMem : hi ∈ cuts)
    (meaning : A → ℝ → Prop) (budget : ℕ) (build : ℝ → ℝ → List (ℝ × A))
    (pieces : ∀ a b, lo ≤ a → b ≤ hi → a < b →
      (∀ z ∈ cuts, z ∉ Ioo a b) →
      arcEndListValid meaning a b (build a b) ∧ (build a b).length ≤ budget) :
    let out := assembleMicrospanEnds build lo (microspanStops cuts lo hi)
    arcEndListValid meaning lo hi out ∧ out.length ≤ (cuts.card - 1) * budget := by
  obtain ⟨valid, count⟩ := assembleMicrospanEnds_from_valid cuts meaning budget build le_rfl _
    (microspanStops_valid cuts positive) pieces
  have bound := microspanStops_length_le_pred cuts positive loMem hiMem
  exact ⟨valid, count.trans (Nat.mul_le_mul_right budget (by omega))⟩

#print axioms assembleMicrospanEnds_spec

#print axioms microspanStops_valid

#print axioms microspan_inside_cutAtom
#print axioms microspanStops_length
#print axioms microspanStops_length_le_pred

end BaselineAudit
