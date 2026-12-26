module

public import RedBlueArcScanAudit
public import RedBlueArcMaximumRamAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def arcOptionHeight {n : ℕ} (a b : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    Option ℝ := by
  classical
  exact if x - a i ∈ Icc (-1 : ℝ) 1 then some (unitArcHeight (a i) (b i) x) else none

@[expose] public noncomputable def arcScanStep {n : ℕ} (a b : Fin n → ℝ) (x : ℝ)
    (best : Option (Fin n)) (i : Fin n) : Option (Fin n) :=
  if replaceArcHeight (best.bind (arcOptionHeight a b x)) (arcOptionHeight a b x i) then some i else best

public theorem scanFeasibleArcs_eq_of_spec {n : ℕ} {a b : Fin n → ℝ} {x : ℝ}
    {candidates : List (Fin n)} {j : Fin n} (mem : j ∈ candidates) (feasible : x - a j ∈ Icc (-1 : ℝ) 1)
    (greatest : ∀ k ∈ candidates, x - a k ∈ Icc (-1 : ℝ) 1 →
      unitArcHeight (a k) (b k) x ≤ unitArcHeight (a j) (b j) x ∧
      (unitArcHeight (a k) (b k) x = unitArcHeight (a j) (b j) x → k ≤ j)) :
    scanFeasibleArcs a b x candidates = some j := by
  cases eq : scanFeasibleArcs a b x candidates with
  | none => exact False.elim ((scanFeasibleArcs_eq_none a b x candidates).mp eq j mem feasible)
  | some i =>
    obtain ⟨imem, ifeas, igreat⟩ := scanFeasibleArcs_spec eq
    obtain ⟨ji, jtie⟩ := igreat j mem feasible
    obtain ⟨ij, itie⟩ := greatest i imem ifeas
    have h := le_antisymm ij ji
    exact congrArg some (le_antisymm (itie h) (jtie h.symm))

public theorem arcScan_foldl_spec {n : ℕ} (a b : Fin n → ℝ) (x : ℝ) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.foldl (arcScanStep a b x) none = none ↔ ∀ k ∈ l, x - a k ∉ Icc (-1 : ℝ) 1) ∧
      ∀ j, l.foldl (arcScanStep a b x) none = some j →
        j ∈ l ∧ x - a j ∈ Icc (-1 : ℝ) 1 ∧
        ∀ k ∈ l, x - a k ∈ Icc (-1 : ℝ) 1 →
          unitArcHeight (a k) (b k) x ≤ unitArcHeight (a j) (b j) x ∧
          (unitArcHeight (a k) (b k) x = unitArcHeight (a j) (b j) x → k ≤ j) := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l i ih =>
    intro sorted
    have sortedL : l.Pairwise (· < ·) := (List.pairwise_append.mp sorted).1
    have below : ∀ k ∈ l, k < i := fun k hk ↦ (List.pairwise_append.mp sorted).2.2 k hk i (by simp)
    obtain ⟨noneIff, someSpec⟩ := ih sortedL
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    classical
    by_cases fi : x - a i ∈ Icc (-1 : ℝ) 1
    · have hi : arcOptionHeight a b x i = some (unitArcHeight (a i) (b i) x) := by
        simp [arcOptionHeight, fi]
      cases prev : l.foldl (arcScanStep a b x) none with
      | none =>
        have noFeas := noneIff.mp prev
        have step : arcScanStep a b x none i = some i := by simp [arcScanStep, hi, replaceArcHeight]
        rw [step]
        refine ⟨⟨fun h ↦ absurd h (by simp), fun h ↦ absurd fi (h i (by simp))⟩, fun j hj ↦ ?_⟩
        cases hj
        refine ⟨by simp, fi, fun k hk fk ↦ ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact absurd fk (noFeas k hk)
        · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
      | some p =>
        obtain ⟨pmem, pfeas, pgreat⟩ := someSpec p prev
        have hp : arcOptionHeight a b x p = some (unitArcHeight (a p) (b p) x) := by
          simp [arcOptionHeight, pfeas]
        by_cases le : unitArcHeight (a p) (b p) x ≤ unitArcHeight (a i) (b i) x
        · have step : arcScanStep a b x (some p) i = some i := by
            simp [arcScanStep, hi, hp, replaceArcHeight, le]
          rw [step]
          refine ⟨⟨fun h ↦ absurd h (by simp), fun h ↦ absurd fi (h i (by simp))⟩, fun j hj ↦ ?_⟩
          cases hj
          refine ⟨by simp, fi, fun k hk fk ↦ ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · obtain ⟨kp, _⟩ := pgreat k hk fk
            exact ⟨kp.trans le, fun _ ↦ (below k hk).le⟩
          · exact ⟨le_rfl, fun _ ↦ le_rfl⟩
        · have step : arcScanStep a b x (some p) i = some p := by
            simp [arcScanStep, hi, hp, replaceArcHeight, le]
          rw [step]
          refine ⟨⟨fun h ↦ absurd h (by simp), fun h ↦ absurd pfeas (h p (by simp [pmem]))⟩, fun j hj ↦ ?_⟩
          cases hj
          refine ⟨by simp [pmem], pfeas, fun k hk fk ↦ ?_⟩
          simp only [List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · exact pgreat k hk fk
          · exact ⟨(not_le.mp le).le, fun h ↦ absurd h (ne_of_lt (not_le.mp le))⟩
    · have hi : arcOptionHeight a b x i = none := by simp [arcOptionHeight, fi]
      have step : ∀ best, arcScanStep a b x best i = best := by
        intro best; simp [arcScanStep, hi, replaceArcHeight]
      rw [step]
      refine ⟨?_, fun j hj ↦ ?_⟩
      · rw [noneIff]
        constructor
        · intro h k hk
          simp only [List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · exact h k hk
          · exact fi
        · intro h k hk
          exact h k (by simp [hk])
      · obtain ⟨jmem, jfeas, jgreat⟩ := someSpec j hj
        refine ⟨by simp [jmem], jfeas, fun k hk fk ↦ ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hk
        rcases hk with hk | rfl
        · exact jgreat k hk fk
        · exact absurd fk fi

public theorem scanFeasibleArcs_eq_foldl {n : ℕ} (a b : Fin n → ℝ) (x : ℝ) (l : List (Fin n))
    (sorted : l.Pairwise (· < ·)) :
    scanFeasibleArcs a b x l = l.foldl (arcScanStep a b x) none := by
  obtain ⟨noneIff, someSpec⟩ := arcScan_foldl_spec a b x l sorted
  cases eq : l.foldl (arcScanStep a b x) none with
  | none => exact (scanFeasibleArcs_eq_none a b x l).mpr (noneIff.mp eq)
  | some j =>
    obtain ⟨mem, feas, great⟩ := someSpec j eq
    exact scanFeasibleArcs_eq_of_spec mem feas great

#print axioms scanFeasibleArcs_eq_of_spec
#print axioms arcScan_foldl_spec
#print axioms scanFeasibleArcs_eq_foldl

end BaselineAudit
