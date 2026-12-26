module

public import RedBlueArcAudit

namespace BaselineAudit

open Set

@[expose] public noncomputable def scanFeasibleArcs {n : ℕ} (a b : Fin n → ℝ) (x : ℝ)
    (candidates : List (Fin n)) : Option (Fin n) := by
  classical
  exact (candidates.filter (fun i ↦ decide (x - a i ∈ Icc (-1 : ℝ) 1))).argmax
    (fun i ↦ toLex (unitArcHeight (a i) (b i) x, i))

public theorem scanFeasibleArcs_eq_none {n : ℕ} (a b : Fin n → ℝ) (x : ℝ)
    (candidates : List (Fin n)) :
    scanFeasibleArcs a b x candidates = none ↔
      ∀ i ∈ candidates, x - a i ∉ Icc (-1 : ℝ) 1 := by
  classical
  simp only [scanFeasibleArcs, List.argmax_eq_none, List.filter_eq_nil_iff, decide_eq_true_eq]

public theorem scanFeasibleArcs_spec {n : ℕ} {a b : Fin n → ℝ} {x : ℝ}
    {candidates : List (Fin n)} {i : Fin n} (found : scanFeasibleArcs a b x candidates = some i) :
    i ∈ candidates ∧ x - a i ∈ Icc (-1 : ℝ) 1 ∧
      (∀ j ∈ candidates, x - a j ∈ Icc (-1 : ℝ) 1 →
        unitArcHeight (a j) (b j) x ≤ unitArcHeight (a i) (b i) x ∧
        (unitArcHeight (a j) (b j) x = unitArcHeight (a i) (b i) x → j ≤ i)) := by
  classical
  unfold scanFeasibleArcs at found
  have member := List.argmax_mem found
  have inCandidates := List.mem_filter.mp member
  refine ⟨inCandidates.1, of_decide_eq_true inCandidates.2, ?_⟩
  intro j mem feasible
  have jmem : j ∈ candidates.filter (fun k ↦ decide (x - a k ∈ Icc (-1 : ℝ) 1)) :=
    List.mem_filter.mpr ⟨mem, decide_eq_true feasible⟩
  exact Prod.Lex.toLex_le_toLex'.mp (List.le_of_mem_argmax jmem found)

public theorem scanFeasibleArcs_eq_some_of_mem {n : ℕ} {a b : Fin n → ℝ} {x : ℝ}
    {candidates : List (Fin n)} {i : Fin n}
    (winner : RightmostArcMaximizer a b x i) (inWindow : i ∈ candidates) :
    scanFeasibleArcs a b x candidates = some i := by
  cases eq : scanFeasibleArcs a b x candidates with
  | none => exact False.elim ((scanFeasibleArcs_eq_none a b x candidates).mp eq i inWindow winner.feasible)
  | some j =>
    obtain ⟨_, feasible, greatest⟩ := scanFeasibleArcs_spec eq
    obtain ⟨leHeight, tie⟩ := greatest i inWindow winner.feasible
    have equal := le_antisymm leHeight (winner.maximal j feasible)
    exact congrArg some (le_antisymm (winner.tie j feasible equal.symm) (tie equal))

#print axioms scanFeasibleArcs_eq_none
#print axioms scanFeasibleArcs_spec
#print axioms scanFeasibleArcs_eq_some_of_mem

end BaselineAudit
