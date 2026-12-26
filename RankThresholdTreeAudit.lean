module

public import RankThresholdAudit

namespace BaselineAudit

public inductive RankThresholdTree (H : Type*) : ℕ → Type _
  | leaf (own : H) : RankThresholdTree H 0
  | branch {depth : ℕ} (own : H) (last : ℕ)
      (children : Fin (last + 1) → RankThresholdTree H depth) : RankThresholdTree H (depth + 1)

namespace RankThresholdTree

@[expose] public def allThreshold {H : Type*} [LinearOrder H] :
    {depth : ℕ} → RankThresholdTree H depth → H
  | _, .leaf own => own
  | _, .branch own _ children =>
    allRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ allThreshold (children i))

@[expose] public def anyThreshold {H : Type*} [LinearOrder H] :
    {depth : ℕ} → RankThresholdTree H depth → H
  | _, .leaf own => own
  | _, .branch own _ children =>
    anyRankThreshold own Finset.univ Finset.univ_nonempty (fun i ↦ anyThreshold (children i))

@[expose] public def leafPathsSatisfy {H : Type*} [LinearOrder H] (predicate : H → Prop) :
    {depth : ℕ} → RankThresholdTree H depth → H → Prop
  | _, .leaf own, inherited => predicate (min inherited own)
  | _, .branch own _ children, inherited =>
    ∀ i, leafPathsSatisfy predicate (children i) (min inherited own)

public theorem cover_iff {H : Type*} [LinearOrder H] {depth : ℕ}
    (tree : RankThresholdTree H depth) (inherited query : H) :
    min inherited tree.allThreshold ≤ query ↔ tree.leafPathsSatisfy (· ≤ query) inherited := by
  induction tree generalizing inherited with
  | leaf own => rfl
  | branch own _ children ih =>
    unfold allThreshold
    refine (allRankThreshold_cover own inherited query Finset.univ Finset.univ_nonempty _).trans ?_
    simp only [Finset.mem_univ, true_implies, leafPathsSatisfy]
    exact forall_congr' (fun i ↦ ih i (min inherited own))

public theorem avoid_iff {H : Type*} [LinearOrder H] {depth : ℕ}
    (tree : RankThresholdTree H depth) (inherited query : H) :
    query < min inherited tree.anyThreshold ↔ tree.leafPathsSatisfy (query < ·) inherited := by
  induction tree generalizing inherited with
  | leaf own => rfl
  | branch own _ children ih =>
    unfold anyThreshold
    refine (anyRankThreshold_avoid own inherited query Finset.univ Finset.univ_nonempty _).trans ?_
    simp only [Finset.mem_univ, true_implies, leafPathsSatisfy]
    exact forall_congr' (fun i ↦ ih i (min inherited own))

end RankThresholdTree

#print axioms RankThresholdTree.cover_iff
#print axioms RankThresholdTree.avoid_iff

end BaselineAudit
