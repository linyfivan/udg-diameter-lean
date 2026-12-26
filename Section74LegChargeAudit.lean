module

public import Section74ConvRowsAudit
public import Section74MaxCrossAudit
public import Section74DescriptorAudit
import all GlobalRestrictionAudit

namespace BaselineAudit

open scoped BigOperators

public theorem crossingCount_le_maxClassCrossing {I X : Type*} [Fintype X]
    (draw : I → Bool) (reference rows : Finset I) (sub : rows ⊆ reference)
    (membership : I → X → Bool) (x a : X)
    (same : ∀ i ∈ reference, draw i = true → membership i x = membership i a) :
    crossingCount rows membership x a ≤
      (maxClassCrossing draw reference Finset.univ membership : ℝ) := by
  have base := anchor_crossings_le_of_not_failure
    (unit_not_mem_sampleHittingFailure_maxClassCrossing draw reference Finset.univ membership)
    (Finset.mem_univ x) (Finset.mem_univ a) same
  refine le_trans ?_ base
  rw [crossingCount_eq_card, crossingCount_eq_card]
  exact_mod_cast Finset.card_le_card (by
    unfold separatingRows
    exact Finset.filter_subset_filter _ sub)

public theorem legCharge_le {B P I X : Type*} [DecidableEq I] [DecidableEq X] [Fintype X]
    (draw : I → Bool) (reference : Finset I) (membership : I → X → Bool)
    (blocks : Finset B) (vertices : B → Finset X) (pieces : Finset P)
    (region : B → P → Finset X) (rows : P → Finset I) (anchor : B → X)
    (partition : Set.PairwiseDisjoint (↑blocks : Set B) vertices)
    (contained : ∀ b ∈ blocks, ∀ p ∈ pieces, region b p ⊆ vertices b)
    (rowsDisjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (rowsInside : ∀ p ∈ pieces, rows p ⊆ reference)
    (classes : ∀ b ∈ blocks, ∀ x ∈ vertices b, ∀ i ∈ reference, draw i = true →
      membership i x = membership i (anchor b)) :
    (∑ b ∈ blocks, ∑ p ∈ pieces, ∑ i ∈ rows p,
      ((blockExceptions (region b p) (membership i)
        (blockMajority (region b p) (membership i))).card : ℝ))
      ≤ (Fintype.card X : ℝ) * (maxClassCrossing draw reference Finset.univ membership : ℝ) := by
  have union : pieces.biUnion rows ⊆ reference := Finset.biUnion_subset.mpr rowsInside
  calc
    _ ≤ ((blocks.biUnion vertices).card : ℝ) *
          (maxClassCrossing draw reference Finset.univ membership : ℝ) :=
      aggregate_blockMinority_le_partition blocks vertices pieces region rows membership anchor _
        partition contained rowsDisjoint (fun b hb x hx ↦
          crossingCount_le_maxClassCrossing draw reference _ union membership x (anchor b)
            (classes b hb x hx))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast Finset.card_le_univ _

#print axioms crossingCount_le_maxClassCrossing
#print axioms legCharge_le

@[expose] public def legMinorityTotal {P : Type*} {m n : ℕ} (matrix : Fin m → Fin n → Bool)
    (blocks : List RowBlock) (pieces : Finset P) (region : RowBlock → P → Finset (Fin n))
    (rows : P → Finset (Fin m)) : ℕ :=
  ∑ p ∈ pieces, ∑ i ∈ rows p,
    (blocks.map fun b ↦ (blockExceptions (region b p) (matrix i)
      (blockMajority (region b p) (matrix i))).card).sum

public theorem RowBlockPartition.members_disjoint {X : Type*} {n : ℕ}
    {source target : X ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset X}
    (partition : RowBlockPartition source target blocks members) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin blocks.length)) : Set (Fin blocks.length))
      (fun k ↦ members blocks[k]) := by
  have ordered := List.pairwise_iff_getElem.mp partition.ordered
  have apart (j k : Fin blocks.length) (lt : j < k) : Disjoint (members blocks[j]) (members blocks[k]) := by
    have gap := ordered j k j.isLt k.isLt lt
    apply Finset.disjoint_left.mpr
    intro x hj hk
    have inJ := (partition.targetBlock _ (List.getElem_mem j.isLt) x).mp hj
    have inK := (partition.targetBlock _ (List.getElem_mem k.isLt) x).mp hk
    omega
  intro j _ k _ ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact apart j k lt
  · exact (apart k j gt).symm

public theorem legMinorityTotal_le {P : Type*} {m n : ℕ}
    (draw : Fin m → Bool) (reference : Finset (Fin m)) (matrix : Fin m → Fin n → Bool)
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x ∈ members b, ∀ i ∈ reference, draw i = true →
      matrix i x = matrix i a)
    (pieces : Finset P) (region : RowBlock → P → Finset (Fin n)) (rows : P → Finset (Fin m))
    (contained : ∀ b ∈ blocks, ∀ p ∈ pieces, region b p ⊆ members b)
    (rowsDisjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (rowsInside : ∀ p ∈ pieces, rows p ⊆ reference) :
    legMinorityTotal matrix blocks pieces region rows ≤
      n * maxClassCrossing draw reference Finset.univ matrix := by
  have pick (k : Fin blocks.length) : ∃ a : Fin n, ∀ x ∈ members blocks[k], ∀ i ∈ reference,
      draw i = true → matrix i x = matrix i a := classes _ (List.getElem_mem k.isLt)
  choose anchor anchorSpec using pick
  have core := legCharge_le draw reference matrix Finset.univ (fun k : Fin blocks.length ↦ members blocks[k])
    pieces (fun k p ↦ region blocks[k] p) rows anchor partition.members_disjoint
    (fun k _ p hp ↦ contained _ (List.getElem_mem k.isLt) p hp) rowsDisjoint rowsInside
    (fun k _ x hx ↦ anchorSpec k x hx)
  have listSum (p : P) (i : Fin m) :
      (((blocks.map fun b ↦ (blockExceptions (region b p) (matrix i)
        (blockMajority (region b p) (matrix i))).card).sum : ℕ) : ℝ) =
      ∑ k : Fin blocks.length, ((blockExceptions (region blocks[k] p) (matrix i)
        (blockMajority (region blocks[k] p) (matrix i))).card : ℝ) := by
    rw [Nat.cast_list_sum, List.map_map]
    exact (Fin.sum_univ_fun_getElem blocks _).symm
  have total : (legMinorityTotal matrix blocks pieces region rows : ℝ) =
      ∑ k : Fin blocks.length, ∑ p ∈ pieces, ∑ i ∈ rows p,
        ((blockExceptions (region blocks[k] p) (matrix i)
          (blockMajority (region blocks[k] p) (matrix i))).card : ℝ) := by
    unfold legMinorityTotal
    push_cast [listSum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_comm
  have real : (legMinorityTotal matrix blocks pieces region rows : ℝ) ≤
      (n : ℝ) * (maxClassCrossing draw reference Finset.univ matrix : ℝ) := by
    rw [total]
    simpa using core
  exact_mod_cast real

#print axioms RowBlockPartition.members_disjoint
#print axioms legMinorityTotal_le

public theorem sameSignature_endpoint_coarse {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    {view : RoundPathView} (endpoint : view = step.views.1 ∨ view = step.views.2)
    {x a : Fin n} (same : SameSignature (viewSample tag draw view) matrix x a) :
    ∀ i ∈ viewRows tag step.coarseView, draw i = true → matrix i x = matrix i a := by
  unfold SameSignature at same
  intro i hi picked
  have common := (conversionRows_eq_coarse tag step).2.1
  rw [common, Finset.mem_inter] at hi
  have inView : i ∈ viewRows tag view := by
    rcases endpoint with rfl | rfl
    · exact hi.1
    · exact hi.2
  exact same i (by rw [viewSample_eq_on_rows tag draw view inView]; exact picked)

public theorem conversionLeg_charge_le {P : Type*} {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool) (step : RoundConversion)
    {view : RoundPathView} (endpoint : view = step.views.1 ∨ view = step.views.2)
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature (viewSample tag draw view) matrix x a)
    (pieces : Finset P) (region : RowBlock → P → Finset (Fin n)) (rows : P → Finset (Fin m))
    (contained : ∀ b ∈ blocks, ∀ p ∈ pieces, region b p ⊆ members b)
    (rowsDisjoint : Set.PairwiseDisjoint (↑pieces : Set P) rows)
    (rowsInside : ∀ p ∈ pieces, rows p ⊆ conversionRows tag step) :
    legMinorityTotal matrix blocks pieces region rows ≤
      n * maxClassCrossing draw (viewRows tag step.coarseView) Finset.univ matrix := by
  have coarse := (conversionRows_eq_coarse tag step).1
  apply legMinorityTotal_le draw _ matrix partition _ pieces region rows contained rowsDisjoint
  · intro p hp
    rw [← coarse]
    exact rowsInside p hp
  · intro b hb
    obtain ⟨a, spec⟩ := classes b hb
    exact ⟨a, fun x hx ↦ sameSignature_endpoint_coarse tag draw matrix step endpoint
      ((spec x).mp hx)⟩

public theorem conversionLeg_charge_pieces_le {P : Type*} {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (center : Fin m → Fin n) (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool)
    (step : RoundConversion)
    {view : RoundPathView} (endpoint : view = step.views.1 ∨ view = step.views.2)
    {source target : Fin n ≃ Fin n} {blocks : List RowBlock} {members : RowBlock → Finset (Fin n)}
    (partition : RowBlockPartition source target blocks members)
    (classes : ∀ b ∈ blocks, ∃ a : Fin n, ∀ x : Fin n, x ∈ members b ↔
      SameSignature (viewSample tag draw view) matrix x a)
    (pieces : Finset P) (centers ground : P → Finset (Fin n))
    (centersDisjoint : Set.PairwiseDisjoint (↑pieces : Set P) centers) :
    legMinorityTotal matrix blocks pieces (fun b p ↦ members b ∩ ground p)
        (fun p ↦ (conversionRows tag step).filter (fun i ↦ center i ∈ centers p)) ≤
      n * maxClassCrossing draw (viewRows tag step.coarseView) Finset.univ matrix := by
  apply conversionLeg_charge_le tag draw matrix step endpoint partition classes pieces
  · intro b _ p _
    exact Finset.inter_subset_left
  · intro p hp q hq ne
    exact (conversionRowsAt_subset_disjoint tag center step (centers p) (centers q)).2
      (centersDisjoint hp hq ne)
  · intro p _
    exact Finset.filter_subset _ _

#print axioms sameSignature_endpoint_coarse
#print axioms conversionLeg_charge_le
#print axioms conversionLeg_charge_pieces_le

public theorem roundConversion_legCharges {m n : ℕ} (tag : Fin m → RoundRowFamily)
    (center : Fin m → Fin n) (draw : Fin m → Bool) (matrix : Fin m → Fin n → Bool)
    (step : RoundConversion) (source target : Fin n ≃ Fin n)
    (sourceRespects : Respects (viewSample tag draw step.views.1)
      (fun i x ↦ matrix i (source.symm x)))
    (targetRespects : Respects (viewSample tag draw step.views.2)
      (fun i x ↦ matrix i (target.symm x))) :
    ∃ shared : Fin n ≃ Fin n, ∃ first last : List RowBlock,
      ∃ firstMembers lastMembers : RowBlock → Finset (Fin n),
        RowBlockPartition source shared first firstMembers ∧
        RowBlockPartition shared target last lastMembers ∧
        ∀ (P : Type) (pieces : Finset P) (centers ground : P → Finset (Fin n)),
          Set.PairwiseDisjoint (↑pieces : Set P) centers →
          legMinorityTotal matrix first pieces (fun b p ↦ firstMembers b ∩ ground p)
              (fun p ↦ (conversionRows tag step).filter (fun i ↦ center i ∈ centers p)) ≤
            n * maxClassCrossing draw (viewRows tag step.coarseView) Finset.univ matrix ∧
          legMinorityTotal matrix last pieces (fun b p ↦ lastMembers b ∩ ground p)
              (fun p ↦ (conversionRows tag step).filter (fun i ↦ center i ∈ centers p)) ≤
            n * maxClassCrossing draw (viewRows tag step.coarseView) Finset.univ matrix := by
  obtain ⟨shared, first, last, firstMembers, lastMembers, fp, lp, _, _, fc, lc⟩ :=
    roundConversion_rowBlockPartitions tag draw matrix step source target sourceRespects
      targetRespects
  refine ⟨shared, first, last, firstMembers, lastMembers, fp, lp, ?_⟩
  intro P pieces centers ground disjoint
  exact ⟨conversionLeg_charge_pieces_le tag center draw matrix step (Or.inl rfl) fp fc pieces
      centers ground disjoint,
    conversionLeg_charge_pieces_le tag center draw matrix step (Or.inr rfl) lp lc pieces
      centers ground disjoint⟩

#print axioms roundConversion_legCharges

end BaselineAudit
