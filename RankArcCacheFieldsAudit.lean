module

public import RankArcNodeDescriptorRamAudit
public import RankArcCacheBuildAudit
import all RankArcCacheBuildAudit

namespace BaselineAudit

open Set

@[expose] public def RankArcFieldMode.field (mode : RankArcFieldMode) (node : RankArcCacheNode) :
    Option (List (ℝ × (ℝ × ℝ))) :=
  match mode with
  | .own => node.own
  | .cover => node.cover
  | .hit => node.hit

@[expose] public def RankArcNodeFieldsValid (R left right : ℝ) (node : RankArcCacheNode) : Prop :=
  ∀ mode : RankArcFieldMode, ∃ target, arcFieldRepresents R left right (mode.field node) target

@[expose] public def RankArcTreeFieldsValid (R left right : ℝ) :
    {depth : ℕ} → RankThresholdTree RankArcCacheNode depth → Prop
  | _, .leaf node => RankArcNodeFieldsValid R left right node
  | _, .branch node _ children =>
    RankArcNodeFieldsValid R left right node ∧ ∀ i, RankArcTreeFieldsValid R left right (children i)

public theorem buildRankArcCache_fieldsValid {A : Type*} (start stop : A → ℕ)
    (center : A → ℝ × ℝ) (R left right : ℝ) (positive : left < right)
    {depth : ℕ} (tree : RankThresholdTree (ℕ × ℕ) depth) (records : Finset A)
    (feasible : ∀ r ∈ records, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) :
    RankArcTreeFieldsValid R left right (buildRankArcCache start stop center R left right tree records) := by
  have root {d} (t : RankThresholdTree (ℕ × ℕ) d) (rs : Finset A)
      (valid : ∀ r ∈ rs, ∀ x ∈ Icc left right, 0 ≤ R - (x - (center r).1)^2) :
      RankArcNodeFieldsValid R left right (buildRankArcCache start stop center R left right t rs).rootValue := by
    obtain ⟨_, own, cover, hit⟩ := buildRankArcCache_root start stop center R left right positive t rs valid
    intro mode
    cases mode with
    | own => exact ⟨_, own⟩
    | cover => exact ⟨_, cover⟩
    | hit => exact ⟨_, hit⟩
  induction tree generalizing records with
  | leaf interval =>
    simpa [buildRankArcCache, RankArcTreeFieldsValid, RankThresholdTree.rootValue] using
      root (.leaf interval) records feasible
  | branch interval last children ih =>
    have here := root (.branch interval last children) records feasible
    refine ⟨here, ?_⟩
    intro i
    exact ih i (childBlockRecords records start stop interval (children i).block)
      (fun r mem ↦ feasible r (Finset.mem_filter.mp mem).1)

#print axioms buildRankArcCache_fieldsValid

end BaselineAudit
