module

public import RankArcPackedTreeMemoryAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem RankArcPackedNodeMemory.mono {w address count vectorBase : ℕ}
    {small large : Set ℕ} {node : RankArcCacheNode} {memory : BitVec w → Option (Value w)}
    (sub : small ⊆ large) (layout : RankArcPackedNodeMemory large address count vectorBase node memory) :
    RankArcPackedNodeMemory small address count vectorBase node memory := by
  refine ⟨layout.capacity, layout.headerClean.mono_right sub, layout.lowerFits, layout.upperFits,
    layout.lower, layout.upper, layout.children, ?_⟩
  intro mode
  obtain ⟨endBase, centerBase, field, clean⟩ := layout.fields mode
  exact ⟨endBase, centerBase, field, clean.mono_right sub⟩

public theorem RankArcPackedTreeMemory.mono {w : ℕ} {small large : Set ℕ}
    {memory : BitVec w → Option (Value w)} {depth address : ℕ}
    {tree : RankThresholdTree RankArcCacheNode depth} (sub : small ⊆ large)
    (layout : RankArcPackedTreeMemory large memory address tree) :
    RankArcPackedTreeMemory small memory address tree := by
  induction layout with
  | leaf here => exact .leaf (here.mono sub)
  | branch childAddress here fits clean cells _ ih =>
    exact .branch childAddress (here.mono sub) fits (clean.mono_right sub) cells ih

public theorem RankArcMemoryPreserved.mono {w : ℕ} {small large : Set ℕ}
    {before after : BitVec w → Option (Value w)} (sub : small ⊆ large)
    (update : RankArcMemoryPreserved small before after) :
    RankArcMemoryPreserved large before after :=
  fun a fits clean ↦ update a fits (fun h ↦ clean (sub h))

public theorem RankArcMemoryPreserved.refl {w : ℕ} (mutable : Set ℕ)
    (memory : BitVec w → Option (Value w)) : RankArcMemoryPreserved mutable memory memory :=
  fun _ _ _ ↦ rfl

public theorem RankArcMemoryPreserved.write {w c : ℕ} {v : Option (Value w)}
    {memory : BitVec w → Option (Value w)} (fits : c < 2 ^ w) :
    RankArcMemoryPreserved {c} memory
      (fun i ↦ if i = BitVec.ofNat w c then v else memory i) := by
  intro a aFits clean
  have ne : a ≠ c := fun h ↦ clean (by simp [h])
  have distinct : BitVec.ofNat w a ≠ BitVec.ofNat w c := by
    intro eq
    exact ne (by simpa [Nat.mod_eq_of_lt aFits, Nat.mod_eq_of_lt fits] using congrArg BitVec.toNat eq)
  simp [distinct]

#print axioms RankArcPackedTreeMemory.mono
#print axioms RankArcMemoryPreserved.mono
#print axioms RankArcMemoryPreserved.write

end BaselineAudit
