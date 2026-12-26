module

public import RankArcPackedFieldMemoryAudit
public import RankArcCacheFieldsAudit
public import RankArcChildrenHeaderRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def RankArcMemoryPreserved {w : ℕ} (mutable : Set ℕ)
    (before after : BitVec w → Option (Value w)) : Prop :=
  ∀ a : ℕ, a < 2 ^ w → a ∉ mutable → after (BitVec.ofNat w a) = before (BitVec.ofNat w a)

public theorem RankArcMemoryPreserved.trans {w : ℕ} {mutable : Set ℕ}
    {first second third : BitVec w → Option (Value w)}
    (firstUpdate : RankArcMemoryPreserved mutable first second)
    (secondUpdate : RankArcMemoryPreserved mutable second third) :
    RankArcMemoryPreserved mutable first third := fun a fits clean ↦
  (secondUpdate a fits clean).trans (firstUpdate a fits clean)

public structure RankArcPackedNodeMemory {w : ℕ} (mutable : Set ℕ)
    (address count vectorBase : ℕ) (node : RankArcCacheNode)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : address + 12 < 2 ^ w
  headerClean : Disjoint (Ico address (address + 13)) mutable
  lowerFits : node.interval.1 < 2 ^ w
  upperFits : node.interval.2 < 2 ^ w
  lower : memory (BitVec.ofNat w address) = some (.word (BitVec.ofNat w node.interval.1))
  upper : memory (BitVec.ofNat w (address + 1)) = some (.word (BitVec.ofNat w node.interval.2))
  children : RankArcChildrenHeaderMemory address count vectorBase memory
  fields : ∀ mode : RankArcFieldMode, ∃ endBase centerBase,
    RankArcPackedFieldMemory (address + mode.offset) endBase centerBase (mode.field node) memory ∧
    Disjoint (rankArcPackedFieldAddresses (address + mode.offset)
      (arcFieldPieceCount (mode.field node)) endBase centerBase) mutable

public theorem RankArcPackedNodeMemory.congr {w address count vectorBase : ℕ}
    {mutable : Set ℕ} {node : RankArcCacheNode} {before after : BitVec w → Option (Value w)}
    (layout : RankArcPackedNodeMemory mutable address count vectorBase node before)
    (update : RankArcMemoryPreserved mutable before after) :
    RankArcPackedNodeMemory mutable address count vectorBase node after := by
  have fits := layout.capacity
  have header (a : ℕ) (h : a ∈ Ico address (address + 13)) :
      after (BitVec.ofNat w a) = before (BitVec.ofNat w a) :=
    update a (by have upper := h.2; omega) (disjoint_left.mp layout.headerClean h)
  obtain ⟨childFits, countFits, vectorFits, countCell, baseCell⟩ := layout.children
  refine ⟨fits, layout.headerClean, layout.lowerFits, layout.upperFits, ?_, ?_,
    ⟨childFits, countFits, vectorFits, ?_, ?_⟩, ?_⟩
  · rw [header address ⟨by omega, by omega⟩]
    exact layout.lower
  · rw [header (address + 1) ⟨by omega, by omega⟩]
    exact layout.upper
  · rw [header (address + 2) ⟨by omega, by omega⟩]
    exact countCell
  · rw [header (address + 3) ⟨by omega, by omega⟩]
    exact baseCell
  · intro mode
    obtain ⟨endBase, centerBase, field, clean⟩ := layout.fields mode
    exact ⟨endBase, centerBase, field.congr (fun a ha hfit ↦ update a hfit (disjoint_left.mp clean ha)), clean⟩

public inductive RankArcPackedTreeMemory {w : ℕ} (mutable : Set ℕ)
    (memory : BitVec w → Option (Value w)) :
    {depth : ℕ} → ℕ → RankThresholdTree RankArcCacheNode depth → Prop
  | leaf {address vectorBase : ℕ} {node : RankArcCacheNode} :
    RankArcPackedNodeMemory mutable address 0 vectorBase node memory →
    RankArcPackedTreeMemory mutable memory address (.leaf node)
  | branch {depth address vectorBase last : ℕ} {node : RankArcCacheNode}
      {children : Fin (last + 1) → RankThresholdTree RankArcCacheNode depth}
      (childAddress : Fin (last + 1) → ℕ) :
    RankArcPackedNodeMemory mutable address (last + 1) vectorBase node memory →
    vectorBase + (last + 1) ≤ 2 ^ w →
    Disjoint (Ico vectorBase (vectorBase + (last + 1))) mutable →
    (∀ i : Fin (last + 1),
      memory (BitVec.ofNat w (vectorBase + i.val)) = some (.word (BitVec.ofNat w (childAddress i)))) →
    (∀ i : Fin (last + 1), RankArcPackedTreeMemory mutable memory (childAddress i) (children i)) →
    RankArcPackedTreeMemory mutable memory address (.branch node last children)

public theorem RankArcPackedTreeMemory.congr {w : ℕ} {mutable : Set ℕ}
    {before after : BitVec w → Option (Value w)} {depth address : ℕ}
    {tree : RankThresholdTree RankArcCacheNode depth}
    (layout : RankArcPackedTreeMemory mutable before address tree)
    (update : RankArcMemoryPreserved mutable before after) :
    RankArcPackedTreeMemory mutable after address tree := by
  induction layout with
  | leaf here => exact .leaf (here.congr update)
  | @branch _ _ vectorBase last _ _ childAddress here fits clean cells descend ih =>
    refine .branch childAddress (here.congr update) fits clean ?_ ih
    intro i
    have positive := i.isLt
    have member : vectorBase + i.val ∈ Ico vectorBase (vectorBase + (last + 1)) :=
      ⟨by omega, by omega⟩
    rw [update _ (by omega) (disjoint_left.mp clean member)]
    exact cells i

public theorem RankArcPackedTreeMemory.addressFits {w : ℕ} {mutable : Set ℕ}
    {memory : BitVec w → Option (Value w)} {depth address : ℕ}
    {tree : RankThresholdTree RankArcCacheNode depth}
    (layout : RankArcPackedTreeMemory mutable memory address tree) : address + 12 < 2 ^ w := by
  cases layout with
  | leaf here => exact here.capacity
  | branch _ here => exact here.capacity

#print axioms RankArcMemoryPreserved.trans
#print axioms RankArcPackedNodeMemory.congr
#print axioms RankArcPackedTreeMemory.congr
#print axioms RankArcPackedTreeMemory.addressFits

end BaselineAudit
