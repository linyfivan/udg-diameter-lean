module

public import RankArcQuerySpaceAudit
public import RankArcTreePieceCapAudit
public import RankArcWorklistAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def RankArcPackedWork {w : ℕ} (mutable : Set ℕ)
    (memory : BitVec w → Option (Value w)) (R left right : ℝ) (pieceCap : ℕ)
    (encoded : BitVec w × BitVec w) (item : RankArcWork) : Prop :=
  ∃ address, encoded.1 = BitVec.ofNat w address ∧ encoded.2 = (if item.inheritedHit then 1 else 0) ∧
    RankArcPackedTreeMemory mutable memory address item.tree ∧
    RankArcTreeFieldsValid R left right item.tree ∧ RankArcTreePieceCap pieceCap item.tree

public theorem RankArcPackedWork.congr {w : ℕ} {mutable : Set ℕ}
    {memory next : BitVec w → Option (Value w)} {R left right : ℝ} {pieceCap : ℕ}
    {encoded : BitVec w × BitVec w} {item : RankArcWork}
    (itemPacked : RankArcPackedWork mutable memory R left right pieceCap encoded item)
    (update : RankArcMemoryPreserved mutable memory next) :
    RankArcPackedWork mutable next R left right pieceCap encoded item := by
  obtain ⟨address, pointer, bit, layout, fields, cap⟩ := itemPacked
  exact ⟨address, pointer, bit, layout.congr update, fields, cap⟩

@[expose] public def rankArcChildAddressWord {w count : ℕ}
    (address : Fin count → ℕ) (i : ℕ) : BitVec w :=
  if hi : i < count then BitVec.ofNat w (address ⟨i, hi⟩) else 0

public theorem rankArcPackedWork_children {w depth count pieceCap : ℕ} {mutable : Set ℕ}
    {memory : BitVec w → Option (Value w)} {R left right : ℝ}
    (address : Fin count → ℕ) (children : Fin count → RankThresholdTree RankArcCacheNode depth)
    (inherited : Bool)
    (layout : ∀ i, RankArcPackedTreeMemory mutable memory (address i) (children i))
    (fields : ∀ i, RankArcTreeFieldsValid R left right (children i))
    (cap : ∀ i, RankArcTreePieceCap pieceCap (children i)) :
    List.Forall₂ (RankArcPackedWork mutable memory R left right pieceCap)
      ((List.range count).map fun i ↦
        (rankArcChildAddressWord address i, if inherited then 1 else 0))
      ((List.finRange count).map fun i ↦ ⟨depth, children i, inherited⟩) := by
  apply List.forall₂_of_length_eq_of_get (by simp)
  intro i leftIdx rightIdx
  have hi : i < count := by simpa using leftIdx
  have child : RankArcPackedWork mutable memory R left right pieceCap
      (BitVec.ofNat w (address ⟨i, hi⟩), if inherited then 1 else 0)
      ⟨depth, children ⟨i, hi⟩, inherited⟩ :=
    ⟨address ⟨i, hi⟩, rfl, rfl, layout _, fields _, cap _⟩
  simpa [List.get_eq_getElem, rankArcChildAddressWord, hi] using child

@[expose] public def RankArcWorkReady {w : ℕ} (slots : RankArcQuerySlots)
    (maxFrames pieceCap lo hi : ℕ) (R left right x y : ℝ)
    (pending : List RankArcWork) (σ : Store w) : Prop :=
  ∃ encoded : List (BitVec w × BitVec w),
    RankArcStackReady slots.stack encoded σ ∧
    List.Forall₂ (RankArcPackedWork (slots.mutable maxFrames) σ.memory R left right pieceCap) encoded pending ∧
    RankArcQueryMetadata slots maxFrames lo hi R x y σ.memory ∧
    rankArcWorkBudget lo hi pending ≤ maxFrames ∧
    σ.reg 6 = some (comparisonWord w true) ∧
    σ.reg 7 = some (comparisonWord w !pending.isEmpty)

#print axioms RankArcPackedWork.congr
#print axioms rankArcPackedWork_children

end BaselineAudit
