module

public import RankArcChildrenHeaderRamAudit
public import RankArcPushChildrenRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def pushRankArcNodeChildren : Stmt :=
  .seq loadRankArcChildrenHeader pushRankArcChildrenLoop

public theorem pushRankArcNodeChildren_steps {w base node vectorBase count : ℕ}
    (child : ℕ → BitVec w) {items : List (BitVec w × BitVec w)} {inherited : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (nodeHeader : RankArcChildrenHeaderMemory node count vectorBase σ.memory)
    (stack : RankArcStackReady base items σ)
    (nodePtr : σ.reg 4 = some (.word (BitVec.ofNat w node)))
    (inheritedReg : σ.reg 6 = some (.word inherited))
    (space : base + 2 * (items.length + count) < 2 ^ w)
    (vectorFits : vectorBase + count ≤ 2 ^ w)
    (vectors : ∀ i < count, σ.memory (BitVec.ofNat w (vectorBase + i)) = some (.word (child i)))
    (separate : ∀ i < count,
      vectorBase + i ∉ Ico (base + 2 * items.length) (base + 2 * (items.length + count))) :
    ∃ out, Exec tape pushRankArcNodeChildren σ cursor (10 * count + 7) (.normal out cursor) ∧
      Steps (machineStep pushRankArcNodeChildren.toProgram) tape (σ.at 0) cursor (10 * count + 7)
        (out.at pushRankArcNodeChildren.size) cursor ∧
      RankArcStackReady base (((List.range count).map fun i ↦ (child i, inherited)) ++ items) out ∧
      out.reg 6 = some (.word inherited) ∧
      ∀ address : ℕ, address < 2 ^ w →
        address ∉ Ico (base + 2 * items.length) (base + 2 * (items.length + count)) →
        out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address) := by
  obtain ⟨loaded, load, _, countReg, vectorReg, _, _, _, stackReg, ancestorReg, _, mem, oneReg⟩ :=
    loadRankArcChildrenHeader_steps (tape := tape) (cursor := cursor) nodeHeader nodePtr
  have oneFits : 1 < 2 ^ w := by
    have addressFits := nodeHeader.addressFits
    omega
  have loadedStack : RankArcStackReady base items loaded :=
    ⟨stackReg.trans stack.1, by rw [mem]; exact stack.2⟩
  obtain ⟨out, loop, _, ready, _, _, _, ancestor, preserved⟩ :=
    pushRankArcChildrenLoop_steps (tape := tape) (cursor := cursor) child loadedStack countReg
      vectorReg oneReg (ancestorReg.trans inheritedReg) oneFits nodeHeader.countFits space vectorFits
      (by rwa [mem]) separate
  have run : Exec tape pushRankArcNodeChildren σ cursor (10 * count + 7) (.normal out cursor) := by
    rw [show 10 * count + 7 = 6 + (10 * count + 1) by omega]
    exact Exec.seqNormal load loop
  refine ⟨out, run, ?_, ready, ancestor.trans (ancestorReg.trans inheritedReg), ?_⟩
  · simpa [Reaches] using run.compile_correct pushRankArcNodeChildren.toProgram 0
      pushRankArcNodeChildren.contains_toProgram
  · intro address fits fresh
    rw [preserved address fits fresh, mem]

#print axioms pushRankArcNodeChildren_steps

end BaselineAudit
