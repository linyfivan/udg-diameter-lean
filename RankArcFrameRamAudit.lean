module

public import RankArcControlSlotRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure RankArcFrameMemory {w : ℕ} (base : ℕ) (node stackEnd inherited : BitVec w)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : base + 2 < 2 ^ w
  nodeCell : memory (BitVec.ofNat w base) = some (.word node)
  stackCell : memory (BitVec.ofNat w (base + 1)) = some (.word stackEnd)
  inheritedCell : memory (BitVec.ofNat w (base + 2)) = some (.word inherited)

@[expose] public def saveRankArcFrame (base : ℕ) : Stmt :=
  .seq (storeRankArcControl 4 0 base)
    (.seq (storeRankArcControl 5 0 (base + 1)) (storeRankArcControl 6 0 (base + 2)))

@[expose] public def restoreRankArcFrame (base : ℕ) : Stmt :=
  .seq (loadRankArcControl 4 4 base) (loadRankArcControl 5 5 (base + 1))

public theorem saveRankArcFrame_steps {w base : ℕ} {node stackEnd inherited : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fits : base + 2 < 2 ^ w)
    (nodeReg : σ.reg 4 = some (.word node)) (stackReg : σ.reg 5 = some (.word stackEnd))
    (inheritedReg : σ.reg 6 = some (.word inherited)) :
    ∃ out, Exec tape (saveRankArcFrame base) σ cursor 6 (.normal out cursor) ∧
      Steps (machineStep (saveRankArcFrame base).toProgram) tape (σ.at 0) cursor 6
        (out.at (saveRankArcFrame base).size) cursor ∧
      RankArcFrameMemory base node stackEnd inherited out.memory ∧
      (∀ address : ℕ, address < 2 ^ w → address ∉ Ico base (base + 3) →
        out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address)) ∧
      ∀ r : Register, r ≠ 0 → out.reg r = σ.reg r := by
  obtain ⟨withNode, putNode, storedNode, regsNode⟩ :=
    storeRankArcControl_exec (tape := tape) (cursor := cursor) (slot := base) 4 0 (by decide)
      (by omega) nodeReg
  obtain ⟨withStack, putStack, storedStack, regsStack⟩ :=
    storeRankArcControl_exec (tape := tape) (cursor := cursor) (slot := base + 1) 5 0 (by decide)
      (by omega) ((regsNode 5 (by decide)).trans stackReg)
  obtain ⟨out, putInherited, storedInherited, regsInherited⟩ :=
    storeRankArcControl_exec (tape := tape) (cursor := cursor) (slot := base + 2) 6 0 (by decide)
      fits ((regsStack 6 (by decide)).trans ((regsNode 6 (by decide)).trans inheritedReg))
  have run : Exec tape (saveRankArcFrame base) σ cursor 6 (.normal out cursor) :=
    Exec.seqNormal putNode (Exec.seqNormal putStack putInherited)
  have noAlias {a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (ne : a ≠ b) :
      BitVec.ofNat w a ≠ BitVec.ofNat w b := by
    intro eq
    apply ne
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq
  have baseToStack := noAlias (a := base) (b := base + 1) (by omega) (by omega) (by omega)
  have baseToInherited := noAlias (a := base) (b := base + 2) (by omega) fits (by omega)
  have stackToInherited := noAlias (a := base + 1) (b := base + 2) (by omega) fits (by omega)
  refine ⟨out, run, ?_, ⟨fits, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa [Reaches] using run.compile_correct (saveRankArcFrame base).toProgram 0
      (saveRankArcFrame base).contains_toProgram
  · simp [storedInherited, storedStack, storedNode, baseToInherited, baseToStack]
  · simp [storedInherited, storedStack, stackToInherited]
  · simp [storedInherited]
  · intro address width fresh
    have valid : ¬ (base ≤ address ∧ address < base + 3) := fresh
    have notNode := noAlias (a := address) (b := base) width (by omega) (by omega)
    have notStack := noAlias (a := address) (b := base + 1) width (by omega) (by omega)
    have notBit := noAlias (a := address) (b := base + 2) width fits (by omega)
    simp [storedInherited, storedStack, storedNode, notNode, notStack, notBit]
  · intro r notScratch
    exact (regsInherited r notScratch).trans ((regsStack r notScratch).trans (regsNode r notScratch))

public theorem restoreRankArcFrame_steps {w base : ℕ} {node stackEnd inherited : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (frame : RankArcFrameMemory base node stackEnd inherited σ.memory) :
    ∃ out, Exec tape (restoreRankArcFrame base) σ cursor 4 (.normal out cursor) ∧
      Steps (machineStep (restoreRankArcFrame base).toProgram) tape (σ.at 0) cursor 4
        (out.at (restoreRankArcFrame base).size) cursor ∧
      out.reg 4 = some (.word node) ∧ out.reg 5 = some (.word stackEnd) ∧
      out.reg 6 = σ.reg 6 ∧ out.memory = σ.memory := by
  have fits := frame.capacity
  obtain ⟨withNode, readNode, nodeReg, memNode, regsNode⟩ :=
    loadRankArcControl_exec (tape := tape) (cursor := cursor) (slot := base) 4 4
      (by omega) frame.nodeCell
  obtain ⟨out, readStack, stackReg, memStack, regsStack⟩ :=
    loadRankArcControl_exec (σ := withNode) (tape := tape) (cursor := cursor) (slot := base + 1) 5 5
      (by omega) (by rw [memNode]; exact frame.stackCell)
  have run : Exec tape (restoreRankArcFrame base) σ cursor 4 (.normal out cursor) :=
    Exec.seqNormal readNode readStack
  refine ⟨out, run, ?_, (regsStack 4 (by decide) (by decide)).trans nodeReg, stackReg,
    (regsStack 6 (by decide) (by decide)).trans (regsNode 6 (by decide) (by decide)),
    memStack.trans memNode⟩
  simpa [Reaches] using run.compile_correct (restoreRankArcFrame base).toProgram 0
    (restoreRankArcFrame base).contains_toProgram

#print axioms saveRankArcFrame_steps
#print axioms restoreRankArcFrame_steps

end BaselineAudit
