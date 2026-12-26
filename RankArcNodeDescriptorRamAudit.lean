module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

public inductive RankArcFieldMode
  | own | cover | hit

@[expose] public def RankArcFieldMode.offset : RankArcFieldMode → ℕ
  | .own => 4
  | .cover => 7
  | .hit => 10

public theorem RankArcFieldMode.offset_le (mode : RankArcFieldMode) : mode.offset ≤ 10 := by
  cases mode <;> decide

@[expose] public def selectRankArcNodeDescriptor (mode : RankArcFieldMode) : Stmt :=
  .seq (.prim (.wordConst 5 mode.offset)) (.prim (.wordBinary .add 4 4 5))

public theorem selectRankArcNodeDescriptor_steps {w node : ℕ} (mode : RankArcFieldMode)
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w node)))
    (descriptorFits : node + mode.offset + 2 < 2 ^ w) :
    ∃ out : Store w,
      Exec tape (selectRankArcNodeDescriptor mode) σ cursor 2 (.normal out cursor) ∧
      Steps (machineStep (selectRankArcNodeDescriptor mode).toProgram) tape (σ.at 0) cursor 2
        (out.at (selectRankArcNodeDescriptor mode).size) cursor ∧
      out.reg 4 = some (.word (BitVec.ofNat w (node + mode.offset))) ∧
      out.memory = σ.memory ∧ ∀ r : Register, r ≠ 4 → r ≠ 5 → out.reg r = σ.reg r := by
  let withOffset := σ.writeWord 5 (BitVec.ofNat w mode.offset)
  let out := withOffset.writeWord 4 (BitVec.ofNat w (node + mode.offset))
  have literal : Exec tape (.prim (.wordConst 5 mode.offset)) σ cursor 1
      (.normal withOffset cursor) :=
    Exec.wordConst 5 (by omega)
  have add : Exec tape (.prim (.wordBinary .add 4 4 5)) withOffset cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 4 4 5 (a := BitVec.ofNat w node) (b := BitVec.ofNat w mode.offset)
      (by simpa [withOffset, Store.writeWord] using pointer) (by simp [withOffset])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have run : Exec tape (selectRankArcNodeDescriptor mode) σ cursor 2 (.normal out cursor) :=
    Exec.seqNormal literal add
  refine ⟨out, run, ?_, by simp [out], rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct (selectRankArcNodeDescriptor mode).toProgram 0
      (selectRankArcNodeDescriptor mode).contains_toProgram
  · intro r notPointer notOffset
    simp [out, withOffset, Store.writeWord, notPointer, notOffset]

@[expose] public def loadRankArcChildPointer : Stmt :=
  .seq (.prim (.wordBinary .add 4 4 2)) (.prim (.load .word 4 4))

public theorem loadRankArcChildPointer_steps {w vectorBase count ordinal child : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (baseReg : σ.reg 4 = some (.word (BitVec.ofNat w vectorBase)))
    (ordinalReg : σ.reg 2 = some (.word (BitVec.ofNat w ordinal)))
    (ordinalIn : ordinal < count) (vectorFits : vectorBase + count ≤ 2 ^ w)
    (childFits : child < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w (vectorBase + ordinal)) = some (.word (BitVec.ofNat w child))) :
    ∃ out : Store w,
      Exec tape loadRankArcChildPointer σ cursor 2 (.normal out cursor) ∧
      Steps (machineStep loadRankArcChildPointer.toProgram) tape (σ.at 0) cursor 2
        (out.at loadRankArcChildPointer.size) cursor ∧
      out.reg 4 = some (.word (BitVec.ofNat w child)) ∧
      (BitVec.ofNat w (vectorBase + ordinal)).toNat = vectorBase + ordinal ∧
      (BitVec.ofNat w child).toNat = child ∧ out.memory = σ.memory ∧
      ∀ r : Register, r ≠ 4 → out.reg r = σ.reg r := by
  let addressed := σ.writeWord 4 (BitVec.ofNat w (vectorBase + ordinal))
  let out := addressed.writeWord 4 (BitVec.ofNat w child)
  have add : Exec tape (.prim (.wordBinary .add 4 4 2)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordBinary .add 4 4 2 baseReg ordinalReg (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have load : Exec tape (.prim (.load .word 4 4)) addressed cursor 1 (.normal out cursor) :=
    Exec.loadWord 4 4 (addr := BitVec.ofNat w (vectorBase + ordinal)) (by simp [addressed]) cell
  have run : Exec tape loadRankArcChildPointer σ cursor 2 (.normal out cursor) :=
    Exec.seqNormal add load
  have addressFits : vectorBase + ordinal < 2 ^ w := by omega
  refine ⟨out, run, ?_, by simp [out], ?_, ?_, rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct loadRankArcChildPointer.toProgram 0
      loadRankArcChildPointer.contains_toProgram
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt addressFits)
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt childFits)
  · intro r notPointer
    simp [out, addressed, Store.writeWord, notPointer]

#print axioms RankArcFieldMode.offset_le
#print axioms selectRankArcNodeDescriptor_steps
#print axioms loadRankArcChildPointer_steps

end BaselineAudit
