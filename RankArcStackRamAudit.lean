module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def pushRankArcWork : Stmt :=
  .seq (.prim (.store 5 4))
    (.seq (.prim (.wordConst 7 1))
      (.seq (.prim (.wordBinary .add 5 5 7))
        (.seq (.prim (.store 5 6)) (.prim (.wordBinary .add 5 5 7)))))

@[expose] public def popRankArcWork : Stmt :=
  .seq (.prim (.wordConst 7 1))
    (.seq (.prim (.wordBinary .sub 5 5 7))
      (.seq (.prim (.load .word 6 5))
        (.seq (.prim (.wordBinary .sub 5 5 7)) (.prim (.load .word 4 5)))))

public theorem pushRankArcWork_steps {w base : ℕ} {node inherited : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fits : base + 2 < 2 ^ w)
    (pointer : σ.reg 5 = some (.word (BitVec.ofNat w base)))
    (nodeReg : σ.reg 4 = some (.word node)) (ancestor : σ.reg 6 = some (.word inherited)) :
    ∃ out, Exec tape pushRankArcWork σ cursor 5 (.normal out cursor) ∧
      Steps (machineStep pushRankArcWork.toProgram) tape (σ.at 0) cursor 5
        (out.at pushRankArcWork.size) cursor ∧
      out.reg 5 = some (.word (BitVec.ofNat w (base + 2))) ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (base + 1) then some (.word inherited)
        else if address = BitVec.ofNat w base then some (.word node) else σ.memory address) ∧
      ∀ r, r ≠ 5 → r ≠ 7 → out.reg r = σ.reg r := by
  let s₁ := σ.writeCellWord (BitVec.ofNat w base) node
  let s₂ := s₁.writeWord 7 (BitVec.ofNat w 1)
  let s₃ := s₂.writeWord 5 (BitVec.ofNat w (base + 1))
  let s₄ := s₃.writeCellWord (BitVec.ofNat w (base + 1)) inherited
  let out := s₄.writeWord 5 (BitVec.ofNat w (base + 2))
  have putNode : Exec tape (.prim (.store 5 4)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.storeWord 5 4 pointer nodeReg
  have one : Exec tape (.prim (.wordConst 7 1)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordConst 7 (by omega)
  have advance : Exec tape (.prim (.wordBinary .add 5 5 7)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .add 5 5 7 (a := BitVec.ofNat w base) (b := BitVec.ofNat w 1)
      (by simpa [s₂, s₁, Store.writeCellWord, Store.writeWord] using pointer) (by simp [s₂])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have putBit : Exec tape (.prim (.store 5 6)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.storeWord 5 6 (addr := BitVec.ofNat w (base + 1)) (by simp [s₃])
      (by simpa [s₃, s₂, s₁, Store.writeCellWord, Store.writeWord] using ancestor)
  have advanceMore : Exec tape (.prim (.wordBinary .add 5 5 7)) s₄ cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 5 5 7 (a := BitVec.ofNat w (base + 1)) (b := BitVec.ofNat w 1)
      (by simp [s₄, s₃, Store.writeCellWord]) (by simp [s₄, s₃, s₂, Store.writeCellWord, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have run : Exec tape pushRankArcWork σ cursor 5 (.normal out cursor) :=
    Exec.seqNormal putNode (Exec.seqNormal one (Exec.seqNormal advance (Exec.seqNormal putBit advanceMore)))
  refine ⟨out, run, ?_, by simp [out], rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct pushRankArcWork.toProgram 0 pushRankArcWork.contains_toProgram
  · intro r notCursor notOne
    simp [out, s₄, s₃, s₂, s₁, Store.writeCellWord, Store.writeWord, notCursor, notOne]

public theorem popRankArcWork_steps {w base : ℕ} {node inherited : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fits : base + 2 < 2 ^ w)
    (pointer : σ.reg 5 = some (.word (BitVec.ofNat w (base + 2))))
    (nodeCell : σ.memory (BitVec.ofNat w base) = some (.word node))
    (ancestorCell : σ.memory (BitVec.ofNat w (base + 1)) = some (.word inherited)) :
    ∃ out, Exec tape popRankArcWork σ cursor 5 (.normal out cursor) ∧
      Steps (machineStep popRankArcWork.toProgram) tape (σ.at 0) cursor 5
        (out.at popRankArcWork.size) cursor ∧
      out.reg 4 = some (.word node) ∧ out.reg 6 = some (.word inherited) ∧
      out.reg 5 = some (.word (BitVec.ofNat w base)) ∧ out.memory = σ.memory ∧
      ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  have oneFits : 1 < 2 ^ w := by omega
  let s₁ := σ.writeWord 7 (BitVec.ofNat w 1)
  let s₂ := s₁.writeWord 5 (BitVec.ofNat w (base + 1))
  let s₃ := s₂.writeWord 6 inherited
  let s₄ := s₃.writeWord 5 (BitVec.ofNat w base)
  let out := s₄.writeWord 4 node
  have one : Exec tape (.prim (.wordConst 7 1)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordConst 7 oneFits
  have retreat : Exec tape (.prim (.wordBinary .sub 5 5 7)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .sub 5 5 7 (a := BitVec.ofNat w (base + 2)) (b := BitVec.ofNat w 1)
      (by simpa [s₁, Store.writeWord] using pointer) (by simp [s₁])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega : 1 ≤ base + 2)])
  have getBit : Exec tape (.prim (.load .word 6 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.loadWord 6 5 (addr := BitVec.ofNat w (base + 1)) (by simp [s₂]) ancestorCell
  have retreatMore : Exec tape (.prim (.wordBinary .sub 5 5 7)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.wordBinary .sub 5 5 7 (a := BitVec.ofNat w (base + 1)) (b := BitVec.ofNat w 1)
      (by simp [s₃, s₂, Store.writeWord]) (by simp [s₃, s₂, s₁, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega : 1 ≤ base + 1)])
  have getNode : Exec tape (.prim (.load .word 4 5)) s₄ cursor 1 (.normal out cursor) :=
    Exec.loadWord 4 5 (addr := BitVec.ofNat w base) (by simp [s₄]) nodeCell
  have run : Exec tape popRankArcWork σ cursor 5 (.normal out cursor) :=
    Exec.seqNormal one (Exec.seqNormal retreat (Exec.seqNormal getBit (Exec.seqNormal retreatMore getNode)))
  refine ⟨out, run, ?_, by simp [out], by simp [out, s₄, s₃, Store.writeWord],
    by simp [out, s₄, Store.writeWord], rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct popRankArcWork.toProgram 0 popRankArcWork.contains_toProgram
  · intro r notNode notCursor notBit notOne
    simp [out, s₄, s₃, s₂, s₁, Store.writeWord, notNode, notCursor, notBit, notOne]

#print axioms pushRankArcWork_steps
#print axioms popRankArcWork_steps

end BaselineAudit
