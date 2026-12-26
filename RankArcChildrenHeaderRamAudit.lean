module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

public structure RankArcChildrenHeaderMemory {w : ℕ} (node count vectorBase : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  addressFits : node + 3 < 2 ^ w
  countFits : count < 2 ^ w
  vectorBaseFits : vectorBase < 2 ^ w
  countCell : memory (BitVec.ofNat w (node + 2)) = some (.word (BitVec.ofNat w count))
  vectorBaseCell : memory (BitVec.ofNat w (node + 3)) = some (.word (BitVec.ofNat w vectorBase))

@[expose] public def loadRankArcChildrenHeader : Stmt :=
  .seq (.prim (.wordConst 2 2))
    (.seq (.prim (.wordBinary .add 3 4 2))
      (.seq (.prim (.load .word 0 3))
        (.seq (.prim (.wordConst 2 1))
          (.seq (.prim (.wordBinary .add 3 3 2)) (.prim (.load .word 1 3))))))

public theorem loadRankArcChildrenHeader_steps {w node count vectorBase : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (layout : RankArcChildrenHeaderMemory node count vectorBase σ.memory)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w node))) :
    ∃ out : Store w,
      Exec tape loadRankArcChildrenHeader σ cursor 6 (.normal out cursor) ∧
      Steps (machineStep loadRankArcChildrenHeader.toProgram) tape (σ.at 0) cursor 6
        (out.at loadRankArcChildrenHeader.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w vectorBase)) ∧
      (BitVec.ofNat w count).toNat = count ∧ (BitVec.ofNat w vectorBase).toNat = vectorBase ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧ out.reg 6 = σ.reg 6 ∧ out.reg 7 = σ.reg 7 ∧
      out.memory = σ.memory ∧ out.reg 2 = some (.word 1) := by
  have addressFits := layout.addressFits
  let s₁ := σ.writeWord 2 (BitVec.ofNat w 2)
  let s₂ := s₁.writeWord 3 (BitVec.ofNat w (node + 2))
  let s₃ := s₂.writeWord 0 (BitVec.ofNat w count)
  let s₄ := s₃.writeWord 2 (BitVec.ofNat w 1)
  let s₅ := s₄.writeWord 3 (BitVec.ofNat w (node + 3))
  let out := s₅.writeWord 1 (BitVec.ofNat w vectorBase)
  have two : Exec tape (.prim (.wordConst 2 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordConst 2 (by omega)
  have countAddress : Exec tape (.prim (.wordBinary .add 3 4 2)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .add 3 4 2 (a := BitVec.ofNat w node) (b := BitVec.ofNat w 2)
      (by simpa [s₁, Store.writeWord] using pointer) (by simp [s₁])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have readCount : Exec tape (.prim (.load .word 0 3)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.loadWord 0 3 (addr := BitVec.ofNat w (node + 2)) (by simp [s₂]) layout.countCell
  have one : Exec tape (.prim (.wordConst 2 1)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.wordConst 2 (by omega)
  have baseAddress : Exec tape (.prim (.wordBinary .add 3 3 2)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.wordBinary .add 3 3 2 (a := BitVec.ofNat w (node + 2)) (b := BitVec.ofNat w 1)
      (by simp [s₄, s₃, s₂, Store.writeWord]) (by simp [s₄])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have readBase : Exec tape (.prim (.load .word 1 3)) s₅ cursor 1 (.normal out cursor) :=
    Exec.loadWord 1 3 (addr := BitVec.ofNat w (node + 3)) (by simp [s₅]) layout.vectorBaseCell
  have run : Exec tape loadRankArcChildrenHeader σ cursor 6 (.normal out cursor) :=
    Exec.seqNormal two (Exec.seqNormal countAddress (Exec.seqNormal readCount
      (Exec.seqNormal one (Exec.seqNormal baseAddress readBase))))
  refine ⟨out, run, ?_, ?_, by simp [out], ?_, ?_, ?_⟩
  · simpa [Reaches] using run.compile_correct loadRankArcChildrenHeader.toProgram 0
      loadRankArcChildrenHeader.contains_toProgram
  · simp [out, s₅, s₄, s₃, Store.writeWord]
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt layout.countFits)
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt layout.vectorBaseFits)
  · simp [out, s₅, s₄, s₃, s₂, s₁, Store.writeWord]

#print axioms loadRankArcChildrenHeader_steps

end BaselineAudit
