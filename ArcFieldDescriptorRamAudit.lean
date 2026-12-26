module

public import RealCutProbeRamAudit

namespace BaselineAudit

open UDG.Ram

public structure ArcFieldDescriptorMemory {w : ℕ} (descriptor count endBase centerBase : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : descriptor + 2 < 2 ^ w
  countCell : memory (BitVec.ofNat w descriptor) = some (.word (BitVec.ofNat w count))
  endpointCell : memory (BitVec.ofNat w (descriptor + 1)) = some (.word (BitVec.ofNat w endBase))
  centerCell : memory (BitVec.ofNat w (descriptor + 2)) = some (.word (BitVec.ofNat w centerBase))

@[expose] public def prepareArcFieldDescriptor (header querySlot : ℕ) : Stmt :=
  .seq (.prim (.load .word 1 4))
    (.seq (.prim (.wordConst 5 1))
      (.seq (.prim (.wordBinary .add 4 4 5))
        (.seq (.prim (.load .word 3 4))
          (.seq (.prim (.wordBinary .add 4 4 5))
            (.seq (.prim (.load .word 6 4))
              (.seq (.prim (.wordConst 4 querySlot))
                (.seq (.prim (.load .real 2 4))
                  (.seq (.prim (.wordConst 4 (header + 1)))
                    (.seq (.prim (.store 4 6)) (.prim (.wordConst 0 0)))))))))))

public theorem prepareArcFieldDescriptor_steps {w descriptor count endBase centerBase header querySlot : ℕ}
    {x : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (layout : ArcFieldDescriptorMemory descriptor count endBase centerBase σ.memory)
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w descriptor)))
    (queryFits : querySlot < 2 ^ w)
    (queryCell : σ.memory (BitVec.ofNat w querySlot) = some (.real x))
    (headerFits : header + 1 < 2 ^ w) :
    ∃ out : Store w,
      Exec tape (prepareArcFieldDescriptor header querySlot) σ cursor 11 (.normal out cursor) ∧
      Steps (machineStep (prepareArcFieldDescriptor header querySlot).toProgram) tape (σ.at 0) cursor 11
        (out.at (prepareArcFieldDescriptor header querySlot).size) cursor ∧
      RealCutRegisters out 0 count x endBase ∧ out.reg 7 = σ.reg 7 ∧
      out.memory = fun address ↦ if address = BitVec.ofNat w (header + 1)
        then some (.word (BitVec.ofNat w centerBase)) else σ.memory address := by
  let s₁ := σ.writeWord 1 (BitVec.ofNat w count)
  let s₂ := s₁.writeWord 5 (BitVec.ofNat w 1)
  let s₃ := s₂.writeWord 4 (BitVec.ofNat w (descriptor + 1))
  let s₄ := s₃.writeWord 3 (BitVec.ofNat w endBase)
  let s₅ := s₄.writeWord 4 (BitVec.ofNat w (descriptor + 2))
  let s₆ := s₅.writeWord 6 (BitVec.ofNat w centerBase)
  let s₇ := s₆.writeWord 4 (BitVec.ofNat w querySlot)
  let s₈ := s₇.writeRegisterValue 2 (.real x)
  let s₉ := s₈.writeWord 4 (BitVec.ofNat w (header + 1))
  let s₁₀ := s₉.writeCellWord (BitVec.ofNat w (header + 1)) (BitVec.ofNat w centerBase)
  let out := s₁₀.writeWord 0 0
  have countRead : Exec tape (.prim (.load .word 1 4)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.loadWord 1 4 pointer layout.countCell
  have one : Exec tape (.prim (.wordConst 5 1)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordConst 5 (by
      have capacity := layout.capacity
      omega)
  have endpointAddress : Exec tape (.prim (.wordBinary .add 4 4 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .add 4 4 5 (a := BitVec.ofNat w descriptor) (b := BitVec.ofNat w 1)
      (by simp [s₂, s₁, Store.writeWord, pointer]) (by simp [s₂])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have endpointRead : Exec tape (.prim (.load .word 3 4)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.loadWord 3 4 (addr := BitVec.ofNat w (descriptor + 1)) (by simp [s₃]) layout.endpointCell
  have centerAddress : Exec tape (.prim (.wordBinary .add 4 4 5)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.wordBinary .add 4 4 5 (a := BitVec.ofNat w (descriptor + 1)) (b := BitVec.ofNat w 1)
      (by simp [s₄, s₃, Store.writeWord]) (by simp [s₄, s₃, s₂, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have centerRead : Exec tape (.prim (.load .word 6 4)) s₅ cursor 1 (.normal s₆ cursor) :=
    Exec.loadWord 6 4 (addr := BitVec.ofNat w (descriptor + 2)) (by simp [s₅]) layout.centerCell
  have queryAddress : Exec tape (.prim (.wordConst 4 querySlot)) s₆ cursor 1 (.normal s₇ cursor) :=
    Exec.wordConst 4 queryFits
  have queryRead : Exec tape (.prim (.load .real 2 4)) s₇ cursor 1 (.normal s₈ cursor) :=
    Exec.loadRealValue 2 4 (addr := BitVec.ofNat w querySlot) (by simp [s₇]) queryCell
  have headerAddress : Exec tape (.prim (.wordConst 4 (header + 1))) s₈ cursor 1 (.normal s₉ cursor) :=
    Exec.wordConst 4 headerFits
  have headerWrite : Exec tape (.prim (.store 4 6)) s₉ cursor 1 (.normal s₁₀ cursor) :=
    Exec.storeWord 4 6 (addr := BitVec.ofNat w (header + 1)) (v := BitVec.ofNat w centerBase)
      (by simp [s₉]) (by simp [s₉, s₈, s₇, s₆, Store.writeRegisterValue, Store.writeWord])
  have initLower : Exec tape (.prim (.wordConst 0 0)) s₁₀ cursor 1 (.normal out cursor) :=
    Exec.wordConst 0 (Nat.two_pow_pos w)
  have run : Exec tape (prepareArcFieldDescriptor header querySlot) σ cursor 11 (.normal out cursor) :=
    Exec.seqNormal countRead (Exec.seqNormal one (Exec.seqNormal endpointAddress
      (Exec.seqNormal endpointRead (Exec.seqNormal centerAddress (Exec.seqNormal centerRead
        (Exec.seqNormal queryAddress (Exec.seqNormal queryRead (Exec.seqNormal headerAddress
          (Exec.seqNormal headerWrite initLower)))))))))
  refine ⟨out, run, ?_, ?_, ?_, rfl⟩
  · simpa [Reaches] using run.compile_correct (prepareArcFieldDescriptor header querySlot).toProgram 0
      (prepareArcFieldDescriptor header querySlot).contains_toProgram
  · constructor <;>
      simp [out, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁,
        Store.writeCellWord, Store.writeRegisterValue, Store.writeWord]
  · simp [out, s₁₀, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁,
      Store.writeCellWord, Store.writeRegisterValue, Store.writeWord]

#print axioms prepareArcFieldDescriptor_steps

end BaselineAudit
