module

public import RedBlueIndexedArcAudit
import all IntervalSearchAudit

namespace BaselineAudit

open UDG.Ram

public structure RealCutMemory {w : ℕ} (cut : ℕ → ℝ) (base count : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : base + count ≤ 2 ^ w
  cells : ∀ i < count, memory (BitVec.ofNat w (base + i)) = some (.real (cut i))

public structure RealCutRegisters {w : ℕ} (σ : Store w) (lo len : ℕ) (query : ℝ)
    (base : ℕ) : Prop where
  lower : σ.reg 0 = some (.word (BitVec.ofNat w lo))
  length : σ.reg 1 = some (.word (BitVec.ofNat w len))
  queryReg : σ.reg 2 = some (.real query)
  arrayBase : σ.reg 3 = some (.word (BitVec.ofNat w base))

@[expose] public def realCutProbe : Stmt :=
  .seq (.prim (.wordConst 4 2))
    (.seq (.prim (.wordBinary .div 5 1 4))
      (.seq (.prim (.wordBinary .add 6 0 5))
        (.seq (.prim (.wordBinary .add 4 3 6))
          (.seq (.prim (.load .real 7 4)) (.prim (.realBinary .lt 7 7 2))))))

public theorem realCutProbe_steps {w base count lo len : ℕ} {cut : ℕ → ℝ} {query : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RealCutMemory cut base count σ.memory)
    (regs : RealCutRegisters σ lo len query base)
    (within : lo + len ≤ count) (nonempty : 0 < len)
    (lenFit : len < 2 ^ w) (twoFit : 2 < 2 ^ w) :
    let rank := lo + len / 2
    ∃ out : Store w,
      Exec tape realCutProbe σ cursor 6 (.normal out cursor) ∧
      Steps (machineStep realCutProbe.toProgram) tape (σ.at 0) cursor 6
        (out.at realCutProbe.size) cursor ∧
      RealCutRegisters out lo len query base ∧ out.memory = σ.memory ∧
      (∃ addr : BitVec w, out.reg 4 = some (.word addr) ∧ addr.toNat = base + rank) ∧
      out.reg 5 = some (.word (BitVec.ofNat w (len / 2))) ∧
      out.reg 6 = some (.word (BitVec.ofNat w rank)) ∧
      out.reg 7 = some (comparisonWord w (decide (cut rank < query))) := by
  let mid := len / 2
  let rank := lo + mid
  let address := base + rank
  have rankBound : rank < count := by dsimp [rank, mid]; omega
  have addressFit : address < 2 ^ w :=
    (Nat.add_lt_add_left rankBound base).trans_le array.capacity
  let s₁ := σ.writeWord 4 (BitVec.ofNat w 2)
  let s₂ := s₁.writeWord 5 (BitVec.ofNat w mid)
  let s₃ := s₂.writeWord 6 (BitVec.ofNat w rank)
  let s₄ := s₃.writeWord 4 (BitVec.ofNat w address)
  let s₅ := s₄.writeRegisterValue 7 (.real (cut rank))
  let out := s₅.writeRegisterValue 7 (comparisonWord w (decide (cut rank < query)))
  have constant : Exec tape (.prim (.wordConst 4 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordConst 4 twoFit
  have half : Exec tape (.prim (.wordBinary .div 5 1 4)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .div 5 1 4 (by simpa [s₁, Store.writeWord] using regs.length)
      (by simp [s₁]) (eval_div_two lenFit twoFit)
  have midpoint : Exec tape (.prim (.wordBinary .add 6 0 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .add 6 0 5 (b := BitVec.ofNat w mid)
      (by simpa [s₂, s₁, Store.writeWord] using regs.lower) (by simp [s₂])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, rank])
  have pointer : Exec tape (.prim (.wordBinary .add 4 3 6)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.wordBinary .add 4 3 6 (b := BitVec.ofNat w rank)
      (by simpa [s₃, s₂, s₁, Store.writeWord] using regs.arrayBase) (by simp [s₃])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, address])
  have read : Exec tape (.prim (.load .real 7 4)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.loadRealValue 7 4 (addr := BitVec.ofNat w address) (by simp [s₄])
      (array.cells rank rankBound)
  have compare : Exec tape (.prim (.realBinary .lt 7 7 2)) s₅ cursor 1 (.normal out cursor) :=
    Exec.realBinaryValue .lt 7 7 2 (by simp [s₅])
      (by simpa [s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord] using regs.queryReg)
      rfl
  have run : Exec tape realCutProbe σ cursor 6 (.normal out cursor) :=
    Exec.seqNormal constant (Exec.seqNormal half (Exec.seqNormal midpoint
      (Exec.seqNormal pointer (Exec.seqNormal read compare))))
  refine ⟨out, run, ?_, ⟨?_, ?_, ?_, ?_⟩, rfl, ⟨BitVec.ofNat w address, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [Reaches] using run.compile_correct realCutProbe.toProgram 0 realCutProbe.contains_toProgram
  · simpa [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord] using regs.lower
  · simpa [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord] using regs.length
  · simpa [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord] using regs.queryReg
  · simpa [out, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord] using regs.arrayBase
  · simp [out, s₅, s₄, Store.writeRegisterValue]
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt addressFit)
  · simp [out, s₅, s₄, s₃, s₂, Store.writeRegisterValue, Store.writeWord, mid]
  · simp [out, s₅, s₄, s₃, Store.writeRegisterValue, Store.writeWord, rank, mid]
  · simp [out, rank, mid]

#print axioms realCutProbe_steps

end BaselineAudit
