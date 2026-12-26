module

public import RedBlueArcRamAudit
import all RealRam

namespace UDG.Ram.Exec

public theorem loadRealValue {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (dst address : Register) {addr : BitVec w} {value : ℝ}
    (pointer : σ.reg address = some (.word addr)) (cell : σ.memory addr = some (.real value)) :
    Exec tape (.prim (.load .real dst address)) σ cursor 1
      (.normal (σ.writeRegisterValue dst (.real value)) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRegisterValue, setReg, registerResult,
    pointer, cell, Option.filter, matchesTag]

end UDG.Ram.Exec

namespace BaselineAudit

open UDG.Ram

public structure RedCenterMemory {w n : ℕ} (base : ℕ) (a b : Fin n → ℝ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : base + 2 * n < 2 ^ w
  xCells : ∀ i : Fin n, memory (BitVec.ofNat w (base + 2 * i.val)) = some (.real (a i))
  yCells : ∀ i : Fin n, memory (BitVec.ofNat w (base + 2 * i.val + 1)) = some (.real (b i))

@[expose] public def loadRedCenter : Stmt :=
  .seq (.prim (.wordConst 3 2)) (.seq (.prim (.wordBinary .mul 4 2 3))
    (.seq (.prim (.wordBinary .add 4 1 4)) (.seq (.prim (.load .real 1 4))
      (.seq (.prim (.wordConst 3 1)) (.seq (.prim (.wordBinary .add 4 4 3))
        (.prim (.load .real 2 4)))))))

private theorem loadRedCenter_exec {w n base : ℕ} {a b : Fin n → ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (i : Fin n) (array : RedCenterMemory base a b σ.memory)
    (pointer : σ.reg 1 = some (.word (BitVec.ofNat w base)))
    (rank : σ.reg 2 = some (.word (BitVec.ofNat w i.val))) :
    ∃ out, Exec tape loadRedCenter σ cursor 7 (.normal out cursor) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = some (.real (a i)) ∧
      out.reg 2 = some (.real (b i)) ∧ out.memory = σ.memory := by
  let address := base + 2 * i.val
  have cap := array.capacity
  have rankBound := i.isLt
  let s₁ := σ.writeWord 3 (BitVec.ofNat w 2)
  let s₂ := s₁.writeWord 4 (BitVec.ofNat w (2 * i.val))
  let s₃ := s₂.writeWord 4 (BitVec.ofNat w address)
  let s₄ := s₃.writeRegisterValue 1 (.real (a i))
  let s₅ := s₄.writeWord 3 (BitVec.ofNat w 1)
  let s₆ := s₅.writeWord 4 (BitVec.ofNat w (address + 1))
  let out := s₆.writeRegisterValue 2 (.real (b i))
  have c₂ : Exec tape (.prim (.wordConst 3 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordConst 3 (by omega)
  have mul : Exec tape (.prim (.wordBinary .mul 4 2 3)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .mul 4 2 3 (a := BitVec.ofNat w i.val) (b := BitVec.ofNat w 2)
      (by simpa [s₁, Store.writeWord] using rank) (by simp [s₁])
      (by simp [evalWordBinary, BitVec.ofNat_mul_ofNat, Nat.mul_comm])
  have add : Exec tape (.prim (.wordBinary .add 4 1 4)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .add 4 1 4 (a := BitVec.ofNat w base) (b := BitVec.ofNat w (2 * i.val))
      (by simpa [s₂, s₁, Store.writeWord] using pointer) (by simp [s₂])
      (by simp [address, evalWordBinary, BitVec.ofNat_add_ofNat])
  have x : Exec tape (.prim (.load .real 1 4)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.loadRealValue 1 4 (addr := BitVec.ofNat w address) (by simp [s₃]) (array.xCells i)
  have c₁ : Exec tape (.prim (.wordConst 3 1)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.wordConst 3 (by omega)
  have next : Exec tape (.prim (.wordBinary .add 4 4 3)) s₅ cursor 1 (.normal s₆ cursor) :=
    Exec.wordBinary .add 4 4 3 (a := BitVec.ofNat w address) (b := BitVec.ofNat w 1)
      (by simp [s₅, s₄, s₃, Store.writeWord, Store.writeRegisterValue]) (by simp [s₅])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have y : Exec tape (.prim (.load .real 2 4)) s₆ cursor 1 (.normal out cursor) :=
    Exec.loadRealValue 2 4 (addr := BitVec.ofNat w (address + 1)) (by simp [s₆]) (array.yCells i)
  refine ⟨out, Exec.seqNormal c₂ (Exec.seqNormal mul (Exec.seqNormal add
    (Exec.seqNormal x (Exec.seqNormal c₁ (Exec.seqNormal next y))))), ?_, ?_, ?_, rfl⟩
  all_goals simp [out, s₆, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord]

@[expose] public def evaluateIndexedRedArc : Stmt := .seq loadRedCenter evaluateRedArc

public theorem evaluateIndexedRedArc_steps {w n base : ℕ} {a b : Fin n → ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} {x : ℝ} (i : Fin n)
    (array : RedCenterMemory base a b σ.memory) (query : σ.reg 0 = some (.real x))
    (pointer : σ.reg 1 = some (.word (BitVec.ofNat w base)))
    (rank : σ.reg 2 = some (.word (BitVec.ofNat w i.val))) :
    let feasible := 0 ≤ 1 - (x - a i) ^ 2
    ∃ out : Store w,
      Exec tape evaluateIndexedRedArc σ cursor 16 (.normal out cursor) ∧
      Steps (machineStep evaluateIndexedRedArc.toProgram) tape (σ.at 0) cursor 16
        (out.at evaluateIndexedRedArc.size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide feasible)) ∧
      (feasible → out.reg 7 = some (.real (unitArcHeight (a i) (b i) x))) ∧
      (¬feasible → out.reg 7 = some (.word 0)) ∧ out.memory = σ.memory ∧ out.reg 0 = σ.reg 0 := by
  have cap := array.capacity
  have hasRank := i.isLt
  obtain ⟨loaded, read, reg0, reg1, reg2, memory⟩ :=
    loadRedCenter_exec (tape := tape) (cursor := cursor) i array pointer rank
  obtain ⟨out, evaluate, _, guard, valid, invalid, unchanged, in0, _, _⟩ :=
    evaluateRedArc_steps (tape := tape) (cursor := cursor) (reg0.trans query) reg1 reg2 (by omega)
  have run : Exec tape evaluateIndexedRedArc σ cursor 16 (.normal out cursor) :=
    Exec.seqNormal read evaluate
  refine ⟨out, run, ?_, guard, valid, invalid, unchanged.trans memory, in0.trans reg0⟩
  simpa [Reaches] using run.compile_correct evaluateIndexedRedArc.toProgram 0
    evaluateIndexedRedArc.contains_toProgram

#print axioms evaluateIndexedRedArc_steps

end BaselineAudit
