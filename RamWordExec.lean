module

public import RamStruct
import all RealRam

namespace UDG.Ram

@[expose] public def Store.writeWord {w : ℕ} (σ : Store w) (dst : Register) (v : BitVec w) :
    Store w :=
  {σ with reg := fun r ↦ if r = dst then some (.word v) else σ.reg r}

@[simp] public theorem Store.writeWord_reg_same {w : ℕ} (σ : Store w) (r : Register)
    (v : BitVec w) : (σ.writeWord r v).reg r = some (.word v) := by
  simp [Store.writeWord]

public theorem Store.writeWord_reg_other {w : ℕ} (σ : Store w) {r dst : Register}
    (v : BitVec w) (different : r ≠ dst) : (σ.writeWord dst v).reg r = σ.reg r := by
  simp [Store.writeWord, different]

@[simp] public theorem Store.writeWord_memory {w : ℕ} (σ : Store w) (dst : Register)
    (v : BitVec w) : (σ.writeWord dst v).memory = σ.memory := rfl

@[simp] public theorem Store.writeWord_twice {w : ℕ} (σ : Store w) (dst : Register)
    (a b : BitVec w) :
    (σ.writeWord dst a).writeWord dst b = σ.writeWord dst b := by
  simp only [Store.writeWord]
  congr 1
  funext r
  by_cases h : r = dst <;> simp [h]

@[expose] public def Store.writeCellWord {w : ℕ} (σ : Store w) (addr v : BitVec w) : Store w :=
  {σ with memory := fun i ↦ if i = addr then some (.word v) else σ.memory i}

namespace Exec

variable {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}

public theorem wordConst (dst : Register) {n : ℕ} (fits : n < 2 ^ w) :
    Exec tape (.prim (.wordConst dst n)) σ cursor 1
      (.normal (σ.writeWord dst (BitVec.ofNat w n)) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeWord, setReg, fits]

public theorem wordBinary (op : WordBinaryOp) (dst left right : Register)
    {a b result : BitVec w} (ha : σ.reg left = some (.word a))
    (hb : σ.reg right = some (.word b))
    (eval : evalWordBinary op (.word a) (.word b) = some (.word result)) :
    Exec tape (.prim (.wordBinary op dst left right)) σ cursor 1
      (.normal (σ.writeWord dst result) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeWord, setReg, registerResult, ha, hb, eval]

public theorem loadWord (dst address : Register) {addr v : BitVec w}
    (ha : σ.reg address = some (.word addr)) (hv : σ.memory addr = some (.word v)) :
    Exec tape (.prim (.load .word dst address)) σ cursor 1
      (.normal (σ.writeWord dst v) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeWord, setReg, registerResult, ha, hv, Option.filter,
    matchesTag]

public theorem storeWord (address src : Register) {addr v : BitVec w}
    (ha : σ.reg address = some (.word addr)) (hv : σ.reg src = some (.word v)) :
    Exec tape (.prim (.store address src)) σ cursor 1
      (.normal (σ.writeCellWord addr v) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeCellWord, ha, hv]

end Exec

#print axioms Exec.wordConst
#print axioms Exec.wordBinary
#print axioms Exec.loadWord
#print axioms Exec.storeWord

end UDG.Ram
