module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def loadRankArcControl (dst scratch : Register) (slot : ℕ) : Stmt :=
  .seq (.prim (.wordConst scratch slot)) (.prim (.load .word dst scratch))

@[expose] public def storeRankArcControl (src scratch : Register) (slot : ℕ) : Stmt :=
  .seq (.prim (.wordConst scratch slot)) (.prim (.store scratch src))

public theorem loadRankArcControl_exec {w slot : ℕ} {value : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (dst scratch : Register) (fits : slot < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w slot) = some (.word value)) :
    ∃ out, Exec tape (loadRankArcControl dst scratch slot) σ cursor 2 (.normal out cursor) ∧
      out.reg dst = some (.word value) ∧ out.memory = σ.memory ∧
      ∀ r : Register, r ≠ dst → r ≠ scratch → out.reg r = σ.reg r := by
  let addressed := σ.writeWord scratch (BitVec.ofNat w slot)
  let out := addressed.writeWord dst value
  have putAddress : Exec tape (.prim (.wordConst scratch slot)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordConst scratch fits
  have read : Exec tape (.prim (.load .word dst scratch)) addressed cursor 1 (.normal out cursor) :=
    Exec.loadWord dst scratch (addr := BitVec.ofNat w slot) (by simp [addressed]) cell
  refine ⟨out, Exec.seqNormal putAddress read, by simp [out], rfl, ?_⟩
  intro r notTarget notScratch
  simp [out, addressed, Store.writeWord, notTarget, notScratch]

public theorem storeRankArcControl_exec {w slot : ℕ} {value : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (src scratch : Register) (sourceLive : src ≠ scratch)
    (fits : slot < 2 ^ w) (source : σ.reg src = some (.word value)) :
    ∃ out, Exec tape (storeRankArcControl src scratch slot) σ cursor 2 (.normal out cursor) ∧
      out.memory = (fun address ↦ if address = BitVec.ofNat w slot
        then some (.word value) else σ.memory address) ∧
      ∀ r : Register, r ≠ scratch → out.reg r = σ.reg r := by
  let addressed := σ.writeWord scratch (BitVec.ofNat w slot)
  let out := addressed.writeCellWord (BitVec.ofNat w slot) value
  have putAddress : Exec tape (.prim (.wordConst scratch slot)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordConst scratch fits
  have putValue : Exec tape (.prim (.store scratch src)) addressed cursor 1 (.normal out cursor) :=
    Exec.storeWord scratch src (addr := BitVec.ofNat w slot) (by simp [addressed])
      (by simpa [addressed, Store.writeWord, sourceLive] using source)
  refine ⟨out, Exec.seqNormal putAddress putValue, rfl, ?_⟩
  intro r notScratch
  simp [out, addressed, Store.writeCellWord, Store.writeWord, notScratch]

#print axioms loadRankArcControl_exec
#print axioms storeRankArcControl_exec

end BaselineAudit
