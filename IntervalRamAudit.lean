module

public import IntervalRankAudit
public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def RankedRun.field (run : RankedRun) (field : Fin 3) : ℕ :=
  if field = 0 then run.start else if field = 1 then run.stop else run.before

public structure RankedRunMemory {w : ℕ} (runs : Array RankedRun) (base : ℕ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : base + 3 * runs.size < 2 ^ w
  valuesFit : ∀ i < runs.size, ∀ field, (rankedRunAt runs i).field field < 2 ^ w
  cells : ∀ i < runs.size, ∀ field : Fin 3,
    memory (BitVec.ofNat w (base + 3 * i + field.val)) =
      some (.word (BitVec.ofNat w ((rankedRunAt runs i).field field)))

public theorem RankedRunMemory.address_lt {w : ℕ} {runs : Array RankedRun} {base : ℕ}
    {memory : BitVec w → Option (Value w)} (array : RankedRunMemory runs base memory)
    {i : ℕ} (index : i < runs.size) (field : Fin 3) : base + 3 * i + field.val < 2 ^ w := by
  have h := field.isLt
  have cap := array.capacity
  omega

@[expose] public def runRecordAddress : Stmt :=
  .seq (.prim (.wordConst 4 3))
    (.seq (.prim (.wordBinary .mul 7 6 4))
      (.prim (.wordBinary .add 7 3 7)))

@[expose] public def loadRunStart : Stmt :=
  .seq runRecordAddress (.prim (.load .word 7 7))

public theorem runRecordAddress_exec {w : ℕ} {runs : Array RankedRun} {base i : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (index : i < runs.size)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (indexReg : σ.reg 6 = some (.word (BitVec.ofNat w i))) :
    Exec tape runRecordAddress σ cursor 3
      (.normal ((σ.writeWord 4 (BitVec.ofNat w 3)).writeWord 7
        (BitVec.ofNat w (base + 3 * i))) cursor) := by
  have cap := array.capacity
  have fitsThree : 3 < 2 ^ w := by
    have enough : 3 ≤ base + 3 * runs.size := by omega
    exact enough.trans_lt cap
  let s1 := σ.writeWord 4 (BitVec.ofNat w 3)
  let s2 := s1.writeWord 7 (BitVec.ofNat w (3 * i))
  let s3 := s2.writeWord 7 (BitVec.ofNat w (base + 3 * i))
  have a := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 4 fitsThree
  have b : Exec tape (.prim (.wordBinary .mul 7 6 4)) s1 cursor 1 (.normal s2 cursor) := by
    apply Exec.wordBinary (a := BitVec.ofNat w i) (b := BitVec.ofNat w 3)
    · simpa [s1, Store.writeWord] using indexReg
    · simp [s1]
    · simp [evalWordBinary, BitVec.ofNat_mul_ofNat, Nat.mul_comm]
  have c : Exec tape (.prim (.wordBinary .add 7 3 7)) s2 cursor 1 (.normal s3 cursor) := by
    apply Exec.wordBinary (a := BitVec.ofNat w base) (b := BitVec.ofNat w (3 * i))
    · simpa [s2, s1, Store.writeWord] using baseReg
    · simp [s2]
    · simp [evalWordBinary, BitVec.ofNat_add_ofNat]
  simpa [runRecordAddress, s3, s2, s1] using Exec.seqNormal a (Exec.seqNormal b c)

public theorem loadRunStart_exec {w : ℕ} {runs : Array RankedRun} {base i : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (array : RankedRunMemory runs base σ.memory) (index : i < runs.size)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (indexReg : σ.reg 6 = some (.word (BitVec.ofNat w i))) :
    Exec tape loadRunStart σ cursor 4
      (.normal ((σ.writeWord 4 (BitVec.ofNat w 3)).writeWord 7
        (BitVec.ofNat w (rankedRunAt runs i).start)) cursor) := by
  have h := runRecordAddress_exec (tape := tape) (cursor := cursor) array index baseReg indexReg
  have contents := array.cells i index 0
  simpa [loadRunStart, RankedRun.field] using Exec.seqNormal h
    (Exec.loadWord 7 7 (addr := BitVec.ofNat w (base + 3 * i))
      (v := BitVec.ofNat w (rankedRunAt runs i).start) (by simp)
      (by simpa [RankedRun.field] using contents))

@[expose] public def loadRunField (field : Fin 3) : Stmt :=
  .seq runRecordAddress
    (.seq (.prim (.wordConst 4 field.val))
      (.seq (.prim (.wordBinary .add 7 7 4)) (.prim (.load .word 7 7))))

public theorem loadRunField_exec {w : ℕ} {runs : Array RankedRun} {base i : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (field : Fin 3)
    (array : RankedRunMemory runs base σ.memory) (index : i < runs.size)
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w base)))
    (indexReg : σ.reg 6 = some (.word (BitVec.ofNat w i))) :
    Exec tape (loadRunField field) σ cursor 6
      (.normal ((σ.writeWord 4 (BitVec.ofNat w field.val)).writeWord 7
        (BitVec.ofNat w ((rankedRunAt runs i).field field))) cursor) := by
  let s := (σ.writeWord 4 (BitVec.ofNat w 3)).writeWord 7 (BitVec.ofNat w (base + 3 * i))
  let off := s.writeWord 4 (BitVec.ofNat w field.val)
  let addr := off.writeWord 7 (BitVec.ofNat w (base + 3 * i + field.val))
  have fit := array.address_lt index field
  have fieldFit : field.val < 2 ^ w := by omega
  have a := runRecordAddress_exec (tape := tape) (cursor := cursor) array index baseReg indexReg
  have b := Exec.wordConst (σ := s) (tape := tape) (cursor := cursor) 4 fieldFit
  have c : Exec tape (.prim (.wordBinary .add 7 7 4)) off cursor 1 (.normal addr cursor) :=
    Exec.wordBinary .add 7 7 4 (a := BitVec.ofNat w (base + 3 * i)) (b := BitVec.ofNat w field.val)
      (by simp [off, s, Store.writeWord]) (by simp [off])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have d := Exec.loadWord (σ := addr) (tape := tape) (cursor := cursor) 7 7
    (by simp [addr] : addr.reg 7 = some (.word (BitVec.ofNat w (base + 3 * i + field.val))))
    (by exact array.cells i index field)
  have collapse : addr.writeWord 7 (BitVec.ofNat w ((rankedRunAt runs i).field field)) =
      (σ.writeWord 4 (BitVec.ofNat w field.val)).writeWord 7
        (BitVec.ofNat w ((rankedRunAt runs i).field field)) := by
    simp only [addr, off, s, Store.writeWord]
    congr 1
    funext r
    by_cases h : r = 7 <;> by_cases h' : r = 4 <;> simp [h, h']
  rw [collapse] at d
  exact Exec.seqNormal a (Exec.seqNormal b (Exec.seqNormal c d))

#print axioms RankedRunMemory.address_lt
#print axioms runRecordAddress_exec
#print axioms loadRunStart_exec
#print axioms loadRunField_exec

end BaselineAudit
