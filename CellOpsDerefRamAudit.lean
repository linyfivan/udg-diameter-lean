module

public import CellOpsRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def storeWordDeref (src ptrSlot off : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 src)
    (.seq (loadRankArcControl 1 7 ptrSlot)
      (.seq (.prim (.wordConst 2 off)) (.seq (.prim (.wordBinary .add 1 1 2)) (.prim (.store 1 0)))))

public theorem storeWordDeref_exec {w src ptrSlot off p : ℕ} {v : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (srcFits : src < 2 ^ w) (ptrFits : ptrSlot < 2 ^ w)
    (offFits : off < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w src) = some (.word v))
    (ptr : σ.memory (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape (storeWordDeref src ptrSlot off) σ cursor 7 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory (p + off) (.word v) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := src) (tape := tape)
    (cursor := cursor) 0 7 srcFits cell
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := ptrSlot) (tape := tape)
    (cursor := cursor) 1 7 ptrFits (by rw [m1]; exact ptr)
  let s3 := s2.writeWord 2 (BitVec.ofNat w off)
  have e3 : Exec tape (.prim (.wordConst 2 off)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 2 offFits
  let s4 := s3.writeWord 1 (BitVec.ofNat w (p + off))
  have e4 : Exec tape (.prim (.wordBinary .add 1 1 2)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 1 1 2 (a := BitVec.ofNat w p) (b := BitVec.ofNat w off)
      (by simp [s3, Store.writeWord, r1]) (by simp [s3]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e5 := Exec.storeWord (σ := s4) (tape := tape) (cursor := cursor) (v := v)
    (addr := BitVec.ofNat w (p + off)) 1 0 (by simp [s4])
    (by simp [s4, s3, Store.writeWord]; rw [f2 0 (by decide) (by decide)]; exact r0)
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5))), ?_⟩
  funext i
  simp [Store.writeCellWord, cellUpdate, s4, s3, m2, m1]

@[expose] public def derefRealCell (ptrSlot off dst : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 ptrSlot)
    (.seq (.prim (.wordConst 2 off))
      (.seq (.prim (.wordBinary .add 1 1 2))
        (.seq (.prim (.load .real 0 1)) (.seq (.prim (.wordConst 7 dst)) (.prim (.store 7 0))))))

public theorem derefRealCell_exec {w ptrSlot off dst p : ℕ} {x : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (ptrFits : ptrSlot < 2 ^ w) (offFits : off < 2 ^ w) (dstFits : dst < 2 ^ w)
    (ptr : σ.memory (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (cell : σ.memory (BitVec.ofNat w (p + off)) = some (.real x)) :
    ∃ out : Store w, Exec tape (derefRealCell ptrSlot off dst) σ cursor 7 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.real x) := by
  obtain ⟨s1, e1, r1, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := ptrSlot) (tape := tape)
    (cursor := cursor) 1 7 ptrFits ptr
  let s2 := s1.writeWord 2 (BitVec.ofNat w off)
  have e2 : Exec tape (.prim (.wordConst 2 off)) s1 cursor 1 (.normal s2 cursor) := Exec.wordConst 2 offFits
  let s3 := s2.writeWord 1 (BitVec.ofNat w (p + off))
  have e3 : Exec tape (.prim (.wordBinary .add 1 1 2)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .add 1 1 2 (a := BitVec.ofNat w p) (b := BitVec.ofNat w off)
      (by simp [s2, Store.writeWord, r1]) (by simp [s2]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s4 := s3.writeRegisterValue 0 (.real x)
  have e4 : Exec tape (.prim (.load .real 0 1)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.loadRealValue 0 1 (addr := BitVec.ofNat w (p + off)) (by simp [s3])
      (by simpa [s3, s2, m1] using cell)
  let s5 := s4.writeWord 7 (BitVec.ofNat w dst)
  have e5 : Exec tape (.prim (.wordConst 7 dst)) s4 cursor 1 (.normal s5 cursor) := Exec.wordConst 7 dstFits
  have e6 := Exec.storeRealValue (σ := s5) (tape := tape) (cursor := cursor) 7 0
    (pointer := BitVec.ofNat w dst) (value := x) (by simp [s5])
    (by simp [s5, s4, Store.writeWord, Store.writeRegisterValue])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, s5, s4, s3, s2, m1]

#print axioms storeWordDeref_exec
#print axioms derefRealCell_exec

end BaselineAudit
