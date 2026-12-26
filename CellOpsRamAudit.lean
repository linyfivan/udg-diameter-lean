module

public import LowerEnvelopeScanRamAudit
public import ArcFieldEmitRamAudit
public import RedBlueIndexedArcAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def copyWordCell (src dst : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 src) (storeRankArcControl 0 7 dst)

public theorem copyWordCell_exec {w src dst : ℕ} {v : BitVec w} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (srcFits : src < 2 ^ w) (dstFits : dst < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w src) = some (.word v)) :
    ∃ out : Store w, Exec tape (copyWordCell src dst) σ cursor 4 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word v) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := src) (tape := tape)
    (cursor := cursor) 0 7 srcFits cell
  obtain ⟨s2, e2, m2, _⟩ := storeRankArcControl_exec (σ := s1) (slot := dst) (tape := tape)
    (cursor := cursor) 0 7 (by decide) dstFits r0
  exact ⟨s2, Exec.seqNormal e1 e2, by rw [m2, m1]; rfl⟩

@[expose] public def copyRealCell (src dst : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 src))
    (.seq (.prim (.load .real 0 7)) (.seq (.prim (.wordConst 7 dst)) (.prim (.store 7 0))))

public theorem copyRealCell_exec {w src dst : ℕ} {x : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (srcFits : src < 2 ^ w) (dstFits : dst < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w src) = some (.real x)) :
    ∃ out : Store w, Exec tape (copyRealCell src dst) σ cursor 4 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.real x) := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w src)
  have e1 : Exec tape (.prim (.wordConst 7 src)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 7 srcFits
  let s2 := s1.writeRegisterValue 0 (.real x)
  have e2 : Exec tape (.prim (.load .real 0 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w src) (by simp [s1]) (by simpa [s1] using cell)
  let s3 := s2.writeWord 7 (BitVec.ofNat w dst)
  have e3 : Exec tape (.prim (.wordConst 7 dst)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 7 dstFits
  have e4 := Exec.storeRealValue (σ := s3) (tape := tape) (cursor := cursor) 7 0
    (pointer := BitVec.ofNat w dst) (value := x) (by simp [s3])
    (by simp [s3, s2, Store.writeWord, Store.writeRegisterValue])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, s3, s2, s1]

@[expose] public def derefWordCell (ptrSlot off dst : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 ptrSlot)
    (.seq (.prim (.wordConst 2 off))
      (.seq (.prim (.wordBinary .add 1 1 2))
        (.seq (.prim (.load .word 0 1)) (storeRankArcControl 0 7 dst))))

public theorem derefWordCell_exec {w ptrSlot off dst p : ℕ} {v : BitVec w} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (ptrFits : ptrSlot < 2 ^ w) (offFits : off < 2 ^ w)
    (dstFits : dst < 2 ^ w)
    (ptr : σ.memory (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (cell : σ.memory (BitVec.ofNat w (p + off)) = some (.word v)) :
    ∃ out : Store w, Exec tape (derefWordCell ptrSlot off dst) σ cursor 7 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word v) := by
  obtain ⟨s1, e1, r1, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := ptrSlot) (tape := tape)
    (cursor := cursor) 1 7 ptrFits ptr
  let s2 := s1.writeWord 2 (BitVec.ofNat w off)
  have e2 : Exec tape (.prim (.wordConst 2 off)) s1 cursor 1 (.normal s2 cursor) := Exec.wordConst 2 offFits
  let s3 := s2.writeWord 1 (BitVec.ofNat w (p + off))
  have e3 : Exec tape (.prim (.wordBinary .add 1 1 2)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .add 1 1 2 (a := BitVec.ofNat w p) (b := BitVec.ofNat w off) (by simp [s2, Store.writeWord, r1]) (by simp [s2])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s4 := s3.writeWord 0 v
  have e4 : Exec tape (.prim (.load .word 0 1)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.loadWord 0 1 (addr := BitVec.ofNat w (p + off)) (by simp [s3]) (by simpa [s3, s2, m1] using cell)
  obtain ⟨s5, e5, m5, _⟩ := storeRankArcControl_exec (σ := s4) (slot := dst) (tape := tape)
    (cursor := cursor) (value := v) 0 7 (by decide) dstFits (by simp [s4])
  refine ⟨s5, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5))), ?_⟩
  rw [m5]
  funext i
  simp [cellUpdate, s4, s3, s2, m1]

@[expose] public def addRepeat : ℕ → Stmt
  | 0 => .prim (.wordConst 2 0)
  | k + 1 => .seq (.prim (.wordBinary .add 0 0 1)) (addRepeat k)

public theorem addRepeat_exec {w : ℕ} {tape : BitTape} {cursor : ℕ} (twoFits : 2 < 2 ^ w) :
    ∀ (k : ℕ) (σ : Store w) (a b : ℕ), σ.reg 0 = some (.word (BitVec.ofNat w a)) →
      σ.reg 1 = some (.word (BitVec.ofNat w b)) →
      ∃ out : Store w, Exec tape (addRepeat k) σ cursor (k + 1) (.normal out cursor) ∧
        out.reg 0 = some (.word (BitVec.ofNat w (a + k * b))) ∧ out.memory = σ.memory
  | 0, σ, a, _, r0, _ =>
    ⟨_, Exec.wordConst 2 (by omega), by simp [Store.writeWord, r0], by simp⟩
  | k + 1, σ, a, b, r0, r1 => by
    let s1 := σ.writeWord 0 (BitVec.ofNat w (a + b))
    have e1 : Exec tape (.prim (.wordBinary .add 0 0 1)) σ cursor 1 (.normal s1 cursor) :=
      Exec.wordBinary .add 0 0 1 r0 r1 (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
    obtain ⟨out, run, o0, om⟩ := addRepeat_exec twoFits k s1 (a + b) b (by simp [s1])
      (by simp [s1, Store.writeWord, r1])
    refine ⟨out, ?_, by rw [o0, show a + b + k * b = a + (k + 1) * b by ring], by rw [om]; simp [s1]⟩
    have := Exec.seqNormal e1 run
    rwa [show 1 + (k + 1) = k + 1 + 1 by omega] at this

@[expose] public def bumpCell (dst aSlot bSlot mult : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot) (.seq (addRepeat mult) (storeRankArcControl 0 7 dst)))

public theorem bumpCell_exec {w dst aSlot bSlot mult a b : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (twoFits : 2 < 2 ^ w) (aFits : aSlot < 2 ^ w) (bFits : bSlot < 2 ^ w)
    (dstFits : dst < 2 ^ w)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : σ.memory (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) :
    ∃ out : Store w, Exec tape (bumpCell dst aSlot bSlot mult) σ cursor (mult + 7) (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w (a + mult * b))) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
    (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
  obtain ⟨s3, e3, s3r0, m3⟩ := addRepeat_exec (tape := tape) (cursor := cursor) twoFits mult s2 a b
    (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) 0 7 (by decide) dstFits s3r0
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4))
  rw [show 2 + (2 + (mult + 1 + 2)) = mult + 7 by omega] at run
  refine ⟨s4, run, ?_⟩
  rw [m4, m3, m2, m1]
  rfl

@[expose] public def addConstCell (dst aSlot k : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (.prim (.wordConst 1 k)) (.seq (.prim (.wordBinary .add 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem addConstCell_exec {w dst aSlot k a : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (aFits : aSlot < 2 ^ w) (kFits : k < 2 ^ w) (dstFits : dst < 2 ^ w)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a))) :
    ∃ out : Store w, Exec tape (addConstCell dst aSlot k) σ cursor 6 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w (a + k))) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  let s2 := s1.writeWord 1 (BitVec.ofNat w k)
  have e2 : Exec tape (.prim (.wordConst 1 k)) s1 cursor 1 (.normal s2 cursor) := Exec.wordConst 1 kFits
  let s3 := s2.writeWord 0 (BitVec.ofNat w (a + k))
  have e3 : Exec tape (.prim (.wordBinary .add 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .add 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w k) (by simp [s2, Store.writeWord, r0]) (by simp [s2])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := BitVec.ofNat w (a + k)) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, s3, s2, m1]

@[expose] public def subConstCell (dst aSlot k : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (.prim (.wordConst 1 k)) (.seq (.prim (.wordBinary .sub 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem subConstCell_exec {w dst aSlot k a : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (aFits : aSlot < 2 ^ w) (kFits : k < 2 ^ w) (dstFits : dst < 2 ^ w) (le : k ≤ a)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a))) :
    ∃ out : Store w, Exec tape (subConstCell dst aSlot k) σ cursor 6 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w (a - k))) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  let s2 := s1.writeWord 1 (BitVec.ofNat w k)
  have e2 : Exec tape (.prim (.wordConst 1 k)) s1 cursor 1 (.normal s2 cursor) := Exec.wordConst 1 kFits
  let s3 := s2.writeWord 0 (BitVec.ofNat w (a - k))
  have e3 : Exec tape (.prim (.wordBinary .sub 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .sub 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w k) (by simp [s2, Store.writeWord, r0]) (by simp [s2])
      (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ kFits le])
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := BitVec.ofNat w (a - k)) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, s3, s2, m1]

@[expose] public def storeDiffIndirect (aSlot bSlot ptrSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary .sub 0 0 1)) (.seq (loadRankArcControl 1 7 ptrSlot) (.prim (.store 1 0)))))

public theorem storeDiffIndirect_exec {w aSlot bSlot ptrSlot a b p : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (aFits : aSlot < 2 ^ w) (bFits : bSlot < 2 ^ w)
    (ptrFits : ptrSlot < 2 ^ w) (bLe : b ≤ a) (aLt : a < 2 ^ w)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : σ.memory (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (ptr : σ.memory (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape (storeDiffIndirect aSlot bSlot ptrSlot) σ cursor 8 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory p (.word (BitVec.ofNat w (a - b))) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
    (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
  let s3 := s2.writeWord 0 (BitVec.ofNat w (a - b))
  have e3 : Exec tape (.prim (.wordBinary .sub 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .sub 0 0 1 (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
      (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) bLe])
  obtain ⟨s4, e4, r1', m4, f4⟩ := loadRankArcControl_exec (σ := s3) (slot := ptrSlot) (tape := tape)
    (cursor := cursor) 1 7 ptrFits (by simpa [s3, m2, m1] using ptr)
  have e5 := Exec.storeWord (σ := s4) (tape := tape) (cursor := cursor) (v := BitVec.ofNat w (a - b)) 1 0 r1'
    (by rw [f4 0 (by decide) (by decide)]; simp [s3])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5))), ?_⟩
  funext i
  simp [Store.writeCellWord, cellUpdate, m4, s3, m2, m1]

#print axioms copyWordCell_exec
#print axioms copyRealCell_exec
#print axioms derefWordCell_exec
#print axioms addRepeat_exec
#print axioms bumpCell_exec
#print axioms addConstCell_exec
#print axioms subConstCell_exec
#print axioms storeDiffIndirect_exec

end BaselineAudit
