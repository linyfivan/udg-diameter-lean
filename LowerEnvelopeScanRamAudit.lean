module

public import LowerEnvelopeScanAudit
public import RankArcControlSlotRamAudit
public import BinaryRankReportBodyAudit
public import RedBlueIndexedArcAudit
public import ArcFieldEmitRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure EnvelopeScanSlots where
  span : LowerArcMergeSpanSlots
  leftEnd : ℕ
  leftCenter : ℕ
  leftCount : ℕ
  rightEnd : ℕ
  rightCenter : ℕ
  rightCount : ℕ

@[expose] public def cellUpdate {w : ℕ} (memory : BitVec w → Option (Value w)) (slot : ℕ)
    (v : Value w) : BitVec w → Option (Value w) :=
  fun i ↦ if i = BitVec.ofNat w slot then some v else memory i

public theorem cellUpdate_same {w : ℕ} (memory : BitVec w → Option (Value w)) (slot : ℕ) (v : Value w) :
    cellUpdate memory slot v (BitVec.ofNat w slot) = some v := by
  simp [cellUpdate]

public theorem cellUpdate_other {w a slot : ℕ} (memory : BitVec w → Option (Value w)) (v : Value w)
    (aFits : a < 2 ^ w) (slotFits : slot < 2 ^ w) (ne : a ≠ slot) :
    cellUpdate memory slot v (BitVec.ofNat w a) = memory (BitVec.ofNat w a) := by
  simp [cellUpdate, reportWord_ne aFits slotFits ne]

public theorem one_ne_zero_word {w : ℕ} (oneFits : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := by
  intro zero
  have := congrArg BitVec.toNat zero
  simp [Nat.mod_eq_of_lt oneFits] at this

public theorem comparisonWord_true (w : ℕ) : comparisonWord w true = .word 1 := rfl

public theorem comparisonWord_false (w : ℕ) : comparisonWord w false = .word 0 := rfl

@[expose] public def loadScanStops (S : EnvelopeScanSlots) : Stmt :=
  .seq (loadRankArcControl 5 7 S.leftEnd)
    (.seq (.prim (.load .real 1 5)) (.seq (loadRankArcControl 6 7 S.rightEnd) (.prim (.load .real 2 6))))

public theorem loadScanStops_exec {w pL pR : ℕ} {a b : ℝ} {S : EnvelopeScanSlots} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (leFits : S.leftEnd < 2 ^ w) (reFits : S.rightEnd < 2 ^ w)
    (leCell : σ.memory (BitVec.ofNat w S.leftEnd) = some (.word (BitVec.ofNat w pL)))
    (reCell : σ.memory (BitVec.ofNat w S.rightEnd) = some (.word (BitVec.ofNat w pR)))
    (aCell : σ.memory (BitVec.ofNat w pL) = some (.real a))
    (bCell : σ.memory (BitVec.ofNat w pR) = some (.real b)) :
    ∃ out : Store w, Exec tape (loadScanStops S) σ cursor 6 (.normal out cursor) ∧
      out.reg 1 = some (.real a) ∧ out.reg 2 = some (.real b) ∧ out.memory = σ.memory ∧
      ∀ r : Register, r ≠ 1 → r ≠ 2 → r ≠ 5 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  obtain ⟨s1, e1, r15, m1, g1⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 5 7 leFits leCell
  let s2 := s1.writeRegisterValue 1 (.real a)
  have e2 : Exec tape (.prim (.load .real 1 5)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 1 5 r15 (by rw [m1]; exact aCell)
  obtain ⟨s3, e3, r36, m3, g3⟩ := loadRankArcControl_exec (σ := s2) (tape := tape) (cursor := cursor) 6 7 reFits
    (by simpa [s2, m1] using reCell)
  let s4 := s3.writeRegisterValue 2 (.real b)
  have e4 : Exec tape (.prim (.load .real 2 6)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.loadRealValue 2 6 r36 (by rw [m3]; simpa [s2, m1] using bCell)
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_, by simp [s4], ?_, ?_⟩
  · simp only [s4, Store.writeRegisterValue, show (1 : Register) ≠ 2 by decide, ite_false]
    rw [g3 1 (by decide) (by decide)]
    simp [s2]
  · simp [s4, m3, s2, m1]
  · intro r h1 h2 h5 h6 h7
    simp only [s4, Store.writeRegisterValue, h2, ite_false]
    rw [g3 r h6 h7]
    simp only [s2, Store.writeRegisterValue, h1, ite_false]
    exact g1 r h5 h7

@[expose] public def storeScanStop (S : EnvelopeScanSlots) : Stmt :=
  .seq (loadScanStops S) (.seq (.prim (.realBinary .lt 3 1 2))
    (.seq (.prim (.wordConst 7 S.span.hi)) (.ite 3 (.prim (.store 7 2)) (.prim (.store 7 1)))))

public theorem storeScanStop_exec {w pL pR : ℕ} {a b : ℝ} {S : EnvelopeScanSlots} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (oneFits : 1 < 2 ^ w) (leFits : S.leftEnd < 2 ^ w)
    (reFits : S.rightEnd < 2 ^ w) (hiFits : S.span.hi < 2 ^ w)
    (leCell : σ.memory (BitVec.ofNat w S.leftEnd) = some (.word (BitVec.ofNat w pL)))
    (reCell : σ.memory (BitVec.ofNat w S.rightEnd) = some (.word (BitVec.ofNat w pR)))
    (aCell : σ.memory (BitVec.ofNat w pL) = some (.real a))
    (bCell : σ.memory (BitVec.ofNat w pR) = some (.real b)) :
    ∃ (k : ℕ) (out : Store w), Exec tape (storeScanStop S) σ cursor k (.normal out cursor) ∧ k ≤ 11 ∧
      out.memory = cellUpdate σ.memory S.span.hi (.real (min a b)) := by
  obtain ⟨s, e1, ra, rb, ms, _⟩ := loadScanStops_exec (tape := tape) (cursor := cursor) leFits reFits
    leCell reCell aCell bCell
  let s2 := s.writeRegisterValue 3 (comparisonWord w (decide (a < b)))
  have e2 : Exec tape (.prim (.realBinary .lt 3 1 2)) s cursor 1 (.normal s2 cursor) :=
    Exec.realBinaryValue .lt 3 1 2 ra rb (by simp [evalRealBinary])
  let s3 := s2.writeWord 7 (BitVec.ofNat w S.span.hi)
  have e3 : Exec tape (.prim (.wordConst 7 S.span.hi)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 7 hiFits
  have p7 : s3.reg 7 = some (.word (BitVec.ofNat w S.span.hi)) := by simp [s3]
  have s3a : s3.reg 1 = some (.real a) := by simp [s3, s2, Store.writeWord, Store.writeRegisterValue, ra]
  have s3b : s3.reg 2 = some (.real b) := by simp [s3, s2, Store.writeWord, Store.writeRegisterValue, rb]
  by_cases lt : a < b
  · have test : s3.reg 3 = some (.word 1) := by
      simp [s3, s2, Store.writeWord, Store.writeRegisterValue, lt, comparisonWord_true]
    have store := Exec.storeRealValue (tape := tape) (cursor := cursor) 7 1 p7 s3a
    refine ⟨_, _, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3
      (Exec.iteNonzero (x := .prim (.store 7 2)) test (one_ne_zero_word oneFits) store))), by omega, ?_⟩
    rw [min_eq_left lt.le]
    funext i
    simp [Store.writeRealCell, cellUpdate, s3, s2, ms]
  · have test : s3.reg 3 = some (.word 0) := by
      simp [s3, s2, Store.writeWord, Store.writeRegisterValue, lt, comparisonWord_false]
    have store := Exec.storeRealValue (tape := tape) (cursor := cursor) 7 2 p7 s3b
    refine ⟨_, _, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3
      (Exec.iteZeroNormal (y := .prim (.store 7 1)) test store))), by omega, ?_⟩
    rw [min_eq_right (not_lt.mp lt)]
    funext i
    simp [Store.writeRealCell, cellUpdate, s3, s2, ms]

@[expose] public def loadScanCenters (S : EnvelopeScanSlots) : Stmt :=
  .seq (loadRankArcControl 5 7 S.leftCenter) (.seq (.prim (.load .real 1 5))
    (.seq (.prim (.wordConst 6 1)) (.seq (.prim (.wordBinary .add 5 5 6)) (.seq (.prim (.load .real 2 5))
      (.seq (loadRankArcControl 5 7 S.rightCenter) (.seq (.prim (.load .real 3 5))
        (.seq (.prim (.wordBinary .add 5 5 6)) (.seq (.prim (.load .real 4 5))
          (.seq (.prim (.wordConst 7 S.span.radius)) (.prim (.load .real 0 7)))))))))))

public theorem loadScanCenters_exec {w qL qR : ℕ} {R a b c e : ℝ} {S : EnvelopeScanSlots} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (oneFits : 1 < 2 ^ w) (lcFits : S.leftCenter < 2 ^ w)
    (rcFits : S.rightCenter < 2 ^ w) (radiusFits : S.span.radius < 2 ^ w)
    (lcCell : σ.memory (BitVec.ofNat w S.leftCenter) = some (.word (BitVec.ofNat w qL)))
    (rcCell : σ.memory (BitVec.ofNat w S.rightCenter) = some (.word (BitVec.ofNat w qR)))
    (aCell : σ.memory (BitVec.ofNat w qL) = some (.real a))
    (bCell : σ.memory (BitVec.ofNat w (qL + 1)) = some (.real b))
    (cCell : σ.memory (BitVec.ofNat w qR) = some (.real c))
    (eCell : σ.memory (BitVec.ofNat w (qR + 1)) = some (.real e))
    (radiusCell : σ.memory (BitVec.ofNat w S.span.radius) = some (.real R)) :
    ∃ out : Store w, Exec tape (loadScanCenters S) σ cursor 13 (.normal out cursor) ∧
      out.reg 0 = some (.real R) ∧ out.reg 1 = some (.real a) ∧ out.reg 2 = some (.real b) ∧
      out.reg 3 = some (.real c) ∧ out.reg 4 = some (.real e) ∧ out.memory = σ.memory := by
  obtain ⟨s1, e1, r15, m1, _⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 5 7 lcFits lcCell
  let s2 := s1.writeRegisterValue 1 (.real a)
  have e2 : Exec tape (.prim (.load .real 1 5)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 1 5 r15 (by rw [m1]; exact aCell)
  let s3 := s2.writeWord 6 (BitVec.ofNat w 1)
  have e3 : Exec tape (.prim (.wordConst 6 1)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 6 oneFits
  let s4 := s3.writeWord 5 (BitVec.ofNat w (qL + 1))
  have e4 : Exec tape (.prim (.wordBinary .add 5 5 6)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w qL) (b := BitVec.ofNat w 1)
      (by simp [s3, s2, Store.writeWord, Store.writeRegisterValue, r15]) (by simp [s3])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s5 := s4.writeRegisterValue 2 (.real b)
  have e5 : Exec tape (.prim (.load .real 2 5)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.loadRealValue 2 5 (addr := BitVec.ofNat w (qL + 1)) (by simp [s4]) (by simpa [s4, s3, s2, m1] using bCell)
  obtain ⟨s6, e6, r65, m6, g6⟩ := loadRankArcControl_exec (σ := s5) (tape := tape) (cursor := cursor) 5 7 rcFits
    (by simpa [s5, s4, s3, s2, m1] using rcCell)
  let s7 := s6.writeRegisterValue 3 (.real c)
  have e7 : Exec tape (.prim (.load .real 3 5)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.loadRealValue 3 5 r65 (by rw [m6]; simpa [s5, s4, s3, s2, m1] using cCell)
  have six : s7.reg 6 = some (.word (BitVec.ofNat w 1)) := by
    simp only [s7, Store.writeRegisterValue, show (6 : Register) ≠ 3 by decide, ite_false]
    rw [g6 6 (by decide) (by decide)]
    simp [s5, s4, s3, Store.writeRegisterValue, Store.writeWord]
  let s8 := s7.writeWord 5 (BitVec.ofNat w (qR + 1))
  have e8 : Exec tape (.prim (.wordBinary .add 5 5 6)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w qR) (b := BitVec.ofNat w 1)
      (by simp [s7, Store.writeRegisterValue, r65]) six
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s9 := s8.writeRegisterValue 4 (.real e)
  have e9 : Exec tape (.prim (.load .real 4 5)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.loadRealValue 4 5 (addr := BitVec.ofNat w (qR + 1)) (by simp [s8]) (by simpa [s8, s7, m6, s5, s4, s3, s2, m1] using eCell)
  let s10 := s9.writeWord 7 (BitVec.ofNat w S.span.radius)
  have e10 : Exec tape (.prim (.wordConst 7 S.span.radius)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.wordConst 7 radiusFits
  let s11 := s10.writeRegisterValue 0 (.real R)
  have e11 : Exec tape (.prim (.load .real 0 7)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w S.span.radius) (by simp [s10]) (by simpa [s10, s9, s8, s7, m6, s5, s4, s3, s2, m1] using radiusCell)
  have mem : s11.memory = σ.memory := by simp [s11, s10, s9, s8, s7, m6, s5, s4, s3, s2, m1]
  have reg2 : s6.reg 2 = some (.real b) := by
    rw [g6 2 (by decide) (by decide)]
    simp [s5]
  have reg1 : s6.reg 1 = some (.real a) := by
    rw [g6 1 (by decide) (by decide)]
    simp [s5, s4, s3, s2, Store.writeRegisterValue, Store.writeWord]
  refine ⟨s11, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
      (Exec.seqNormal e9 (Exec.seqNormal e10 e11))))))))), by simp [s11], ?_, ?_, ?_, ?_, mem⟩
  · simp [s11, s10, s9, s8, s7, Store.writeRegisterValue, Store.writeWord, reg1]
  · simp [s11, s10, s9, s8, s7, Store.writeRegisterValue, Store.writeWord, reg2]
  · simp [s11, s10, s9, s8, s7, Store.writeRegisterValue, Store.writeWord]
  · simp [s11, s10, s9, Store.writeRegisterValue, Store.writeWord]

@[expose] public def saveScanCursors (S : EnvelopeScanSlots) : Stmt :=
  .seq (storeRankArcControl 0 7 S.span.endpointCursor) (.seq (storeRankArcControl 1 7 S.span.centerCursor)
    (.seq (.prim (.wordConst 7 S.span.hi)) (.seq (.prim (.load .real 1 7))
      (.seq (.prim (.wordConst 7 S.span.lo)) (.prim (.store 7 1))))))

public theorem saveScanCursors_exec {w : ℕ} {E C : BitVec w} {m : ℝ} {S : EnvelopeScanSlots} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (endFits : S.span.endpointCursor < 2 ^ w)
    (centerFits : S.span.centerCursor < 2 ^ w) (hiFits : S.span.hi < 2 ^ w) (loFits : S.span.lo < 2 ^ w)
    (hiEnd : S.span.hi ≠ S.span.endpointCursor) (hiCenter : S.span.hi ≠ S.span.centerCursor)
    (endReg : σ.reg 0 = some (.word E)) (centerReg : σ.reg 1 = some (.word C))
    (hiCell : σ.memory (BitVec.ofNat w S.span.hi) = some (.real m)) :
    ∃ out : Store w, Exec tape (saveScanCursors S) σ cursor 8 (.normal out cursor) ∧
      out.memory = cellUpdate (cellUpdate (cellUpdate σ.memory S.span.endpointCursor (.word E))
        S.span.centerCursor (.word C)) S.span.lo (.real m) := by
  obtain ⟨s1, e1, m1, g1⟩ := storeRankArcControl_exec (tape := tape) (cursor := cursor) 0 7 (by decide)
    endFits endReg
  obtain ⟨s2, e2, m2, _⟩ := storeRankArcControl_exec (σ := s1) (tape := tape) (cursor := cursor) 1 7
    (by decide) centerFits (by rw [g1 1 (by decide)]; exact centerReg)
  let s3 := s2.writeWord 7 (BitVec.ofNat w S.span.hi)
  have e3 : Exec tape (.prim (.wordConst 7 S.span.hi)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 7 hiFits
  let s4 := s3.writeRegisterValue 1 (.real m)
  have e4 : Exec tape (.prim (.load .real 1 7)) s3 cursor 1 (.normal s4 cursor) := by
    refine Exec.loadRealValue 1 7 (addr := BitVec.ofNat w S.span.hi) (by simp [s3]) ?_
    simp only [s3, Store.writeWord_memory, m2, m1]
    simp (disch := omega) only [reportWord_eq_false, ite_false]
    exact hiCell
  let s5 := s4.writeWord 7 (BitVec.ofNat w S.span.lo)
  have e5 : Exec tape (.prim (.wordConst 7 S.span.lo)) s4 cursor 1 (.normal s5 cursor) := Exec.wordConst 7 loFits
  have e6 := Exec.storeRealValue (σ := s5) (tape := tape) (cursor := cursor) 7 1
    (pointer := BitVec.ofNat w S.span.lo) (value := m) (by simp [s5])
    (by simp [s5, s4, Store.writeWord, Store.writeRegisterValue])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5 e6)))), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, s5, s4, s3, m2, m1]

@[expose] public def bumpControl (slot delta : ℕ) (op : WordBinaryOp) : Stmt :=
  .seq (loadRankArcControl 5 7 slot)
    (.seq (.prim (.wordConst 6 delta)) (.seq (.prim (.wordBinary op 5 5 6)) (storeRankArcControl 5 7 slot)))

public theorem bumpControl_exec {w slot v delta : ℕ} {op : WordBinaryOp} {result : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (slotFits : slot < 2 ^ w) (deltaFits : delta < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w slot) = some (.word (BitVec.ofNat w v)))
    (eval : evalWordBinary op (.word (BitVec.ofNat w v)) (.word (BitVec.ofNat w delta)) = some (.word result)) :
    ∃ out : Store w, Exec tape (bumpControl slot delta op) σ cursor 6 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory slot (.word result) ∧
      ∀ r : Register, r ≠ 5 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  obtain ⟨s1, e1, r15, m1, g1⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 5 7 slotFits cell
  let s2 := s1.writeWord 6 (BitVec.ofNat w delta)
  have e2 : Exec tape (.prim (.wordConst 6 delta)) s1 cursor 1 (.normal s2 cursor) := Exec.wordConst 6 deltaFits
  let s3 := s2.writeWord 5 result
  have e3 : Exec tape (.prim (.wordBinary op 5 5 6)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary op 5 5 6 (a := BitVec.ofNat w v) (b := BitVec.ofNat w delta) (by simp [s2, Store.writeWord, r15]) (by simp [s2]) eval
  obtain ⟨s4, e4, m4, g4⟩ := storeRankArcControl_exec (σ := s3) (tape := tape) (cursor := cursor) (value := result) 5 7
    (by decide) slotFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_, ?_⟩
  · rw [m4]
    funext i
    simp [cellUpdate, s3, s2, m1]
  · intro r h5 h6 h7
    rw [g4 r h7]
    simp [s3, s2, Store.writeWord, h5, h6]
    exact g1 r h5 h7

public theorem bumpAdd_eval {w v delta : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w v)) (.word (BitVec.ofNat w delta)) =
      some (.word (BitVec.ofNat w (v + delta))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem bumpSub_eval {w v delta : ℕ} (le : delta ≤ v) (fits : v < 2 ^ w) :
    evalWordBinary .sub (.word (BitVec.ofNat w v)) (.word (BitVec.ofNat w delta)) =
      some (.word (BitVec.ofNat w (v - delta))) := by
  simp only [evalWordBinary]
  rw [BitVec.ofNat_sub_ofNat_of_le v delta (by omega) le]

@[expose] public def advanceScanSide (endSlot centerSlot countSlot : ℕ) : Stmt :=
  .seq (bumpControl endSlot 1 .add) (.seq (bumpControl centerSlot 2 .add) (bumpControl countSlot 1 .sub))

@[expose] public def advancedCells {w : ℕ} (memory : BitVec w → Option (Value w))
    (endSlot centerSlot countSlot p q n : ℕ) : BitVec w → Option (Value w) :=
  cellUpdate (cellUpdate (cellUpdate memory endSlot (.word (BitVec.ofNat w (p + 1))))
    centerSlot (.word (BitVec.ofNat w (q + 2)))) countSlot (.word (BitVec.ofNat w (n - 1)))

public theorem advanceScanSide_exec {w endSlot centerSlot countSlot p q n : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (twoFits : 2 < 2 ^ w)
    (endFits : endSlot < 2 ^ w) (centerFits : centerSlot < 2 ^ w) (countFits : countSlot < 2 ^ w)
    (ec : endSlot ≠ centerSlot) (en : endSlot ≠ countSlot) (cn : centerSlot ≠ countSlot)
    (positive : 1 ≤ n) (nFits : n < 2 ^ w)
    (endCell : σ.memory (BitVec.ofNat w endSlot) = some (.word (BitVec.ofNat w p)))
    (centerCell : σ.memory (BitVec.ofNat w centerSlot) = some (.word (BitVec.ofNat w q)))
    (countCell : σ.memory (BitVec.ofNat w countSlot) = some (.word (BitVec.ofNat w n))) :
    ∃ out : Store w, Exec tape (advanceScanSide endSlot centerSlot countSlot) σ cursor 18 (.normal out cursor) ∧
      out.memory = advancedCells σ.memory endSlot centerSlot countSlot p q n ∧
      ∀ r : Register, r ≠ 5 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  obtain ⟨s1, e1, m1, g1⟩ := bumpControl_exec (tape := tape) (cursor := cursor) (v := p) (delta := 1) endFits (by omega) endCell
    bumpAdd_eval
  obtain ⟨s2, e2, m2, g2⟩ := bumpControl_exec (σ := s1) (tape := tape) (cursor := cursor) (v := q) (delta := 2) centerFits twoFits
    (by rw [m1, cellUpdate_other _ _ centerFits endFits (Ne.symm ec)]; exact centerCell) bumpAdd_eval
  obtain ⟨s3, e3, m3, g3⟩ := bumpControl_exec (σ := s2) (tape := tape) (cursor := cursor) (v := n) (delta := 1) countFits (by omega)
    (by rw [m2, cellUpdate_other _ _ countFits centerFits (Ne.symm cn), m1,
          cellUpdate_other _ _ countFits endFits (Ne.symm en)]; exact countCell)
    (bumpSub_eval positive nFits)
  refine ⟨s3, Exec.seqNormal e1 (Exec.seqNormal e2 e3), ?_, ?_⟩
  · rw [m3, m2, m1]
    rfl
  · intro r h5 h6 h7
    rw [g3 r h5 h6 h7, g2 r h5 h6 h7, g1 r h5 h6 h7]

@[expose] public def advanceScan (S : EnvelopeScanSlots) : Stmt :=
  .seq (loadScanStops S) (.seq (.prim (.realBinary .lt 3 2 1))
    (.seq (.ite 3 (advanceScanSide S.leftEnd S.leftCenter S.leftCount) reportNoop)
      (.seq (.prim (.realBinary .lt 4 1 2))
        (.ite 4 (advanceScanSide S.rightEnd S.rightCenter S.rightCount) reportNoop))))

@[expose] public def scanFlag (S : EnvelopeScanSlots) : Stmt :=
  .seq (loadRankArcControl 1 7 S.leftCount) (.seq (loadRankArcControl 2 7 S.rightCount)
    (.seq (.prim (.wordConst 3 0)) (.seq (.prim (.wordBinary .lt 1 3 1))
      (.seq (.prim (.wordBinary .lt 2 3 2)) (.prim (.wordBinary .and 7 1 2))))))

public theorem scanFlag_exec {w nL nR : ℕ} {S : EnvelopeScanSlots} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (oneFits : 1 < 2 ^ w)
    (lnFits : S.leftCount < 2 ^ w) (rnFits : S.rightCount < 2 ^ w)
    (nLFits : nL < 2 ^ w) (nRFits : nR < 2 ^ w)
    (lnCell : σ.memory (BitVec.ofNat w S.leftCount) = some (.word (BitVec.ofNat w nL)))
    (rnCell : σ.memory (BitVec.ofNat w S.rightCount) = some (.word (BitVec.ofNat w nR))) :
    ∃ out : Store w, Exec tape (scanFlag S) σ cursor 8 (.normal out cursor) ∧ out.memory = σ.memory ∧
      ∃ v : BitVec w, out.reg 7 = some (.word v) ∧ (v = 0 ↔ nL = 0 ∨ nR = 0) := by
  obtain ⟨s1, e1, r11, m1, _⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 1 7 lnFits lnCell
  obtain ⟨s2, e2, r22, m2, g2⟩ := loadRankArcControl_exec (σ := s1) (tape := tape) (cursor := cursor) 2 7 rnFits
    (by rw [m1]; exact rnCell)
  let s3 := s2.writeWord 3 (BitVec.ofNat w 0)
  have e3 : Exec tape (.prim (.wordConst 3 0)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 3 (by omega)
  let bL : BitVec w := if 0 < nL then 1 else 0
  let bR : BitVec w := if 0 < nR then 1 else 0
  have ultL : (BitVec.ofNat w 0).ult (BitVec.ofNat w nL) = decide (0 < nL) := by
    simp [BitVec.ult, Nat.mod_eq_of_lt nLFits]
  have ultR : (BitVec.ofNat w 0).ult (BitVec.ofNat w nR) = decide (0 < nR) := by
    simp [BitVec.ult, Nat.mod_eq_of_lt nRFits]
  let s4 := s3.writeWord 1 bL
  have e4 : Exec tape (.prim (.wordBinary .lt 1 3 1)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .lt 1 3 1 (a := BitVec.ofNat w 0) (b := BitVec.ofNat w nL) (by simp [s3]) (by simp [s3, Store.writeWord, g2 1 (by decide) (by decide), r11])
      (by simp [evalWordBinary, ultL, comparisonWord, bL])
  let s5 := s4.writeWord 2 bR
  have e5 : Exec tape (.prim (.wordBinary .lt 2 3 2)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordBinary .lt 2 3 2 (a := BitVec.ofNat w 0) (b := BitVec.ofNat w nR) (by simp [s4, s3, Store.writeWord]) (by simp [s4, s3, Store.writeWord, r22])
      (by simp [evalWordBinary, ultR, comparisonWord, bR])
  let s6 := s5.writeWord 7 (bL.and bR)
  have e6 : Exec tape (.prim (.wordBinary .and 7 1 2)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.wordBinary .and 7 1 2 (a := bL) (b := bR) (by simp [s5, s4, Store.writeWord]) (by simp [s5]) (by simp [evalWordBinary])
  refine ⟨s6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5 e6)))),
    by simp [s6, s5, s4, s3, m2, m1], bL.and bR, by simp [s6], ?_⟩
  have one := one_ne_zero_word oneFits
  change bL &&& bR = 0 ↔ nL = 0 ∨ nR = 0
  by_cases hL : 0 < nL <;> by_cases hR : 0 < nR
  · have both : bL &&& bR = 1 := by simp [bL, bR, hL, hR]
    rw [both]
    exact ⟨fun h ↦ absurd h one, fun h ↦ by omega⟩
  all_goals (simp [bL, bR, hL, hR]; omega)

public theorem advanceSideIf_exec {w endSlot centerSlot countSlot p q n : ℕ} {t : Register} {bit : Bool}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (oneFits : 1 < 2 ^ w) (twoFits : 2 < 2 ^ w)
    (endFits : endSlot < 2 ^ w) (centerFits : centerSlot < 2 ^ w) (countFits : countSlot < 2 ^ w)
    (ec : endSlot ≠ centerSlot) (en : endSlot ≠ countSlot) (cn : centerSlot ≠ countSlot)
    (positive : bit = false → 1 ≤ n) (nFits : n < 2 ^ w)
    (test : σ.reg t = some (comparisonWord w bit))
    (endCell : σ.memory (BitVec.ofNat w endSlot) = some (.word (BitVec.ofNat w p)))
    (centerCell : σ.memory (BitVec.ofNat w centerSlot) = some (.word (BitVec.ofNat w q)))
    (countCell : σ.memory (BitVec.ofNat w countSlot) = some (.word (BitVec.ofNat w n))) :
    ∃ (k : ℕ) (out : Store w),
      Exec tape (.ite t (advanceScanSide endSlot centerSlot countSlot) reportNoop) σ cursor k (.normal out cursor) ∧
      k ≤ 20 ∧
      out.memory = (if bit then σ.memory else advancedCells σ.memory endSlot centerSlot countSlot p q n) ∧
      ∀ r : Register, r ≠ 0 → r ≠ 5 → r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  cases bit with
  | true =>
    refine ⟨_, _, Exec.iteNonzero (x := advanceScanSide endSlot centerSlot countSlot) test
      (one_ne_zero_word oneFits) reportNoop_exec, le_refl _ |>.trans (by omega), by simp, ?_⟩
    intro r h0 _ _ _
    simp [Store.writeWord, h0]
  | false =>
    obtain ⟨out, run, mem, regs⟩ := advanceScanSide_exec (tape := tape) (cursor := cursor) twoFits endFits
      centerFits countFits ec en cn (positive rfl) nFits endCell centerCell countCell
    exact ⟨_, out, Exec.iteZeroNormal test run, by omega, by simpa using mem,
      fun r _ h5 h6 h7 ↦ regs r h5 h6 h7⟩

@[expose] public noncomputable def advanceScanMemory {w : ℕ} (S : EnvelopeScanSlots)
    (memory : BitVec w → Option (Value w)) (a b : ℝ) (pL qL nL pR qR nR : ℕ) :
    BitVec w → Option (Value w) := by
  classical
  exact
    let left := if b < a then memory else advancedCells memory S.leftEnd S.leftCenter S.leftCount pL qL nL
    if a < b then left else advancedCells left S.rightEnd S.rightCenter S.rightCount pR qR nR

public theorem advanceScan_exec {w pL qL nL pR qR nR : ℕ} {a b : ℝ} {S : EnvelopeScanSlots} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (twoFits : 2 < 2 ^ w)
    (fits : ∀ s ∈ [S.leftEnd, S.leftCenter, S.leftCount, S.rightEnd, S.rightCenter, S.rightCount], s < 2 ^ w)
    (distinct : [S.leftEnd, S.leftCenter, S.leftCount, S.rightEnd, S.rightCenter, S.rightCount].Nodup)
    (nLPos : 1 ≤ nL) (nRPos : 1 ≤ nR) (nLFits : nL < 2 ^ w) (nRFits : nR < 2 ^ w)
    (leCell : σ.memory (BitVec.ofNat w S.leftEnd) = some (.word (BitVec.ofNat w pL)))
    (lcCell : σ.memory (BitVec.ofNat w S.leftCenter) = some (.word (BitVec.ofNat w qL)))
    (lnCell : σ.memory (BitVec.ofNat w S.leftCount) = some (.word (BitVec.ofNat w nL)))
    (reCell : σ.memory (BitVec.ofNat w S.rightEnd) = some (.word (BitVec.ofNat w pR)))
    (rcCell : σ.memory (BitVec.ofNat w S.rightCenter) = some (.word (BitVec.ofNat w qR)))
    (rnCell : σ.memory (BitVec.ofNat w S.rightCount) = some (.word (BitVec.ofNat w nR)))
    (aCell : σ.memory (BitVec.ofNat w pL) = some (.real a))
    (bCell : σ.memory (BitVec.ofNat w pR) = some (.real b)) :
    ∃ (k : ℕ) (out : Store w), Exec tape (advanceScan S) σ cursor k (.normal out cursor) ∧ k ≤ 48 ∧
      out.memory = advanceScanMemory S σ.memory a b pL qL nL pR qR nR := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at fits
  obtain ⟨leF, lcF, lnF, reF, rcF, rnF⟩ := fits
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨d6, d7, d8, d9⟩, ⟨d10, d11, d12⟩, ⟨d13, d14⟩, d15, _⟩ := distinct
  have oneFits : 1 < 2 ^ w := by omega
  obtain ⟨s1, e1, ra, rb, m1, _⟩ := loadScanStops_exec (tape := tape) (cursor := cursor) leF reF
    leCell reCell aCell bCell
  let s2 := s1.writeRegisterValue 3 (comparisonWord w (decide (b < a)))
  have e2 : Exec tape (.prim (.realBinary .lt 3 2 1)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.realBinaryValue .lt 3 2 1 rb ra (by simp [evalRealBinary])
  obtain ⟨k3, s3, e3, c3, m3, g3⟩ := advanceSideIf_exec (σ := s2) (tape := tape) (cursor := cursor)
    (t := 3) (bit := decide (b < a)) oneFits twoFits leF lcF lnF d1 d2 d6 (fun _ ↦ nLPos) nLFits
    (by simp [s2]) (by simpa [s2, m1] using leCell) (by simpa [s2, m1] using lcCell)
    (by simpa [s2, m1] using lnCell)
  have r1 : s3.reg 1 = some (.real a) := by
    rw [g3 1 (by decide) (by decide) (by decide) (by decide)]
    simp [s2, Store.writeRegisterValue, ra]
  have r2 : s3.reg 2 = some (.real b) := by
    rw [g3 2 (by decide) (by decide) (by decide) (by decide)]
    simp [s2, Store.writeRegisterValue, rb]
  let s4 := s3.writeRegisterValue 4 (comparisonWord w (decide (a < b)))
  have e4 : Exec tape (.prim (.realBinary .lt 4 1 2)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.realBinaryValue .lt 4 1 2 r1 r2 (by simp [evalRealBinary])
  have keepRight (s : ℕ) (sF : s < 2 ^ w) (x : s ≠ S.leftEnd) (y : s ≠ S.leftCenter) (z : s ≠ S.leftCount) :
      s4.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    simp only [s4, Store.writeRegisterValue_memory, m3, s2, Store.writeRegisterValue_memory, m1]
    split
    · rfl
    · simp only [advancedCells]
      rw [cellUpdate_other _ _ sF lnF z, cellUpdate_other _ _ sF lcF y, cellUpdate_other _ _ sF leF x]
  obtain ⟨k5, s5, e5, c5, m5, _⟩ := advanceSideIf_exec (σ := s4) (tape := tape) (cursor := cursor)
    (t := 4) (bit := decide (a < b)) oneFits twoFits reF rcF rnF d13 d14 d15 (fun _ ↦ nRPos) nRFits
    (by simp [s4]) (by rw [keepRight _ reF (Ne.symm d3) (Ne.symm d7) (Ne.symm d10)]; exact reCell)
    (by rw [keepRight _ rcF (Ne.symm d4) (Ne.symm d8) (Ne.symm d11)]; exact rcCell)
    (by rw [keepRight _ rnF (Ne.symm d5) (Ne.symm d9) (Ne.symm d12)]; exact rnCell)
  refine ⟨_, s5, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5))), by omega, ?_⟩
  rw [m5]
  simp only [s4, Store.writeRegisterValue_memory, m3, s2, m1, advanceScanMemory, decide_eq_true_eq]

#print axioms storeScanStop_exec
#print axioms loadScanCenters_exec
#print axioms saveScanCursors_exec
#print axioms advanceScanSide_exec
#print axioms advanceScan_exec
#print axioms scanFlag_exec

end BaselineAudit
