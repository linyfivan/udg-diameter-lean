module

public import Bfs74SpecAudit
public import Bfs74BatchLogicAudit
public import GridCoordinateRamAudit
public import Cache74ParamsAudit
public import MemSpecLayoutAudit
public import CellOpsDerefRamAudit
import all RealRam

namespace BaselineAudit
open UDG.Ram

section primitives
variable {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}

public theorem geom74_realToWord_exec (dst src : Register) {x : ℝ} {v : Value w}
    (hs : σ.reg src = some (.real x)) (eval : evalRealToWord (.real x) = some v) :
    Exec tape (.prim (.realToWord dst src)) σ cursor 1
      (.normal (σ.writeRegisterValue dst v) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRegisterValue, setReg, registerResult, hs, eval]

public theorem geom74_wordToReal_exec (dst src : Register) {b : BitVec w}
    (hs : σ.reg src = some (.word b)) :
    Exec tape (.prim (.wordToReal dst src)) σ cursor 1
      (.normal (σ.writeRegisterValue dst (.real (b.toNat : ℝ))) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRegisterValue, setReg, registerResult, hs,
    evalWordToReal]

public theorem evalRealToWord_natCast {d : ℕ} (fits : d < 2 ^ w) :
    evalRealToWord (w := w) (.real (d : ℝ)) = some (.word (BitVec.ofNat w d)) := by
  have hf : Int.floor (d : ℝ) = (d : ℤ) := Int.floor_natCast d
  unfold evalRealToWord
  simp [hf, fits]

public theorem toNat_ofNat_of_lt {a : ℕ} (fits : a < 2 ^ w) : (BitVec.ofNat w a).toNat = a := by
  simp [Nat.mod_eq_of_lt fits]

public theorem comparisonWord_eq_ofNat (p : Prop) [Decidable p] :
    comparisonWord w (decide p) = .word (BitVec.ofNat w (if p then 1 else 0)) := by
  unfold comparisonWord
  by_cases h : p <;> simp [h]

end primitives

@[expose] public def pointCell74 (P cx cy : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 P)) (.seq (.prim (.load .word 5 7))
  (.seq (.prim (.load .real 0 5)) (.seq (.prim (.wordConst 6 1))
  (.seq (.prim (.wordBinary .add 5 5 6)) (.seq (.prim (.load .real 1 5))
  (.seq computeHalfUnitCell
  (.seq (.prim (.wordConst 7 cx)) (.seq (.prim (.store 7 3))
  (.seq (.prim (.wordConst 7 cy)) (.prim (.store 7 4)))))))))))

public theorem pointCell74_exec {w P cx cy p : ℕ} {q : ℝ × ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (PFits : P < 2 ^ w) (cxFits : cx < 2 ^ w) (cyFits : cy < 2 ^ w)
    (oneFits : 1 < 2 ^ w)
    (ptr : σ.memory (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)))
    (xCell : σ.memory (BitVec.ofNat w p) = some (.real q.1))
    (yCell : σ.memory (BitVec.ofNat w (p + 1)) = some (.real q.2)) :
    ∃ out : Store w, Exec tape (pointCell74 P cx cy) σ cursor 15 (.normal out cursor) ∧
      out.memory = cellUpdate (cellUpdate σ.memory cx (.real ((halfUnitCell q).1 : ℝ))) cy
        (.real ((halfUnitCell q).2 : ℝ)) := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w P)
  have e1 : Exec tape (.prim (.wordConst 7 P)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 PFits
  let s2 := s1.writeWord 5 (BitVec.ofNat w p)
  have e2 : Exec tape (.prim (.load .word 5 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadWord 5 7 (addr := BitVec.ofNat w P) (by simp [s1]) (by simpa [s1] using ptr)
  let s3 := s2.writeRegisterValue 0 (.real q.1)
  have e3 : Exec tape (.prim (.load .real 0 5)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.loadRealValue 0 5 (addr := BitVec.ofNat w p) (by simp [s2])
      (by simpa [s2, s1] using xCell)
  let s4 := s3.writeWord 6 (BitVec.ofNat w 1)
  have e4 : Exec tape (.prim (.wordConst 6 1)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordConst 6 oneFits
  let s5 := s4.writeWord 5 (BitVec.ofNat w (p + 1))
  have e5 : Exec tape (.prim (.wordBinary .add 5 5 6)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w p) (b := BitVec.ofNat w 1)
      (by simp [s4, s3, s2, Store.writeWord, Store.writeRegisterValue]) (by simp [s4])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s6 := s5.writeRegisterValue 1 (.real q.2)
  have e6 : Exec tape (.prim (.load .real 1 5)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.loadRealValue 1 5 (addr := BitVec.ofNat w (p + 1)) (by simp [s5])
      (by simpa [s5, s4, s3, s2, s1] using yCell)
  obtain ⟨s7, e7, -, r3, r4, -, -, m7⟩ := computeHalfUnitCell_steps (σ := s6) (tape := tape)
    (cursor := cursor) (p := q)
    (by simp [s6, s5, s4, s3, Store.writeWord, Store.writeRegisterValue]) (by simp [s6])
  let s8 := s7.writeWord 7 (BitVec.ofNat w cx)
  have e8 : Exec tape (.prim (.wordConst 7 cx)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.wordConst 7 cxFits
  have e9 := Exec.storeRealValue (σ := s8) (tape := tape) (cursor := cursor) 7 3
    (pointer := BitVec.ofNat w cx) (by simp [s8]) (by simpa [s8, Store.writeWord] using r3)
  let s9 := s8.writeRealCell (BitVec.ofNat w cx) ((halfUnitCell q).1 : ℝ)
  let s10 := s9.writeWord 7 (BitVec.ofNat w cy)
  have e10 : Exec tape (.prim (.wordConst 7 cy)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.wordConst 7 cyFits
  have e11 := Exec.storeRealValue (σ := s10) (tape := tape) (cursor := cursor) 7 4
    (pointer := BitVec.ofNat w cy) (by simp [s10])
    (by simpa [s10, s9, s8, Store.writeWord, Store.writeRealCell] using r4)
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
    (Exec.seqNormal e9 (Exec.seqNormal e10 e11))))))))), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, s10, s9, s8, m7, s6, s5, s4, s3, s2, s1]

public theorem pointCell74_spec {w P cx cy p : ℕ} {q : ℝ × ℝ} {m : Mem w}
    (ptr : m (BitVec.ofNat w P) = some (.word (BitVec.ofNat w p)))
    (xCell : m (BitVec.ofNat w p) = some (.real q.1))
    (yCell : m (BitVec.ofNat w (p + 1)) = some (.real q.2))
    (PFits : P < 2 ^ w := by omega) (cxFits : cx < 2 ^ w := by omega)
    (cyFits : cy < 2 ^ w := by omega) (oneFits : 1 < 2 ^ w := by omega) :
    MemSpec (pointCell74 P cx cy) m
      (Writes 15 (cellUpdate (cellUpdate m cx (.real ((halfUnitCell q).1 : ℝ))) cy
        (.real ((halfUnitCell q).2 : ℝ)))) :=
  .of_exec fun _ _ _ hσ ↦ by
    subst hσ
    exact pointCell74_exec PFits cxFits cyFits oneFits ptr xCell yCell

@[expose] public def extremeCell74 (op : RealBinaryOp) (dst src : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 dst)) (.seq (.prim (.load .real 0 7))
  (.seq (.prim (.wordConst 7 src)) (.seq (.prim (.load .real 1 7))
  (.seq (.prim (.realBinary .sub 2 0 1)) (.seq (.prim (.realBinary .mul 2 2 2))
  (.seq (.prim (.realUnary .sqrt 2 2)) (.seq (.prim (.realBinary .add 3 0 1))
  (.seq (.prim (.realBinary op 3 3 2)) (.seq (.prim (.realConst 4 (1 / 2)))
  (.seq (.prim (.realBinary .mul 3 3 4))
  (.seq (.prim (.wordConst 7 dst)) (.prim (.store 7 3)))))))))))))

@[expose] public def minCell74 (dst src : ℕ) : Stmt := extremeCell74 .sub dst src

@[expose] public def maxCell74 (dst src : ℕ) : Stmt := extremeCell74 .add dst src

public theorem extremeCell74_exec {w : ℕ} {op : RealBinaryOp} {dst src : ℕ} {x y z : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dstFits : dst < 2 ^ w) (srcFits : src < 2 ^ w)
    (dCell : σ.memory (BitVec.ofNat w dst) = some (.real x))
    (sCell : σ.memory (BitVec.ofNat w src) = some (.real y))
    (eval : evalRealBinary (w := w) op (.real (x + y)) (.real (Real.sqrt ((x - y) * (x - y)))) =
      some (.real z)) :
    ∃ out : Store w, Exec tape (extremeCell74 op dst src) σ cursor 13 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.real (z * ((1 / 2 : ℚ) : ℝ))) := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w dst)
  have e1 : Exec tape (.prim (.wordConst 7 dst)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 dstFits
  let s2 := s1.writeRegisterValue 0 (.real x)
  have e2 : Exec tape (.prim (.load .real 0 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w dst) (by simp [s1])
      (by simpa [s1] using dCell)
  let s3 := s2.writeWord 7 (BitVec.ofNat w src)
  have e3 : Exec tape (.prim (.wordConst 7 src)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 7 srcFits
  let s4 := s3.writeRegisterValue 1 (.real y)
  have e4 : Exec tape (.prim (.load .real 1 7)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.loadRealValue 1 7 (addr := BitVec.ofNat w src) (by simp [s3])
      (by simpa [s3, s2, s1] using sCell)
  have r40 : s4.reg 0 = some (.real x) := by
    simp [s4, s3, s2, Store.writeWord, Store.writeRegisterValue]
  have r41 : s4.reg 1 = some (.real y) := by simp [s4]
  let s5 := s4.writeRegisterValue 2 (.real (x - y))
  have e5 : Exec tape (.prim (.realBinary .sub 2 0 1)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.realBinaryValue .sub 2 0 1 r40 r41 rfl
  let s6 := s5.writeRegisterValue 2 (.real ((x - y) * (x - y)))
  have e6 : Exec tape (.prim (.realBinary .mul 2 2 2)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.realBinaryValue .mul 2 2 2 (by simp [s5]) (by simp [s5]) rfl
  let s7 := s6.writeRegisterValue 2 (.real (Real.sqrt ((x - y) * (x - y))))
  have e7 : Exec tape (.prim (.realUnary .sqrt 2 2)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.realUnaryValue .sqrt 2 2 (a := (x - y) * (x - y)) (by simp [s6])
      (by simp [evalRealUnary, mul_self_nonneg])
  let s8 := s7.writeRegisterValue 3 (.real (x + y))
  have e8 : Exec tape (.prim (.realBinary .add 3 0 1)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.realBinaryValue .add 3 0 1 (by simpa [s7, s6, s5, Store.writeRegisterValue] using r40)
      (by simpa [s7, s6, s5, Store.writeRegisterValue] using r41) rfl
  let s9 := s8.writeRegisterValue 3 (.real z)
  have e9 : Exec tape (.prim (.realBinary op 3 3 2)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.realBinaryValue op 3 3 2 (by simp [s8]) (by simp [s8, s7, Store.writeRegisterValue])
      eval
  let s10 := s9.writeRegisterValue 4 (.real ((1 / 2 : ℚ) : ℝ))
  have e10 : Exec tape (.prim (.realConst 4 (1 / 2))) s9 cursor 1 (.normal s10 cursor) :=
    Exec.realConstant 4 (1 / 2)
  let s11 := s10.writeRegisterValue 3 (.real (z * ((1 / 2 : ℚ) : ℝ)))
  have e11 : Exec tape (.prim (.realBinary .mul 3 3 4)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.realBinaryValue .mul 3 3 4 (by simp [s10, s9, Store.writeRegisterValue]) (by simp [s10])
      rfl
  let s12 := s11.writeWord 7 (BitVec.ofNat w dst)
  have e12 : Exec tape (.prim (.wordConst 7 dst)) s11 cursor 1 (.normal s12 cursor) :=
    Exec.wordConst 7 dstFits
  have e13 := Exec.storeRealValue (σ := s12) (tape := tape) (cursor := cursor) 7 3
    (pointer := BitVec.ofNat w dst) (value := z * ((1 / 2 : ℚ) : ℝ)) (by simp [s12])
    (by simp [s12, s11, Store.writeWord])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
    (Exec.seqNormal e9 (Exec.seqNormal e10 (Exec.seqNormal e11
    (Exec.seqNormal e12 e13))))))))))), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]

public theorem min_eq_half_formula (x y : ℝ) :
    (x + y - Real.sqrt ((x - y) * (x - y))) * ((1 / 2 : ℚ) : ℝ) = min x y := by
  rw [Real.sqrt_mul_self_eq_abs]
  push_cast
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

public theorem max_eq_half_formula (x y : ℝ) :
    (x + y + Real.sqrt ((x - y) * (x - y))) * ((1 / 2 : ℚ) : ℝ) = max x y := by
  rw [Real.sqrt_mul_self_eq_abs]
  push_cast
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

public theorem minCell74_spec {w dst src : ℕ} {x y : ℝ} {m : Mem w}
    (dCell : m (BitVec.ofNat w dst) = some (.real x))
    (sCell : m (BitVec.ofNat w src) = some (.real y))
    (dstFits : dst < 2 ^ w := by omega) (srcFits : src < 2 ^ w := by omega) :
    MemSpec (minCell74 dst src) m (Writes 13 (cellUpdate m dst (.real (min x y)))) :=
  .of_exec fun tape cursor _ hσ ↦ by
    subst hσ
    have h := extremeCell74_exec (op := .sub) (tape := tape) (cursor := cursor) dstFits srcFits
      dCell sCell rfl
    rwa [min_eq_half_formula] at h

public theorem maxCell74_spec {w dst src : ℕ} {x y : ℝ} {m : Mem w}
    (dCell : m (BitVec.ofNat w dst) = some (.real x))
    (sCell : m (BitVec.ofNat w src) = some (.real y))
    (dstFits : dst < 2 ^ w := by omega) (srcFits : src < 2 ^ w := by omega) :
    MemSpec (maxCell74 dst src) m (Writes 13 (cellUpdate m dst (.real (max x y)))) :=
  .of_exec fun tape cursor _ hσ ↦ by
    subst hσ
    have h := extremeCell74_exec (op := .add) (tape := tape) (cursor := cursor) dstFits srcFits
      dCell sCell rfl
    rwa [max_eq_half_formula] at h

@[expose] public def keyCell74 (dst xS yS mxS myS wS : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 xS)) (.seq (.prim (.load .real 0 7))
  (.seq (.prim (.wordConst 7 mxS)) (.seq (.prim (.load .real 1 7))
  (.seq (.prim (.realBinary .sub 0 0 1)) (.seq (.prim (.realToWord 0 0))
  (.seq (.prim (.wordConst 7 yS)) (.seq (.prim (.load .real 1 7))
  (.seq (.prim (.wordConst 7 myS)) (.seq (.prim (.load .real 2 7))
  (.seq (.prim (.realBinary .sub 1 1 2)) (.seq (.prim (.realToWord 1 1))
  (.seq (.prim (.wordConst 7 wS)) (.seq (.prim (.load .word 2 7))
  (.seq (.prim (.wordBinary .mul 0 0 2)) (.seq (.prim (.wordBinary .add 0 0 1))
  (.seq (.prim (.wordConst 7 dst)) (.prim (.store 7 0))))))))))))))))))

public theorem keyCell74_exec {w dst xS yS mxS myS wS dx dy W : ℕ} {X X0 Y Y0 : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dstFits : dst < 2 ^ w) (xFits : xS < 2 ^ w)
    (yFits : yS < 2 ^ w) (mxFits : mxS < 2 ^ w) (myFits : myS < 2 ^ w) (wFits : wS < 2 ^ w)
    (dxFits : dx < 2 ^ w) (dyFits : dy < 2 ^ w)
    (xCell : σ.memory (BitVec.ofNat w xS) = some (.real X))
    (mxCell : σ.memory (BitVec.ofNat w mxS) = some (.real X0))
    (yCell : σ.memory (BitVec.ofNat w yS) = some (.real Y))
    (myCell : σ.memory (BitVec.ofNat w myS) = some (.real Y0))
    (wCell : σ.memory (BitVec.ofNat w wS) = some (.word (BitVec.ofNat w W)))
    (hx : X - X0 = (dx : ℝ)) (hy : Y - Y0 = (dy : ℝ)) :
    ∃ out : Store w, Exec tape (keyCell74 dst xS yS mxS myS wS) σ cursor 18 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w (dx * W + dy))) := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w xS)
  have e1 : Exec tape (.prim (.wordConst 7 xS)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 xFits
  let s2 := s1.writeRegisterValue 0 (.real X)
  have e2 : Exec tape (.prim (.load .real 0 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w xS) (by simp [s1])
      (by simpa [s1] using xCell)
  let s3 := s2.writeWord 7 (BitVec.ofNat w mxS)
  have e3 : Exec tape (.prim (.wordConst 7 mxS)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 7 mxFits
  let s4 := s3.writeRegisterValue 1 (.real X0)
  have e4 : Exec tape (.prim (.load .real 1 7)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.loadRealValue 1 7 (addr := BitVec.ofNat w mxS) (by simp [s3])
      (by simpa [s3, s2, s1] using mxCell)
  let s5 := s4.writeRegisterValue 0 (.real (dx : ℝ))
  have e5 : Exec tape (.prim (.realBinary .sub 0 0 1)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.realBinaryValue .sub 0 0 1 (a := X) (b := X0)
      (by simp [s4, s3, s2, Store.writeWord, Store.writeRegisterValue])
      (by simp [s4]) (by rw [← hx]; rfl)
  let s6 := s5.writeRegisterValue 0 (.word (BitVec.ofNat w dx))
  have e6 : Exec tape (.prim (.realToWord 0 0)) s5 cursor 1 (.normal s6 cursor) :=
    geom74_realToWord_exec 0 0 (by simp [s5]) (evalRealToWord_natCast dxFits)
  let s7 := s6.writeWord 7 (BitVec.ofNat w yS)
  have e7 : Exec tape (.prim (.wordConst 7 yS)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordConst 7 yFits
  let s8 := s7.writeRegisterValue 1 (.real Y)
  have e8 : Exec tape (.prim (.load .real 1 7)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.loadRealValue 1 7 (addr := BitVec.ofNat w yS) (by simp [s7])
      (by simpa [s7, s6, s5, s4, s3, s2, s1] using yCell)
  let s9 := s8.writeWord 7 (BitVec.ofNat w myS)
  have e9 : Exec tape (.prim (.wordConst 7 myS)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.wordConst 7 myFits
  let s10 := s9.writeRegisterValue 2 (.real Y0)
  have e10 : Exec tape (.prim (.load .real 2 7)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.loadRealValue 2 7 (addr := BitVec.ofNat w myS) (by simp [s9])
      (by simpa [s9, s8, s7, s6, s5, s4, s3, s2, s1] using myCell)
  let s11 := s10.writeRegisterValue 1 (.real (dy : ℝ))
  have e11 : Exec tape (.prim (.realBinary .sub 1 1 2)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.realBinaryValue .sub 1 1 2 (a := Y) (b := Y0)
      (by simp [s10, s9, s8, Store.writeWord, Store.writeRegisterValue]) (by simp [s10])
      (by rw [← hy]; rfl)
  let s12 := s11.writeRegisterValue 1 (.word (BitVec.ofNat w dy))
  have e12 : Exec tape (.prim (.realToWord 1 1)) s11 cursor 1 (.normal s12 cursor) :=
    geom74_realToWord_exec 1 1 (by simp [s11]) (evalRealToWord_natCast dyFits)
  let s13 := s12.writeWord 7 (BitVec.ofNat w wS)
  have e13 : Exec tape (.prim (.wordConst 7 wS)) s12 cursor 1 (.normal s13 cursor) :=
    Exec.wordConst 7 wFits
  let s14 := s13.writeWord 2 (BitVec.ofNat w W)
  have e14 : Exec tape (.prim (.load .word 2 7)) s13 cursor 1 (.normal s14 cursor) :=
    Exec.loadWord 2 7 (addr := BitVec.ofNat w wS) (by simp [s13])
      (by simpa [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1] using wCell)
  let s15 := s14.writeWord 0 (BitVec.ofNat w (dx * W))
  have e15 : Exec tape (.prim (.wordBinary .mul 0 0 2)) s14 cursor 1 (.normal s15 cursor) :=
    Exec.wordBinary .mul 0 0 2 (a := BitVec.ofNat w dx) (b := BitVec.ofNat w W)
      (by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, Store.writeWord,
        Store.writeRegisterValue])
      (by simp [s14])
      (by simp only [evalWordBinary]; rw [ofNat_mul_ofNat_eq])
  let s16 := s15.writeWord 0 (BitVec.ofNat w (dx * W + dy))
  have e16 : Exec tape (.prim (.wordBinary .add 0 0 1)) s15 cursor 1 (.normal s16 cursor) :=
    Exec.wordBinary .add 0 0 1 (a := BitVec.ofNat w (dx * W)) (b := BitVec.ofNat w dy)
      (by simp [s15])
      (by simp [s15, s14, s13, s12, Store.writeWord, Store.writeRegisterValue])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s17 := s16.writeWord 7 (BitVec.ofNat w dst)
  have e17 : Exec tape (.prim (.wordConst 7 dst)) s16 cursor 1 (.normal s17 cursor) :=
    Exec.wordConst 7 dstFits
  have e18 := Exec.storeWord (σ := s17) (tape := tape) (cursor := cursor) 7 0
    (addr := BitVec.ofNat w dst) (v := BitVec.ofNat w (dx * W + dy)) (by simp [s17])
    (by simp [s17, s16, Store.writeWord])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
    (Exec.seqNormal e9 (Exec.seqNormal e10 (Exec.seqNormal e11 (Exec.seqNormal e12
    (Exec.seqNormal e13 (Exec.seqNormal e14 (Exec.seqNormal e15 (Exec.seqNormal e16
    (Exec.seqNormal e17 e18)))))))))))))))), ?_⟩
  funext i
  simp [Store.writeCellWord, cellUpdate, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7,
    s6, s5, s4, s3, s2, s1]

public theorem keyCell74_spec {w dst xS yS mxS myS wS dx dy W : ℕ} {X X0 Y Y0 : ℝ} {m : Mem w}
    (xCell : m (BitVec.ofNat w xS) = some (.real X))
    (mxCell : m (BitVec.ofNat w mxS) = some (.real X0))
    (yCell : m (BitVec.ofNat w yS) = some (.real Y))
    (myCell : m (BitVec.ofNat w myS) = some (.real Y0))
    (wCell : m (BitVec.ofNat w wS) = some (.word (BitVec.ofNat w W)))
    (hx : X - X0 = (dx : ℝ)) (hy : Y - Y0 = (dy : ℝ))
    (dstFits : dst < 2 ^ w := by omega) (xFits : xS < 2 ^ w := by omega)
    (yFits : yS < 2 ^ w := by omega) (mxFits : mxS < 2 ^ w := by omega)
    (myFits : myS < 2 ^ w := by omega) (wFits : wS < 2 ^ w := by omega)
    (dxFits : dx < 2 ^ w := by omega) (dyFits : dy < 2 ^ w := by omega) :
    MemSpec (keyCell74 dst xS yS mxS myS wS) m
      (Writes 18 (cellUpdate m dst (.word (BitVec.ofNat w (dx * W + dy))))) :=
  .of_exec fun _ _ _ hσ ↦ by
    subst hσ
    exact keyCell74_exec dstFits xFits yFits mxFits myFits wFits dxFits dyFits xCell mxCell yCell
      myCell wCell hx hy

@[expose] public def spanCheck74 (dst nS axS AxS ayS AyS : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 nS)) (.seq (.prim (.load .word 0 7))
  (.seq (.prim (.wordBinary .add 0 0 0)) (.seq (.prim (.wordToReal 0 0))
  (.seq (.prim (.wordConst 7 AxS)) (.seq (.prim (.load .real 1 7))
  (.seq (.prim (.wordConst 7 axS)) (.seq (.prim (.load .real 2 7))
  (.seq (.prim (.realBinary .sub 1 1 2)) (.seq (.prim (.realBinary .le 1 1 0))
  (.seq (.prim (.wordConst 7 AyS)) (.seq (.prim (.load .real 2 7))
  (.seq (.prim (.wordConst 7 ayS)) (.seq (.prim (.load .real 3 7))
  (.seq (.prim (.realBinary .sub 2 2 3)) (.seq (.prim (.realBinary .le 2 2 0))
  (.seq (.prim (.wordBinary .mul 1 1 2))
  (.seq (.prim (.wordConst 7 dst)) (.prim (.store 7 1)))))))))))))))))))

public theorem ite_mul_ite_nat (p q : Prop) [Decidable p] [Decidable q] :
    (if p then 1 else 0) * (if q then 1 else 0) = (if p ∧ q then 1 else 0 : ℕ) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

public theorem spanCheck74_exec {w dst nS axS AxS ayS AyS N : ℕ} {ax Ax ay Ay : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dstFits : dst < 2 ^ w) (nFits : nS < 2 ^ w)
    (axFits : axS < 2 ^ w) (AxFits : AxS < 2 ^ w) (ayFits : ayS < 2 ^ w) (AyFits : AyS < 2 ^ w)
    (twoN : N + N < 2 ^ w)
    (nCell : σ.memory (BitVec.ofNat w nS) = some (.word (BitVec.ofNat w N)))
    (axCell : σ.memory (BitVec.ofNat w axS) = some (.real ax))
    (AxCell : σ.memory (BitVec.ofNat w AxS) = some (.real Ax))
    (ayCell : σ.memory (BitVec.ofNat w ayS) = some (.real ay))
    (AyCell : σ.memory (BitVec.ofNat w AyS) = some (.real Ay)) :
    ∃ out : Store w, Exec tape (spanCheck74 dst nS axS AxS ayS AyS) σ cursor 19
      (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w
        (if Ax - ax ≤ ((N + N : ℕ) : ℝ) ∧ Ay - ay ≤ ((N + N : ℕ) : ℝ) then 1 else 0))) := by
  let B : ℝ := ((N + N : ℕ) : ℝ)
  let s1 := σ.writeWord 7 (BitVec.ofNat w nS)
  have e1 : Exec tape (.prim (.wordConst 7 nS)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 nFits
  let s2 := s1.writeWord 0 (BitVec.ofNat w N)
  have e2 : Exec tape (.prim (.load .word 0 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadWord 0 7 (addr := BitVec.ofNat w nS) (by simp [s1]) (by simpa [s1] using nCell)
  let s3 := s2.writeWord 0 (BitVec.ofNat w (N + N))
  have e3 : Exec tape (.prim (.wordBinary .add 0 0 0)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .add 0 0 0 (a := BitVec.ofNat w N) (b := BitVec.ofNat w N)
      (by simp [s2]) (by simp [s2]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s4 := s3.writeRegisterValue 0 (.real B)
  have e4 : Exec tape (.prim (.wordToReal 0 0)) s3 cursor 1 (.normal s4 cursor) := by
    have h := geom74_wordToReal_exec (σ := s3) (tape := tape) (cursor := cursor) 0 0
      (b := BitVec.ofNat w (N + N)) (by simp [s3])
    rwa [toNat_ofNat_of_lt twoN] at h
  let s5 := s4.writeWord 7 (BitVec.ofNat w AxS)
  have e5 : Exec tape (.prim (.wordConst 7 AxS)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordConst 7 AxFits
  let s6 := s5.writeRegisterValue 1 (.real Ax)
  have e6 : Exec tape (.prim (.load .real 1 7)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.loadRealValue 1 7 (addr := BitVec.ofNat w AxS) (by simp [s5])
      (by simpa [s5, s4, s3, s2, s1] using AxCell)
  let s7 := s6.writeWord 7 (BitVec.ofNat w axS)
  have e7 : Exec tape (.prim (.wordConst 7 axS)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordConst 7 axFits
  let s8 := s7.writeRegisterValue 2 (.real ax)
  have e8 : Exec tape (.prim (.load .real 2 7)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.loadRealValue 2 7 (addr := BitVec.ofNat w axS) (by simp [s7])
      (by simpa [s7, s6, s5, s4, s3, s2, s1] using axCell)
  let s9 := s8.writeRegisterValue 1 (.real (Ax - ax))
  have e9 : Exec tape (.prim (.realBinary .sub 1 1 2)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.realBinaryValue .sub 1 1 2 (a := Ax) (b := ax)
      (by simp [s8, s7, s6, Store.writeWord, Store.writeRegisterValue]) (by simp [s8]) rfl
  let f1 : ℕ := if Ax - ax ≤ B then 1 else 0
  let s10 := s9.writeRegisterValue 1 (.word (BitVec.ofNat w f1))
  have e10 : Exec tape (.prim (.realBinary .le 1 1 0)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.realBinaryValue .le 1 1 0 (a := Ax - ax) (b := B) (by simp [s9])
      (by simp [s9, s8, s7, s6, s5, s4, Store.writeWord, Store.writeRegisterValue])
      (by rw [← comparisonWord_eq_ofNat]; rfl)
  have r10 : s10.reg 1 = some (.word (BitVec.ofNat w f1)) := by simp [s10]
  let s11 := s10.writeWord 7 (BitVec.ofNat w AyS)
  have e11 : Exec tape (.prim (.wordConst 7 AyS)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.wordConst 7 AyFits
  let s12 := s11.writeRegisterValue 2 (.real Ay)
  have e12 : Exec tape (.prim (.load .real 2 7)) s11 cursor 1 (.normal s12 cursor) :=
    Exec.loadRealValue 2 7 (addr := BitVec.ofNat w AyS) (by simp [s11])
      (by simpa [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1] using AyCell)
  let s13 := s12.writeWord 7 (BitVec.ofNat w ayS)
  have e13 : Exec tape (.prim (.wordConst 7 ayS)) s12 cursor 1 (.normal s13 cursor) :=
    Exec.wordConst 7 ayFits
  let s14 := s13.writeRegisterValue 3 (.real ay)
  have e14 : Exec tape (.prim (.load .real 3 7)) s13 cursor 1 (.normal s14 cursor) :=
    Exec.loadRealValue 3 7 (addr := BitVec.ofNat w ayS) (by simp [s13])
      (by simpa [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1] using ayCell)
  let s15 := s14.writeRegisterValue 2 (.real (Ay - ay))
  have e15 : Exec tape (.prim (.realBinary .sub 2 2 3)) s14 cursor 1 (.normal s15 cursor) :=
    Exec.realBinaryValue .sub 2 2 3 (a := Ay) (b := ay)
      (by simp [s14, s13, s12, Store.writeWord, Store.writeRegisterValue]) (by simp [s14]) rfl
  let f2 : ℕ := if Ay - ay ≤ B then 1 else 0
  let s16 := s15.writeRegisterValue 2 (.word (BitVec.ofNat w f2))
  have e16 : Exec tape (.prim (.realBinary .le 2 2 0)) s15 cursor 1 (.normal s16 cursor) :=
    Exec.realBinaryValue .le 2 2 0 (a := Ay - ay) (b := B) (by simp [s15])
      (by simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, Store.writeWord,
        Store.writeRegisterValue])
      (by rw [← comparisonWord_eq_ofNat]; rfl)
  have r16 : s16.reg 1 = some (.word (BitVec.ofNat w f1)) := by
    simp only [s16, s15, s14, s13, s12, s11, Store.writeWord, Store.writeRegisterValue]
    simpa using r10
  let s17 := s16.writeWord 1 (BitVec.ofNat w (f1 * f2))
  have e17 : Exec tape (.prim (.wordBinary .mul 1 1 2)) s16 cursor 1 (.normal s17 cursor) :=
    Exec.wordBinary .mul 1 1 2 (a := BitVec.ofNat w f1) (b := BitVec.ofNat w f2) r16
      (by simp [s16])
      (by simp only [evalWordBinary]; rw [ofNat_mul_ofNat_eq])
  let s18 := s17.writeWord 7 (BitVec.ofNat w dst)
  have e18 : Exec tape (.prim (.wordConst 7 dst)) s17 cursor 1 (.normal s18 cursor) :=
    Exec.wordConst 7 dstFits
  have e19 := Exec.storeWord (σ := s18) (tape := tape) (cursor := cursor) 7 1
    (addr := BitVec.ofNat w dst) (v := BitVec.ofNat w (f1 * f2)) (by simp [s18])
    (by simp [s18, s17, Store.writeWord])
  have hf : f1 * f2 =
      (if Ax - ax ≤ ((N + N : ℕ) : ℝ) ∧ Ay - ay ≤ ((N + N : ℕ) : ℝ) then 1 else 0) :=
    ite_mul_ite_nat _ _
  rw [← hf]
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
    (Exec.seqNormal e9 (Exec.seqNormal e10 (Exec.seqNormal e11 (Exec.seqNormal e12
    (Exec.seqNormal e13 (Exec.seqNormal e14 (Exec.seqNormal e15 (Exec.seqNormal e16
    (Exec.seqNormal e17 (Exec.seqNormal e18 e19))))))))))))))))), ?_⟩
  funext i
  simp only [Store.writeCellWord, cellUpdate, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9,
    s8, s7, s6, s5, s4, s3, s2, s1, Store.writeWord_memory, Store.writeRegisterValue_memory]

public theorem spanCheck74_spec {w dst nS axS AxS ayS AyS N : ℕ} {ax Ax ay Ay : ℝ} {m : Mem w}
    (nCell : m (BitVec.ofNat w nS) = some (.word (BitVec.ofNat w N)))
    (axCell : m (BitVec.ofNat w axS) = some (.real ax))
    (AxCell : m (BitVec.ofNat w AxS) = some (.real Ax))
    (ayCell : m (BitVec.ofNat w ayS) = some (.real ay))
    (AyCell : m (BitVec.ofNat w AyS) = some (.real Ay))
    (twoN : N + N < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega)
    (nFits : nS < 2 ^ w := by omega) (axFits : axS < 2 ^ w := by omega)
    (AxFits : AxS < 2 ^ w := by omega) (ayFits : ayS < 2 ^ w := by omega)
    (AyFits : AyS < 2 ^ w := by omega) :
    MemSpec (spanCheck74 dst nS axS AxS ayS AyS) m
      (Writes 19 (cellUpdate m dst (.word (BitVec.ofNat w
        (if Ax - ax ≤ ((N + N : ℕ) : ℝ) ∧ Ay - ay ≤ ((N + N : ℕ) : ℝ) then 1 else 0))))) :=
  .of_exec fun _ _ _ hσ ↦ by
    subst hσ
    exact spanCheck74_exec dstFits nFits axFits AxFits ayFits AyFits twoN nCell axCell AxCell
      ayCell AyCell

@[expose] public def dir74Disc : ℕ := 210

public theorem dir74Disc_cell : dir74Small < dir74Disc ∧ dir74Disc < 224 := by decide

@[expose] public def geomKeyBase74 (B n : ℕ) : ℕ := B + 34 * n + 82

public theorem geomKeyBase74_eq_spare (n : ℕ) :
    geomKeyBase74 (regionBase n .bfsWork) n = bfsPrivate74 n + bp74Spare n := by
  unfold geomKeyBase74 bfsPrivate74 bp74Spare bp74ListB bp74ListA bp74Stamp
  rw [bp74Static_eq]
  ring

public theorem geomKeys74_in_spare (n : ℕ) : bp74Spare n + n ≤ bp74Frame n := by
  unfold bp74Frame
  omega

@[expose] public def GeomKeys74Frame {w : ℕ} (C KB n : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 12 ≤ i) → i ≠ dir74Disc → (i < KB ∨ KB + n ≤ i) →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

namespace GeomKeys74Frame

variable {w C KB n : ℕ}

public theorem refl (m : Mem w) : GeomKeys74Frame C KB n m m := fun _ _ _ _ _ ↦ rfl

public theorem trans {m₁ m₂ m₃ : Mem w} (h₁ : GeomKeys74Frame C KB n m₁ m₂)
    (h₂ : GeomKeys74Frame C KB n m₂ m₃) : GeomKeys74Frame C KB n m₁ m₃ :=
  fun i fi a b c ↦ (h₂ i fi a b c).trans (h₁ i fi a b c)

public theorem update {m m' : Mem w} {a : ℕ} {v : Value w} (h : GeomKeys74Frame C KB n m m')
    (fa : a < 2 ^ w)
    (ha : (C ≤ a ∧ a < C + 12) ∨ a = dir74Disc ∨ (KB ≤ a ∧ a < KB + n)) :
    GeomKeys74Frame C KB n m (cellUpdate m' a v) := by
  intro i fi hc hd hk
  rw [cellUpdate_other m' v fi fa (by unfold dir74Disc at hd ha; omega)]
  exact h i fi hc hd hk

public theorem same {m m' : Mem w} (h : GeomKeys74Frame C KB n m m') {lo hi : ℕ}
    (hc : hi ≤ C ∨ C + 12 ≤ lo) (hd : hi ≤ dir74Disc ∨ dir74Disc < lo)
    (hk : hi ≤ KB ∨ KB + n ≤ lo) : Same lo hi m m' :=
  fun i fi li ui ↦ h i fi (by omega) (by omega) (by omega)

end GeomKeys74Frame

public noncomputable abbrev cellX74 {n : ℕ} (point : Fin n → ℝ × ℝ) (v : Fin n) : ℤ :=
  (halfUnitCell (point v)).1

public noncomputable abbrev cellY74 {n : ℕ} (point : Fin n → ℝ × ℝ) (v : Fin n) : ℤ :=
  (halfUnitCell (point v)).2

@[expose] public noncomputable def geomMin74 {n : ℕ} (f : Fin n → ℤ) : ℤ :=
  if h : 0 < n then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ f else 0

public theorem geomMin74_le {n : ℕ} (f : Fin n → ℤ) (v : Fin n) : geomMin74 f ≤ f v := by
  unfold geomMin74
  rw [dite_eq_left v.pos]
  exact Finset.inf'_le _ (Finset.mem_univ v)

public theorem geomMin74_eq {n : ℕ} {f : Fin n → ℤ} {a : ℤ} (lb : ∀ v, a ≤ f v)
    (att : ∃ v, f v = a) : geomMin74 f = a := by
  obtain ⟨v, hv⟩ := att
  apply le_antisymm
  · rw [← hv]
    exact geomMin74_le f v
  · unfold geomMin74
    rw [dite_eq_left v.pos]
    exact Finset.le_inf' _ _ (fun u _ ↦ lb u)

@[expose] public def geomSpanOk74 {n : ℕ} (point : Fin n → ℝ × ℝ) : Prop :=
  ∀ u v : Fin n, cellX74 point u ≤ cellX74 point v + 2 * n ∧
    cellY74 point u ≤ cellY74 point v + 2 * n

@[expose] public noncomputable def geomDiscFlag74 {n : ℕ} (point : Fin n → ℝ × ℝ) : ℕ :=
  open Classical in if geomSpanOk74 point then 0 else 1

@[expose] public noncomputable def geomKey74 {n : ℕ} (point : Fin n → ℝ × ℝ) (v : Fin n) : ℕ :=
  (cellX74 point v - geomMin74 (cellX74 point)).toNat * (2 * n + 1) +
    (cellY74 point v - geomMin74 (cellY74 point)).toNat

public theorem geomDiscFlag74_eq_zero_iff {n : ℕ} (point : Fin n → ℝ × ℝ) :
    geomDiscFlag74 point = 0 ↔ geomSpanOk74 point := by
  unfold geomDiscFlag74
  split_ifs with h <;> simp [h]

public theorem geomDiscFlag74_eq_one_iff {n : ℕ} (point : Fin n → ℝ × ℝ) :
    geomDiscFlag74 point = 1 ↔ ¬ geomSpanOk74 point := by
  unfold geomDiscFlag74
  split_ifs with h <;> simp [h]

public theorem geomSpanOk74_of_connected {n : ℕ} (point : Fin n → ℝ × ℝ)
    (conn : (thresholdGraph point 1).Connected) : geomSpanOk74 point :=
  fun u v ↦ ⟨halfUnitCell_span_fst_of_connected point conn u v,
    halfUnitCell_span_snd_of_connected point conn u v⟩

public theorem not_connected_of_not_geomSpanOk74 {n : ℕ} (point : Fin n → ℝ × ℝ)
    (h : ¬ geomSpanOk74 point) : ¬ (thresholdGraph point 1).Connected :=
  fun conn ↦ h (geomSpanOk74_of_connected point conn)

public theorem geomSpanOk74_of_ctx {n : ℕ} (ctx : Section74Context n)
    (conn : ctx.graph.Connected) : geomSpanOk74 ctx.point :=
  geomSpanOk74_of_connected ctx.point conn

public theorem geomDisc74_exactDiameter {n : ℕ} (hn : 0 < n) (point : UDG.Spec.Input n)
    (h : ¬ geomSpanOk74 (fun v ↦ halfCoordinates (point v))) :
    UDG.Spec.exactDiameter point = ⊤ := by
  have g : thresholdGraph (fun v ↦ halfCoordinates (point v)) 1 =
      UDG.Spec.unitDiskGraph point :=
    Section74Context.ofInput_graph point 0 0
  apply UDG.Spec.exactDiameter_disconnected hn point
  rw [← g]
  exact not_connected_of_not_geomSpanOk74 _ h

public theorem geomKey74_coord_bounds {n : ℕ} {point : Fin n → ℝ × ℝ}
    (ok : geomSpanOk74 point) (v : Fin n) :
    0 ≤ cellX74 point v - geomMin74 (cellX74 point) ∧
      cellX74 point v - geomMin74 (cellX74 point) ≤ 2 * n ∧
      0 ≤ cellY74 point v - geomMin74 (cellY74 point) ∧
      cellY74 point v - geomMin74 (cellY74 point) ≤ 2 * n := by
  have hpos := v.pos
  have mx := geomMin74_le (cellX74 point) v
  have my := geomMin74_le (cellY74 point) v
  obtain ⟨u, hu⟩ : ∃ u, cellX74 point u = geomMin74 (cellX74 point) := by
    unfold geomMin74
    rw [dite_eq_left hpos]
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (cellX74 point)
    exact ⟨u, hu.symm⟩
  obtain ⟨u', hu'⟩ : ∃ u, cellY74 point u = geomMin74 (cellY74 point) := by
    unfold geomMin74
    rw [dite_eq_left hpos]
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      ⟨⟨0, hpos⟩, Finset.mem_univ _⟩ (cellY74 point)
    exact ⟨u, hu.symm⟩
  have b1 := (ok v u).1
  have b2 := (ok v u').2
  omega

private theorem mul_add_inj {a b c d W : ℕ} (hb : b < W) (hd : d < W)
    (h : a * W + b = c * W + d) : a = c ∧ b = d := by
  have hW : 0 < W := by omega
  have h1 : (b + a * W) / W = a := by
    rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hb, Nat.zero_add]
  have h2 : (d + c * W) / W = c := by
    rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hd, Nat.zero_add]
  have ac : a = c := by
    rw [← h1, ← h2, Nat.add_comm b, Nat.add_comm d, h]
  subst ac
  omega

public theorem geomKey74_lt {n : ℕ} {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point)
    (v : Fin n) : geomKey74 point v < (2 * n + 1) ^ 2 := by
  obtain ⟨x0, x1, y0, y1⟩ := geomKey74_coord_bounds ok v
  unfold geomKey74
  have hx : (cellX74 point v - geomMin74 (cellX74 point)).toNat ≤ 2 * n := by omega
  have hy : (cellY74 point v - geomMin74 (cellY74 point)).toNat ≤ 2 * n := by omega
  generalize (cellX74 point v - geomMin74 (cellX74 point)).toNat = a at hx
  generalize (cellY74 point v - geomMin74 (cellY74 point)).toNat = b at hy
  nlinarith

public theorem geomKey74_eq_iff {n : ℕ} {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point)
    (u v : Fin n) :
    geomKey74 point u = geomKey74 point v ↔ halfUnitCell (point u) = halfUnitCell (point v) := by
  constructor
  · intro h
    obtain ⟨ux0, ux1, uy0, uy1⟩ := geomKey74_coord_bounds ok u
    obtain ⟨vx0, vx1, vy0, vy1⟩ := geomKey74_coord_bounds ok v
    unfold geomKey74 at h
    obtain ⟨hx, hy⟩ := mul_add_inj (by omega) (by omega) h
    have ex := congrArg (fun k : ℕ ↦ (k : ℤ)) hx
    have ey := congrArg (fun k : ℕ ↦ (k : ℤ)) hy
    simp only [Int.toNat_of_nonneg ux0, Int.toNat_of_nonneg vx0, Int.toNat_of_nonneg uy0,
      Int.toNat_of_nonneg vy0] at ex ey
    exact Prod.ext (by simp only [cellX74] at ex; omega) (by simp only [cellY74] at ey; omega)
  · intro h
    unfold geomKey74
    simp only [cellX74, cellY74, h]

public theorem geomKey74_lt_word {n : ℕ} {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point)
    (v : Fin n) : geomKey74 point v < 2 ^ wordWidth 96 n := by
  have k := geomKey74_lt ok v
  have q := quadratic_le_seg n
  have s := seg_lt n
  have h2 : (2 * n + 1) ^ 2 ≤ (2 * (n + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have : (2 * n + 1) ^ 2 ≤ 512 * (n + 2) ^ 2 := by rw [mul_pow] at h2; nlinarith
  omega

@[expose] public def Ext74 {n : ℕ} (f : Fin n → ℤ) (j : ℕ) (a A : ℤ) : Prop :=
  (∀ v : Fin n, (v : ℕ) < j → a ≤ f v ∧ f v ≤ A) ∧ (∃ v, f v = a) ∧ (∃ v, f v = A)

public theorem Ext74.init {n : ℕ} (f : Fin n → ℤ) (v : Fin n) : Ext74 f 0 (f v) (f v) :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), ⟨v, rfl⟩, ⟨v, rfl⟩⟩

public theorem Ext74.step {n : ℕ} {f : Fin n → ℤ} {j : ℕ} {a A : ℤ} (h : Ext74 f j a A)
    (hj : j < n) : Ext74 f (j + 1) (min a (f ⟨j, hj⟩)) (max A (f ⟨j, hj⟩)) := by
  obtain ⟨bd, ⟨u, hu⟩, ⟨u', hu'⟩⟩ := h
  refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge (v : ℕ) j with lt | ge
    · have := bd v lt
      exact ⟨min_le_of_left_le this.1, le_max_of_le_left this.2⟩
    · have e : v = ⟨j, hj⟩ := Fin.ext (by simp only; omega)
      subst e
      exact ⟨min_le_right _ _, le_max_right _ _⟩
  · rcases le_total a (f ⟨j, hj⟩) with h | h
    · exact ⟨u, by rw [min_eq_left h, hu]⟩
    · exact ⟨⟨j, hj⟩, by rw [min_eq_right h]⟩
  · rcases le_total A (f ⟨j, hj⟩) with h | h
    · exact ⟨⟨j, hj⟩, by rw [max_eq_right h]⟩
    · exact ⟨u', by rw [max_eq_left h, hu']⟩

public theorem Ext74.min_eq {n : ℕ} {f : Fin n → ℤ} {a A : ℤ} (h : Ext74 f n a A) :
    geomMin74 f = a :=
  geomMin74_eq (fun v ↦ (h.1 v v.isLt).1) h.2.1

public theorem geomSpan74_iff_ext {n : ℕ} {point : Fin n → ℝ × ℝ} {a A b B : ℤ}
    (ex : Ext74 (cellX74 point) n a A) (ey : Ext74 (cellY74 point) n b B) :
    ((A : ℝ) - a ≤ ((n + n : ℕ) : ℝ) ∧ (B : ℝ) - b ≤ ((n + n : ℕ) : ℝ)) ↔
      geomSpanOk74 point := by
  have cast : ∀ X x : ℤ, ((X : ℝ) - x ≤ ((n + n : ℕ) : ℝ) ↔ X - x ≤ 2 * n) := by
    intro X x
    have e : ((n + n : ℕ) : ℝ) = ((2 * (n : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [e, ← Int.cast_sub, Int.cast_le]
  rw [cast, cast]
  obtain ⟨bx, ⟨ux, hux⟩, ⟨ux', hux'⟩⟩ := ex
  obtain ⟨by_, ⟨uy, huy⟩, ⟨uy', huy'⟩⟩ := ey
  constructor
  · rintro ⟨h1, h2⟩ u v
    have pu := bx u u.isLt
    have pv := bx v v.isLt
    have qu := by_ u u.isLt
    have qv := by_ v v.isLt
    constructor <;> omega
  · intro ok
    have o1 := (ok ux' ux).1
    have o2 := (ok uy' uy).2
    constructor <;> omega

public theorem inputAt_point_fst {w n I : ℕ} {point : Fin n → ℝ × ℝ} {m : Mem w}
    (h : InputAt m I point) (j : Fin n) :
    m (BitVec.ofNat w (I + 1 + 2 * (j : ℕ))) = some (.real (point j).1) := by
  have c := h.coords (2 * j) (by omega)
  have hlt : 2 * (j : ℕ) / 2 < n := by omega
  have e : (⟨2 * (j : ℕ) / 2, hlt⟩ : Fin n) = j := Fin.ext (by simp only; omega)
  unfold inputCoord at c
  rw [dite_eq_left hlt, ite_eq_left (by omega), e] at c
  exact c

public theorem inputAt_point_snd {w n I : ℕ} {point : Fin n → ℝ × ℝ} {m : Mem w}
    (h : InputAt m I point) (j : Fin n) :
    m (BitVec.ofNat w (I + 1 + 2 * (j : ℕ) + 1)) = some (.real (point j).2) := by
  have c := h.coords (2 * j + 1) (by omega)
  have hlt : (2 * (j : ℕ) + 1) / 2 < n := by omega
  have e : (⟨(2 * (j : ℕ) + 1) / 2, hlt⟩ : Fin n) = j := Fin.ext (by simp only; omega)
  unfold inputCoord at c
  rw [dite_eq_left hlt, ite_eq_right (by omega), e, show I + 1 + (2 * (j : ℕ) + 1) =
    I + 1 + 2 * (j : ℕ) + 1 by omega] at c
  exact c

@[expose] public def geomScanBody74 (C : ℕ) : Stmt :=
  .seq (pointCell74 (C + 1) (C + 6) (C + 7))
  (.seq (minCell74 (C + 2) (C + 6)) (.seq (minCell74 (C + 3) (C + 7))
  (.seq (maxCell74 (C + 4) (C + 6)) (.seq (maxCell74 (C + 5) (C + 7))
  (.seq (addConstCell (C + 1) (C + 1) 2) (subConstCell C C 1))))))

@[expose] public def geomKeyBody74 (C : ℕ) : Stmt :=
  .seq (pointCell74 (C + 1) (C + 6) (C + 7))
  (.seq (keyCell74 (C + 11) (C + 6) (C + 7) (C + 2) (C + 3) (C + 10))
  (.seq (storeWordDeref (C + 11) (C + 9) 0)
  (.seq (addConstCell (C + 9) (C + 9) 1)
  (.seq (addConstCell (C + 1) (C + 1) 2) (subConstCell C C 1)))))

@[expose] public def geomKeysPhase74 (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 dir74Disc)
  (.seq (bumpCell (C + 10) dir74N dir74N 1)
  (.seq (addConstCell (C + 10) (C + 10) 1)
  (.seq (copyWordCell (dir74Base .bfsWork) (C + 9))
  (.seq (bumpCell (C + 9) (C + 9) dir74N 34)
  (.seq (addConstCell (C + 9) (C + 9) 82)
  (.seq (addConstCell (C + 1) (dir74Base .input) 1)
  (.seq (copyWordCell dir74N C) (whileCell C (geomKeyBody74 C)))))))))

@[expose] public def geomMain74 (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 1) (dir74Base .input) 1)
  (.seq (pointCell74 (C + 1) (C + 2) (C + 3))
  (.seq (copyRealCell (C + 2) (C + 4))
  (.seq (copyRealCell (C + 3) (C + 5))
  (.seq (whileCell C (geomScanBody74 C))
  (.seq (spanCheck74 (C + 8) dir74N (C + 2) (C + 4) (C + 3) (C + 5))
    (iteCell (C + 8) (storeConstCell 1 dir74Disc) (geomKeysPhase74 C)))))))

@[expose] public def geomKeys74 (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N C) (iteCell C (storeConstCell 0 dir74Disc) (geomMain74 C))

local macro "gframe" : tactic => `(tactic| (repeat' (first
  | assumption
  | exact GeomKeys74Frame.refl _
  | refine GeomKeys74Frame.update ?_ (by omega) (by omega))))

@[expose] public def GeomScanInv74 {w : ℕ} (C n I KB : ℕ) (point : Fin n → ℝ × ℝ) (m0 : Mem w)
    (i : ℕ) (m : Mem w) : Prop :=
  i ≤ n ∧ GeomKeys74Frame C KB n m0 m ∧ Holds m C i ∧ Holds m (C + 1) (I + 1 + 2 * (n - i)) ∧
  ∃ a b A B : ℤ, m (BitVec.ofNat w (C + 2)) = some (.real (a : ℝ)) ∧
    m (BitVec.ofNat w (C + 3)) = some (.real (b : ℝ)) ∧
    m (BitVec.ofNat w (C + 4)) = some (.real (A : ℝ)) ∧
    m (BitVec.ofNat w (C + 5)) = some (.real (B : ℝ)) ∧
    Ext74 (cellX74 point) (n - i) a A ∧ Ext74 (cellY74 point) (n - i) b B

public theorem geomScanBody74_step {w C n I KB : ℕ} {point : Fin n → ℝ × ℝ} {m0 : Mem w}
    (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KB) (top : KB + n ≤ 2 ^ w)
    (input : InputAt m0 I point) (i : ℕ) (m : Mem w)
    (inv : GeomScanInv74 C n I KB point m0 (i + 1) m) :
    MemSpec (geomScanBody74 C) m fun k m' ↦ GeomScanInv74 C n I KB point m0 i m' ∧ k ≤ 79 := by
  obtain ⟨hi, fr, cC, cP, a, b, A, B, ca, cb, cA, cB, ex, ey⟩ := inv
  have hD : dir74Disc = 210 := rfl
  have hj : n - (i + 1) < n := by omega
  have xC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
      some (.real (point ⟨n - (i + 1), hj⟩).1) := by
    rw [fr (I + 1 + 2 * (n - (i + 1))) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_fst input ⟨n - (i + 1), hj⟩
  have yC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
      some (.real (point ⟨n - (i + 1), hj⟩).2) := by
    rw [fr (I + 1 + 2 * (n - (i + 1)) + 1) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_snd input ⟨n - (i + 1), hj⟩
  unfold geomScanBody74
  mstep pointCell74_spec (q := point ⟨n - (i + 1), hj⟩) cP xC yC
  mstep minCell74_spec (by cell_read [Holds]) (by cell_read [Holds])
  mstep minCell74_spec (by cell_read [Holds]) (by cell_read [Holds])
  mstep maxCell74_spec (by cell_read [Holds]) (by cell_read [Holds])
  mstep maxCell74_spec (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mlast subConstCell_spec (by cell_read [Holds])
  have e1 : I + 1 + 2 * (n - (i + 1)) + 2 = I + 1 + 2 * (n - i) := by omega
  have e2 : n - i = n - (i + 1) + 1 := by omega
  refine ⟨⟨by omega, by gframe, by cell_read [Holds, Nat.add_sub_cancel],
    by cell_read [Holds, e1],
    min a (cellX74 point ⟨n - (i + 1), hj⟩), min b (cellY74 point ⟨n - (i + 1), hj⟩),
    max A (cellX74 point ⟨n - (i + 1), hj⟩), max B (cellY74 point ⟨n - (i + 1), hj⟩),
    by cell_read [Holds, Int.cast_min], by cell_read [Holds, Int.cast_min],
    by cell_read [Holds, Int.cast_max], by cell_read [Holds, Int.cast_max],
    by rw [e2]; exact ex.step hj, by rw [e2]; exact ey.step hj⟩, by omega⟩

public theorem geomScanLoop74 {w C n I KB : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem w}
    (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KB) (top : KB + n ≤ 2 ^ w)
    (input : InputAt m0 I point) (start : GeomScanInv74 C n I KB point m0 n m) :
    MemSpec (whileCell C (geomScanBody74 C)) m fun k m' ↦
      GeomScanInv74 C n I KB point m0 0 m' ∧ k ≤ 83 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 79) (GeomScanInv74 C n I KB point m0)
    (by omega) (fun i m h ↦ ⟨by have := h.1; omega, h.2.2.1⟩)
    (fun i m h ↦ geomScanBody74_step ctrl lowI hiI top input i m h) start) ?_
  rintro k m' ⟨h, hk⟩
  exact ⟨h, by omega⟩

@[expose] public def GeomKeyInv74 {w : ℕ} (C n I KB : ℕ) (point : Fin n → ℝ × ℝ) (m0 : Mem w)
    (i : ℕ) (m : Mem w) : Prop :=
  i ≤ n ∧ GeomKeys74Frame C KB n m0 m ∧ Holds m C i ∧ Holds m (C + 1) (I + 1 + 2 * (n - i)) ∧
  Holds m (C + 9) (KB + (n - i)) ∧ Holds m (C + 10) (2 * n + 1) ∧
  m (BitVec.ofNat w (C + 2)) = some (.real (geomMin74 (cellX74 point) : ℝ)) ∧
  m (BitVec.ofNat w (C + 3)) = some (.real (geomMin74 (cellY74 point) : ℝ)) ∧
  Holds m dir74Disc 0 ∧ ∀ v : Fin n, (v : ℕ) < n - i → Holds m (KB + v) (geomKey74 point v)

private theorem natCast_toNat_of_nonneg {x : ℤ} (h : 0 ≤ x) : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]

public theorem geomKeyBody74_step {w C n I KB : ℕ} {point : Fin n → ℝ × ℝ} {m0 : Mem w}
    (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KB) (top : KB + n ≤ 2 ^ w)
    (input : InputAt m0 I point) (ok : geomSpanOk74 point) (i : ℕ) (m : Mem w)
    (inv : GeomKeyInv74 C n I KB point m0 (i + 1) m) :
    MemSpec (geomKeyBody74 C) m fun k m' ↦ GeomKeyInv74 C n I KB point m0 i m' ∧ k ≤ 58 := by
  obtain ⟨hi, fr, cC, cP, cQ, cW, cmx, cmy, cD, keys⟩ := inv
  have hD : dir74Disc = 210 := rfl
  have hj : n - (i + 1) < n := by omega
  have xC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) =
      some (.real (point ⟨n - (i + 1), hj⟩).1) := by
    rw [fr (I + 1 + 2 * (n - (i + 1))) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_fst input ⟨n - (i + 1), hj⟩
  have yC : m (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
      some (.real (point ⟨n - (i + 1), hj⟩).2) := by
    rw [fr (I + 1 + 2 * (n - (i + 1)) + 1) (by omega) (by omega) (by omega) (by omega)]
    exact inputAt_point_snd input ⟨n - (i + 1), hj⟩
  obtain ⟨x0, x1, y0, y1⟩ := geomKey74_coord_bounds ok ⟨n - (i + 1), hj⟩
  have hx : ((cellX74 point ⟨n - (i + 1), hj⟩ : ℤ) : ℝ) - (geomMin74 (cellX74 point) : ℝ) =
      (((cellX74 point ⟨n - (i + 1), hj⟩ - geomMin74 (cellX74 point)).toNat : ℕ) : ℝ) := by
    rw [natCast_toNat_of_nonneg x0, Int.cast_sub]
  have hy : ((cellY74 point ⟨n - (i + 1), hj⟩ : ℤ) : ℝ) - (geomMin74 (cellY74 point) : ℝ) =
      (((cellY74 point ⟨n - (i + 1), hj⟩ - geomMin74 (cellY74 point)).toNat : ℕ) : ℝ) := by
    rw [natCast_toNat_of_nonneg y0, Int.cast_sub]
  unfold geomKeyBody74
  mstep pointCell74_spec (q := point ⟨n - (i + 1), hj⟩) cP xC yC
  mstep keyCell74_spec (W := 2 * n + 1) (by cell_read [Holds]) (by cell_read [Holds])
    (by cell_read [Holds]) (by cell_read [Holds]) (by cell_read [Holds]) hx hy
  mstep storeWordDeref_spec (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mlast subConstCell_spec (by cell_read [Holds])
  have e1 : I + 1 + 2 * (n - (i + 1)) + 2 = I + 1 + 2 * (n - i) := by omega
  have e2 : KB + (n - (i + 1)) + 1 = KB + (n - i) := by omega
  refine ⟨⟨by omega, by gframe, by cell_read [Holds, Nat.add_sub_cancel],
    by cell_read [Holds, e1], by cell_read [Holds, e2], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_⟩, by omega⟩
  intro v hv
  rcases Nat.lt_or_ge (v : ℕ) (n - (i + 1)) with lt | ge
  · have old := keys v lt
    cell_read [Holds]
  · have hv' : v = ⟨n - (i + 1), hj⟩ := Fin.ext (by simp only; omega)
    subst hv'
    show Holds _ (KB + (n - (i + 1))) _
    cell_read [Holds]

public theorem geomKeyLoop74 {w C n I KB : ℕ} {point : Fin n → ℝ × ℝ} {m0 m : Mem w}
    (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ KB) (top : KB + n ≤ 2 ^ w)
    (input : InputAt m0 I point) (ok : geomSpanOk74 point)
    (start : GeomKeyInv74 C n I KB point m0 n m) :
    MemSpec (whileCell C (geomKeyBody74 C)) m fun k m' ↦
      GeomKeyInv74 C n I KB point m0 0 m' ∧ k ≤ 62 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 58) (GeomKeyInv74 C n I KB point m0)
    (by omega) (fun i m h ↦ ⟨by have := h.1; omega, h.2.2.1⟩)
    (fun i m h ↦ geomKeyBody74_step ctrl lowI hiI top input ok i m h) start) ?_
  rintro k m' ⟨h, hk⟩
  exact ⟨h, by omega⟩

public theorem geomKeys74_spec {w C n I B : ℕ} {point : Fin n → ℝ × ℝ} {m : Mem w}
    (ctrl : C + 12 ≤ 192) (lowI : 256 ≤ I) (hiI : I + 2 * n + 1 ≤ geomKeyBase74 B n)
    (top : geomKeyBase74 B n + n ≤ 2 ^ w)
    (nCell : Holds m dir74N n) (iCell : Holds m (dir74Base .input) I)
    (bCell : Holds m (dir74Base .bfsWork) B) (input : InputAt m I point) :
    MemSpec (geomKeys74 C) m fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 point) ∧
      (geomSpanOk74 point →
        ∀ v : Fin n, Holds m' (geomKeyBase74 B n + v) (geomKey74 point v)) ∧
      GeomKeys74Frame C (geomKeyBase74 B n) n m m' ∧ k ≤ 145 * (n + 1) := by
  have hN : dir74N = 193 := rfl
  have hD : dir74Disc = 210 := rfl
  have hI : dir74Base .input = 225 := rfl
  have hB : dir74Base .bfsWork = 228 := rfl
  have hKB : geomKeyBase74 B n = B + 34 * n + 82 := rfl
  generalize geomKeyBase74 B n = KB at hiI top hKB ⊢
  unfold geomKeys74
  mstep copyWordCell_spec nCell
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine MemSpec.iteCell_zero (by cell_read [Holds]) ?_
    mlast storeConstCell_spec
    have flag : geomDiscFlag74 point = 0 :=
      (geomDiscFlag74_eq_zero_iff point).mpr (fun u ↦ u.elim0)
    refine ⟨by rw [flag]; cell_read [Holds], fun _ v ↦ v.elim0, by gframe, by omega⟩
  · refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w n) (by cell_read [Holds])
      (ofNat_word_ne_zero hn (by omega)) ?_
    have xC0 : m (BitVec.ofNat w (I + 1)) = some (.real (point ⟨0, hn⟩).1) := by
      simpa using inputAt_point_fst input ⟨0, hn⟩
    have yC0 : m (BitVec.ofNat w (I + 1 + 1)) = some (.real (point ⟨0, hn⟩).2) := by
      simpa using inputAt_point_snd input ⟨0, hn⟩
    unfold geomMain74
    mstep addConstCell_spec (by cell_read [Holds])
    mstep pointCell74_spec (q := point ⟨0, hn⟩) (by cell_read [Holds]) (by cell_read [Holds])
      (by cell_read [Holds])
    mstep copyRealCell_spec (by cell_read [Holds])
    mstep copyRealCell_spec (by cell_read [Holds])
    have e0 : I + 1 + 2 * (n - n) = I + 1 := by omega
    have s0 : n - n = 0 := Nat.sub_self n
    refine MemSpec.bind (geomScanLoop74 (m0 := m) ctrl lowI hiI top input
      ⟨le_rfl, by gframe, by cell_read [Holds], by cell_read [Holds, e0],
        cellX74 point ⟨0, hn⟩, cellY74 point ⟨0, hn⟩, cellX74 point ⟨0, hn⟩,
        cellY74 point ⟨0, hn⟩, by cell_read [Holds], by cell_read [Holds],
        by cell_read [Holds], by cell_read [Holds], by rw [s0]; exact Ext74.init _ _,
        by rw [s0]; exact Ext74.init _ _⟩) ?_
    rintro k₁ m₂ ⟨⟨-, fr₂, -, -, a, b, A, B', ca, cb, cA, cB, ex, ey⟩, hk₁⟩
    rw [Nat.sub_zero] at ex ey
    have nC₂ : Holds m₂ dir74N n := by
      rw [Holds, fr₂ dir74N (by omega) (by omega) (by omega) (by omega)]
      exact nCell
    have iC₂ : Holds m₂ (dir74Base .input) I := by
      rw [Holds, fr₂ (dir74Base .input) (by omega) (by omega) (by omega) (by omega)]
      exact iCell
    have bC₂ : Holds m₂ (dir74Base .bfsWork) B := by
      rw [Holds, fr₂ (dir74Base .bfsWork) (by omega) (by omega) (by omega) (by omega)]
      exact bCell
    mstep spanCheck74_spec (N := n) nC₂ ca cA cb cB
    by_cases P : (A : ℝ) - a ≤ ((n + n : ℕ) : ℝ) ∧ (B' : ℝ) - b ≤ ((n + n : ℕ) : ℝ)
    · have ok := (geomSpan74_iff_ext ex ey).mp P
      rw [ite_eq_left P]
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) (by cell_read [Holds])
        (ofNat_word_ne_zero one_pos (by omega)) ?_
      unfold geomKeysPhase74
      mstep storeConstCell_spec
      mstep bumpCell_spec (by cell_read [Holds]) (by cell_read [Holds])
      mstep addConstCell_spec (by cell_read [Holds])
      mstep copyWordCell_spec (by cell_read [Holds])
      mstep bumpCell_spec (by cell_read [Holds]) (by cell_read [Holds])
      mstep addConstCell_spec (by cell_read [Holds])
      mstep addConstCell_spec (by cell_read [Holds])
      mstep copyWordCell_spec (by cell_read [Holds])
      have eW : n + n + 1 = 2 * n + 1 := by omega
      have eQ : B + 34 * n + 82 = KB + (n - n) := by omega
      refine MemSpec.mono (geomKeyLoop74 (m0 := m) ctrl lowI hiI top input ok
        ⟨le_rfl, by gframe, by cell_read [Holds], by cell_read [Holds, e0],
          by cell_read [Holds, eQ], by cell_read [Holds, eW],
          by rw [ex.min_eq]; cell_read [Holds], by rw [ey.min_eq]; cell_read [Holds],
          by cell_read [Holds], fun v hv ↦ absurd hv (by omega)⟩) ?_
      rintro k₃ m₃ ⟨⟨-, fr₃, -, -, -, -, -, -, cD₃, keys₃⟩, hk₃⟩
      refine ⟨by rw [(geomDiscFlag74_eq_zero_iff point).mpr ok]; exact cD₃,
        fun _ v ↦ keys₃ v (by omega), fr₃, by omega⟩
    · have nok : ¬ geomSpanOk74 point := fun ok ↦ P ((geomSpan74_iff_ext ex ey).mpr ok)
      rw [ite_eq_right P]
      refine MemSpec.iteCell_zero (by cell_read [Holds]) ?_
      mlast storeConstCell_spec
      refine ⟨by rw [(geomDiscFlag74_eq_one_iff point).mpr nok]; cell_read [Holds],
        fun ok ↦ absurd ok nok, by gframe, by omega⟩

public theorem geomKeys74_spec_word {n C Δ : ℕ} {point : Fin n → ℝ × ℝ}
    {m : Mem (wordWidth 96 n)} (ctrl : C + 12 ≤ 192) (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) point) :
    MemSpec (geomKeys74 C) m fun k m' ↦
      Holds m' dir74Disc (geomDiscFlag74 point) ∧
      (geomSpanOk74 point →
        ∀ v : Fin n, Holds m' (bfsPrivate74 n + bp74Spare n + v) (geomKey74 point v)) ∧
      GeomKeys74Frame C (bfsPrivate74 n + bp74Spare n) n m m' ∧ k ≤ 145 * (n + 1) := by
  obtain ⟨dn, -, -, -, db⟩ := dir
  rw [← geomKeyBase74_eq_spare]
  have low := low_le_seg n
  have fits := bfs74_private_fits n
  have sfit := static74_fits n
  have cells := bp74Cells_eq n
  have spare : bp74Spare n = 32 + 32 * (n + 1) := by
    unfold bp74Spare bp74ListB bp74ListA bp74Stamp
    rw [bp74Static_eq]
    ring
  have kb := geomKeyBase74_eq_spare n
  have hin : regionBase n .input = seg n := by
    unfold regionBase segBase Region74.index
    ring
  have hbw : regionBase n .bfsWork = 4 * seg n := by
    unfold regionBase segBase Region74.index
    ring
  refine geomKeys74_spec ctrl ?_ ?_ ?_ dn (db .input) (db .bfsWork) input
  · omega
  · unfold geomKeyBase74
    omega
  · rw [kb]
    generalize (10 * Nat.clog 2 (n + 2) + 4) * (2 * n + 1) = X at cells
    omega

public theorem GeomKeys74Frame.same_dir {w C KB n : ℕ} {m m' : Mem w}
    (h : GeomKeys74Frame C KB n m m') (ctrl : C + 12 ≤ 192) (hKB : cstackBase ≤ KB) :
    Same low74Dir dir74Disc m m' ∧ Same (dir74Disc + 1) cstackBase m m' := by
  have hD : dir74Disc = 210 := rfl
  unfold low74Dir cstackBase at *
  exact ⟨h.same (by omega) (by omega) (by omega), h.same (by omega) (by omega) (by omega)⟩

public theorem GeomKeys74Frame.dir74 {w C KB n n' Δ : ℕ} {m m' : Mem w}
    (h : GeomKeys74Frame C KB n m m') (ctrl : C + 12 ≤ 192) (hKB : cstackBase ≤ KB)
    (fits : cstackBase ≤ 2 ^ w) (d : Dir74 m n' Δ) : Dir74 m' n' Δ := by
  obtain ⟨dn, dc, ds, dd, db⟩ := d
  unfold cstackBase at hKB fits
  have rd : ∀ i, 192 ≤ i → i < 256 → i ≠ 210 → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i li ui ne ↦ h i (by omega) (by omega) (by unfold dir74Disc; omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, fun r ↦ ?_⟩
  · rw [rd _ (by decide) (by decide) (by decide)]; exact dn
  · rw [rd _ (by decide) (by decide) (by decide)]; exact dc
  · rw [rd _ (by decide) (by decide) (by decide)]; exact ds
  · rw [rd _ (by decide) (by decide) (by decide)]; exact dd
  · have := r.index_lt
    unfold region74Count at this
    rw [rd _ (by unfold dir74Base; omega) (by unfold dir74Base; omega)
      (by unfold dir74Base; omega)]
    exact db r

public theorem GeomKeys74Frame.same_regions {n C : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : GeomKeys74Frame C (bfsPrivate74 n + bp74Spare n) n m m') (ctrl : C + 12 ≤ 192) :
    Same (regionBase n .input) (bfsPrivate74 n + bp74Spare n) m m' ∧
      Same (bfsPrivate74 n + bp74Frame n) (2 ^ wordWidth 96 n) m m' := by
  have low := low_le_seg n
  have hin : regionBase n .input = seg n := by
    unfold regionBase segBase Region74.index
    ring
  have sp := geomKeys74_in_spare n
  have hp : 256 ≤ bfsPrivate74 n := by
    have hbw : regionBase n .bfsWork = 4 * seg n := by
      unfold regionBase segBase Region74.index
      ring
    unfold bfsPrivate74
    omega
  have hD : dir74Disc = 210 := rfl
  exact ⟨h.same (by omega) (by omega) (by omega), h.same (by omega) (by omega) (by omega)⟩

#print axioms geom74_realToWord_exec
#print axioms geom74_wordToReal_exec
#print axioms evalRealToWord_natCast
#print axioms toNat_ofNat_of_lt
#print axioms comparisonWord_eq_ofNat
#print axioms pointCell74_exec
#print axioms pointCell74_spec
#print axioms extremeCell74_exec
#print axioms min_eq_half_formula
#print axioms max_eq_half_formula
#print axioms minCell74_spec
#print axioms maxCell74_spec
#print axioms keyCell74_exec
#print axioms keyCell74_spec
#print axioms ite_mul_ite_nat
#print axioms spanCheck74_exec
#print axioms spanCheck74_spec
#print axioms dir74Disc_cell
#print axioms geomKeyBase74_eq_spare
#print axioms geomKeys74_in_spare
#print axioms GeomKeys74Frame.refl
#print axioms GeomKeys74Frame.trans
#print axioms GeomKeys74Frame.update
#print axioms GeomKeys74Frame.same
#print axioms geomMin74_le
#print axioms geomMin74_eq
#print axioms geomDiscFlag74_eq_zero_iff
#print axioms geomDiscFlag74_eq_one_iff
#print axioms geomSpanOk74_of_connected
#print axioms not_connected_of_not_geomSpanOk74
#print axioms geomSpanOk74_of_ctx
#print axioms geomDisc74_exactDiameter
#print axioms geomKey74_coord_bounds
#print axioms geomKey74_lt
#print axioms geomKey74_eq_iff
#print axioms geomKey74_lt_word
#print axioms Ext74.init
#print axioms Ext74.step
#print axioms Ext74.min_eq
#print axioms geomSpan74_iff_ext
#print axioms inputAt_point_fst
#print axioms inputAt_point_snd
#print axioms geomScanBody74_step
#print axioms geomScanLoop74
#print axioms geomKeyBody74_step
#print axioms geomKeyLoop74
#print axioms geomKeys74_spec
#print axioms geomKeys74_spec_word
#print axioms GeomKeys74Frame.same_dir
#print axioms GeomKeys74Frame.dir74
#print axioms GeomKeys74Frame.same_regions

end BaselineAudit
