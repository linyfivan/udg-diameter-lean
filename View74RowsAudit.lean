module

public import Static74Audit
public import View74SigBridgeAudit
public import MemSpecLayoutAudit
public import CellOpsRamAudit
public import CellOpsDerefRamAudit
public import BernoulliSamplerRamAudit
import all RealRam
import all GeometryAudit

namespace BaselineAudit
open UDG.Ram

public theorem bitWord_eq_ofNat_ite (w : ℕ) (b : Bool) :
    bitWord w b = BitVec.ofNat w (if b then 1 else 0) := by
  cases b <;> rfl

public theorem bitWord_eq_ofNat_toNat (w : ℕ) (b : Bool) :
    bitWord w b = BitVec.ofNat w b.toNat := by
  cases b <;> rfl

public theorem evalWordBinary_and_bitWord (w : ℕ) (a b : Bool) :
    evalWordBinary .and (.word (bitWord w a) : Value w) (.word (bitWord w b)) =
      some (.word (bitWord w (a && b))) := by
  cases a <;> cases b <;> simp [evalWordBinary, bitWord]

public theorem evalWordBinary_or_bitWord (w : ℕ) (a b : Bool) :
    evalWordBinary .or (.word (bitWord w a) : Value w) (.word (bitWord w b)) =
      some (.word (bitWord w (a || b))) := by
  cases a <;> cases b <;> simp [evalWordBinary, bitWord]

public theorem evalWordBinary_eq_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (bitWord w (decide (a = b)))) := by
  by_cases h : a = b
  · subst h
    simp [evalWordBinary, comparisonWord, bitWord]
  · have ne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro e
      have := congrArg BitVec.toNat e
      simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [evalWordBinary, comparisonWord, bitWord, ne, h]

public theorem evalWordBinary_le_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .le (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (bitWord w (decide (a ≤ b)))) := by
  simp [evalWordBinary, comparisonWord, bitWord, BitVec.ule, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

public theorem evalWordBinary_lt_ofNat {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (bitWord w (decide (a < b)))) := by
  simp [evalWordBinary, comparisonWord, bitWord, BitVec.ult, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

@[expose] public def wordOpCell (op : WordBinaryOp) (dst a b : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 a)
  (.seq (loadRankArcControl 2 7 b)
  (.seq (.prim (.wordBinary op 0 1 2)) (storeRankArcControl 0 7 dst)))

public theorem wordOpCell_spec {w : ℕ} {m : Mem w} {op : WordBinaryOp} {dst a b : ℕ}
    {va vb r : BitVec w}
    (aCell : m (BitVec.ofNat w a) = some (.word va))
    (bCell : m (BitVec.ofNat w b) = some (.word vb))
    (eval : evalWordBinary op (.word va) (.word vb) = some (.word r))
    (aFits : a < 2 ^ w := by omega) (bFits : b < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (wordOpCell op dst a b) m (Writes 7 (cellUpdate m dst (.word r))) := by
  refine .of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r1, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 1 7 aFits aCell
  obtain ⟨s2, e2, r2, m2, o2⟩ := loadRankArcControl_exec (σ := s1) (tape := tape)
    (cursor := cursor) 2 7 bFits (by rw [m1]; exact bCell)
  let s3 := s2.writeWord 0 r
  have e3 : Exec tape (.prim (.wordBinary op 0 1 2)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary op 0 1 2 (by rw [o2 1 (by decide) (by decide)]; exact r1) r2 eval
  obtain ⟨s4, e4, m4, -⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := r) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4, show s3.memory = σ.memory by simp [s3, m2, m1]]
  rfl

@[expose] public def nearCell (ptr cx dst : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 ptr)
  (.seq (.prim (.load .real 2 1))
  (.seq (.prim (.wordConst 7 1))
  (.seq (.prim (.wordBinary .add 1 1 7))
  (.seq (.prim (.load .real 3 1))
  (.seq (.prim (.wordConst 7 cx))
  (.seq (.prim (.load .real 4 7))
  (.seq (.prim (.wordConst 7 (cx + 1)))
  (.seq (.prim (.load .real 5 7))
  (.seq (.prim (.realBinary .sub 4 4 2))
  (.seq (.prim (.realBinary .mul 4 4 4))
  (.seq (.prim (.realBinary .sub 5 5 3))
  (.seq (.prim (.realBinary .mul 5 5 5))
  (.seq (.prim (.realBinary .add 4 4 5))
  (.seq (.prim (.realConst 6 1))
  (.seq (.prim (.realBinary .le 0 4 6)) (storeRankArcControl 0 7 dst))))))))))))))))

public theorem nearCell_spec {w : ℕ} {m : Mem w} {ptr cx dst p : ℕ} {xv yv xc yc : ℝ}
    (ptrCell : m (BitVec.ofNat w ptr) = some (.word (BitVec.ofNat w p)))
    (xvCell : m (BitVec.ofNat w p) = some (.real xv))
    (yvCell : m (BitVec.ofNat w (p + 1)) = some (.real yv))
    (xcCell : m (BitVec.ofNat w cx) = some (.real xc))
    (ycCell : m (BitVec.ofNat w (cx + 1)) = some (.real yc))
    (ptrFits : ptr < 2 ^ w := by omega) (oneFits : 1 < 2 ^ w := by omega)
    (cxFits : cx + 1 < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (nearCell ptr cx dst) m (Writes 19 (cellUpdate m dst
      (.word (bitWord w (decide (squaredSeparation (xc, yc) (xv, yv) ≤ 1)))))) := by
  refine .of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r1, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 1 7 ptrFits ptrCell
  let s2 := s1.writeRegisterValue 2 (.real xv)
  have e2 : Exec tape (.prim (.load .real 2 1)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 2 1 r1 (by rw [m1]; exact xvCell)
  let s3 := s2.writeWord 7 (BitVec.ofNat w 1)
  have e3 : Exec tape (.prim (.wordConst 7 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 7 oneFits
  let s4 := s3.writeWord 1 (BitVec.ofNat w (p + 1))
  have e4 : Exec tape (.prim (.wordBinary .add 1 1 7)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 1 1 7 (a := BitVec.ofNat w p) (b := BitVec.ofNat w 1)
      (by simp [s3, s2, Store.writeWord, Store.writeRegisterValue, r1]) (by simp [s3])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s5 := s4.writeRegisterValue 3 (.real yv)
  have e5 : Exec tape (.prim (.load .real 3 1)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.loadRealValue 3 1 (addr := BitVec.ofNat w (p + 1)) (by simp [s4])
      (by simp [s4, s3, s2, m1]; exact yvCell)
  let s6 := s5.writeWord 7 (BitVec.ofNat w cx)
  have e6 : Exec tape (.prim (.wordConst 7 cx)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.wordConst 7 (by omega)
  let s7 := s6.writeRegisterValue 4 (.real xc)
  have e7 : Exec tape (.prim (.load .real 4 7)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.loadRealValue 4 7 (addr := BitVec.ofNat w cx) (by simp [s6])
      (by simp [s6, s5, s4, s3, s2, m1]; exact xcCell)
  let s8 := s7.writeWord 7 (BitVec.ofNat w (cx + 1))
  have e8 : Exec tape (.prim (.wordConst 7 (cx + 1))) s7 cursor 1 (.normal s8 cursor) :=
    Exec.wordConst 7 cxFits
  let s9 := s8.writeRegisterValue 5 (.real yc)
  have e9 : Exec tape (.prim (.load .real 5 7)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.loadRealValue 5 7 (addr := BitVec.ofNat w (cx + 1)) (by simp [s8])
      (by simp [s8, s7, s6, s5, s4, s3, s2, m1]; exact ycCell)
  let s10 := s9.writeRegisterValue 4 (.real (xc - xv))
  have e10 : Exec tape (.prim (.realBinary .sub 4 4 2)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.realBinaryValue .sub 4 4 2
      (by simp [s9, s8, s7, Store.writeRegisterValue, Store.writeWord])
      (by simp [s9, s8, s7, s6, s5, s4, s3, s2, Store.writeRegisterValue, Store.writeWord]) rfl
  let s11 := s10.writeRegisterValue 4 (.real ((xc - xv) * (xc - xv)))
  have e11 : Exec tape (.prim (.realBinary .mul 4 4 4)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.realBinaryValue .mul 4 4 4 (by simp [s10]) (by simp [s10]) rfl
  let s12 := s11.writeRegisterValue 5 (.real (yc - yv))
  have e12 : Exec tape (.prim (.realBinary .sub 5 5 3)) s11 cursor 1 (.normal s12 cursor) :=
    Exec.realBinaryValue .sub 5 5 3
      (by simp [s11, s10, s9, Store.writeRegisterValue])
      (by simp [s11, s10, s9, s8, s7, s6, s5, Store.writeRegisterValue, Store.writeWord]) rfl
  let s13 := s12.writeRegisterValue 5 (.real ((yc - yv) * (yc - yv)))
  have e13 : Exec tape (.prim (.realBinary .mul 5 5 5)) s12 cursor 1 (.normal s13 cursor) :=
    Exec.realBinaryValue .mul 5 5 5 (by simp [s12]) (by simp [s12]) rfl
  let q := (xc - xv) * (xc - xv) + (yc - yv) * (yc - yv)
  let s14 := s13.writeRegisterValue 4 (.real q)
  have e14 : Exec tape (.prim (.realBinary .add 4 4 5)) s13 cursor 1 (.normal s14 cursor) :=
    Exec.realBinaryValue .add 4 4 5
      (by simp [s13, s12, s11, Store.writeRegisterValue]) (by simp [s13]) rfl
  let s15 := s14.writeRegisterValue 6 (.real ((1 : ℚ) : ℝ))
  have e15 : Exec tape (.prim (.realConst 6 1)) s14 cursor 1 (.normal s15 cursor) :=
    Exec.realConstant 6 1
  let s16 := s15.writeRegisterValue 0 (comparisonWord w (decide (q ≤ ((1 : ℚ) : ℝ))))
  have e16 : Exec tape (.prim (.realBinary .le 0 4 6)) s15 cursor 1 (.normal s16 cursor) :=
    Exec.realBinaryValue .le 0 4 6 (by simp [s15, s14, Store.writeRegisterValue])
      (by simp [s15]) rfl
  obtain ⟨s17, e17, m17, -⟩ := storeRankArcControl_exec (σ := s16) (slot := dst) (tape := tape)
    (cursor := cursor) (value := bitWord w (decide (q ≤ ((1 : ℚ) : ℝ)))) 0 7 (by decide)
    dstFits (by simp only [s16, Store.writeRegisterValue_same]; rfl)
  refine ⟨s17, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
    (Exec.seqNormal e9 (Exec.seqNormal e10 (Exec.seqNormal e11 (Exec.seqNormal e12
    (Exec.seqNormal e13 (Exec.seqNormal e14 (Exec.seqNormal e15
    (Exec.seqNormal e16 e17))))))))))))))), ?_⟩
  have key : decide (q ≤ ((1 : ℚ) : ℝ)) = decide (squaredSeparation (xc, yc) (xv, yv) ≤ 1) := by
    simp [q, squaredSeparation, sq]
  rw [m17, ← key, show s16.memory = σ.memory by simp [s16, s15, s14, s13, s12, s11, s10, s9,
    s8, s7, s6, s5, s4, s3, s2, m1]]
  rfl

@[expose] public def skipStmt : Stmt := .prim (.wordConst 0 0)

public theorem skipStmt_spec {w : ℕ} (m : Mem w) : MemSpec skipStmt m (Writes 1 m) :=
  .of_exec fun _ _ σ hσ ↦ ⟨_, Exec.wordConst 0 (Nat.two_pow_pos w), by simp [hσ]⟩

@[expose] public def FrameOn {w : ℕ} (W : ℕ → Prop) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → ¬ W i → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

public theorem FrameOn.refl {w : ℕ} (W : ℕ → Prop) (m : Mem w) : FrameOn W m m :=
  fun _ _ _ ↦ rfl

public theorem FrameOn.trans {w : ℕ} {W : ℕ → Prop} {m₁ m₂ m₃ : Mem w} (h₁ : FrameOn W m₁ m₂)
    (h₂ : FrameOn W m₂ m₃) : FrameOn W m₁ m₃ :=
  fun i fi wi ↦ (h₂ i fi wi).trans (h₁ i fi wi)

public theorem FrameOn.mono {w : ℕ} {W W' : ℕ → Prop} {m m' : Mem w} (h : FrameOn W m m')
    (sub : ∀ i, W i → W' i) : FrameOn W' m m' :=
  fun i fi wi ↦ h i fi fun hw ↦ wi (sub i hw)

public theorem FrameOn.read {w : ℕ} {W : ℕ → Prop} {m m' : Mem w} (h : FrameOn W m m') {i : ℕ}
    (fi : i < 2 ^ w) (wi : ¬ W i) : m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
  h i fi wi

public theorem FrameOn.update {w a : ℕ} {W : ℕ → Prop} {m m' : Mem w} {v : Value w}
    (h : FrameOn W m m') (fa : a < 2 ^ w) (ha : W a) :
    FrameOn W m (BaselineAudit.cellUpdate m' a v) :=
  fun i fi wi ↦ (cellUpdate_other m' v fi fa (fun e ↦ wi (e ▸ ha))).trans (h i fi wi)

public theorem FrameOn.same {w lo hi : ℕ} {W : ℕ → Prop} {m m' : Mem w} (h : FrameOn W m m')
    (off : ∀ i, lo ≤ i → i < hi → ¬ W i) : Same lo hi m m' :=
  fun i fi li ui ↦ h i fi (off i li ui)

macro "vr_frame" : tactic => `(tactic| (repeat (first
  | refine FrameOn.update ?_ (by omega) (by beta_reduce; omega)
  | exact FrameOn.refl _ _
  | assumption)))

public theorem holds_word_congr {w a b : ℕ} (h : a = b) :
    (some (.word (BitVec.ofNat w a)) : Option (Value w)) = some (.word (BitVec.ofNat w b)) := by
  rw [h]

macro "vr_val" : tactic => `(tactic| ((simp (disch := omega) only [Holds, cellUpdate_other,
    cellUpdate_same, Nat.add_zero]) <;> exact holds_word_congr (by omega)))

syntax "vr_read" (ppSpace colGt term)? : tactic
macro_rules
  | `(tactic| vr_read) => `(tactic|
      (simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero, one_mul,
        Nat.sub_zero, Nat.mul_zero, Fin.eta]) <;> rfl)
  | `(tactic| vr_read $h) => `(tactic| first
      | ((simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero,
          one_mul, Fin.eta]) <;> exact $h)
      | exact $h)

public theorem InputAt.x_cell {w n I : ℕ} {m : Mem w} {point : Fin n → ℝ × ℝ}
    (h : InputAt m I point) (v : Fin n) :
    m (BitVec.ofNat w (I + 1 + 2 * v)) = some (.real (point v).1) := by
  rw [h.coords (2 * v) (by omega)]
  unfold inputCoord
  have h1 : 2 * (v : ℕ) / 2 < n := by omega
  have h2 : 2 * (v : ℕ) % 2 = 0 := by omega
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
  congr 4
  exact Fin.ext (by simp only []; omega)

public theorem InputAt.y_cell {w n I : ℕ} {m : Mem w} {point : Fin n → ℝ × ℝ}
    (h : InputAt m I point) (v : Fin n) :
    m (BitVec.ofNat w (I + 1 + 2 * v + 1)) = some (.real (point v).2) := by
  rw [show I + 1 + 2 * (v : ℕ) + 1 = I + 1 + (2 * v + 1) by omega,
    h.coords (2 * v + 1) (by omega)]
  unfold inputCoord
  have h1 : (2 * (v : ℕ) + 1) / 2 < n := by omega
  have h2 : ¬ (2 * (v : ℕ) + 1) % 2 = 0 := by omega
  simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
  congr 4
  exact Fin.ext (by simp only []; omega)

@[expose] public noncomputable def seedBit {n : ℕ} (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ)
    (nbr : Bool) (lo hi : ℕ) (c v : Fin n) : Bool :=
  (((decide (squaredSeparation (point c) (point v) ≤ 1) && nbr) || decide ((v : ℕ) = c)) &&
    decide (lo ≤ kind v)) && decide (kind v < hi)

@[expose] public noncomputable def seedSet {n : ℕ} (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ)
    (nbr : Bool) (lo hi : ℕ) (c : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ seedBit point kind nbr lo hi c v = true

@[expose] public def seedBody (C : ℕ) : Stmt :=
  .seq (nearCell (C + 13) (C + 10) (C + 16))
  (.seq (wordOpCell .and (C + 16) (C + 16) (C + 3))
  (.seq (wordOpCell .eq (C + 17) (C + 13) (C + 8))
  (.seq (wordOpCell .or (C + 16) (C + 16) (C + 17))
  (.seq (derefWordCell (C + 14) 0 (C + 17))
  (.seq (wordOpCell .le (C + 18) (C + 4) (C + 17))
  (.seq (wordOpCell .and (C + 16) (C + 16) (C + 18))
  (.seq (wordOpCell .lt (C + 18) (C + 17) (C + 5))
  (.seq (wordOpCell .and (C + 16) (C + 16) (C + 18))
  (.seq (storeWordDeref (C + 16) (C + 15) 0)
  (.seq (addConstCell (C + 13) (C + 13) 2)
  (.seq (addConstCell (C + 14) (C + 14) 1)
  (.seq (addConstCell (C + 15) (C + 15) 1) (subConstCell (C + 12) (C + 12) 1)))))))))))))

@[expose] public def seedLoop (C : ℕ) : Stmt := whileCell (C + 12) (seedBody C)

public theorem seedLoop_spec {w n C I K0 Sd c lo hi : ℕ} {m : Mem w}
    {point : Fin n → ℝ × ℝ} {kind : Fin n → ℕ} {nbr : Bool} (hc : c < n)
    (ctrlI : C + 19 ≤ I) (inK : I + 2 * n + 1 ≤ K0) (kS : K0 + n ≤ Sd) (fit : Sd + n < 2 ^ w)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (kindFit : ∀ v, kind v < 2 ^ w)
    (input : InputAt m I point)
    (kindCells : ∀ v : Fin n,
      m (BitVec.ofNat w (K0 + v)) = some (.word (BitVec.ofNat w (kind v))))
    (nbrCell : m (BitVec.ofNat w (C + 3)) = some (.word (bitWord w nbr)))
    (loCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w lo)))
    (hiCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w hi)))
    (cxCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (I + 1 + 2 * c))))
    (xcCell : m (BitVec.ofNat w (C + 10)) = some (.real (point ⟨c, hc⟩).1))
    (ycCell : m (BitVec.ofNat w (C + 11)) = some (.real (point ⟨c, hc⟩).2))
    (cntCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w n)))
    (xpCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (I + 1))))
    (kpCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w K0)))
    (spCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Sd))) :
    MemSpec (seedLoop C) m fun k m' ↦
      (∀ v : Fin n, m' (BitVec.ofNat w (Sd + v)) =
        some (.word (bitWord w (seedBit point kind nbr lo hi ⟨c, hc⟩ v)))) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m' ∧
      k ≤ 110 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 106)
    (fun i m' ↦ i ≤ n ∧ m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w (I + 1 + 2 * (n - i)))) ∧
      m' (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w (K0 + (n - i)))) ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (Sd + (n - i)))) ∧
      (∀ v : Fin n, (v : ℕ) < n - i → m' (BitVec.ofNat w (Sd + v)) =
        some (.word (bitWord w (seedBit point kind nbr lo hi ⟨c, hc⟩ v)))) ∧
      FrameOn (fun i ↦ (C + 12 ≤ i ∧ i < C + 19) ∨ (Sd ≤ i ∧ i < Sd + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc', -⟩
    exact ⟨by omega, hc'⟩
  · rintro i m₁ ⟨hle, hcnt, hxp, hkp, hsp, done, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    have rx : m₁ (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)))) = some (.real (point v).1) := by
      rw [f.read (by omega) (by omega)]
      exact input.x_cell v
    have ry : m₁ (BitVec.ofNat w (I + 1 + 2 * (n - (i + 1)) + 1)) =
        some (.real (point v).2) := by
      rw [f.read (by omega) (by omega)]
      exact input.y_cell v
    have rk : m₁ (BitVec.ofNat w (K0 + (n - (i + 1)))) =
        some (.word (BitVec.ofNat w (kind v))) := by
      rw [f.read (by omega) (by omega)]
      exact kindCells v
    have r3 : m₁ (BitVec.ofNat w (C + 3)) = some (.word (bitWord w nbr)) := by
      rw [f.read (by omega) (by omega)]; exact nbrCell
    have r4 : m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w lo)) := by
      rw [f.read (by omega) (by omega)]; exact loCell
    have r5 : m₁ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w hi)) := by
      rw [f.read (by omega) (by omega)]; exact hiCell
    have r8 : m₁ (BitVec.ofNat w (C + 8)) =
        some (.word (BitVec.ofNat w (I + 1 + 2 * c))) := by
      rw [f.read (by omega) (by omega)]; exact cxCell
    have r10 : m₁ (BitVec.ofNat w (C + 10)) = some (.real (point ⟨c, hc⟩).1) := by
      rw [f.read (by omega) (by omega)]; exact xcCell
    have r11 : m₁ (BitVec.ofNat w (C + 11)) = some (.real (point ⟨c, hc⟩).2) := by
      rw [f.read (by omega) (by omega)]; exact ycCell
    unfold seedBody
    mstep nearCell_spec hxp rx ry r10 r11
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ nbr)
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by cell_read)
      (evalWordBinary_eq_ofNat (w := w) (a := I + 1 + 2 * (n - (i + 1))) (b := I + 1 + 2 * c)
        (by omega) (by omega))
    mstep wordOpCell_spec (op := .or) (by cell_read) (by cell_read)
      (evalWordBinary_or_bitWord w _ _)
    mstep derefWordCell_spec (p := K0 + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep wordOpCell_spec (op := .le) (by cell_read) (by cell_read)
      (evalWordBinary_le_ofNat (w := w) (a := lo) (b := kind v) loFit (kindFit v))
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := kind v) (b := hi) (kindFit v) hiFit)
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep storeWordDeref_spec (p := Sd + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    have eqv : decide (I + 1 + 2 * (n - (i + 1)) = I + 1 + 2 * c) =
        decide (n - (i + 1) = c) := by
      simp only [decide_eq_decide]
      omega
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show I + 1 + 2 * (n - (i + 1)) + 2 = I + 1 + 2 * (n - i) by omega]
    · cell_read [show K0 + (n - (i + 1)) + 1 = K0 + (n - i) by omega]
    · cell_read [show Sd + (n - (i + 1)) + 1 = Sd + (n - i) by omega]
    · intro u hu
      by_cases huv : (u : ℕ) = n - (i + 1)
      · obtain rfl : u = v := Fin.ext huv
        simp (disch := omega) only [v, cellUpdate_other, cellUpdate_same, Nat.add_zero]
        rw [eqv]
        rfl
      · have old := done u (by omega)
        cell_read
    · vr_frame
  · refine ⟨le_rfl, cntCell, by simpa using xpCell, by simpa using kpCell, by simpa using spCell,
      fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, -, done, f⟩, hk⟩
    exact ⟨fun v ↦ done v (by omega), f, by omega⟩

public theorem seedDist_le {n : ℕ} (G : SimpleGraph (Fin n)) (seeds : Set (Fin n)) (k : ℕ)
    (v : Fin n) : seedDist G seeds k v ≤ n := by
  unfold seedDist
  split_ifs with h
  · exact (seedLayer_lt (@Nat.find_spec _ (Classical.decPred _) h).2).le
  · exact le_rfl

@[expose] public def bitBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 15) 0 (C + 16))
  (.seq (wordOpCell .lt (C + 16) (C + 16) dir74N)
  (.seq (storeWordDeref (C + 16) (C + 1) 0)
  (.seq (addConstCell (C + 15) (C + 15) 1)
  (.seq (addConstCell (C + 1) (C + 1) 1) (subConstCell (C + 12) (C + 12) 1)))))

@[expose] public def bitLoop (C : ℕ) : Stmt := whileCell (C + 12) (bitBody C)

public theorem bitLoop_spec {w n C Dd P : ℕ} {m : Mem w} {d : Fin n → ℕ}
    (ctrl : C + 19 ≤ dir74N) (dD : dir74N < Dd) (dP : Dd + n ≤ P) (fit : P + n < 2 ^ w)
    (dFit : ∀ v, d v < 2 ^ w)
    (nCell : m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)))
    (dCells : ∀ v : Fin n, m (BitVec.ofNat w (Dd + v)) = some (.word (BitVec.ofNat w (d v))))
    (wpCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w P)))
    (cntCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w n)))
    (dpCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Dd))) :
    MemSpec (bitLoop C) m fun k m' ↦
      PositionWords P ((List.finRange n).map fun v ↦ (decide (d v < n)).toNat) m' ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (P + n))) ∧
      FrameOn (fun i ↦ i = C + 1 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (P ≤ i ∧ i < P + n)) m m' ∧
      k ≤ 43 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 39)
    (fun i m' ↦ i ≤ n ∧ m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w (Dd + (n - i)))) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (P + (n - i)))) ∧
      (∀ v : Fin n, (v : ℕ) < n - i → m' (BitVec.ofNat w (P + v)) =
        some (.word (BitVec.ofNat w (decide (d v < n)).toNat))) ∧
      FrameOn (fun i ↦ i = C + 1 ∨ (C + 12 ≤ i ∧ i < C + 19) ∨ (P ≤ i ∧ i < P + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc', -⟩
    exact ⟨by omega, hc'⟩
  · rintro i m₁ ⟨hle, hcnt, hdp, hwp, done, f⟩
    have hv : n - (i + 1) < n := by omega
    let v : Fin n := ⟨n - (i + 1), hv⟩
    have rd : m₁ (BitVec.ofNat w (Dd + (n - (i + 1)))) =
        some (.word (BitVec.ofNat w (d v))) := by
      rw [f.read (by omega) (by omega)]
      exact dCells v
    have rn : m₁ (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)) := by
      rw [f.read (by omega) (by omega)]
      exact nCell
    unfold bitBody
    mstep derefWordCell_spec (p := Dd + (n - (i + 1))) hdp (by cell_read)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by cell_read)
      (evalWordBinary_lt_ofNat (w := w) (a := d v) (b := n) (dFit v) (by omega))
    mstep storeWordDeref_spec (p := P + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show Dd + (n - (i + 1)) + 1 = Dd + (n - i) by omega]
    · cell_read [show P + (n - (i + 1)) + 1 = P + (n - i) by omega]
    · intro u hu
      by_cases huv : (u : ℕ) = n - (i + 1)
      · obtain rfl : u = v := Fin.ext huv
        simp (disch := omega) only [v, cellUpdate_other, cellUpdate_same, Nat.add_zero]
        rw [bitWord_eq_ofNat_toNat]
      · have old := done u (by omega)
        cell_read
    · vr_frame
  · refine ⟨le_rfl, cntCell, by simpa using dpCell, by simpa using wpCell,
      fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, wp, done, f⟩, hk⟩
    refine ⟨fun j hj ↦ ?_, by simpa using wp, f, by omega⟩
    have hj' : j < n := by simpa using hj
    simp only [List.getElem_map, List.getElem_finRange]
    exact done ⟨j, hj'⟩ (by simp only []; omega)

public theorem finRange_take_succ {n i : ℕ} (h : i < n) :
    (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, h⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h), List.getElem_finRange]
  rfl

public theorem finRange_drop {n i : ℕ} (h : i < n) :
    (List.finRange n).drop i = ⟨i, h⟩ :: (List.finRange n).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_finRange]
  rfl

public theorem sum_map_add_ite {α : Type*} (l : List α) (p : α → Bool) (A B : ℕ) :
    (l.map fun c ↦ B + if p c then A else 0).sum = B * l.length + A * (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases h : p a <;> simp [h, ih] <;> ring

public theorem sampledMembershipWords_snoc {w n p : ℕ} {m : Mem w} {rows : List (Fin n → Bool)}
    {row : Fin n → Bool} (old : SampledMembershipWords m p rows)
    (new : PositionWords (p + n * rows.length) ((List.finRange n).map fun x ↦ (row x).toNat) m) :
    SampledMembershipWords m p (rows ++ [row]) := by
  induction rows generalizing p with
  | nil => exact ⟨by simpa using new, trivial⟩
  | cons r rest ih =>
    obtain ⟨first, tail⟩ := old
    refine ⟨first, ih tail ?_⟩
    rw [show p + n + n * rest.length = p + n * (r :: rest).length by simp; ring]
    exact new

public theorem stVec_zero (n : ℕ) : stVec n 0 = 16 := by simp [stVec]

public theorem InputAt.of_frame {w n I : ℕ} {W : ℕ → Prop} {m m' : Mem w}
    {point : Fin n → ℝ × ℝ} (h : InputAt m I point) (f : FrameOn W m m') (fit : I + 2 * n < 2 ^ w)
    (off : ∀ i, I ≤ i → i ≤ I + 2 * n → ¬ W i) : InputAt m' I point :=
  ⟨by rw [f.read (by omega) (off _ le_rfl (by omega))]; exact h.size,
    fun j hj ↦ by rw [f.read (by omega) (off _ (by omega) (by omega))]; exact h.coords j hj⟩

public theorem FrameOn.of_bfs {n : ℕ} {m m' : Mem (wordWidth 96 n)}
    (low : Same low74Query cstackBase m m') (mid : Same (seg n) (bfsDist74 n) m m')
    (high : Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m') :
    FrameOn (fun i ↦ i < 128 ∨ (256 ≤ i ∧ i < seg n) ∨
      (bfsDist74 n ≤ i ∧ i < regionBase n .bfsWork + seg n)) m m' := by
  intro i fi wi
  simp only [not_or, not_and, not_lt] at wi
  unfold low74Query cstackBase at low
  by_cases h1 : i < 256
  · exact low i fi (by omega) h1
  · by_cases h2 : i < bfsDist74 n
    · exact mid i fi (by omega) h2
    · exact high i fi (by omega) fi

@[expose] public noncomputable def reportedRow {n : ℕ} (ctx : Section74Context n) (nbr : Bool)
    (lo hi k : ℕ) (c : Fin n) : Fin n → Bool :=
  fun v ↦ decide (seedDist ctx.graph (seedSet ctx.point ctx.kind nbr lo hi c : Set (Fin n)) k v < n)

@[expose] public def rowReport (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (derefRealCell (C + 8) 0 (C + 10))
  (.seq (derefRealCell (C + 8) 1 (C + 11))
  (.seq (copyWordCell dir74N (C + 12))
  (.seq (addConstCell (C + 13) (dir74Base .input) 1)
  (.seq (addConstCell (C + 14) (dir74Base .staticData) 16)
  (.seq (addConstCell (C + 15) (dir74Base .bfsWork) 16)
  (.seq (seedLoop C)
  (.seq (storeWordDeref (C + 2) (dir74Base .bfsWork) 0)
  (.seq bfs
  (.seq (copyWordCell dir74N (C + 12))
  (.seq (addConstCell (C + 15) (dir74Base .bfsWork) 17)
  (.seq (bumpCell (C + 15) (C + 15) dir74N 1)
  (.seq (bitLoop C) (addConstCell (C + 9) (C + 9) 1)))))))))))))

public theorem rowReport_spec {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C P r k lo hi : ℕ} {nbr : Bool} (c : Fin n)
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P) (rowsFit : P + n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (cxCell : Holds m (C + 8) (regionBase n .input + 1 + 2 * c)) (rcCell : Holds m (C + 9) r) :
    MemSpec (rowReport bfs C) m fun k' m' ↦
      PositionWords P ((List.finRange n).map fun v ↦ (reportedRow ctx nbr lo hi k c v).toNat) m' ∧
      Holds m' (C + 1) (P + n) ∧ Holds m' (C + 9) (r + 1) ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = C + 1 ∨ (C + 9 ≤ i ∧ i < C + 19) ∨ (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨ (P ≤ i ∧ i < P + n))
        m m' ∧
      k' ≤ rowSteps T 153 n := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have seg256 := segments_fit n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dI := dB .input
  have dS := dB .staticData
  have dW := dB .bfsWork
  have hdI : dir74Base .input = 225 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hN : dir74N = 193 := rfl
  have xc0 := st.input.x_cell c
  have yc0 := st.input.y_cell c
  have hc := c.isLt
  unfold rowReport
  mstep derefRealCell_spec (p := regionBase n .input + 1 + 2 * c) cxCell
    (by rw [Nat.add_zero]; exact xc0)
  mstep derefRealCell_spec (p := regionBase n .input + 1 + 2 * c) (by vr_read cxCell)
    (by vr_read yc0)
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dI)
  mstep addConstCell_spec (by vr_read dS)
  mstep addConstCell_spec (by vr_read dW)

  have kind0 : ∀ v : Fin n, m (BitVec.ofNat _ (regionBase n .staticData + 16 + v)) =
      some (.word (BitVec.ofNat _ (ctx.kind v))) := fun v ↦ by
    have := st.kind v
    rwa [stVec_zero] at this
  refine MemSpec.bind (seedLoop_spec (point := ctx.point) (kind := ctx.kind) (nbr := nbr)
    (K0 := regionBase n .staticData + 16) (Sd := regionBase n .bfsWork + 16) c.isLt
    (by omega) (by omega) (by omega) (by omega) loFit hiFit
    (fun v ↦ by have := ctx.cover v; rw [st.sigma_eq] at this; omega)
    (st.input.of_frame (W := fun i ↦ C + 10 ≤ i ∧ i < C + 16) (by vr_frame) (by omega)
      (fun i h1 h2 ↦ by omega))
    (fun v ↦ by vr_read kind0 v)
    (by vr_read nbrCell) (by vr_read loCell) (by vr_read hiCell) (by vr_read cxCell) (by vr_read)
    (by vr_read)
    (by vr_read) (by vr_read) (by vr_read) (by vr_read)) ?_
  rintro k₇ m₇ ⟨seeds, f₇, c₇⟩
  have fA : FrameOn (fun i ↦ (C + 10 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork + 16 ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m m₇ := by
    refine FrameOn.trans ?_ (f₇.mono fun i h ↦ by omega)
    vr_frame
  have k7 : m₇ (BitVec.ofNat _ (C + 2)) = some (.word (BitVec.ofNat _ k)) := by
    rw [fA.read (by omega) (by omega)]; exact kCell
  have w7 : m₇ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [fA.read (by omega) (by omega)]; exact dW
  mstep storeWordDeref_spec (p := regionBase n .bfsWork) k7 w7

  have fB : FrameOn (fun i ↦ (C + 10 ≤ i ∧ i < C + 19) ∨
      (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k))) :=
    (fA.mono fun i h ↦ by omega).update (by omega) (by omega)
  have st₈ := st.of_same (by omega) (fB.same fun i h1 h2 ↦ by
      simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
    (fB.same fun i h1 h2 ↦ by omega) (fB.same fun i h1 h2 ↦ by omega)
  have ready₈ := hbfs.ready_frame ctx m _ ready
    (fB.same fun i h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
    (fB.same fun i h1 h2 ↦ by omega) (fB.same fun i h1 h2 ↦ by omega)
    (fB.same fun i h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
      (bfsDepth74 n) k := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₇ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ k)))
        (bfsSeed74 n + v)
        (if v ∈ seedSet ctx.point ctx.kind nbr lo hi c then 1 else 0) := by
    intro v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega), seeds v, bitWord_eq_ofNat_ite]
    simp [seedSet]
  refine MemSpec.bind (hbfs.spec ctx _ (seedSet ctx.point ctx.kind nbr lo hi c) k hk
    st₈.dirs.dir st₈.input ready₈ depth seedCells) ?_
  rintro c₉ m₉ ⟨dist, ready₉, sLow, sMid, sHigh, cB⟩
  have st₉ := st₈.of_bfs_frame sLow sMid
  have fBfs := FrameOn.of_bfs sLow sMid sHigh
  obtain ⟨dN9, -, -, -, dB9⟩ := st₉.dirs.dir
  have dW9 := dB9 .bfsWork
  mstep copyWordCell_spec (by vr_read dN9)
  mstep addConstCell_spec (by vr_read dW9)
  mstep bumpCell_spec (by vr_read) (by vr_read dN9)

  have dCells : ∀ v : Fin n, (cellUpdate (cellUpdate (cellUpdate m₉ (C + 12)
      (.word (BitVec.ofNat _ n))) (C + 15)
      (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17))))
      (C + 15) (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n))))
      (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n + v)) =
      some (.word (BitVec.ofNat _ (seedDist ctx.graph
        (seedSet ctx.point ctx.kind nbr lo hi c : Set (Fin n)) k v))) := by
    intro v
    simp (disch := omega) only [cellUpdate_other]
    rw [show regionBase n .bfsWork + 17 + 1 * n + v = bfsDist74 n + v by omega]
    exact dist v
  have dFit : ∀ v, seedDist ctx.graph (seedSet ctx.point ctx.kind nbr lo hi c : Set (Fin n)) k v <
      2 ^ wordWidth 96 n := fun v ↦
    (Nat.lt_of_le_of_lt (seedDist_le _ _ _ v) (by omega))
  have wp9 : m₉ (BitVec.ofNat _ (C + 1)) = some (.word (BitVec.ofNat _ P)) := by
    rw [sLow.read (by omega) (by unfold low74Query; omega) (by unfold cstackBase; omega),
      fB.read (by omega) (by omega)]
    exact wpCell
  refine MemSpec.bind (bitLoop_spec (Dd := regionBase n .bfsWork + 17 + 1 * n) (P := P)
    (by omega) (by omega) (by omega) rowsFit
    dFit
    (by vr_read dN9) dCells (by vr_read wp9) (by vr_read) (by vr_read)) ?_
  rintro k₁₃ m₁₃ ⟨rowWords, wp, f₁₃, c₁₃⟩
  have fC0 : FrameOn (fun i ↦ i = C + 1 ∨ (C + 9 ≤ i ∧ i < C + 19) ∨ (P ≤ i ∧ i < P + n)) m₉
      m₁₃ := by
    refine FrameOn.trans ?_ (f₁₃.mono fun i h ↦ by omega)
    vr_frame
  have rc13 : m₁₃ (BitVec.ofNat _ (C + 9)) = some (.word (BitVec.ofNat _ r)) := by
    rw [f₁₃.read (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    rw [sLow.read (by omega) (by unfold low74Query; omega) (by unfold cstackBase; omega),
      fB.read (by omega) (by omega)]
    exact rcCell
  mlast addConstCell_spec rc13
  have fC : FrameOn (fun i ↦ i = C + 1 ∨ (C + 9 ≤ i ∧ i < C + 19) ∨ (P ≤ i ∧ i < P + n)) m₉
      (cellUpdate m₁₃ (C + 9) (.word (BitVec.ofNat _ (r + 1)))) :=
    fC0.update (by omega) (by omega)
  refine ⟨fun j hj ↦ ?_, ?_, cellUpdate_same _ _ _, ?_, ?_, ?_, ?_⟩
  · have hj' : j < n := by simpa using hj
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact rowWords j hj
  · show cellUpdate m₁₃ (C + 9) _ (BitVec.ofNat _ (C + 1)) = _
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    exact wp
  · exact hbfs.ready_frame ctx m₉ _ ready₉
      (fC.same fun i h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fC.same fun i h1 h2 ↦ by omega) (fC.same fun i h1 h2 ↦ by omega)
      (fC.same fun i h1 h2 ↦ by unfold bfsPrivate74 at h1; omega)
  · exact st₉.of_same (by omega)
      (fC.same fun i h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fC.same fun i h1 h2 ↦ by omega) (fC.same fun i h1 h2 ↦ by omega)
  · exact (fB.mono fun i h ↦ by omega).trans
      ((fBfs.mono fun i h ↦ by omega).trans (fC.mono fun i h ↦ by omega))
  · unfold rowSteps
    omega

public theorem Static74.update_control {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} {a : ℕ} {v : Value (wordWidth 96 n)} (h : Static74 m ctx L)
    (ha : a < 192) : Static74 (cellUpdate m a v) ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  exact h.of_same (by omega)
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by unfold low74Dir; omega)))
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))

public theorem BfsSeeds74.ready_update
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop} {bfs : Stmt}
    {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T) {n : ℕ} {ctx : Section74Context n}
    {m : Mem (wordWidth 96 n)} {a : ℕ} {v : Value (wordWidth 96 n)} (r : Ready n ctx m)
    (ha : a < 192) : Ready n ctx (cellUpdate m a v) := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  exact hbfs.ready_frame ctx m _ r
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by unfold low74Dir; omega)))
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
    (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))

@[expose] public def scanIdx {n : ℕ} (draw : Fin n → Bool) (i : ℕ) : List (Fin n) :=
  ((List.finRange n).take i).filter draw

public theorem scanIdx_succ {n i : ℕ} (draw : Fin n → Bool) (h : i < n) :
    scanIdx draw (i + 1) = scanIdx draw i ++ (if draw ⟨i, h⟩ then [⟨i, h⟩] else []) := by
  unfold scanIdx
  rw [finRange_take_succ h, List.filter_append]
  cases hd : draw ⟨i, h⟩ <;> simp [hd]

public theorem scanIdx_length_le {n : ℕ} (draw : Fin n → Bool) (i : ℕ) :
    (scanIdx draw i).length ≤ i :=
  (List.length_filter_le _ _).trans (by simp)

public theorem scanIdx_all {n : ℕ} (draw : Fin n → Bool) :
    scanIdx draw n = (List.finRange n).filter draw := by
  unfold scanIdx
  rw [List.take_of_length_le (by simp)]

@[expose] public def centerBody (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 7) 0 (C + 16))
  (.seq (iteCell (C + 16) skipStmt (rowReport bfs C))
  (.seq (addConstCell (C + 7) (C + 7) 1)
  (.seq (addConstCell (C + 8) (C + 8) 2) (subConstCell (C + 6) (C + 6) 1))))

@[expose] public def view74RowsProgram (bfs : Stmt) (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 6))
  (.seq (copyWordCell C (C + 7))
  (.seq (addConstCell (C + 8) (dir74Base .input) 1)
  (.seq (subCells (C + 9) (C + 6) (C + 6)) (whileCell (C + 6) (centerBody bfs C)))))

public theorem ofNat_eq_zero_iff_of_lt {w a : ℕ} (h : a < 2 ^ w) :
    BitVec.ofNat w a = 0 ↔ a = 0 := by
  constructor
  · intro e
    have := congrArg BitVec.toNat e
    simpa [Nat.mod_eq_of_lt h] using this
  · rintro rfl
    rfl

public theorem iteCell_zero_spec {w slot : ℕ} {x y : Stmt} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (cell : m (BitVec.ofNat w slot) = some (.word 0)) (hx : MemSpec x m Q)
    (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m (fun k m' ↦ ∃ k₀, k = k₀ + 4 ∧ Q k₀ m') :=
  MemSpec.iteCell_zero cell (MemSpec.mono hx fun k _ h ↦ ⟨k, rfl, h⟩) fits

public theorem iteCell_nonzero_spec {w slot : ℕ} {x y : Stmt} {m : Mem w}
    {Q : ℕ → Mem w → Prop} {v : BitVec w} (cell : m (BitVec.ofNat w slot) = some (.word v))
    (nonzero : v ≠ 0) (hy : MemSpec y m Q) (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m (fun k m' ↦ ∃ k₀, k = k₀ + 3 ∧ Q k₀ m') :=
  MemSpec.iteCell_nonzero cell nonzero (MemSpec.mono hy fun k _ h ↦ ⟨k, rfl, h⟩) fits

@[expose] public def ScanState
    (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (C tb P : ℕ)
    (row : Fin n → Fin n → Bool) (draw : Fin n → Bool) (m : Mem (wordWidth 96 n)) (i : ℕ)
    (m' : Mem (wordWidth 96 n)) : Prop :=
  i ≤ n ∧ Holds m' (C + 6) (n - i) ∧ Holds m' (C + 7) (tb + i) ∧
    Holds m' (C + 8) (regionBase n .input + 1 + 2 * i) ∧
    Holds m' (C + 9) (scanIdx draw i).length ∧
    Holds m' (C + 1) (P + n * (scanIdx draw i).length) ∧
    SampledMembershipWords m' P ((scanIdx draw i).map row) ∧
    Ready n ctx m' ∧ Static74 m' ctx L ∧
    FrameOn (fun j ↦ j < 128 ∨ j = C + 1 ∨ (C + 6 ≤ j ∧ j < C + 19) ∨ (256 ≤ j ∧ j < seg n) ∨
      (regionBase n .bfsWork ≤ j ∧ j < regionBase n .bfsWork + seg n) ∨
      (P ≤ j ∧ j < P + n * (scanIdx draw i).length)) m m'

private theorem centerSkip_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C tb P : ℕ} {row : Fin n → Fin n → Bool} {draw : Fin n → Bool} {i : ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192) (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hi : i < n) (hd : draw ⟨i, hi⟩ = false)
    (inv : ScanState Ready ctx L C tb P row draw m i m₁) :
    MemSpec (.seq (iteCell (C + 16) skipStmt (rowReport bfs C))
      (.seq (addConstCell (C + 7) (C + 7) 1)
      (.seq (addConstCell (C + 8) (C + 8) 2) (subConstCell (C + 6) (C + 6) 1))))
      (cellUpdate m₁ (C + 16) (.word (bitWord _ false)))
      fun k' m' ↦ ScanState Ready ctx L C tb P row draw m (i + 1) m' ∧ k' ≤ 23 := by
  obtain ⟨hle, h6, h7, h8, h9, h1, words, ready₁, st₁, f⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have hsucc := scanIdx_succ draw hi
  rw [hd] at hsucc
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hsucc
  refine MemSpec.bind (iteCell_zero_spec (by rw [cellUpdate_same]; rfl) (skipStmt_spec _)) ?_
  rintro _ _ ⟨k₀, rfl, rfl, rfl⟩
  mstep addConstCell_spec (by vr_read h7)
  mstep addConstCell_spec (by vr_read h8)
  mlast subConstCell_spec (by vr_read h6)
  refine ⟨?_, by omega⟩
  unfold ScanState
  rw [hsucc]
  refine ⟨by omega, by vr_val, by vr_val, by vr_val, by vr_read h9, by vr_read h1,
    sampledMembershipWords_frame words fun j h1 h2 ↦ ?_,
    hbfs.ready_update (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready₁
      (by omega)) (by omega)) (by omega)) (by omega),
    (((st₁.update_control (by omega)).update_control (by omega)).update_control
      (by omega)).update_control (by omega), by vr_frame⟩
  rw [List.length_map] at h2
  have l1 := Nat.mul_le_mul_left n (scanIdx_length_le draw i)
  have l2 := Nat.mul_le_mul_left n hi.le
  simp (disch := omega) only [cellUpdate_other]

private theorem centerRow_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool} {i : ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192) (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (hi' : i < n) (hd : draw ⟨i, hi'⟩ = true)
    (inv : ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m i m₁) :
    MemSpec (.seq (iteCell (C + 16) skipStmt (rowReport bfs C))
      (.seq (addConstCell (C + 7) (C + 7) 1)
      (.seq (addConstCell (C + 8) (C + 8) 2) (subConstCell (C + 6) (C + 6) 1))))
      (cellUpdate m₁ (C + 16) (.word (bitWord _ true)))
      fun k' m' ↦ ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m (i + 1) m' ∧
        k' ≤ rowSteps T 153 n + 21 := by
  obtain ⟨hle, h6, h7, h8, h9, h1, words, ready₁, st₁, f⟩ := inv
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have one : 1 < 2 ^ wordWidth 96 n := by omega
  have hsucc := scanIdx_succ draw hi'
  rw [hd] at hsucc
  simp only [↓reduceIte] at hsucc
  have hlenle := scanIdx_length_le draw i
  generalize hl : (scanIdx draw i).length = len at *
  have hlen1 : (scanIdx draw (i + 1)).length = len + 1 := by
    rw [hsucc, List.length_append, hl]
    rfl
  have hmul : n * (len + 1) = n * len + n := Nat.mul_succ n len
  have hmul2 : n * (len + 1) ≤ n * n := Nat.mul_le_mul_left n (by omega)
  have rd : ∀ a, C ≤ a → a < C + 6 → a ≠ C + 1 →
      m₁ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) :=
    fun a h1 h2 h3 ↦ f.read (by omega) (by omega)
  refine MemSpec.bind (iteCell_nonzero_spec (cellUpdate_same _ _ _) (one_ne_zero_bitvec one)
    (rowReport_spec hbfs ⟨i, hi'⟩ (st₁.update_control (by omega))
      (hbfs.ready_update ready₁ (by omega)) lowC highC (P := P + n * len) (by omega)
      (by omega) hk loFit hiFit (by vr_read h1)
      (by vr_read ((rd (C + 2) (by omega) (by omega) (by omega)).trans kCell))
      (by vr_read ((rd (C + 3) (by omega) (by omega) (by omega)).trans nbrCell))
      (by vr_read ((rd (C + 4) (by omega) (by omega) (by omega)).trans loCell))
      (by vr_read ((rd (C + 5) (by omega) (by omega) (by omega)).trans hiCell))
      (by vr_read h8) (by vr_read h9))) ?_
  rintro _ m₃ ⟨k₀, rfl, rows, wp3, rc3, ready₃, st₃, f₃, c₃⟩
  have r7 : m₃ (BitVec.ofNat _ (C + 7)) = some (.word (BitVec.ofNat _ (tb + i))) := by
    rw [f₃.read (by omega) (by omega)]; vr_read h7
  have r8 : m₃ (BitVec.ofNat _ (C + 8)) =
      some (.word (BitVec.ofNat _ (regionBase n .input + 1 + 2 * i))) := by
    rw [f₃.read (by omega) (by omega)]; vr_read h8
  have r6 : m₃ (BitVec.ofNat _ (C + 6)) = some (.word (BitVec.ofNat _ (n - i))) := by
    rw [f₃.read (by omega) (by omega)]; vr_read h6
  mstep addConstCell_spec r7
  mstep addConstCell_spec (by vr_read r8)
  mlast subConstCell_spec (by vr_read r6)
  have f13 : FrameOn (fun j ↦ j < 128 ∨ j = C + 1 ∨ (C + 6 ≤ j ∧ j < C + 19) ∨
      (256 ≤ j ∧ j < seg n) ∨
      (regionBase n .bfsWork ≤ j ∧ j < regionBase n .bfsWork + seg n) ∨
      (P ≤ j ∧ j < P + n * (len + 1))) m₁ m₃ :=
    ((FrameOn.refl _ _).update (by omega) (by omega)).trans (f₃.mono fun j h ↦ by omega)
  refine ⟨?_, by omega⟩
  unfold ScanState
  rw [hlen1]
  refine ⟨by omega, by vr_val, by vr_val, by vr_val, by vr_read rc3, ?_, ?_,
    hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready₃
      (by omega)) (by omega)) (by omega),
    ((st₃.update_control (by omega)).update_control (by omega)).update_control (by omega), ?_⟩
  · vr_read (wp3.trans (holds_word_congr (by omega)))
  · rw [hsucc, List.map_append, List.map_singleton]
    refine sampledMembershipWords_snoc (sampledMembershipWords_frame words
      fun j h1 h2 ↦ ?_) ?_
    · rw [List.length_map, hl] at h2
      simp (disch := omega) only [cellUpdate_other]
      rw [f₃.read (by omega) (by omega), cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    · intro j hj
      have hj' : j < n := by simpa using hj
      rw [List.length_map, hl]
      simp (disch := omega) only [cellUpdate_other]
      exact rows j hj
  · refine (f.mono fun j h ↦ by omega).trans ?_
    vr_frame

private theorem centerBody_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m m₁ : Mem (wordWidth 96 n)}
    {C tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool} {i : ℕ}
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (bitsLo : regionBase n .table ≤ tb) (bitsHi : tb + n ≤ regionBase n .staticData)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (bits : ∀ c : Fin n,
      m (BitVec.ofNat _ (tb + c)) = some (.word (bitWord (wordWidth 96 n) (draw c))))
    (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi)
    (hi' : i < n) (inv : ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m i m₁) :
    MemSpec (centerBody bfs C) m₁ fun k' m' ↦
      ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m (i + 1) m' ∧
        k' + 4 ≤ 34 + if draw ⟨i, hi'⟩ then rowSteps T 153 n else 0 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have h7 := inv.2.2.1
  have f := inv.2.2.2.2.2.2.2.2.2
  have bit : m₁ (BitVec.ofNat _ (tb + i + 0)) =
      some (.word (bitWord (wordWidth 96 n) (draw ⟨i, hi'⟩))) := by
    rw [Nat.add_zero, f.read (by omega) (by omega)]
    exact bits ⟨i, hi'⟩
  unfold centerBody
  mstep derefWordCell_spec (p := tb + i) h7 bit
  cases hd : draw ⟨i, hi'⟩
  · refine MemSpec.mono (centerSkip_spec hbfs lowC highC rowsLo rowsFit hi' hd inv) ?_
    rintro k' m' ⟨s, c⟩
    exact ⟨s, by simp only [Bool.false_eq_true, ↓reduceIte]; omega⟩
  · refine MemSpec.mono (centerRow_spec hbfs lowC highC rowsLo rowsFit hk loFit hiFit kCell
      nbrCell loCell hiCell hi' hd inv) ?_
    rintro k' m' ⟨s, c⟩
    exact ⟨s, by simp only [↓reduceIte]; omega⟩

public theorem view74Rows_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C tb P k lo hi : ℕ} {nbr : Bool} {draw : Fin n → Bool}
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (bitsLo : regionBase n .table ≤ tb) (bitsHi : tb + n ≤ regionBase n .staticData)
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : k < 2 ^ wordWidth 96 n) (loFit : lo < 2 ^ wordWidth 96 n)
    (hiFit : hi < 2 ^ wordWidth 96 n)
    (bits : ∀ c : Fin n,
      m (BitVec.ofNat _ (tb + c)) = some (.word (bitWord (wordWidth 96 n) (draw c))))
    (tbCell : Holds m C tb) (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) k)
    (nbrCell : m (BitVec.ofNat _ (C + 3)) = some (.word (bitWord _ nbr)))
    (loCell : Holds m (C + 4) lo) (hiCell : Holds m (C + 5) hi) :
    MemSpec (view74RowsProgram bfs C) m fun k' m' ↦
      SampledMembershipWords m' P
        (((List.finRange n).filter draw).map (reportedRow ctx nbr lo hi k)) ∧
      Holds m' (C + 1) (P + n * ((List.finRange n).filter draw).length) ∧
      Holds m' (C + 9) ((List.finRange n).filter draw).length ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = C + 1 ∨ (C + 6 ≤ i ∧ i < C + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
        (P ≤ i ∧ i < P + n * ((List.finRange n).filter draw).length)) m m' ∧
      k' ≤ ((List.finRange n).filter draw).length * rowSteps T 153 n + 34 * n + 24 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨dN, -, -, -, dB⟩ := st.dirs.dir
  have dI := dB .input
  have hdI : dir74Base .input = 225 := rfl
  have hN : dir74N = 193 := rfl
  unfold view74RowsProgram
  mstep copyWordCell_spec (by vr_read dN)
  mstep copyWordCell_spec (by vr_read tbCell)
  mstep addConstCell_spec (by vr_read dI)
  mstep subCells_spec (by vr_read) (by vr_read)
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (ScanState Ready ctx L C tb P (reportedRow ctx nbr lo hi k) draw m)
    (fun i ↦ n - i)
    (fun i ↦ (((List.finRange n).drop i).map
      fun c ↦ 34 + if draw c then rowSteps T 153 n else 0).sum)
    (by omega) ?guard ?step (g := 0) ?start) ?post
  case guard =>
    rintro i m' ⟨-, cnt, -⟩
    exact ⟨_, cnt⟩
  case start =>
    have e0 : scanIdx draw 0 = [] := by simp [scanIdx]
    unfold ScanState
    rw [e0]
    refine ⟨Nat.zero_le _, by vr_val, by vr_val, by vr_val, ?_, ?_, trivial,
      hbfs.ready_update (hbfs.ready_update (hbfs.ready_update (hbfs.ready_update ready
        (by omega)) (by omega)) (by omega)) (by omega),
      ((((st.update_control (by omega)).update_control (by omega)).update_control
        (by omega)).update_control (by omega)), by vr_frame⟩
    · simp (disch := omega) only [Holds, cellUpdate_same, List.length_nil, Nat.sub_self]
    · simp (disch := omega) only [Holds, cellUpdate_other, List.length_nil, Nat.mul_zero,
        Nat.add_zero]
      exact wpCell
  case step =>
    rintro i m₁ v inv hv nz
    have h6 := inv.2.1
    have hi : i < n := by
      by_contra hc
      apply nz
      have e := Value.word.inj (Option.some.inj (hv.symm.trans h6))
      rw [e, show n - i = 0 by omega]
      rfl
    refine MemSpec.mono (centerBody_spec hbfs lowC highC bitsLo bitsHi rowsLo rowsFit hk loFit
      hiFit bits kCell nbrCell loCell hiCell hi inv) ?_
    rintro k' m' ⟨s, c⟩
    refine ⟨i + 1, s, by omega, ?_⟩
    rw [finRange_drop hi, List.map_cons, List.sum_cons]
    omega
  case post =>
    rintro k' m' ⟨g', ⟨hle, h6, -, -, h9, h1, words, ready', st', f⟩, hz, hk'⟩
    have e := Value.word.inj (Option.some.inj (h6.symm.trans hz))
    have g0 : n - g' = 0 := (ofNat_eq_zero_iff_of_lt (by omega)).mp e
    obtain rfl : n = g' := by omega
    rw [scanIdx_all] at h9 h1 words f
    refine ⟨words, h1, h9, ready', st', f, ?_⟩
    simp only [List.drop_zero] at hk'
    rw [sum_map_add_ite, List.length_finRange] at hk'
    rw [Nat.mul_comm (List.filter draw (List.finRange n)).length]
    omega

@[expose] public def familyParams (σ : ℕ) : RoundRowFamily → Bool × ℕ × ℕ
  | .previousFull => (false, 0, σ)
  | .typed t => (true, t - 1, t)
  | .cumulative t => (true, 0, t)

public theorem mem_seedSet {n : ℕ} (point : Fin n → ℝ × ℝ) (kind : Fin n → ℕ) (nbr : Bool)
    (lo hi : ℕ) (c v : Fin n) :
    v ∈ (seedSet point kind nbr lo hi c : Set (Fin n)) ↔
      (((squaredSeparation (point c) (point v) ≤ 1 ∧ nbr = true) ∨ v = c) ∧ lo ≤ kind v) ∧
        kind v < hi := by
  simp [seedSet, seedBit, Fin.val_inj]

public theorem seedSet_familyParams {n : ℕ} (ctx : Section74Context n) (f : RoundRowFamily)
    (c : Fin n) :
    (seedSet ctx.point ctx.kind (familyParams ctx.σ f).1 (familyParams ctx.σ f).2.1
      (familyParams ctx.σ f).2.2 c : Set (Fin n)) = roundReportSeeds ctx.graph ctx.kind f c := by
  ext v
  have cov := ctx.cover v
  have near : (v = c ∨ ctx.graph.Adj c v) ↔
      (squaredSeparation (ctx.point c) (ctx.point v) ≤ 1 ∨ v = c) := by
    have adj : ctx.graph.Adj c v ↔ c ≠ v ∧ squaredSeparation (ctx.point c) (ctx.point v) ≤ 1 :=
      Iff.rfl
    rw [adj]
    constructor
    · rintro (rfl | ⟨-, h⟩)
      · exact Or.inr rfl
      · exact Or.inl h
    · rintro (h | rfl)
      · by_cases e : v = c
        · exact Or.inl e
        · exact Or.inr ⟨fun e' ↦ e e'.symm, h⟩
      · exact Or.inl rfl
  rw [mem_seedSet]
  cases f with
  | previousFull =>
    simp only [familyParams, roundReportSeeds, Set.mem_singleton_iff]
    simp [cov]
  | typed t =>
    simp only [familyParams, roundReportSeeds, Set.mem_ofPred_eq, near, and_true]
    constructor
    · rintro ⟨⟨h, a⟩, b⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, a⟩
      exact ⟨⟨h, by omega⟩, by omega⟩
  | cumulative t =>
    simp only [familyParams, roundReportSeeds, Set.mem_ofPred_eq, near, and_true]
    constructor
    · rintro ⟨⟨h, -⟩, b⟩
      exact ⟨h, b⟩
    · rintro ⟨h, b⟩
      exact ⟨⟨h, Nat.zero_le _⟩, b⟩

public theorem radius_sub_one_toNat {n : ℕ} (ctx : Section74Context n) (j : ℕ) :
    (ctx.radius j - 1).toNat = ctx.E - 4 * ctx.Δ + j := by
  unfold Section74Context.radius Section74Context.r0
  omega

public theorem reportedRow_eq_rowMatrix {n : ℕ} (ctx : Section74Context n) (j : ℕ)
    (s : Fin (2 * ctx.σ + 1)) (c : Fin n) :
    reportedRow ctx (familyParams ctx.σ (slotFamily ctx.σ s)).1
        (familyParams ctx.σ (slotFamily ctx.σ s)).2.1
        (familyParams ctx.σ (slotFamily ctx.σ s)).2.2 (ctx.radius j - 1).toNat c =
      ctx.rowMatrix j (finProdFinEquiv (s, c)) := by
  funext v
  have pos : 0 < ctx.radius j := by
    unfold Section74Context.radius Section74Context.r0
    omega
  have key : v ∈ roundBallRow ctx.graph ctx.kind (ctx.radius j) (slotFamily ctx.σ s) c ↔
      seedDist ctx.graph (seedSet ctx.point ctx.kind (familyParams ctx.σ (slotFamily ctx.σ s)).1
        (familyParams ctx.σ (slotFamily ctx.σ s)).2.1
        (familyParams ctx.σ (slotFamily ctx.σ s)).2.2 c : Set (Fin n))
        (ctx.radius j - 1).toNat v < n := by
    rw [roundBallRow_mem_iff_seedDist, seedSet_familyParams]
    simp [pos]
  have ht : ctx.tag (finProdFinEquiv (s, c)) = slotFamily ctx.σ s := roundTag_local _ _ s c
  have hc : ctx.center (finProdFinEquiv (s, c)) = c := roundCenter_local _ _ s c
  show _ = roundBallBit ctx.graph ctx.kind (ctx.radius j) (ctx.tag (finProdFinEquiv (s, c)))
    (ctx.center (finProdFinEquiv (s, c))) v
  rw [ht, hc, Bool.eq_iff_iff]
  simp only [reportedRow, roundBallBit, decide_eq_true_eq]
  exact key.symm

@[expose] public def familyBitOffset (σ n j s : ℕ) : ℕ :=
  if s = 0 ∧ 0 < j then n * (2 * σ) + (2 * σ + 1) * n * (j - 1) else n * s + (2 * σ + 1) * n * j

public theorem roundTableIndex_family {rounds σ n : ℕ} (j : Fin rounds) (s : Fin (2 * σ + 1))
    (c : Fin n) :
    (roundTableIndex j (finProdFinEquiv (s, c)) : ℕ) = familyBitOffset σ n j s + c := by
  unfold roundTableIndex roundSource familyBitOffset
  simp only [Equiv.symm_apply_apply]
  split_ifs with h1
  · simp only [finProdFinEquiv_apply_val, Fin.val_last]
    ring
  · simp only [finProdFinEquiv_apply_val]
    ring

@[expose] public def familyIdx {σ n : ℕ} (draw : Fin ((2 * σ + 1) * n) → Bool)
    (s : Fin (2 * σ + 1)) : List (Fin ((2 * σ + 1) * n)) :=
  ((List.finRange n).filter fun c ↦ draw (finProdFinEquiv (s, c))).map
    fun c ↦ finProdFinEquiv (s, c)

public theorem familyIdx_sampleRowList {σ n : ℕ} (draw : Fin ((2 * σ + 1) * n) → Bool)
    (s : Fin (2 * σ + 1)) (row : Fin ((2 * σ + 1) * n) → Fin n → Bool) :
    SampleRowList (fun i ↦ decide (roundTag σ n i = slotFamily σ s) && draw i) row
      (familyIdx draw s) ((familyIdx draw s).map row) := by
  refine ⟨rfl, ?_, fun i ↦ ?_⟩
  · refine ((List.nodup_finRange n).filter _).map ?_
    intro a b h
    exact (Prod.mk.inj (finProdFinEquiv.injective h)).2
  · simp only [familyIdx, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by simp, hc⟩
    · rintro ⟨ht, hd⟩
      have hs : (finProdFinEquiv.symm i).1 = s := slotFamily_injective σ ht
      refine ⟨(finProdFinEquiv.symm i).2, ?_, ?_⟩
      · rw [← hs, Prod.mk.eta, Equiv.apply_symm_apply]
        exact hd
      · rw [← hs, Prod.mk.eta, Equiv.apply_symm_apply]

public theorem viewSample_single {m : ℕ} (tag : Fin m → RoundRowFamily) (draw : Fin m → Bool)
    {view : RoundPathView} {f : RoundRowFamily} (h : view.families = {f}) :
    viewSample tag draw view = fun i ↦ decide (tag i = f) && draw i := by
  funext i
  simp [viewSample, viewRows, h]

public theorem SampleRowList.append {m n : ℕ} {s₁ s₂ s : Fin m → Bool}
    {row : Fin m → Fin n → Bool} {idx₁ idx₂ : List (Fin m)} {rows₁ rows₂ : List (Fin n → Bool)}
    (h₁ : SampleRowList s₁ row idx₁ rows₁) (h₂ : SampleRowList s₂ row idx₂ rows₂)
    (disj : ∀ i, ¬ (s₁ i = true ∧ s₂ i = true)) (cover : ∀ i, s i = (s₁ i || s₂ i)) :
    SampleRowList s row (idx₁ ++ idx₂) (rows₁ ++ rows₂) := by
  refine ⟨by rw [h₁.rows_eq, h₂.rows_eq, List.map_append], ?_, fun i ↦ ?_⟩
  · exact h₁.nodup.append h₂.nodup fun a ha hb ↦
      disj a ⟨(h₁.mem_iff a).mp ha, (h₂.mem_iff a).mp hb⟩
  · rw [List.mem_append, h₁.mem_iff, h₂.mem_iff, cover, Bool.or_eq_true]

public theorem familyParams_le (σ : ℕ) (s : Fin (2 * σ + 1)) :
    (familyParams σ (slotFamily σ s)).2.1 ≤ σ ∧ (familyParams σ (slotFamily σ s)).2.2 ≤ σ := by
  have := s.isLt
  unfold slotFamily
  split_ifs <;> simp only [familyParams] <;> omega

public theorem view74Rows_paper
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n} {m : Mem (wordWidth 96 n)}
    {C P : ℕ} (j : Fin ctx.rounds) (s : Fin (2 * ctx.σ + 1))
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool)
    (st : Static74 m ctx L) (ready : Ready n ctx m)
    (lowC : 128 ≤ C) (highC : C + 19 ≤ 192)
    (tableFit : regionBase n .table + ctx.rounds * ((2 * ctx.σ + 1) * n) ≤
      regionBase n .staticData)
    (table : ∀ q : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)),
      m (BitVec.ofNat _ (regionBase n .table + q)) =
        some (.word (bitWord (wordWidth 96 n) (raw q))))
    (rowsLo : regionBase n .bfsWork + seg n ≤ P)
    (rowsFit : P + n * n < 2 ^ wordWidth 96 n)
    (hk : ctx.E - 4 * ctx.Δ + j < 2 ^ wordWidth 96 n)
    (tbCell : Holds m C (regionBase n .table + familyBitOffset ctx.σ n j s))
    (wpCell : Holds m (C + 1) P) (kCell : Holds m (C + 2) (ctx.E - 4 * ctx.Δ + j))
    (nbrCell : m (BitVec.ofNat _ (C + 3)) =
      some (.word (bitWord _ (familyParams ctx.σ (slotFamily ctx.σ s)).1)))
    (loCell : Holds m (C + 4) (familyParams ctx.σ (slotFamily ctx.σ s)).2.1)
    (hiCell : Holds m (C + 5) (familyParams ctx.σ (slotFamily ctx.σ s)).2.2) :
    MemSpec (view74RowsProgram bfs C) m fun k' m' ↦
      SampledMembershipWords m' P
        ((familyIdx (fun i ↦ raw (roundTableIndex j i)) s).map (ctx.rowMatrix j)) ∧
      SampleRowList
        (fun i ↦ decide (ctx.tag i = slotFamily ctx.σ s) && raw (roundTableIndex j i))
        (ctx.rowMatrix j) (familyIdx (fun i ↦ raw (roundTableIndex j i)) s)
        ((familyIdx (fun i ↦ raw (roundTableIndex j i)) s).map (ctx.rowMatrix j)) ∧
      Holds m' (C + 1) (P + n * (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).length) ∧
      Holds m' (C + 9) (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).length ∧
      Ready n ctx m' ∧ Static74 m' ctx L ∧
      FrameOn (fun i ↦ i < 128 ∨ i = C + 1 ∨ (C + 6 ≤ i ∧ i < C + 19) ∨
        (256 ≤ i ∧ i < seg n) ∨
        (regionBase n .bfsWork ≤ i ∧ i < regionBase n .bfsWork + seg n) ∨
        (P ≤ i ∧ i < P + n * (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).length)) m m' ∧
      k' ≤ (familyIdx (fun i ↦ raw (roundTableIndex j i)) s).length * rowSteps T 153 n +
        34 * n + 24 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have seg256 := segments_fit n
  have sig := st.sigma_eq
  obtain ⟨loLe, hiLe⟩ := familyParams_le ctx.σ s
  let draw : Fin ((2 * ctx.σ + 1) * n) → Bool := fun i ↦ raw (roundTableIndex j i)
  have hrows : ((List.finRange n).filter fun c ↦ draw (finProdFinEquiv (s, c))).map
      (reportedRow ctx (familyParams ctx.σ (slotFamily ctx.σ s)).1
        (familyParams ctx.σ (slotFamily ctx.σ s)).2.1
        (familyParams ctx.σ (slotFamily ctx.σ s)).2.2 (ctx.E - 4 * ctx.Δ + j)) =
      (familyIdx draw s).map (ctx.rowMatrix j) := by
    simp only [familyIdx, List.map_map]
    refine List.map_congr_left fun c _ ↦ ?_
    rw [Function.comp_apply, ← radius_sub_one_toNat, reportedRow_eq_rowMatrix]
  have hlen : ((List.finRange n).filter fun c ↦ draw (finProdFinEquiv (s, c))).length =
      (familyIdx draw s).length := by
    simp [familyIdx]
  have bitsHi : regionBase n .table + familyBitOffset ctx.σ n j s + n ≤
      regionBase n .staticData := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have : familyBitOffset ctx.σ 0 j s = 0 := by simp [familyBitOffset]
      omega
    · have := (roundTableIndex j (finProdFinEquiv (s, (⟨n - 1, by omega⟩ : Fin n)))).isLt
      rw [roundTableIndex_family] at this
      simp only [] at this
      omega
  refine MemSpec.mono (view74Rows_spec hbfs (draw := fun c ↦ draw (finProdFinEquiv (s, c)))
    st ready lowC highC (by omega) bitsHi rowsLo rowsFit hk (by omega) (by omega)
    (fun c ↦ by
      rw [Nat.add_assoc, ← roundTableIndex_family j s c]
      exact table _)
    tbCell wpCell kCell nbrCell loCell hiCell) ?_
  rintro k' m' ⟨words, h1, h9, ready', st', f, cost⟩
  rw [hrows] at words
  rw [hlen] at h1 h9 f cost
  exact ⟨words, familyIdx_sampleRowList draw s _, h1, h9, ready', st', f, cost⟩

#print axioms bitWord_eq_ofNat_ite
#print axioms bitWord_eq_ofNat_toNat
#print axioms evalWordBinary_and_bitWord
#print axioms evalWordBinary_or_bitWord
#print axioms evalWordBinary_eq_ofNat
#print axioms evalWordBinary_le_ofNat
#print axioms evalWordBinary_lt_ofNat
#print axioms wordOpCell_spec
#print axioms nearCell_spec
#print axioms skipStmt_spec
#print axioms FrameOn.refl
#print axioms FrameOn.trans
#print axioms FrameOn.mono
#print axioms FrameOn.read
#print axioms FrameOn.update
#print axioms FrameOn.same
#print axioms holds_word_congr
#print axioms InputAt.x_cell
#print axioms InputAt.y_cell
#print axioms seedLoop_spec
#print axioms seedDist_le
#print axioms bitLoop_spec
#print axioms finRange_take_succ
#print axioms finRange_drop
#print axioms sum_map_add_ite
#print axioms sampledMembershipWords_snoc
#print axioms stVec_zero
#print axioms InputAt.of_frame
#print axioms FrameOn.of_bfs
#print axioms rowReport_spec
#print axioms Static74.update_control
#print axioms BfsSeeds74.ready_update
#print axioms scanIdx_succ
#print axioms scanIdx_length_le
#print axioms scanIdx_all
#print axioms ofNat_eq_zero_iff_of_lt
#print axioms iteCell_zero_spec
#print axioms iteCell_nonzero_spec
#print axioms view74Rows_spec
#print axioms mem_seedSet
#print axioms seedSet_familyParams
#print axioms radius_sub_one_toNat
#print axioms reportedRow_eq_rowMatrix
#print axioms roundTableIndex_family
#print axioms familyIdx_sampleRowList
#print axioms viewSample_single
#print axioms SampleRowList.append
#print axioms familyParams_le
#print axioms view74Rows_paper

end BaselineAudit
