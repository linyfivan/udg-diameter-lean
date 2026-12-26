module

public import ArcEndCoalesceAudit
public import LowerEnvelopeScanAudit
public import ArcFieldEmitRamAudit
public import RankArcControlSlotRamAudit
public import RedBlueIndexedArcAudit
public import RankArcPackedMonoAudit

namespace BaselineAudit

open UDG.Ram Set

private theorem ofNat_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro e
  have := congrArg BitVec.toNat e
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem bv_one_ne_zero {w : ℕ} (h : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := by
  intro e
  have := congrArg BitVec.toNat e
  simp [Nat.mod_eq_of_lt h] at this

@[expose] public def coalesceLoadCenters (W : ℕ) : Stmt :=
  .seq (loadRankArcControl 5 7 (W + 1))
  (.seq (.prim (.wordConst 0 1))
  (.seq (.prim (.load .real 3 5))
  (.seq (.prim (.wordBinary .add 5 5 0))
  (.seq (.prim (.load .real 4 5))
  (.seq (.prim (.wordBinary .add 5 5 0))
  (.seq (.prim (.load .real 1 5))
  (.seq (.prim (.wordBinary .add 5 5 0))
        (.prim (.load .real 2 5)))))))))

public theorem coalesceLoadCenters_exec {w W q : ℕ} {a b a' b' : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (slotFits : W + 1 < 2 ^ w)
    (ptr : σ.memory (BitVec.ofNat w (W + 1)) = some (.word (BitVec.ofNat w q)))
    (ha : σ.memory (BitVec.ofNat w q) = some (.real a))
    (hb : σ.memory (BitVec.ofNat w (q + 1)) = some (.real b))
    (ha' : σ.memory (BitVec.ofNat w (q + 2)) = some (.real a'))
    (hb' : σ.memory (BitVec.ofNat w (q + 3)) = some (.real b')) :
    ∃ out : Store w, Exec tape (coalesceLoadCenters W) σ cursor 10 (.normal out cursor) ∧
      out.reg 1 = some (.real a') ∧ out.reg 2 = some (.real b') ∧ out.reg 3 = some (.real a) ∧
      out.reg 4 = some (.real b) ∧ out.reg 6 = σ.reg 6 ∧ out.memory = σ.memory := by
  obtain ⟨s1, e1, r5, m1, f1⟩ := loadRankArcControl_exec (σ := σ) (slot := W + 1) (tape := tape)
    (cursor := cursor) 5 7 slotFits ptr
  let s2 := s1.writeWord 0 (BitVec.ofNat w 1)
  have e2 : Exec tape (.prim (.wordConst 0 1)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.wordConst 0 (by omega)
  have s2r0 : s2.reg 0 = some (.word (BitVec.ofNat w 1)) := by simp [s2]
  have s2r5 : s2.reg 5 = some (.word (BitVec.ofNat w q)) := by simp [s2, Store.writeWord, r5]
  let s3 := s2.writeRegisterValue 3 (.real a)
  have e3 : Exec tape (.prim (.load .real 3 5)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.loadRealValue 3 5 s2r5 (by simpa [s2, m1] using ha)
  let s4 := s3.writeWord 5 (BitVec.ofNat w (q + 1))
  have e4 : Exec tape (.prim (.wordBinary .add 5 5 0)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 5 5 0 (a := BitVec.ofNat w q) (b := BitVec.ofNat w 1)
      (by simp [s3, Store.writeRegisterValue, s2r5]) (by simp [s3, Store.writeRegisterValue, s2r0])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s5 := s4.writeRegisterValue 4 (.real b)
  have e5 : Exec tape (.prim (.load .real 4 5)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.loadRealValue 4 5 (addr := BitVec.ofNat w (q + 1)) (by simp [s4]) (by simpa [s4, s3, s2, m1] using hb)
  let s6 := s5.writeWord 5 (BitVec.ofNat w (q + 2))
  have e6 : Exec tape (.prim (.wordBinary .add 5 5 0)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.wordBinary .add 5 5 0 (a := BitVec.ofNat w (q + 1)) (b := BitVec.ofNat w 1)
      (by simp [s5, s4, Store.writeRegisterValue])
      (by simp [s5, s4, s3, Store.writeRegisterValue, Store.writeWord, s2r0])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, Nat.add_assoc])
  let s7 := s6.writeRegisterValue 1 (.real a')
  have e7 : Exec tape (.prim (.load .real 1 5)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.loadRealValue 1 5 (addr := BitVec.ofNat w (q + 2)) (by simp [s6]) (by simpa [s6, s5, s4, s3, s2, m1] using ha')
  let s8 := s7.writeWord 5 (BitVec.ofNat w (q + 3))
  have e8 : Exec tape (.prim (.wordBinary .add 5 5 0)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.wordBinary .add 5 5 0 (a := BitVec.ofNat w (q + 2)) (b := BitVec.ofNat w 1)
      (by simp [s7, s6, Store.writeRegisterValue])
      (by simp [s7, s6, s5, s4, s3, Store.writeRegisterValue, Store.writeWord, s2r0])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, Nat.add_assoc])
  let s9 := s8.writeRegisterValue 2 (.real b')
  have e9 : Exec tape (.prim (.load .real 2 5)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.loadRealValue 2 5 (addr := BitVec.ofNat w (q + 3)) (by simp [s8]) (by simpa [s8, s7, s6, s5, s4, s3, s2, m1] using hb')
  refine ⟨s9, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 e9))))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s9, s8, s7, Store.writeRegisterValue, Store.writeWord]
  · simp [s9]
  · simp [s9, s8, s7, s6, s5, s4, s3, Store.writeRegisterValue, Store.writeWord]
  · simp [s9, s8, s7, s6, s5, Store.writeRegisterValue, Store.writeWord]
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, Store.writeRegisterValue, Store.writeWord]
    exact f1 6 (by decide) (by decide)
  · simp [s9, s8, s7, s6, s5, s4, s3, s2, m1]

@[expose] public def coalesceFlag : Stmt :=
  .seq (.prim (.realBinary .eq 1 3 1))
    (.seq (.prim (.realBinary .eq 2 4 2)) (.prim (.wordBinary .mul 1 1 2)))

public theorem coalesceFlag_exec {w : ℕ} {a b a' b' : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (r1 : σ.reg 1 = some (.real a')) (r2 : σ.reg 2 = some (.real b'))
    (r3 : σ.reg 3 = some (.real a)) (r4 : σ.reg 4 = some (.real b)) :
    ∃ out : Store w, Exec tape coalesceFlag σ cursor 3 (.normal out cursor) ∧
      out.reg 1 = some (comparisonWord w (decide (a = a' ∧ b = b'))) ∧
      (∀ r : Register, r ≠ 1 → r ≠ 2 → out.reg r = σ.reg r) ∧ out.memory = σ.memory := by
  let s1 := σ.writeRegisterValue 1 (comparisonWord w (decide (a = a')))
  have e1 : Exec tape (.prim (.realBinary .eq 1 3 1)) σ cursor 1 (.normal s1 cursor) :=
    Exec.realBinaryValue .eq 1 3 1 r3 r1 (by simp [evalRealBinary])
  let s2 := s1.writeRegisterValue 2 (comparisonWord w (decide (b = b')))
  have e2 : Exec tape (.prim (.realBinary .eq 2 4 2)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.realBinaryValue .eq 2 4 2 (a := b) (b := b') (by simp [s1, Store.writeRegisterValue, r4])
      (by simp [s1, Store.writeRegisterValue, r2]) (by simp [evalRealBinary])
  let x : BitVec w := if a = a' then 1 else 0
  let y : BitVec w := if b = b' then 1 else 0
  let s3 := s2.writeWord 1 (x * y)
  have e3 : Exec tape (.prim (.wordBinary .mul 1 1 2)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .mul 1 1 2 (a := x) (b := y)
      (by simp [s2, s1, Store.writeRegisterValue, comparisonWord, x])
      (by simp [s2, comparisonWord, y]) (by simp [evalWordBinary])
  refine ⟨s3, Exec.seqNormal e1 (Exec.seqNormal e2 e3), ?_, ?_, ?_⟩
  · by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [s3, comparisonWord, x, y, h1, h2]
  · intro r n1 n2
    simp [s3, s2, s1, Store.writeWord, Store.writeRegisterValue, n1, n2]
  · simp [s3, s2, s1]

@[expose] public def coalesceEmit (W : ℕ) : Stmt :=
  .seq (loadRankArcControl 2 7 W)
  (.seq (.prim (.load .real 2 2))
  (.seq (loadRankArcControl 0 7 (W + 2))
  (.seq (loadRankArcControl 1 7 (W + 3))
  (.seq (.prim (.wordConst 5 1))
  (.seq emitArcFieldSegment
  (.seq (storeRankArcControl 0 7 (W + 2))
        (storeRankArcControl 1 7 (W + 3))))))))

public theorem coalesceEmit_exec {w W p e c : ℕ} {stop a b : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (slotFits : W + 3 < 2 ^ w) (eFits : e + 1 < 2 ^ w) (cFits : c + 2 < 2 ^ w)
    (endPtr : σ.memory (BitVec.ofNat w W) = some (.word (BitVec.ofNat w p)))
    (stopCell : σ.memory (BitVec.ofNat w p) = some (.real stop))
    (outEnd : σ.memory (BitVec.ofNat w (W + 2)) = some (.word (BitVec.ofNat w e)))
    (outCenter : σ.memory (BitVec.ofNat w (W + 3)) = some (.word (BitVec.ofNat w c)))
    (r3 : σ.reg 3 = some (.real a)) (r4 : σ.reg 4 = some (.real b)) :
    ∃ out : Store w, Exec tape (coalesceEmit W) σ cursor 18 (.normal out cursor) ∧
      out.reg 6 = σ.reg 6 ∧
      out.memory = fun addr ↦
        if addr = BitVec.ofNat w (W + 3) then some (.word (BitVec.ofNat w (c + 2)))
        else if addr = BitVec.ofNat w (W + 2) then some (.word (BitVec.ofNat w (e + 1)))
        else if addr = BitVec.ofNat w (c + 1) then some (.real b)
        else if addr = BitVec.ofNat w c then some (.real a)
        else if addr = BitVec.ofNat w e then some (.real stop)
        else σ.memory addr := by
  obtain ⟨s1, e1, s1r2, m1, f1⟩ := loadRankArcControl_exec (σ := σ) (slot := W) (tape := tape)
    (cursor := cursor) 2 7 (by omega) endPtr
  let s2 := s1.writeRegisterValue 2 (.real stop)
  have e2 : Exec tape (.prim (.load .real 2 2)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 2 2 s1r2 (by rw [m1]; exact stopCell)
  obtain ⟨s3, e3, s3r0, m3, f3⟩ := loadRankArcControl_exec (σ := s2) (slot := W + 2) (tape := tape)
    (cursor := cursor) 0 7 (by omega) (by simpa [s2, m1] using outEnd)
  obtain ⟨s4, e4, s4r1, m4, f4⟩ := loadRankArcControl_exec (σ := s3) (slot := W + 3) (tape := tape)
    (cursor := cursor) 1 7 (by omega) (by rw [m3]; simpa [s2, m1] using outCenter)
  let s5 := s4.writeWord 5 (BitVec.ofNat w 1)
  have e5 : Exec tape (.prim (.wordConst 5 1)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordConst 5 (by omega)
  have back (r : Register) (h0 : r ≠ 0) (h1 : r ≠ 1) (h2 : r ≠ 2) (h5 : r ≠ 5) (h7 : r ≠ 7) :
      s5.reg r = σ.reg r := by
    rw [show s5.reg r = s4.reg r by simp [s5, Store.writeWord, h5], f4 r h1 h7, f3 r h0 h7,
      show s2.reg r = s1.reg r by simp [s2, Store.writeRegisterValue, h2], f1 r h2 h7]
  have s5r0 : s5.reg 0 = some (.word (BitVec.ofNat w e)) := by
    rw [show s5.reg 0 = s4.reg 0 by simp [s5, Store.writeWord], f4 0 (by decide) (by decide), s3r0]
  have s5r1 : s5.reg 1 = some (.word (BitVec.ofNat w c)) := by
    rw [show s5.reg 1 = s4.reg 1 by simp [s5, Store.writeWord], s4r1]
  have s5r2 : s5.reg 2 = some (.real stop) := by
    rw [show s5.reg 2 = s4.reg 2 by simp [s5, Store.writeWord], f4 2 (by decide) (by decide),
      f3 2 (by decide) (by decide)]
    simp [s2]
  have s5r3 : s5.reg 3 = some (.real a) := by
    rw [back 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r3
  have s5r4 : s5.reg 4 = some (.real b) := by
    rw [back 4 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact r4
  have s5r5 : s5.reg 5 = some (.word 1) := by simp only [s5, Store.writeWord_reg_same]; rfl
  have m5 : s5.memory = σ.memory := by simp [s5, m4, m3, s2, m1]
  obtain ⟨s6, e6, _, s6r0, s6r1, _, _, m6, f6⟩ := emitArcFieldSegment_steps (σ := s5) (tape := tape)
    (cursor := cursor) s5r0 s5r1 s5r2 s5r3 s5r4 s5r5 eFits cFits
  obtain ⟨s7, e7, m7, f7⟩ := storeRankArcControl_exec (σ := s6) (slot := W + 2) (tape := tape)
    (cursor := cursor) 0 7 (by decide) (by omega) s6r0
  obtain ⟨s8, e8, m8, f8⟩ := storeRankArcControl_exec (σ := s7) (slot := W + 3) (tape := tape)
    (cursor := cursor) 1 7 (by decide) (by omega) (by rw [f7 1 (by decide)]; exact s6r1)
  refine ⟨s8, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 e8)))))), ?_, ?_⟩
  · rw [f8 6 (by decide), f7 6 (by decide), f6 6 (by decide) (by decide),
      back 6 (by decide) (by decide) (by decide) (by decide) (by decide)]
  · funext addr
    simp only [m8, m7, m6, m5]

@[expose] public def coalesceAdvance (W : ℕ) : Stmt :=
  .seq (.prim (.wordConst 5 1))
  (.seq (loadRankArcControl 0 7 W)
  (.seq (.prim (.wordBinary .add 0 0 5))
  (.seq (storeRankArcControl 0 7 W)
  (.seq (loadRankArcControl 0 7 (W + 1))
  (.seq (.prim (.wordBinary .add 0 0 5))
  (.seq (.prim (.wordBinary .add 0 0 5))
  (.seq (storeRankArcControl 0 7 (W + 1))
        (.prim (.wordBinary .sub 6 6 5)))))))))

public theorem coalesceAdvance_exec {w W p q n : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (slotFits : W + 1 < 2 ^ w)
    (endPtr : σ.memory (BitVec.ofNat w W) = some (.word (BitVec.ofNat w p)))
    (centerPtr : σ.memory (BitVec.ofNat w (W + 1)) = some (.word (BitVec.ofNat w q)))
    (count : σ.reg 6 = some (.word (BitVec.ofNat w (n + 1)))) :
    ∃ out : Store w, Exec tape (coalesceAdvance W) σ cursor 13 (.normal out cursor) ∧
      out.reg 6 = some (.word (BitVec.ofNat w n)) ∧
      out.memory = fun addr ↦
        if addr = BitVec.ofNat w (W + 1) then some (.word (BitVec.ofNat w (q + 2)))
        else if addr = BitVec.ofNat w W then some (.word (BitVec.ofNat w (p + 1)))
        else σ.memory addr := by
  have oneFits : 1 < 2 ^ w := by omega
  let s1 := σ.writeWord 5 (BitVec.ofNat w 1)
  have e1 : Exec tape (.prim (.wordConst 5 1)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 5 oneFits
  obtain ⟨s2, e2, s2r0, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := W) (tape := tape)
    (cursor := cursor) 0 7 (by omega) (by simpa [s1] using endPtr)
  have s2r5 : s2.reg 5 = some (.word (BitVec.ofNat w 1)) := by
    rw [f2 5 (by decide) (by decide)]; simp [s1]
  let s3 := s2.writeWord 0 (BitVec.ofNat w (p + 1))
  have e3 : Exec tape (.prim (.wordBinary .add 0 0 5)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .add 0 0 5 s2r0 s2r5 (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  obtain ⟨s4, e4, m4, f4⟩ := storeRankArcControl_exec (σ := s3) (slot := W) (value := BitVec.ofNat w (p + 1)) (tape := tape)
    (cursor := cursor) 0 7 (by decide) (by omega) (by simp [s3])
  have s4r5 : s4.reg 5 = some (.word (BitVec.ofNat w 1)) := by
    rw [f4 5 (by decide)]; simp [s3, Store.writeWord, s2r5]
  obtain ⟨s5, e5, s5r0, m5, f5⟩ := loadRankArcControl_exec (σ := s4) (slot := W + 1)
    (value := BitVec.ofNat w q) (tape := tape) (cursor := cursor) 0 7 slotFits (by
      simp only [m4]
      rw [ite_eq_right (ofNat_ne slotFits (by omega) (by omega))]
      simpa [s3, m2, s1] using centerPtr)
  have s5r5 : s5.reg 5 = some (.word (BitVec.ofNat w 1)) := by
    rw [f5 5 (by decide) (by decide), s4r5]
  let s6 := s5.writeWord 0 (BitVec.ofNat w (q + 1))
  have e6 : Exec tape (.prim (.wordBinary .add 0 0 5)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.wordBinary .add 0 0 5 s5r0 s5r5 (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s7 := s6.writeWord 0 (BitVec.ofNat w (q + 2))
  have e7 : Exec tape (.prim (.wordBinary .add 0 0 5)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordBinary .add 0 0 5 (a := BitVec.ofNat w (q + 1)) (b := BitVec.ofNat w 1) (by simp [s6])
      (by simp [s6, Store.writeWord, s5r5])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, Nat.add_assoc])
  obtain ⟨s8, e8, m8, f8⟩ := storeRankArcControl_exec (σ := s7) (slot := W + 1) (value := BitVec.ofNat w (q + 2)) (tape := tape)
    (cursor := cursor) 0 7 (by decide) slotFits (by simp [s7])
  have keep6 : s8.reg 6 = σ.reg 6 := by
    rw [f8 6 (by decide), show s7.reg 6 = s5.reg 6 by simp [s7, s6, Store.writeWord],
      f5 6 (by decide) (by decide), f4 6 (by decide), show s3.reg 6 = s2.reg 6 by simp [s3, Store.writeWord],
      f2 6 (by decide) (by decide)]
    simp [s1, Store.writeWord]
  have s8r5 : s8.reg 5 = some (.word (BitVec.ofNat w 1)) := by
    rw [f8 5 (by decide)]; simp [s7, s6, Store.writeWord, s5r5]
  let s9 := s8.writeWord 6 (BitVec.ofNat w n)
  have e9 : Exec tape (.prim (.wordBinary .sub 6 6 5)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.wordBinary .sub 6 6 5 (a := BitVec.ofNat w (n + 1)) (b := BitVec.ofNat w 1)
      (by rw [keep6]; exact count) s8r5
      (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega)]; simp)
  refine ⟨s9, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 e9))))))), by simp [s9], ?_⟩
  funext addr
  simp only [s9, Store.writeWord_memory, m8, s7, s6, m5, m4, s3, m2, s1]

public structure CoalesceLayout where
  work : ℕ
  inEnds : ℕ
  inCenters : ℕ
  outEnds : ℕ
  outCenters : ℕ
  len : ℕ
  cap : ℕ

@[expose] public def CoalesceLayout.writes (L : CoalesceLayout) : Set ℕ :=
  Ico L.work (L.work + 4) ∪ Ico L.outEnds (L.outEnds + L.cap) ∪
    Ico L.outCenters (L.outCenters + 2 * L.cap)

public structure CoalesceSpace (w : ℕ) (L : CoalesceLayout) : Prop where
  inputAbove : L.work + 4 ≤ L.inEnds
  inputOrdered : L.inEnds + L.len ≤ L.inCenters
  outputAbove : L.inCenters + 2 * L.len ≤ L.outEnds
  outputOrdered : L.outEnds + L.cap ≤ L.outCenters
  fits : L.outCenters + 2 * L.cap < 2 ^ w

public theorem coalesceArcEndsFrom_length_pos {A : Type*} [DecidableEq A] :
    ∀ (pending : ℝ × A) (rest : List (ℝ × A)), 1 ≤ (coalesceArcEndsFrom pending rest).length
  | _, [] => by simp [coalesceArcEndsFrom]
  | pending, next :: rest => by
    have ih := coalesceArcEndsFrom_length_pos next rest
    simp only [coalesceArcEndsFrom]
    split
    · exact ih
    · simp

public structure CoalesceReady {w : ℕ} (L : CoalesceLayout) (total : List (ℝ × (ℝ × ℝ))) (k : ℕ)
    (pending : ℝ × (ℝ × ℝ)) (rest emitted : List (ℝ × (ℝ × ℝ))) (σ : Store w) : Prop where
  input : ArcRecordWords σ.memory (L.inEnds + k) (L.inCenters + 2 * k) (pending :: rest)
  inBound : k + 1 + rest.length ≤ L.len
  endPtr : σ.memory (BitVec.ofNat w L.work) = some (.word (BitVec.ofNat w (L.inEnds + k)))
  centerPtr : σ.memory (BitVec.ofNat w (L.work + 1)) =
    some (.word (BitVec.ofNat w (L.inCenters + 2 * k)))
  outEndPtr : σ.memory (BitVec.ofNat w (L.work + 2)) =
    some (.word (BitVec.ofNat w (L.outEnds + emitted.length)))
  outCenterPtr : σ.memory (BitVec.ofNat w (L.work + 3)) =
    some (.word (BitVec.ofNat w (L.outCenters + 2 * emitted.length)))
  output : ArcRecordWords σ.memory L.outEnds L.outCenters emitted
  room : total.length ≤ L.cap
  owed : emitted ++ coalesceArcEndsFrom pending rest = total
  count : σ.reg 6 = some (.word (BitVec.ofNat w rest.length))

public theorem coalesceEmit_append {w : ℕ} {L : CoalesceLayout} {p : ℕ} {stop a b : ℝ}
    {emitted : List (ℝ × (ℝ × ℝ))} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : CoalesceSpace w L) (room : emitted.length + 1 ≤ L.cap)
    (endPtr : σ.memory (BitVec.ofNat w L.work) = some (.word (BitVec.ofNat w p)))
    (stopCell : σ.memory (BitVec.ofNat w p) = some (.real stop))
    (outEnd : σ.memory (BitVec.ofNat w (L.work + 2)) =
      some (.word (BitVec.ofNat w (L.outEnds + emitted.length))))
    (outCenter : σ.memory (BitVec.ofNat w (L.work + 3)) =
      some (.word (BitVec.ofNat w (L.outCenters + 2 * emitted.length))))
    (words : ArcRecordWords σ.memory L.outEnds L.outCenters emitted)
    (r3 : σ.reg 3 = some (.real a)) (r4 : σ.reg 4 = some (.real b)) :
    ∃ out : Store w, Exec tape (coalesceEmit L.work) σ cursor 18 (.normal out cursor) ∧
      out.reg 6 = σ.reg 6 ∧
      (∀ s, s < 2 ^ w → s ≠ L.work + 2 → s ≠ L.work + 3 → s ≠ L.outEnds + emitted.length →
        s ≠ L.outCenters + 2 * emitted.length → s ≠ L.outCenters + 2 * emitted.length + 1 →
        out.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s)) ∧
      out.memory (BitVec.ofNat w (L.work + 2)) =
        some (.word (BitVec.ofNat w (L.outEnds + (emitted ++ [(stop, a, b)]).length))) ∧
      out.memory (BitVec.ofNat w (L.work + 3)) =
        some (.word (BitVec.ofNat w (L.outCenters + 2 * (emitted ++ [(stop, a, b)]).length))) ∧
      ArcRecordWords out.memory L.outEnds L.outCenters (emitted ++ [(stop, a, b)]) := by
  obtain ⟨wA, iO, oA, oO, fits⟩ := space
  obtain ⟨out, run, r6, mem⟩ := coalesceEmit_exec (σ := σ) (tape := tape) (cursor := cursor)
    (W := L.work) (e := L.outEnds + emitted.length) (c := L.outCenters + 2 * emitted.length)
    (by omega) (by omega) (by omega) endPtr stopCell outEnd outCenter r3 r4
  have keep : ∀ s, s < 2 ^ w → s ≠ L.work + 2 → s ≠ L.work + 3 → s ≠ L.outEnds + emitted.length →
      s ≠ L.outCenters + 2 * emitted.length → s ≠ L.outCenters + 2 * emitted.length + 1 →
      out.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    intro s sF h2 h3 h4 h5 h6
    simp only [mem]
    rw [ite_eq_right (ofNat_ne sF (by omega) h3), ite_eq_right (ofNat_ne sF (by omega) h2),
      ite_eq_right (ofNat_ne sF (by omega) h6), ite_eq_right (ofNat_ne sF (by omega) h5),
      ite_eq_right (ofNat_ne sF (by omega) h4)]
  have len : (emitted ++ [(stop, a, b)]).length = emitted.length + 1 := by simp
  refine ⟨out, run, r6, keep, ?_, ?_, ?_⟩
  · simp only [mem]
    rw [ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)), ite_true, len, Nat.add_assoc]
  · simp only [mem]
    rw [ite_true, len]
    congr 3
  · refine arcRecordWords_append (ArcRecordWords.congr (fun s hs ↦ ?_) words) ?_
    · rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact keep s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · refine ⟨?_, ?_, ?_, trivial⟩
      · simp only [mem]
        rw [ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)),
          ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)),
          ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)),
          ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)), ite_true]
      · simp only [mem]
        rw [ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)),
          ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)),
          ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)), ite_true]
      · simp only [mem]
        rw [ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)),
          ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)), ite_true]

@[expose] public def coalesceBody (W : ℕ) : Stmt :=
  .seq (coalesceLoadCenters W)
    (.seq coalesceFlag (.seq (.ite 1 (coalesceEmit W) (.prim (.wordConst 5 1))) (coalesceAdvance W)))

set_option maxHeartbeats 2000000 in

public theorem coalesceBody_step {w : ℕ} {L : CoalesceLayout} {total : List (ℝ × (ℝ × ℝ))} {k : ℕ}
    {pending next : ℝ × (ℝ × ℝ)} {rest emitted : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (space : CoalesceSpace w L)
    (ready : CoalesceReady L total k pending (next :: rest) emitted σ) :
    ∃ (kk : ℕ) (out : Store w), Exec tape (coalesceBody L.work) σ cursor kk (.normal out cursor) ∧
      kk ≤ 46 ∧
      CoalesceReady L total (k + 1) next rest
        (if pending.2 = next.2 then emitted else emitted ++ [pending]) out ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory := by
  have sp := space
  obtain ⟨wA, iO, oA, oO, fits⟩ := space
  rcases pending with ⟨stop, a, b⟩
  rcases next with ⟨stop', a', b'⟩
  have bound := ready.inBound
  simp only [List.length_cons] at bound
  have roomH : emitted.length + 1 ≤ L.cap := by
    have total := congrArg List.length ready.owed
    have pos := coalesceArcEndsFrom_length_pos (stop, a, b) ((stop', a', b') :: rest)
    rw [List.length_append] at total
    have := ready.room
    omega
  obtain ⟨hStop, hA, hB, tailWords⟩ := ready.input.head
  obtain ⟨_, hA', hB', _⟩ := tailWords.head
  obtain ⟨s1, e1, s1r1, s1r2, s1r3, s1r4, s1r6, m1⟩ :=
    coalesceLoadCenters_exec (σ := σ) (tape := tape) (cursor := cursor) (W := L.work)
      (q := L.inCenters + 2 * k) (by omega) ready.centerPtr hA hB hA'
      (by rw [show L.inCenters + 2 * k + 3 = L.inCenters + 2 * k + 2 + 1 by omega]; exact hB')
  obtain ⟨s2, e2, s2r1, f2, m2⟩ :=
    coalesceFlag_exec (σ := s1) (tape := tape) (cursor := cursor) s1r1 s1r2 s1r3 s1r4
  have mem2 : s2.memory = σ.memory := m2.trans m1
  have s2r6 : s2.reg 6 = σ.reg 6 := by rw [f2 6 (by decide) (by decide), s1r6]
  let emitted' := if (stop, a, b).2 = (stop', a', b').2 then emitted else emitted ++ [(stop, a, b)]
  have lenE : emitted'.length ≤ emitted.length + 1 := by
    simp only [emitted']
    split <;> simp
  have branch : ∃ (k3 : ℕ) (s3 : Store w),
      Exec tape (.ite 1 (coalesceEmit L.work) (.prim (.wordConst 5 1))) s2 cursor k3 (.normal s3 cursor) ∧
      k3 ≤ 20 ∧ s3.reg 6 = σ.reg 6 ∧
      (∀ s, s < 2 ^ w → s ≠ L.work + 2 → s ≠ L.work + 3 → s ≠ L.outEnds + emitted.length →
        s ≠ L.outCenters + 2 * emitted.length → s ≠ L.outCenters + 2 * emitted.length + 1 →
        s3.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s)) ∧
      s3.memory (BitVec.ofNat w (L.work + 2)) =
        some (.word (BitVec.ofNat w (L.outEnds + emitted'.length))) ∧
      s3.memory (BitVec.ofNat w (L.work + 3)) =
        some (.word (BitVec.ofNat w (L.outCenters + 2 * emitted'.length))) ∧
      ArcRecordWords s3.memory L.outEnds L.outCenters emitted' := by
    by_cases same : (a, b) = (a', b')
    · have eqs : a = a' ∧ b = b' := Prod.ext_iff.mp same
      have e' : emitted' = emitted := ite_eq_left same
      rw [e']
      have test : s2.reg 1 = some (.word 1) := by rw [s2r1]; simp [comparisonWord, eqs]
      let s3 := s2.writeWord 5 (BitVec.ofNat w 1)
      have skip : Exec tape (.prim (.wordConst 5 1)) s2 cursor 1 (.normal s3 cursor) :=
        Exec.wordConst 5 (by omega)
      have mem3 : s3.memory = σ.memory := by simp [s3, mem2]
      refine ⟨1 + 1, s3, Exec.iteNonzero (x := coalesceEmit L.work) test (bv_one_ne_zero (by omega)) skip,
        by omega, by simp [s3, Store.writeWord, s2r6], fun s _ _ _ _ _ _ ↦ by rw [mem3], ?_, ?_, ?_⟩
      · rw [mem3]; exact ready.outEndPtr
      · rw [mem3]; exact ready.outCenterPtr
      · rw [mem3]; exact ready.output
    · have neq : ¬ (a = a' ∧ b = b') := fun h ↦ same (Prod.ext h.1 h.2)
      have e' : emitted' = emitted ++ [(stop, a, b)] := ite_eq_right same
      rw [e']
      have test : s2.reg 1 = some (.word 0) := by rw [s2r1]; simp [comparisonWord, neq]
      obtain ⟨s3, emit, s3r6, keep, p3e, p3c, words⟩ := coalesceEmit_append (σ := s2) (tape := tape)
        (cursor := cursor) (p := L.inEnds + k) (stop := stop) (a := a) (b := b) (emitted := emitted) sp (by omega)
        (by rw [mem2]; exact ready.endPtr) (by rw [mem2]; exact hStop)
        (by rw [mem2]; exact ready.outEndPtr) (by rw [mem2]; exact ready.outCenterPtr)
        (by rw [mem2]; exact ready.output)
        (by rw [f2 3 (by decide) (by decide)]; exact s1r3) (by rw [f2 4 (by decide) (by decide)]; exact s1r4)
      refine ⟨18 + 2, s3, Exec.iteZeroNormal (y := .prim (.wordConst 5 1)) test emit, le_refl _,
        by rw [s3r6, s2r6], fun s sF h2 h3 h4 h5 h6 ↦ by rw [keep s sF h2 h3 h4 h5 h6, mem2], p3e, p3c, words⟩
  obtain ⟨k3, s3, e3, c3, s3r6, keep3, p3e, p3c, words3⟩ := branch
  have lenE' : (if (stop, a, b).2 = (stop', a', b').2 then emitted else emitted ++ [(stop, a, b)]).length ≤
      emitted.length + 1 := lenE
  obtain ⟨s4, e4, s4r6, m4⟩ := coalesceAdvance_exec (σ := s3) (tape := tape) (cursor := cursor)
    (W := L.work) (p := L.inEnds + k) (q := L.inCenters + 2 * k) (n := rest.length)
    (by omega)
    (by rw [keep3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact ready.endPtr)
    (by rw [keep3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact ready.centerPtr)
    (by rw [s3r6]; exact ready.count)
  have keep43 : ∀ s, s < 2 ^ w → s ≠ L.work → s ≠ L.work + 1 →
      s4.memory (BitVec.ofNat w s) = s3.memory (BitVec.ofNat w s) := by
    intro s sF h0 h1
    simp only [m4]
    rw [ite_eq_right (ofNat_ne sF (by omega) h1), ite_eq_right (ofNat_ne sF (by omega) h0)]
  have keep4 : ∀ s, s < 2 ^ w → s ≠ L.work → s ≠ L.work + 1 → s ≠ L.work + 2 → s ≠ L.work + 3 →
      s ≠ L.outEnds + emitted.length → s ≠ L.outCenters + 2 * emitted.length →
      s ≠ L.outCenters + 2 * emitted.length + 1 →
      s4.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    intro s sF h0 h1 h2 h3 h4 h5 h6
    rw [keep43 s sF h0 h1]
    exact keep3 s sF h2 h3 h4 h5 h6
  refine ⟨_, s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), by omega,
    ⟨?_, by omega, ?_, ?_, ?_, ?_, ?_, ready.room, ?_, s4r6⟩, ?_⟩
  · rw [show L.inEnds + (k + 1) = L.inEnds + k + 1 by omega,
      show L.inCenters + 2 * (k + 1) = L.inCenters + 2 * k + 2 by omega]
    refine ArcRecordWords.congr (fun s hs ↦ ?_) tailWords
    simp only [List.length_cons] at hs
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact keep4 s (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · simp only [m4]
    rw [ite_eq_right (ofNat_ne (by omega) (by omega) (by omega)), ite_true,
      show L.inEnds + (k + 1) = L.inEnds + k + 1 by omega]
  · simp only [m4]
    rw [ite_true, show L.inCenters + 2 * (k + 1) = L.inCenters + 2 * k + 2 by omega]
  · rw [keep43 _ (by omega) (by omega) (by omega)]; exact p3e
  · rw [keep43 _ (by omega) (by omega) (by omega)]; exact p3c
  · refine ArcRecordWords.congr (fun s hs ↦ ?_) words3
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep43 s (by omega) (by omega) (by omega)
  · have owed := ready.owed
    simp only [coalesceArcEndsFrom] at owed
    simp only [emitted']
    split
    · rename_i h
      simpa [h] using owed
    · rename_i h
      simpa [h] using owed
  · intro s sF clean
    simp only [CoalesceLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le,
      not_lt] at clean
    exact keep4 s sF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

public theorem coalesceLoop_exec {w : ℕ} {L : CoalesceLayout} {total : List (ℝ × (ℝ × ℝ))}
    {tape : BitTape} {cursor : ℕ} (space : CoalesceSpace w L) :
    ∀ (rest : List (ℝ × (ℝ × ℝ))) (k : ℕ) (pending : ℝ × (ℝ × ℝ)) (emitted : List (ℝ × (ℝ × ℝ)))
      (σ : Store w), CoalesceReady L total k pending rest emitted σ →
      ∃ (kk : ℕ) (out : Store w) (k' : ℕ) (last : ℝ × (ℝ × ℝ)) (emitted' : List (ℝ × (ℝ × ℝ))),
        Exec tape (.loop 6 (coalesceBody L.work)) σ cursor kk (.normal out cursor) ∧
        kk ≤ 48 * rest.length + 1 ∧ CoalesceReady L total k' last [] emitted' out ∧
        RankArcMemoryPreserved L.writes σ.memory out.memory
  | [], k, pending, emitted, σ, ready =>
    ⟨1, σ, k, pending, emitted, Exec.loopExit (by simpa using ready.count), by simp, ready,
      RankArcMemoryPreserved.refl _ _⟩
  | next :: rest, k, pending, emitted, σ, ready => by
    have bound := ready.inBound
    have fits := space.fits
    have o1 := space.inputAbove
    have o2 := space.inputOrdered
    have o3 := space.outputAbove
    have o4 := space.outputOrdered
    simp only [List.length_cons] at bound
    obtain ⟨k1, mid, body, cost1, ready', kept⟩ := coalesceBody_step (tape := tape) (cursor := cursor) space ready
    obtain ⟨k2, out, k', last, emitted', loop, cost2, final, kept2⟩ :=
      coalesceLoop_exec space rest (k + 1) next _ mid ready'
    have nonzero : BitVec.ofNat w (rest.length + 1) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show rest.length + 1 < 2 ^ w by omega)] at this
    refine ⟨k1 + 2 + k2, out, k', last, emitted',
      Exec.loopNormal (v := BitVec.ofNat w (rest.length + 1)) ready.count nonzero body loop, ?_, final,
      fun s sF clean ↦ (kept2 s sF clean).trans (kept s sF clean)⟩
    simp only [List.length_cons]
    omega

@[expose] public def coalesceFinal (W : ℕ) : Stmt :=
  .seq (loadRankArcControl 5 7 (W + 1))
  (.seq (.prim (.load .real 3 5))
  (.seq (.prim (.wordConst 0 1))
  (.seq (.prim (.wordBinary .add 5 5 0))
  (.seq (.prim (.load .real 4 5)) (coalesceEmit W)))))

public theorem coalesceFinal_exec {w : ℕ} {L : CoalesceLayout} {total : List (ℝ × (ℝ × ℝ))} {k : ℕ}
    {last : ℝ × (ℝ × ℝ)} {emitted : List (ℝ × (ℝ × ℝ))} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (space : CoalesceSpace w L) (ready : CoalesceReady L total k last [] emitted σ) :
    ∃ out : Store w, Exec tape (coalesceFinal L.work) σ cursor 24 (.normal out cursor) ∧
      ArcRecordWords out.memory L.outEnds L.outCenters total ∧
      out.memory (BitVec.ofNat w (L.work + 2)) =
        some (.word (BitVec.ofNat w (L.outEnds + total.length))) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory := by
  have sp := space
  obtain ⟨wA, iO, oA, oO, fits⟩ := space
  rcases last with ⟨stop, a, b⟩
  have bound := ready.inBound
  simp only [List.length_nil] at bound
  obtain ⟨hStop, hA, hB, _⟩ := ready.input.head
  have done : total = emitted ++ [(stop, a, b)] := by
    rw [← ready.owed]
    rfl
  subst done
  have roomH : emitted.length + 1 ≤ L.cap := by simpa using ready.room
  obtain ⟨s1, e1, s1r5, m1, f1⟩ := loadRankArcControl_exec (σ := σ) (slot := L.work + 1)
    (tape := tape) (cursor := cursor) 5 7 (by omega) ready.centerPtr
  let s2 := s1.writeRegisterValue 3 (.real a)
  have e2 : Exec tape (.prim (.load .real 3 5)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 3 5 s1r5 (by rw [m1]; exact hA)
  let s3 := s2.writeWord 0 (BitVec.ofNat w 1)
  have e3 : Exec tape (.prim (.wordConst 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 0 (by omega)
  let s4 := s3.writeWord 5 (BitVec.ofNat w (L.inCenters + 2 * k + 1))
  have e4 : Exec tape (.prim (.wordBinary .add 5 5 0)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 5 5 0 (a := BitVec.ofNat w (L.inCenters + 2 * k)) (b := BitVec.ofNat w 1)
      (by simp [s3, s2, Store.writeWord, Store.writeRegisterValue, s1r5]) (by simp [s3])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s5 := s4.writeRegisterValue 4 (.real b)
  have e5 : Exec tape (.prim (.load .real 4 5)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.loadRealValue 4 5 (addr := BitVec.ofNat w (L.inCenters + 2 * k + 1)) (by simp [s4]) (by simpa [s4, s3, s2, m1] using hB)
  have m5 : s5.memory = σ.memory := by simp [s5, s4, s3, s2, m1]
  obtain ⟨out, emit, _, keep, ptr, _, words⟩ := coalesceEmit_append (σ := s5) (tape := tape)
    (cursor := cursor) (p := L.inEnds + k) (stop := stop) (a := a) (b := b) (emitted := emitted) sp (by omega)
    (by rw [m5]; exact ready.endPtr) (by rw [m5]; exact hStop) (by rw [m5]; exact ready.outEndPtr)
    (by rw [m5]; exact ready.outCenterPtr) (by rw [m5]; exact ready.output)
    (by simp [s5, s4, s3, s2, Store.writeRegisterValue, Store.writeWord])
    (by simp [s5])
  refine ⟨out, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 emit)))), words, ptr, ?_⟩
  intro s sF clean
  simp only [CoalesceLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le,
    not_lt] at clean
  rw [keep s sF (by omega) (by omega) (by omega) (by omega) (by omega), m5]

@[expose] public def coalesceArcEndsProgram (W : ℕ) : Stmt :=
  .seq (.loop 6 (coalesceBody W)) (coalesceFinal W)

public theorem coalesceArcEndsProgram_steps {w : ℕ} {L : CoalesceLayout}
    {first : ℝ × (ℝ × ℝ)} {rest : List (ℝ × (ℝ × ℝ))} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : CoalesceSpace w L) (inFit : rest.length + 1 ≤ L.len)
    (room : (coalesceArcEnds (first :: rest)).length ≤ L.cap)
    (input : ArcRecordWords σ.memory L.inEnds L.inCenters (first :: rest))
    (endPtr : σ.memory (BitVec.ofNat w L.work) = some (.word (BitVec.ofNat w L.inEnds)))
    (centerPtr : σ.memory (BitVec.ofNat w (L.work + 1)) = some (.word (BitVec.ofNat w L.inCenters)))
    (outEndPtr : σ.memory (BitVec.ofNat w (L.work + 2)) = some (.word (BitVec.ofNat w L.outEnds)))
    (outCenterPtr : σ.memory (BitVec.ofNat w (L.work + 3)) =
      some (.word (BitVec.ofNat w L.outCenters)))
    (count : σ.reg 6 = some (.word (BitVec.ofNat w rest.length))) :
    let result := coalesceArcEnds (first :: rest)
    let program := coalesceArcEndsProgram L.work
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      ArcRecordWords out.memory L.outEnds L.outCenters result ∧
      out.memory (BitVec.ofNat w (L.work + 2)) =
        some (.word (BitVec.ofNat w (L.outEnds + result.length))) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory ∧
      k ≤ 48 * rest.length + 25 := by
  intro result program
  have ready : CoalesceReady L result 0 first rest [] σ :=
    ⟨by simpa using input, by omega, by simpa using endPtr, by simpa using centerPtr,
      by simpa using outEndPtr, by simpa using outCenterPtr, trivial, room,
      by simp [result, coalesceArcEnds], count⟩
  obtain ⟨k1, mid, k', last, emitted', loop, cost, ready', kept⟩ :=
    coalesceLoop_exec (tape := tape) (cursor := cursor) space rest 0 first [] σ ready
  obtain ⟨out, final, words, ptr, kept2⟩ := coalesceFinal_exec (tape := tape) (cursor := cursor) space ready'
  have run : Exec tape program σ cursor (k1 + 24) (.normal out cursor) := Exec.seqNormal loop final
  refine ⟨k1 + 24, out, run, ?_, words, ptr, fun s sF clean ↦ (kept2 s sF clean).trans (kept s sF clean),
    by omega⟩
  simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram

#print axioms coalesceLoadCenters_exec
#print axioms coalesceFlag_exec
#print axioms coalesceEmit_exec
#print axioms coalesceAdvance_exec
#print axioms coalesceEmit_append
#print axioms coalesceBody_step
#print axioms coalesceLoop_exec
#print axioms coalesceFinal_exec
#print axioms coalesceArcEndsProgram_steps

end BaselineAudit
