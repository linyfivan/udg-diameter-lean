module

public import Query74TargetAudit
public import Cache74BuildAudit

namespace BaselineAudit
open UDG.Ram Set

macro "pj_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "pj_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

@[expose] public def proj74StoreReal (src ptrSlot off : ℕ) : Stmt :=
  .seq (loadRealReg 0 src)
  (.seq (loadRankArcControl 1 7 ptrSlot)
  (.seq (.prim (.wordConst 2 off)) (.seq (.prim (.wordBinary .add 1 1 2)) (.prim (.store 1 0)))))

public theorem proj74StoreReal_spec {w src ptrSlot off p : ℕ} {x : ℝ} {m : Mem w}
    (cell : m (BitVec.ofNat w src) = some (.real x))
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (srcFits : src < 2 ^ w := by omega) (ptrFits : ptrSlot < 2 ^ w := by omega)
    (offFits : off < 2 ^ w := by omega) :
    MemSpec (proj74StoreReal src ptrSlot off) m (Writes 7 (cellUpdate m (p + off) (.real x))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRealReg_exec (σ := σ) (slot := src) (tape := tape)
    (cursor := cursor) 0 srcFits cell
  obtain ⟨s2, e2, r1, m2, o2⟩ := loadRankArcControl_exec (σ := s1) (slot := ptrSlot)
    (tape := tape) (cursor := cursor) 1 7 ptrFits (by rw [m1]; exact ptr)
  let s3 := s2.writeWord 2 (BitVec.ofNat w off)
  have e3 : Exec tape (.prim (.wordConst 2 off)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 2 offFits
  let s4 := s3.writeWord 1 (BitVec.ofNat w (p + off))
  have e4 : Exec tape (.prim (.wordBinary .add 1 1 2)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 1 1 2 (a := BitVec.ofNat w p) (b := BitVec.ofNat w off)
      (by simp [s3, Store.writeWord, r1]) (by simp [s3])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e5 := Exec.storeRealValue (σ := s4) (tape := tape) (cursor := cursor) 1 0
    (pointer := BitVec.ofNat w (p + off)) (value := x) (by simp [s4])
    (by simp [s4, s3, Store.writeWord]; rw [o2 0 (by decide) (by decide)]; exact r0)
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5))), ?_⟩
  funext a
  simp [Store.writeRealCell, cellUpdate, s4, s3, m2, m1]

@[expose] public def proj74RealOp (op : RealBinaryOp) (dst a b : ℕ) : Stmt :=
  .seq (loadRealReg 0 a) (.seq (loadRealReg 1 b)
    (.seq (.prim (.realBinary op 2 0 1)) (storeRealReg 2 dst)))

public theorem proj74RealOp_spec {w dst a b : ℕ} {op : RealBinaryOp} {x y z : ℝ} {m : Mem w}
    (aCell : m (BitVec.ofNat w a) = some (.real x)) (bCell : m (BitVec.ofNat w b) = some (.real y))
    (eval : evalRealBinary op (.real x : Value w) (.real y) = some (.real z))
    (aFits : a < 2 ^ w := by omega) (bFits : b < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (proj74RealOp op dst a b) m (Writes 7 (cellUpdate m dst (.real z))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r10, m1, -⟩ := loadRealReg_exec (σ := σ) (slot := a) (tape := tape)
    (cursor := cursor) 0 aFits aCell
  obtain ⟨s2, e2, r21, m2, o2⟩ := loadRealReg_exec (σ := s1) (slot := b) (tape := tape)
    (cursor := cursor) 1 bFits (by rw [m1]; exact bCell)
  have r20 : s2.reg 0 = some (.real x) := by rw [o2 0 (by decide) (by decide)]; exact r10
  have e3 := Exec.realBinaryValue (tape := tape) (cursor := cursor) op 2 0 1 r20 r21 eval
  obtain ⟨s4, e4, m4, -⟩ := storeRealReg_exec (σ := s2.writeRegisterValue 2 (.real z)) (x := z)
    (tape := tape) (cursor := cursor) 2 (by decide) dstFits (by simp [Store.writeRegisterValue])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  simp [Store.writeRegisterValue, m2, m1]

@[expose] public def proj74RealUnary (op : RealUnaryOp) (dst a : ℕ) : Stmt :=
  .seq (loadRealReg 0 a) (.seq (.prim (.realUnary op 1 0)) (storeRealReg 1 dst))

public theorem proj74RealUnary_spec {w dst a : ℕ} {op : RealUnaryOp} {x z : ℝ} {m : Mem w}
    (aCell : m (BitVec.ofNat w a) = some (.real x))
    (eval : evalRealUnary op (.real x : Value w) = some (.real z))
    (aFits : a < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (proj74RealUnary op dst a) m (Writes 5 (cellUpdate m dst (.real z))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r10, m1, -⟩ := loadRealReg_exec (σ := σ) (slot := a) (tape := tape)
    (cursor := cursor) 0 aFits aCell
  have e2 := Exec.realUnaryValue (tape := tape) (cursor := cursor) op 1 0 r10 eval
  obtain ⟨s3, e3, m3, -⟩ := storeRealReg_exec (σ := s1.writeRegisterValue 1 (.real z)) (x := z)
    (tape := tape) (cursor := cursor) 1 (by decide) dstFits (by simp [Store.writeRegisterValue])
  refine ⟨s3, Exec.seqNormal e1 (Exec.seqNormal e2 e3), ?_⟩
  rw [m3]
  simp [Store.writeRegisterValue, m1]

@[expose] public def proj74RealConst (dst : ℕ) (q : ℚ) : Stmt :=
  .seq (.prim (.realConst 0 q)) (storeRealReg 0 dst)

public theorem proj74RealConst_spec {w dst : ℕ} {q : ℚ} {m : Mem w}
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (proj74RealConst dst q) m (Writes 3 (cellUpdate m dst (.real (q : ℝ)))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  have e1 := Exec.realConstant (σ := σ) (tape := tape) (cursor := cursor) 0 q
  obtain ⟨s2, e2, m2, -⟩ := storeRealReg_exec (σ := σ.writeRegisterValue 0 (.real (q : ℝ))) (x := (q : ℝ))
    (tape := tape) (cursor := cursor) 0 (by decide) dstFits (by simp [Store.writeRegisterValue])
  refine ⟨s2, Exec.seqNormal e1 e2, ?_⟩
  rw [m2]
  simp [Store.writeRegisterValue]

@[expose] public def proj74Project (xS yS iS jS rS : ℕ) : Stmt :=
  .seq (loadRealReg 0 xS) (.seq (loadRealReg 1 yS) (.seq (loadRealReg 2 iS)
  (.seq (loadRealReg 3 jS) (.seq projectCellOffset (.seq (storeRealReg 4 xS)
  (.seq (storeRealReg 5 yS) (storeRealReg 6 rS)))))))

public theorem proj74Project_spec {w : ℕ} {m : Mem w} {p : ℝ × ℝ} {i j : ℤ}
    {xS yS iS jS rS : ℕ}
    (xCell : m (BitVec.ofNat w xS) = some (.real p.1))
    (yCell : m (BitVec.ofNat w yS) = some (.real p.2))
    (iCell : m (BitVec.ofNat w iS) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w jS) = some (.real (j : ℝ)))
    (xFits : xS < 2 ^ w := by omega) (yFits : yS < 2 ^ w := by omega)
    (iFits : iS < 2 ^ w := by omega) (jFits : jS < 2 ^ w := by omega)
    (rFits : rS < 2 ^ w := by omega) :
    MemSpec (proj74Project xS yS iS jS rS) m (Writes 23
      (cellUpdate (cellUpdate (cellUpdate m xS (.real (cellTransverse i j p))) yS
        (.real (cellForward i j p))) rS (.real ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s0, e0, r0, m0, o0⟩ := loadRealReg_exec (slot := xS) (tape := tape) (cursor := cursor)
    0 xFits xCell
  obtain ⟨s1, e1, r1, m1, o1⟩ := loadRealReg_exec (σ := s0) (slot := yS) (tape := tape)
    (cursor := cursor) 1 yFits (by rw [m0]; exact yCell)
  obtain ⟨s2, e2, r2, m2, o2⟩ := loadRealReg_exec (σ := s1) (slot := iS) (tape := tape)
    (cursor := cursor) 2 iFits (by rw [m1, m0]; exact iCell)
  obtain ⟨s3, e3, r3, m3, o3⟩ := loadRealReg_exec (σ := s2) (slot := jS) (tape := tape)
    (cursor := cursor) 3 jFits (by rw [m2, m1, m0]; exact jCell)
  have q0 : s3.reg 0 = some (.real p.1) := by
    rw [o3 0 (by decide) (by decide), o2 0 (by decide) (by decide), o1 0 (by decide) (by decide)]
    exact r0
  have q1 : s3.reg 1 = some (.real p.2) := by
    rw [o3 1 (by decide) (by decide), o2 1 (by decide) (by decide)]
    exact r1
  have q2 : s3.reg 2 = some (.real (i : ℝ)) := by
    rw [o3 2 (by decide) (by decide)]
    exact r2
  obtain ⟨s4, e4, -, r44, r45, r46, -, -, -, -, m4⟩ :=
    projectCellOffset_steps (σ := s3) (tape := tape) (cursor := cursor) (p := p) q0 q1 q2 r3
  obtain ⟨s5, e5, m5, o5⟩ := storeRealReg_exec (σ := s4) (tape := tape) (cursor := cursor) 4
    (by decide) xFits r44
  obtain ⟨s6, e6, m6, o6⟩ := storeRealReg_exec (σ := s5) (tape := tape) (cursor := cursor) 5
    (by decide) yFits (by rw [o5 5 (by decide)]; exact r45)
  obtain ⟨s7, e7, m7, -⟩ := storeRealReg_exec (σ := s6) (tape := tape) (cursor := cursor) 6
    (by decide) rFits (by rw [o6 6 (by decide), o5 6 (by decide)]; exact r46)
  refine ⟨s7, Exec.seqNormal e0 (Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3
    (Exec.seqNormal e4 (Exec.seqNormal e5 (Exec.seqNormal e6 e7)))))), ?_⟩
  rw [m7, m6, m5, m4, m3, m2, m1, m0]

@[expose] public def proj74Center {A : Type*} (i j : ℤ) (center : A → ℝ × ℝ) (a : A) : ℝ × ℝ :=
  (cellTransverse i j (center a), cellForward i j (center a))

@[expose] public def proj74Body (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 5))
  (.seq (storeWordDeref (C + 5) (C + 2) 0)
  (.seq (derefWordCell (C + 1) 1 (C + 5))
  (.seq (storeWordDeref (C + 5) (C + 2) 1)
  (.seq (derefRealCell (C + 1) 2 (C + 6))
  (.seq (derefRealCell (C + 1) 3 (C + 7))
  (.seq (proj74Project (C + 6) (C + 7) (C + 3) (C + 4) (C + 8))
  (.seq (proj74StoreReal (C + 6) (C + 2) 2)
  (.seq (proj74StoreReal (C + 7) (C + 2) 3)
  (.seq (addConstCell (C + 1) (C + 1) 4)
  (.seq (addConstCell (C + 2) (C + 2) 4) (subConstCell C C 1)))))))))))

@[expose] public def proj74Loop (C : ℕ) : Stmt := whileCell C (proj74Body C)

private theorem proj74Body_spec {w C c p q a b : ℕ} {z : ℝ × ℝ} {i j : ℤ} {m : Mem w}
    (ctrlP : C + 9 ≤ p) (ctrlQ : C + 9 ≤ q) (order : q ≤ p ∨ p + 4 ≤ q)
    (pFit : p + 4 < 2 ^ w) (qFit : q + 4 < 2 ^ w)
    (c0 : Holds m C (c + 1)) (c1 : Holds m (C + 1) p) (c2 : Holds m (C + 2) q)
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)))
    (c4 : m (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ)))
    (r0 : Holds m p a) (r1 : Holds m (p + 1) b)
    (r2 : m (BitVec.ofNat w (p + 2)) = some (.real z.1))
    (r3 : m (BitVec.ofNat w (p + 3)) = some (.real z.2)) :
    MemSpec (proj74Body C) m fun k m' ↦
      Holds m' C c ∧ Holds m' (C + 1) (p + 4) ∧ Holds m' (C + 2) (q + 4) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ)) ∧
      Holds m' q a ∧ Holds m' (q + 1) b ∧
      m' (BitVec.ofNat w (q + 2)) = some (.real (cellTransverse i j z)) ∧
      m' (BitVec.ofNat w (q + 3)) = some (.real (cellForward i j z)) ∧
      Keeps (C + 9) q (q + 4) m m' ∧ Same 0 C m m' ∧ k = 97 := by
  unfold proj74Body
  mstep derefWordCell_spec (p := p) (v := BitVec.ofNat w a) c1 (by cell_read)
  mstep storeWordDeref_spec (p := q) (v := BitVec.ofNat w a) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := p) (v := BitVec.ofNat w b) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := q) (v := BitVec.ofNat w b) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := p) (x := z.1) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := p) (x := z.2) (by cell_read) (by cell_read)
  mstep proj74Project_spec (p := z) (i := i) (j := j) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read)
  mstep proj74StoreReal_spec (p := q) (x := cellTransverse i j z) (by cell_read) (by cell_read)
  mstep proj74StoreReal_spec (p := q) (x := cellForward i j z) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := p) (by cell_read)
  mstep addConstCell_spec (a := q) (by cell_read)
  mlast subConstCell_spec (a := c + 1) (by cell_read)
  refine ⟨by hold_read [Nat.add_sub_cancel], by hold_read, by hold_read, by cell_read,
    by cell_read, by hold_read, by hold_read, by cell_read, by cell_read, ?_, ?_, rfl⟩
  · pj_keeps
  · pj_same

public theorem proj74Loop_spec {w C N src dst : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {i j : ℤ} {m : Mem w}
    (len : xs.length = N) (ctrlS : C + 9 ≤ src) (ctrlD : C + 9 ≤ dst)
    (order : dst ≤ src ∨ src + 4 * N ≤ dst)
    (srcFit : src + 4 * N < 2 ^ w) (dstFit : dst + 4 * N < 2 ^ w)
    (recs : CacheRecordWords m start stop center src xs)
    (c0 : Holds m C N) (c1 : Holds m (C + 1) src) (c2 : Holds m (C + 2) dst)
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)))
    (c4 : m (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ))) :
    MemSpec (proj74Loop C) m fun k m' ↦
      CacheRecordWords m' start stop (proj74Center i j center) dst xs ∧
      Keeps (C + 9) dst (dst + 4 * N) m m' ∧ Same 0 C m m' ∧ k ≤ 101 * N + 3 := by
  have get := recs.get
  unfold proj74Loop
  refine MemSpec.mono (MemSpec.countdown_const (c := 97)
    (fun r m' ↦ r ≤ N ∧ Holds m' C r ∧ Holds m' (C + 1) (src + 4 * (N - r)) ∧
      Holds m' (C + 2) (dst + 4 * (N - r)) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.real (i : ℝ)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.real (j : ℝ)) ∧
      (∀ t (h : t < xs.length), t < N - r →
        Holds m' (dst + 4 * t) (start xs[t]) ∧ Holds m' (dst + 4 * t + 1) (stop xs[t]) ∧
        m' (BitVec.ofNat w (dst + 4 * t + 2)) =
          some (.real (cellTransverse i j (center xs[t]))) ∧
        m' (BitVec.ofNat w (dst + 4 * t + 3)) =
          some (.real (cellForward i j (center xs[t])))) ∧
      (∀ t (h : t < xs.length), N - r ≤ t →
        Holds m' (src + 4 * t) (start xs[t]) ∧ Holds m' (src + 4 * t + 1) (stop xs[t]) ∧
        m' (BitVec.ofNat w (src + 4 * t + 2)) = some (.real (center xs[t]).1) ∧
        m' (BitVec.ofNat w (src + 4 * t + 3)) = some (.real (center xs[t]).2)) ∧
      Keeps (C + 9) dst (dst + 4 * N) m m' ∧ Same 0 C m m')
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro r m' ⟨hr, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro r m₁ ⟨hr, hc, hp, hq, hi, hj, done, todo, keep, same⟩
    generalize hd : N - (r + 1) = d at hp hq done todo
    have hdN : d < xs.length := by omega
    obtain ⟨t0, t1, t2, t3⟩ := todo d hdN le_rfl
    refine MemSpec.mono (proj74Body_spec (c := r) (p := src + 4 * d) (q := dst + 4 * d)
      (a := start xs[d]) (b := stop xs[d]) (z := center xs[d]) (by omega) (by omega)
      (by omega) (by omega) (by omega) hc hp hq hi hj t0 t1 t2 t3) ?_
    rintro k m₂ ⟨d0, d1, d2, d3, d4, e0, e1, e2, e3, keep2, same2, cost⟩
    have Nr : N - r = d + 1 := by omega
    refine ⟨⟨by omega, d0, ?_, ?_, d3, d4, ?_, ?_, ?_, same.trans same2⟩, by omega⟩
    · rw [Nr, show src + 4 * (d + 1) = src + 4 * d + 4 by ring]; exact d1
    · rw [Nr, show dst + 4 * (d + 1) = dst + 4 * d + 4 by ring]; exact d2
    · intro t h ht
      rw [Nr] at ht
      by_cases e : t = d
      · subst e
        exact ⟨e0, e1, e2, e3⟩
      · obtain ⟨a0, a1, a2, a3⟩ := done t h (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a0
        · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a1
        · rw [keep2.read (by omega) (by omega) (by omega)]; exact a2
        · rw [keep2.read (by omega) (by omega) (by omega)]; exact a3
    · intro t h ht
      rw [Nr] at ht
      obtain ⟨a0, a1, a2, a3⟩ := todo t h (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a0
      · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a1
      · rw [keep2.read (by omega) (by omega) (by omega)]; exact a2
      · rw [keep2.read (by omega) (by omega) (by omega)]; exact a3
    · exact keep.trans (keep2.mono le_rfl (by omega) (by omega))
  · refine ⟨le_rfl, c0, by hold_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero],
      by hold_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero], c3, c4,
      fun t h ht ↦ by omega, fun t h _ ↦ get t h, Keeps.refl _ _ _ _, Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, -, -, done, -, keep, same⟩, cost⟩
    refine ⟨CacheRecordWords.of_get fun t h ↦ ?_, keep, same, by omega⟩
    obtain ⟨a0, a1, a2, a3⟩ := done t h (by omega)
    exact ⟨a0, a1, a2, a3⟩

@[expose] public def proj74Cell (xS yS : ℕ) : Stmt :=
  .seq (loadRealReg 0 xS) (.seq (loadRealReg 1 yS) (.seq computeHalfUnitCell
    (.seq (storeRealReg 3 xS) (storeRealReg 4 yS))))

public theorem proj74Cell_spec {w xS yS : ℕ} {m : Mem w} {p : ℝ × ℝ}
    (xCell : m (BitVec.ofNat w xS) = some (.real p.1))
    (yCell : m (BitVec.ofNat w yS) = some (.real p.2))
    (xFits : xS < 2 ^ w := by omega) (yFits : yS < 2 ^ w := by omega) :
    MemSpec (proj74Cell xS yS) m (Writes 13
      (cellUpdate (cellUpdate m xS (.real ((halfUnitCell p).1 : ℝ))) yS
        (.real ((halfUnitCell p).2 : ℝ)))) := by
  refine MemSpec.of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s0, e0, r0, m0, -⟩ := loadRealReg_exec (slot := xS) (tape := tape) (cursor := cursor)
    0 xFits xCell
  obtain ⟨s1, e1, r1, m1, o1⟩ := loadRealReg_exec (σ := s0) (slot := yS) (tape := tape)
    (cursor := cursor) 1 yFits (by rw [m0]; exact yCell)
  have q0 : s1.reg 0 = some (.real p.1) := by rw [o1 0 (by decide) (by decide)]; exact r0
  obtain ⟨s2, e2, -, r23, r24, -, -, m2⟩ :=
    computeHalfUnitCell_steps (σ := s1) (tape := tape) (cursor := cursor) (p := p) q0 r1
  obtain ⟨s3, e3, m3, o3⟩ := storeRealReg_exec (σ := s2) (tape := tape) (cursor := cursor) 3
    (by decide) xFits r23
  obtain ⟨s4, e4, m4, -⟩ := storeRealReg_exec (σ := s3) (tape := tape) (cursor := cursor) 4
    (by decide) yFits (by rw [o3 4 (by decide)]; exact r24)
  refine ⟨s4, Exec.seqNormal e0 (Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4))), ?_⟩
  rw [m4, m3, m2, m1, m0]

@[expose] public def proj74Slab : Stmt :=
  .seq (bumpCell 136 225 160 2)
  (.seq (derefRealCell 136 1 140)
  (.seq (derefRealCell 136 2 141)
  (.seq (proj74Cell 140 141)
  (.seq (proj74RealConst 139 (1 / 2))
  (.seq (proj74RealOp .mul 140 140 139)
  (.seq (proj74RealOp .mul 141 141 139)
  (.seq (proj74RealConst 139 (1 / 4))
  (.seq (proj74RealOp .add 140 140 139)
  (.seq (proj74RealOp .add 141 141 139)
  (.seq (proj74Project 140 141 161 162 133)
  (.seq (proj74RealOp .mul 142 161 161)
  (.seq (proj74RealUnary .sqrt 142 142)
  (.seq (proj74RealOp .mul 143 162 162)
  (.seq (proj74RealUnary .sqrt 143 143)
  (.seq (proj74RealOp .add 142 142 143)
  (.seq (proj74RealOp .mul 142 142 139)
  (.seq (proj74RealOp .sub 132 140 142) (proj74RealOp .add 134 140 142))))))))))))))))))

public theorem proj74Slab_spec {w sv inB : ℕ} {m : Mem w} {p : ℝ × ℝ} {i j : ℤ}
    (fits : 256 < 2 ^ w) (inLow : 256 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (sCell : Holds m 160 sv) (inCell : Holds m 225 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ))) :
    MemSpec proj74Slab m fun k m' ↦
      m' (BitVec.ofNat w 132) = some (.real (cellTransverseSlab i j (halfUnitCell p)).1) ∧
      m' (BitVec.ofNat w 133) = some (.real ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) ∧
      m' (BitVec.ofNat w 134) = some (.real (cellTransverseSlab i j (halfUnitCell p)).2) ∧
      Same 0 132 m m' ∧ Keeps 144 0 0 m m' ∧ k = 145 := by
  obtain ⟨cx, hcx⟩ : ∃ cx : ℝ, cx =
      ((halfUnitCell p).1 : ℝ) * ((1 / 2 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨cy, hcy⟩ : ∃ cy : ℝ, cy =
      ((halfUnitCell p).2 : ℝ) * ((1 / 2 : ℚ) : ℝ) + ((1 / 4 : ℚ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨wd, hwd⟩ : ∃ wd : ℝ, wd = (Real.sqrt ((i : ℝ) * (i : ℝ)) +
      Real.sqrt ((j : ℝ) * (j : ℝ))) * ((1 / 4 : ℚ) : ℝ) := ⟨_, rfl⟩
  have center : halfUnitCellCenter (halfUnitCell p) = (cx, cy) := by
    rw [hcx, hcy]
    simp only [halfUnitCellCenter, Prod.mk.injEq]
    refine ⟨by push_cast; ring, by push_cast; ring⟩
  have width : cellTransverseHalfWidth i j = wd := by
    rw [hwd, Real.sqrt_mul_self_eq_abs, Real.sqrt_mul_self_eq_abs]
    unfold cellTransverseHalfWidth
    push_cast
    ring
  have hl : (cellTransverseSlab i j (halfUnitCell p)).1 = cellTransverse i j (cx, cy) - wd := by
    simp only [cellTransverseSlab, center, width]
  have hr : (cellTransverseSlab i j (halfUnitCell p)).2 = cellTransverse i j (cx, cy) + wd := by
    simp only [cellTransverseSlab, center, width]
  rw [hl, hr]
  unfold proj74Slab
  mstep bumpCell_spec (mult := 2) inCell sCell
  mstep derefRealCell_spec (p := inB + 2 * sv) (x := p.1) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (p := inB + 2 * sv) (x := p.2) (by cell_read) (by cell_read)
  mstep proj74Cell_spec (p := p) (by cell_read) (by cell_read)
  mstep proj74RealConst_spec (dst := 139) (q := 1 / 2)
  mstep proj74RealOp_spec (op := .mul) (x := ((halfUnitCell p).1 : ℝ))
    (y := ((1 / 2 : ℚ) : ℝ)) (z := ((halfUnitCell p).1 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealOp_spec (op := .mul) (x := ((halfUnitCell p).2 : ℝ))
    (y := ((1 / 2 : ℚ) : ℝ)) (z := ((halfUnitCell p).2 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealConst_spec (dst := 139) (q := 1 / 4)
  mstep proj74RealOp_spec (op := .add) (x := ((halfUnitCell p).1 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (y := ((1 / 4 : ℚ) : ℝ)) (z := cx) (by cell_read) (by cell_read) (by rw [hcx]; rfl)
  mstep proj74RealOp_spec (op := .add) (x := ((halfUnitCell p).2 : ℝ) * ((1 / 2 : ℚ) : ℝ))
    (y := ((1 / 4 : ℚ) : ℝ)) (z := cy) (by cell_read) (by cell_read) (by rw [hcy]; rfl)
  mstep proj74Project_spec (p := (cx, cy)) (i := i) (j := j) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)
  mstep proj74RealOp_spec (op := .mul) (x := (i : ℝ)) (y := (i : ℝ)) (z := (i : ℝ) * (i : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealUnary_spec (op := .sqrt) (x := (i : ℝ) * (i : ℝ))
    (z := Real.sqrt ((i : ℝ) * (i : ℝ))) (by cell_read)
    (by simp [evalRealUnary, mul_self_nonneg])
  mstep proj74RealOp_spec (op := .mul) (x := (j : ℝ)) (y := (j : ℝ)) (z := (j : ℝ) * (j : ℝ))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealUnary_spec (op := .sqrt) (x := (j : ℝ) * (j : ℝ))
    (z := Real.sqrt ((j : ℝ) * (j : ℝ))) (by cell_read)
    (by simp [evalRealUnary, mul_self_nonneg])
  mstep proj74RealOp_spec (op := .add) (x := Real.sqrt ((i : ℝ) * (i : ℝ)))
    (y := Real.sqrt ((j : ℝ) * (j : ℝ)))
    (z := Real.sqrt ((i : ℝ) * (i : ℝ)) + Real.sqrt ((j : ℝ) * (j : ℝ)))
    (by cell_read) (by cell_read) rfl
  mstep proj74RealOp_spec (op := .mul)
    (x := Real.sqrt ((i : ℝ) * (i : ℝ)) + Real.sqrt ((j : ℝ) * (j : ℝ)))
    (y := ((1 / 4 : ℚ) : ℝ)) (z := wd) (by cell_read) (by cell_read) (by rw [hwd]; rfl)
  mstep proj74RealOp_spec (op := .sub) (x := cellTransverse i j (cx, cy)) (y := wd)
    (z := cellTransverse i j (cx, cy) - wd) (by cell_read) (by cell_read) rfl
  mlast proj74RealOp_spec (op := .add) (x := cellTransverse i j (cx, cy)) (y := wd)
    (z := cellTransverse i j (cx, cy) + wd) (by cell_read) (by cell_read) rfl
  refine ⟨by cell_read, by cell_read, by cell_read, ?_, ?_, rfl⟩
  · pj_same
  · pj_keeps

@[expose] public def query74Project : Stmt :=
  .seq proj74Slab
  (.seq (copyWordCell 153 136)
  (.seq (copyWordCell 155 137)
  (.seq (copyWordCell 152 138)
  (.seq (copyRealCell 161 139)
  (.seq (copyRealCell 162 140) (proj74Loop 136))))))

public theorem query74Project_spec {w N sv inB src dst : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {p : ℝ × ℝ} {i j : ℤ} {m : Mem w}
    (len : xs.length = N) (fits : 256 < 2 ^ w) (srcLow : 256 ≤ src) (dstLow : 256 ≤ dst)
    (order : dst ≤ src ∨ src + 4 * N ≤ dst)
    (srcFit : src + 4 * N < 2 ^ w) (dstFit : dst + 4 * N < 2 ^ w)
    (inLow : 256 ≤ inB) (inFit : inB + 2 * sv + 2 < 2 ^ w)
    (recs : CacheRecordWords m start stop center src xs)
    (c152 : Holds m 152 dst) (c153 : Holds m 153 N) (c155 : Holds m 155 src)
    (sCell : Holds m 160 sv) (inCell : Holds m 225 inB)
    (xCell : m (BitVec.ofNat w (inB + 2 * sv + 1)) = some (.real p.1))
    (yCell : m (BitVec.ofNat w (inB + 2 * sv + 2)) = some (.real p.2))
    (iCell : m (BitVec.ofNat w 161) = some (.real (i : ℝ)))
    (jCell : m (BitVec.ofNat w 162) = some (.real (j : ℝ))) :
    MemSpec query74Project m fun k m' ↦
      CacheRecordWords m' start stop (proj74Center i j center) dst xs ∧
      m' (BitVec.ofNat w 132) = some (.real (cellTransverseSlab i j (halfUnitCell p)).1) ∧
      m' (BitVec.ofNat w 133) = some (.real ((i : ℝ) ^ 2 + (j : ℝ) ^ 2)) ∧
      m' (BitVec.ofNat w 134) = some (.real (cellTransverseSlab i j (halfUnitCell p)).2) ∧
      Keeps 145 dst (dst + 4 * N) m m' ∧ Same 0 132 m m' ∧ k ≤ 101 * N + 168 := by
  unfold query74Project
  refine MemSpec.bind (proj74Slab_spec fits inLow inFit sCell inCell xCell yCell iCell jCell) ?_
  rintro k₁ m₁ ⟨l1, r1, h1, same1, keep1, rfl⟩
  have rd (a : ℕ) (ha : 144 ≤ a) (fa : a < 2 ^ w) :
      m₁ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := keep1.read fa ha (Or.inr (Nat.zero_le a))
  have recs₁ : CacheRecordWords m₁ start stop center src xs :=
    CacheRecordWords.of_same (fun a fa la ua ↦ rd a (by omega) fa) (by omega) recs
  have c153' : Holds m₁ 153 N := by rw [Holds, rd 153 (by omega) (by omega)]; exact c153
  have c155' : Holds m₁ 155 src := by rw [Holds, rd 155 (by omega) (by omega)]; exact c155
  have c152' : Holds m₁ 152 dst := by rw [Holds, rd 152 (by omega) (by omega)]; exact c152
  have i' : m₁ (BitVec.ofNat w 161) = some (.real (i : ℝ)) := by
    rw [rd 161 (by omega) (by omega)]; exact iCell
  have j' : m₁ (BitVec.ofNat w 162) = some (.real (j : ℝ)) := by
    rw [rd 162 (by omega) (by omega)]; exact jCell
  mstep copyWordCell_spec c153'
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyRealCell_spec (by cell_read)
  mstep copyRealCell_spec (by cell_read)
  have recs₂ := CacheRecordWords.of_same (m' := cellUpdate (cellUpdate (cellUpdate (cellUpdate
    (cellUpdate m₁ 136 (.word (BitVec.ofNat w N))) 137 (.word (BitVec.ofNat w src))) 138
      (.word (BitVec.ofNat w dst))) 139 (.real (i : ℝ))) 140 (.real (j : ℝ)))
    (fun a fa la ua ↦ by cell_read) (by omega) recs₁
  refine MemSpec.mono (proj74Loop_spec (C := 136) (i := i) (j := j) len (by omega) (by omega)
    order srcFit dstFit recs₂ (by hold_read) (by hold_read) (by hold_read) (by cell_read)
    (by cell_read)) ?_
  rintro k m' ⟨out, keep, same, cost⟩
  refine ⟨out, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [same.read (by omega) (by omega) (by omega)]; cell_read
  · rw [same.read (by omega) (by omega) (by omega)]; cell_read
  · rw [same.read (by omega) (by omega) (by omega)]; cell_read
  · intro a fa ca wa
    rw [keep.read fa ca wa]
    have := cacheBuild74_widen keep1 a fa (by omega) wa
    rw [← this]
    cell_read
  · intro a fa la ua
    rw [same.read fa (by omega) (by omega)]
    rw [← same1 a fa la ua]
    cell_read

public theorem query74Project_source {w N src dst : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {m m' : Mem w} (len : xs.length = N)
    (srcLow : 145 ≤ src) (above : src + 4 * N ≤ dst) (srcFit : src + 4 * N ≤ 2 ^ w)
    (keep : Keeps 145 dst (dst + 4 * N) m m')
    (recs : CacheRecordWords m start stop center src xs) :
    CacheRecordWords m' start stop center src xs :=
  CacheRecordWords.of_same (fun a fa la ua ↦ keep.read fa (by omega) (Or.inl (by omega)))
    (by omega) recs

public theorem query74Project_low_frame {w dst N : ℕ} {m m' : Mem w} (dstLow : 256 ≤ dst)
    (keep : Keeps 145 dst (dst + 4 * N) m m') : Same 160 256 m m' :=
  keep.same (by omega) (Or.inl dstLow)

public theorem CacheRecordWords.finRange {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {base : ℕ}
    (h : CacheRecordWords m start stop center base xs) :
    CacheRecordWords m (fun t : Fin xs.length ↦ start xs[t]) (fun t ↦ stop xs[t])
      (fun t ↦ center xs[t]) base (List.finRange xs.length) := by
  have g := h.get
  refine CacheRecordWords.of_get fun t ht ↦ ?_
  have ht' : t < xs.length := by simpa using ht
  simpa using g t ht'

public theorem query74ProjectBuild_spec {n : ℕ} {m : Mem (wordWidth 96 n)}
    {ctx : Section74Context n} {L : StaticData74 n} {s : Fin n} {o : ℕ} {g' : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {D src dst : ℕ}
    (st : Static74 m ctx L) (h12 : o ≠ 12)
    (nbr : L.groupNeighbour ctx.point (L.grpOf s) o = (g' : ℕ) + 1) (Dpos : 0 < D)
    (proper : ∀ r ∈ L.groupRecords74 g' row, recStart74 r < recStop74 r ∧ recStop74 r ≤ D)
    (count : 2 * (L.groupRecords74 g' row).length ≤ n ^ 2 + 3 * n)
    (srcLow : cstackBase ≤ src) (dstLow : cstackBase ≤ dst)
    (order : dst ≤ src ∨ src + 4 * (L.groupRecords74 g' row).length ≤ dst)
    (srcFit : src + 4 * (L.groupRecords74 g' row).length < 2 ^ wordWidth 96 n)
    (dstBelow : dst + 4 * (L.groupRecords74 g' row).length ≤ regionBase n .build + seg n / 8)
    (records : CacheRecordWords m
      (rankCutIndex (target74Cuts (L.groupRecords74 g' row) D) ∘ recStart74)
      (rankCutIndex (target74Cuts (L.groupRecords74 g' row) D) ∘ recStop74)
      (recCenter74 ctx.point) src (L.groupRecords74 g' row))
    (c152 : Holds m 152 dst) (c153 : Holds m 153 (L.groupRecords74 g' row).length)
    (c154 : Holds m 154 (target74Len (L.groupRecords74 g' row) D)) (c155 : Holds m 155 src)
    (sCell : Holds m 160 s)
    (iCell : m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real ((offsetI74 o : ℤ) : ℝ)))
    (jCell : m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real ((offsetJ74 o : ℤ) : ℝ))) :
    MemSpec (.seq query74Project cacheBuild74) m fun k m' ↦
      (∀ mutable : Set ℕ,
        Disjoint mutable (Ico (regionBase n .cache) (regionBase n .cache + cacheCells n)) →
        RankArcPackedTreeMemory mutable m' (regionBase n .cache)
          (target74Cache ctx.point (L.groupRecords74 g' row) D o (ctx.point s))) ∧
      (∀ a, a < 2 ^ wordWidth 96 n → 160 ≤ a →
        (a < dst ∨ dst + 4 * (L.groupRecords74 g' row).length ≤ a) →
        (a < regionBase n .build + seg n / 8 ∨ segBase n 27 ≤ a) →
        m' (BitVec.ofNat _ a) = m (BitVec.ofNat _ a)) ∧
      Same 160 256 m m' ∧
      k ≤ 101 * (L.groupRecords74 g' row).length + 168 +
        cacheBuild74Cost 300 (target74Start (L.groupRecords74 g' row) D)
          (target74Stop (L.groupRecords74 g' row) D)
          (target74Center ctx.point (L.groupRecords74 g' row) o) (target74Radius o)
          (target74Slab o (ctx.point s)).1 (target74Slab o (ctx.point s)).2
          (target74Len (L.groupRecords74 g' row) D)
          (List.finRange (L.groupRecords74 g' row).length) := by
  set xs := L.groupRecords74 g' row with hxs
  have fitW := segments_fit n
  have lowSeg := low_le_seg n
  have hB : regionBase n .build = 24 * seg n := rfl
  have hI : regionBase n .input = 1 * seg n := rfl
  have h27 : segBase n 27 = 27 * seg n := rfl
  have cs : cstackBase = 256 := rfl
  have hs := s.isLt
  have dirs := st.dirs.dir
  have c225 : Holds m 225 (regionBase n .input) := dirs.2.2.2.2 .input
  have xC : m (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 1)) =
      some (.real (ctx.point s).1) := by
    have h0 := st.input.coords (2 * (s : ℕ)) (by omega)
    rw [inputCoord_two_mul] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 1 = regionBase n .input + 1 + 2 * (s : ℕ) by
      ring]
    exact h0
  have yC : m (BitVec.ofNat _ (regionBase n .input + 2 * (s : ℕ) + 2)) =
      some (.real (ctx.point s).2) := by
    have h0 := st.input.coords (2 * (s : ℕ) + 1) (by omega)
    rw [inputCoord_two_mul_add_one] at h0
    rw [show regionBase n .input + 2 * (s : ℕ) + 2 =
      regionBase n .input + 1 + (2 * (s : ℕ) + 1) by ring]
    exact h0
  have domain : ∀ r ∈ xs, recStart74 r ≤ D ∧ recStop74 r ≤ D :=
    fun r hr ↦ ⟨(proper r hr).1.le.trans (proper r hr).2, (proper r hr).2⟩
  refine MemSpec.bind (query74Project_spec (p := ctx.point s) (i := offsetI74 o)
    (j := offsetJ74 o) (sv := s) rfl (by omega) (by omega) (by omega) order srcFit
    (by omega) (by omega) (by omega) records c152 c153 c155 sCell c225 xC yC iCell jCell) ?_
  rintro k₁ m₁ ⟨recs₁, l1, r1, h1, keep1, same1, cost1⟩
  have rd (a : ℕ) (ha : 145 ≤ a) (fa : a < 2 ^ wordWidth 96 n) (wa : a < dst) :
      m₁ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) := keep1.read fa ha (Or.inl wa)
  have ld : low74Dir = 192 := rfl
  have sameDir : Same low74Dir cstackBase m m₁ := by
    intro a fa la ua
    exact rd a (by omega) fa (by omega)
  have dir₁ : Dir74 m₁ n ctx.Δ := Dir74.of_same dirs sameDir (by omega)
  have recsF := recs₁.finRange
  have proper' : ∀ t : Fin xs.length, target74Start xs D t < target74Stop xs D t ∧
      target74Stop xs D t ≤ target74Len xs D := fun t ↦
    ⟨denseCuts74_proper (List.getElem_mem t.isLt) (proper _ (List.getElem_mem t.isLt)).1,
      (denseCuts74_endpoint_le domain (List.getElem_mem t.isLt)).2⟩
  have full : ∀ t : Fin xs.length, ∀ a ∈ Icc (target74Slab o (ctx.point s)).1
      (target74Slab o (ctx.point s)).2,
      0 ≤ target74Radius o - (a - (target74Center ctx.point xs o t).1) ^ 2 :=
    fun t a ha ↦ st.valid.target74_full h12 nbr row t a ha
  have positive : (target74Slab o (ctx.point s)).1 < (target74Slab o (ctx.point s)).2 :=
    cellTransverseSlab_positive _ (offset74_distinct h12)
  have lenFit : target74Len xs D ≤ 2 * xs.length + 1 := denseCuts74_len_le domain
  have lenPos : 0 < target74Len xs D := denseCuts74_len_pos Dpos
  refine MemSpec.mono (cacheBuild74_spec (Δ := ctx.Δ) (recBase := dst) count lenPos lenFit
    proper' positive full dir₁ dstLow dstBelow
    (by rw [rd 152 (by omega) (by omega) (by omega)]; exact c152)
    (by rw [rd 153 (by omega) (by omega) (by omega)]; exact c153)
    (by rw [rd 154 (by omega) (by omega) (by omega)]; exact c154)
    l1 r1 h1 recsF) ?_
  rintro k₂ m' ⟨cache, keep2, same2, cost2⟩
  refine ⟨cache, ?_, ?_, by omega⟩
  · intro a fa la wa wb
    rw [keep2.read fa la wb]
    exact keep1.read fa (by omega) wa
  · exact (query74Project_low_frame (by unfold cstackBase at dstLow; omega) keep1).trans same2

#print axioms proj74Cell_spec
#print axioms proj74Slab_spec
#print axioms query74Project_spec
#print axioms query74Project_source
#print axioms query74Project_low_frame
#print axioms CacheRecordWords.finRange
#print axioms query74ProjectBuild_spec

#print axioms proj74StoreReal_spec
#print axioms proj74RealOp_spec
#print axioms proj74RealUnary_spec
#print axioms proj74RealConst_spec
#print axioms proj74Project_spec
#print axioms proj74Loop_spec

end BaselineAudit
