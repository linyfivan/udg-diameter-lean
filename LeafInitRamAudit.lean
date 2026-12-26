module

public import EnvelopeTreeRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def storeRealIndirect (src ptrSlot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 src))
    (.seq (.prim (.load .real 0 7)) (.seq (loadRankArcControl 1 7 ptrSlot) (.prim (.store 1 0))))

public theorem storeRealIndirect_exec {w src ptrSlot p : ℕ} {x : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (srcFits : src < 2 ^ w) (ptrFits : ptrSlot < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w src) = some (.real x))
    (ptr : σ.memory (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape (storeRealIndirect src ptrSlot) σ cursor 5 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory p (.real x) := by
  let s1 := σ.writeWord 7 (BitVec.ofNat w src)
  have e1 : Exec tape (.prim (.wordConst 7 src)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 7 srcFits
  let s2 := s1.writeRegisterValue 0 (.real x)
  have e2 : Exec tape (.prim (.load .real 0 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w src) (by simp [s1]) (by simpa [s1] using cell)
  obtain ⟨s3, e3, r1, m3, f3⟩ := loadRankArcControl_exec (σ := s2) (slot := ptrSlot) (tape := tape)
    (cursor := cursor) 1 7 ptrFits (by simpa [s2, s1] using ptr)
  have e4 := Exec.storeRealValue (σ := s3) (tape := tape) (cursor := cursor) 1 0 (value := x) r1
    (by rw [f3 0 (by decide) (by decide)]; simp [s2])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, m3, s2, s1]

@[expose] public def copyRealDeref (srcPtr off dstPtr : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 srcPtr)
  (.seq (.prim (.wordConst 2 off))
  (.seq (.prim (.wordBinary .add 1 1 2))
  (.seq (.prim (.load .real 0 1))
  (.seq (loadRankArcControl 1 7 dstPtr)
  (.seq (.prim (.wordConst 2 off))
  (.seq (.prim (.wordBinary .add 1 1 2)) (.prim (.store 1 0))))))))

public theorem copyRealDeref_exec {w srcPtr off dstPtr p q : ℕ} {x : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (srcFits : srcPtr < 2 ^ w) (offFits : off < 2 ^ w)
    (dstFits : dstPtr < 2 ^ w)
    (src : σ.memory (BitVec.ofNat w srcPtr) = some (.word (BitVec.ofNat w p)))
    (dst : σ.memory (BitVec.ofNat w dstPtr) = some (.word (BitVec.ofNat w q)))
    (cell : σ.memory (BitVec.ofNat w (p + off)) = some (.real x)) :
    ∃ out : Store w, Exec tape (copyRealDeref srcPtr off dstPtr) σ cursor 10 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory (q + off) (.real x) := by
  obtain ⟨s1, e1, r1, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := srcPtr) (tape := tape)
    (cursor := cursor) 1 7 srcFits src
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
  obtain ⟨s5, e5, r1', m5, f5⟩ := loadRankArcControl_exec (σ := s4) (slot := dstPtr) (tape := tape)
    (cursor := cursor) 1 7 dstFits (by simpa [s4, s3, s2, m1] using dst)
  let s6 := s5.writeWord 2 (BitVec.ofNat w off)
  have e6 : Exec tape (.prim (.wordConst 2 off)) s5 cursor 1 (.normal s6 cursor) := Exec.wordConst 2 offFits
  let s7 := s6.writeWord 1 (BitVec.ofNat w (q + off))
  have e7 : Exec tape (.prim (.wordBinary .add 1 1 2)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordBinary .add 1 1 2 (a := BitVec.ofNat w q) (b := BitVec.ofNat w off)
      (by simp [s6, Store.writeWord, r1']) (by simp [s6]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e8 := Exec.storeRealValue (σ := s7) (tape := tape) (cursor := cursor) 1 0 (value := x)
    (pointer := BitVec.ofNat w (q + off))
    (by simp [s7]) (by simp [s7, s6, Store.writeWord]; rw [f5 0 (by decide) (by decide)]; simp [s4])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 e8)))))), ?_⟩
  funext i
  simp [Store.writeRealCell, cellUpdate, s7, s6, m5, s4, s3, s2, m1]

@[expose] public def storeConstIndirect (k ptrSlot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 k)) (.seq (loadRankArcControl 1 7 ptrSlot) (.prim (.store 1 0)))

public theorem storeConstIndirect_exec {w k ptrSlot p : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (kFits : k < 2 ^ w) (ptrFits : ptrSlot < 2 ^ w)
    (ptr : σ.memory (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape (storeConstIndirect k ptrSlot) σ cursor 4 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory p (.word (BitVec.ofNat w k)) := by
  let s1 := σ.writeWord 0 (BitVec.ofNat w k)
  have e1 : Exec tape (.prim (.wordConst 0 k)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 0 kFits
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := ptrSlot) (tape := tape)
    (cursor := cursor) 1 7 ptrFits (by simpa [s1] using ptr)
  have e3 := Exec.storeWord (σ := s2) (tape := tape) (cursor := cursor) (v := BitVec.ofNat w k) 1 0 r1
    (by rw [f2 0 (by decide) (by decide)]; simp [s1])
  refine ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 e3), ?_⟩
  funext i
  simp [Store.writeCellWord, cellUpdate, m2, s1]

public structure LeafCells {w : ℕ} (memory : BitVec w → Option (Value w)) (T src step E C L count : ℕ)
    (hi : ℝ) : Prop where
  src : memory (BitVec.ofNat w T) = some (.word (BitVec.ofNat w src))
  step : memory (BitVec.ofNat w (T + 1)) = some (.word (BitVec.ofNat w step))
  ends : memory (BitVec.ofNat w (T + 2)) = some (.word (BitVec.ofNat w E))
  centers : memory (BitVec.ofNat w (T + 3)) = some (.word (BitVec.ofNat w C))
  lens : memory (BitVec.ofNat w (T + 4)) = some (.word (BitVec.ofNat w L))
  count : memory (BitVec.ofNat w (T + 5)) = some (.word (BitVec.ofNat w count))
  hi : memory (BitVec.ofNat w (T + 6)) = some (.real hi)

@[expose] public def leafBody (T : ℕ) : Stmt :=
  .seq (storeRealIndirect (T + 6) (T + 2))
  (.seq (copyRealDeref T 0 (T + 3))
  (.seq (copyRealDeref T 1 (T + 3))
  (.seq (storeConstIndirect 1 (T + 4))
  (.seq (bumpCell T T (T + 1) 1)
  (.seq (addConstCell (T + 2) (T + 2) 1)
  (.seq (addConstCell (T + 3) (T + 3) 2)
  (.seq (addConstCell (T + 4) (T + 4) 1)
  (.seq (subConstCell (T + 5) (T + 5) 1) (loadRankArcControl 6 7 (T + 5))))))))))

set_option maxHeartbeats 2000000 in
public theorem leafBody_exec {w T src step E C L k : ℕ} {a b hi : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (srcAbove : C + 1 < src) (srcFits : src + 1 < 2 ^ w)
    (lensAbove : T + 7 ≤ L) (endsAbove : L < E) (centersAbove : E < C)
    (fits : C + 1 < 2 ^ w) (stepFits : step < 2 ^ w)
    (cells : LeafCells σ.memory T src step E C L (k + 1) hi)
    (aCell : σ.memory (BitVec.ofNat w src) = some (.real a))
    (bCell : σ.memory (BitVec.ofNat w (src + 1)) = some (.real b)) :
    ∃ out : Store w, Exec tape (leafBody T) σ cursor 63 (.normal out cursor) ∧
      LeafCells out.memory T (src + step) step (E + 1) (C + 2) (L + 1) k hi ∧
      out.memory (BitVec.ofNat w E) = some (.real hi) ∧
      out.memory (BitVec.ofNat w C) = some (.real a) ∧
      out.memory (BitVec.ofNat w (C + 1)) = some (.real b) ∧
      out.memory (BitVec.ofNat w L) = some (.word (BitVec.ofNat w 1)) ∧
      out.reg 6 = some (.word (BitVec.ofNat w k)) ∧
      ∀ x, x < 2 ^ w → (x < T ∨ (T + 6 ≤ x ∧ x ≠ E ∧ x ≠ C ∧ x ≠ C + 1 ∧ x ≠ L)) →
        out.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x) := by
  have twoFits : 2 < 2 ^ w := by omega
  obtain ⟨s1, e1, m1⟩ := storeRealIndirect_exec (σ := σ) (tape := tape) (cursor := cursor) (src := T + 6)
    (ptrSlot := T + 2) (p := E) (by omega) (by omega) cells.hi cells.ends
  obtain ⟨s2, e2, m2⟩ := copyRealDeref_exec (σ := s1) (tape := tape) (cursor := cursor) (srcPtr := T)
    (off := 0) (dstPtr := T + 3) (p := src) (q := C) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.src)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.centers)
    (by simp (disch := omega) only [Nat.add_zero, m1, cellUpdate_other]; exact aCell)
  obtain ⟨s3, e3, m3⟩ := copyRealDeref_exec (σ := s2) (tape := tape) (cursor := cursor) (srcPtr := T)
    (off := 1) (dstPtr := T + 3) (p := src) (q := C) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.src)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.centers)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact bCell)
  obtain ⟨s4, e4, m4⟩ := storeConstIndirect_exec (σ := s3) (tape := tape) (cursor := cursor) (k := 1)
    (ptrSlot := T + 4) (p := L) (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.lens)
  obtain ⟨s5, e5, m5⟩ := bumpCell_exec (σ := s4) (tape := tape) (cursor := cursor) (dst := T) (aSlot := T)
    (bSlot := T + 1) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.src)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.step)
  obtain ⟨s6, e6, m6⟩ := addConstCell_exec (σ := s5) (tape := tape) (cursor := cursor) (dst := T + 2)
    (aSlot := T + 2) (k := 1) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.ends)
  obtain ⟨s7, e7, m7⟩ := addConstCell_exec (σ := s6) (tape := tape) (cursor := cursor) (dst := T + 3)
    (aSlot := T + 3) (k := 2) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.centers)
  obtain ⟨s8, e8, m8⟩ := addConstCell_exec (σ := s7) (tape := tape) (cursor := cursor) (dst := T + 4)
    (aSlot := T + 4) (k := 1) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.lens)
  obtain ⟨s9, e9, m9⟩ := subConstCell_exec (σ := s8) (tape := tape) (cursor := cursor) (dst := T + 5)
    (aSlot := T + 5) (k := 1) (a := k + 1) (by omega) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.count)
  obtain ⟨s10, e10, r6, m10, _⟩ := loadRankArcControl_exec (σ := s9) (slot := T + 5)
    (value := BitVec.ofNat w k) (tape := tape) (cursor := cursor) 6 7 (by omega)
    (by simp (disch := omega) only [m9, cellUpdate_same, Nat.add_sub_cancel])
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 (Exec.seqNormal e9 e10))))))))
  refine ⟨s10, run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, r6, ?_⟩
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.step
  · simp (disch := omega) only [m10, m9, m8, m7, m6, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, cellUpdate_same, Nat.add_sub_cancel]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.hi
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [Nat.add_zero, m10, m9, m8, m7, m6, m5, m4, m3, m2, cellUpdate_other,
      cellUpdate_same] at *
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, cellUpdate_other, cellUpdate_same]
  · intro x xFits h
    simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]

@[expose] public def SrcCenters {w : ℕ} (memory : BitVec w → Option (Value w)) :
    ℕ → ℕ → List (ℝ × ℝ) → Prop
  | _, _, [] => True
  | src, step, p :: ps => memory (BitVec.ofNat w src) = some (.real p.1) ∧
      memory (BitVec.ofNat w (src + 1)) = some (.real p.2) ∧ SrcCenters memory (src + step) step ps

public theorem SrcCenters.congr {w bound : ℕ} {before after : BitVec w → Option (Value w)}
    (same : ∀ x, x < bound → after (BitVec.ofNat w x) = before (BitVec.ofNat w x)) :
    ∀ (ps : List (ℝ × ℝ)) (src step : ℕ), src + step * ps.length + 1 < bound →
      SrcCenters before src step ps → SrcCenters after src step ps
  | [], _, _, _, _ => trivial
  | p :: ps, src, step, h, ⟨a, b, rest⟩ => by
    have hm : step * (ps.length + 1) = step * ps.length + step := Nat.mul_succ _ _
    simp only [List.length_cons] at h
    exact ⟨(same src (by omega)).trans a, (same (src + 1) (by omega)).trans b,
      SrcCenters.congr same ps (src + step) step (by omega) rest⟩

public theorem SrcCenters.congr_above {w lo : ℕ} {before after : BitVec w → Option (Value w)}
    (same : ∀ x, x < 2 ^ w → lo ≤ x → after (BitVec.ofNat w x) = before (BitVec.ofNat w x)) :
    ∀ (ps : List (ℝ × ℝ)) (src step : ℕ), lo ≤ src → src + step * ps.length + 1 < 2 ^ w →
      SrcCenters before src step ps → SrcCenters after src step ps
  | [], _, _, _, _, _ => trivial
  | p :: ps, src, step, hlo, h, ⟨a, b, rest⟩ => by
    have hm : step * (ps.length + 1) = step * ps.length + step := Nat.mul_succ _ _
    simp only [List.length_cons] at h
    exact ⟨(same src (by omega) hlo).trans a, (same (src + 1) (by omega) (by omega)).trans b,
      SrcCenters.congr_above same ps (src + step) step (by omega) (by omega) rest⟩

public theorem SrcCenters.replicate {w src : ℕ} {memory : BitVec w → Option (Value w)} {p : ℝ × ℝ}
    (a : memory (BitVec.ofNat w src) = some (.real p.1))
    (b : memory (BitVec.ofNat w (src + 1)) = some (.real p.2)) :
    ∀ k, SrcCenters memory src 0 (List.replicate k p)
  | 0 => trivial
  | k + 1 => ⟨a, b, by simpa using SrcCenters.replicate a b k⟩

public theorem BlockArray.append {w : ℕ} {memory : BitVec w → Option (Value w)} (s : ℕ)
    (ys : List (List (ℝ × (ℝ × ℝ)))) :
    ∀ (xs : List (List (ℝ × (ℝ × ℝ)))) (E C L : ℕ), BlockArray memory E C L s xs →
      BlockArray memory (E + xs.length * s) (C + 2 * (xs.length * s)) (L + xs.length) s ys →
      BlockArray memory E C L s (xs ++ ys)
  | [], E, C, L, _, rest => by simpa using rest
  | x :: xs, E, C, L, ⟨words, len, more⟩, rest => by
    refine ⟨words, len, BlockArray.append s ys xs (E + s) (C + 2 * s) (L + 1) more ?_⟩
    have h1 : E + s + xs.length * s = E + (xs.length + 1) * s := by ring
    have h2 : C + 2 * s + 2 * (xs.length * s) = C + 2 * ((xs.length + 1) * s) := by ring
    have h3 : L + 1 + xs.length = L + (xs.length + 1) := by ring
    rw [h1, h2, h3]
    simpa using rest

set_option maxHeartbeats 2000000 in

public theorem leafLoop_exec {w T step : ℕ} {hi : ℝ} {tape : BitTape} {cursor : ℕ} (stepFits : step < 2 ^ w) :
    ∀ (ps : List (ℝ × ℝ)) (σ : Store w) (src E C L : ℕ),
      LeafCells σ.memory T src step E C L ps.length hi → SrcCenters σ.memory src step ps →
      C + 2 * ps.length ≤ src → src + step * ps.length + 1 < 2 ^ w → T + 9 ≤ L → L + ps.length ≤ E → E + ps.length ≤ C →
      C + 2 * ps.length + 1 < 2 ^ w → σ.reg 6 = some (.word (BitVec.ofNat w ps.length)) →
      ∃ (k : ℕ) (out : Store w), Exec tape (.loop 6 (leafBody T)) σ cursor k (.normal out cursor) ∧
        BlockArray out.memory E C L 1 (ps.map fun p ↦ [(hi, p)]) ∧
        LeafCells out.memory T (src + step * ps.length) step (E + ps.length) (C + 2 * ps.length)
          (L + ps.length) 0 hi ∧
        (∀ x, x < 2 ^ w → (x < T ∨ (T + 6 ≤ x ∧ x < L) ∨ (L + ps.length ≤ x ∧ x < E) ∨
            (E + ps.length ≤ x ∧ x < C) ∨ C + 2 * ps.length ≤ x) →
          out.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x)) ∧
        k ≤ 65 * ps.length + 1
  | [], σ, src, E, C, L, cells, _, _, _, _, _, _, _, r6 => by
    exact ⟨1, σ, Exec.loopExit (by simpa using r6), trivial, by simpa using cells, fun _ _ _ ↦ rfl,
      by simp⟩
  | p :: ps, σ, src, E, C, L, cells, ⟨a, b, rest⟩, hsrc, hsrcFits, hL, hE, hC, hfits, r6 => by
    simp only [List.length_cons] at hsrc hsrcFits hE hC hfits r6
    have hm : step * (ps.length + 1) = step * ps.length + step := Nat.mul_succ _ _
    obtain ⟨s1, e1, cells1, cE, cC, cC1, cL, s1r6, keep1⟩ :=
      leafBody_exec (σ := σ) (tape := tape) (cursor := cursor) (k := ps.length) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) stepFits cells a b
    have rest1 : SrcCenters s1.memory (src + step) step ps :=
      SrcCenters.congr_above (lo := C + 2) (fun x hx hlo ↦ keep1 x hx (Or.inr (by omega))) ps _ step
        (by omega) (by omega) rest
    obtain ⟨k2, out, run, blocks, cells2, keep2, cost⟩ :=
      leafLoop_exec stepFits ps s1 (src + step) (E + 1) (C + 2) (L + 1) cells1 rest1 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) s1r6
    have nonzero : BitVec.ofNat w (ps.length + 1) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show ps.length + 1 < 2 ^ w by omega)] at this
    have keepHere : ∀ x, x < 2 ^ w → (x = E ∨ x = C ∨ x = C + 1 ∨ x = L) →
        out.memory (BitVec.ofNat w x) = s1.memory (BitVec.ofNat w x) := by
      intro x xFits h
      exact keep2 x xFits (by omega)
    refine ⟨63 + 2 + k2, out, Exec.loopNormal (v := BitVec.ofNat w (ps.length + 1)) r6 nonzero e1 run,
      ⟨⟨(keepHere E (by omega) (by omega)).trans cE, (keepHere C (by omega) (by omega)).trans cC,
        (keepHere (C + 1) (by omega) (by omega)).trans cC1, trivial⟩,
        (keepHere L (by omega) (by omega)).trans (by simpa using cL), by simpa using blocks⟩, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      rw [show src + step * (ps.length + 1) = src + step + step * ps.length by rw [hm]; ring,
        show E + (ps.length + 1) = E + 1 + ps.length by ring,
        show C + 2 * (ps.length + 1) = C + 2 + 2 * ps.length by ring,
        show L + (ps.length + 1) = L + 1 + ps.length by ring]
      exact cells2
    · intro x xFits h
      simp only [List.length_cons] at h
      rw [keep2 x xFits (by omega), keep1 x xFits (by omega)]
    · simp only [List.length_cons]
      omega

@[expose] public def storeConstCell (k dst : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 k)) (storeRankArcControl 0 7 dst)

public theorem storeConstCell_exec {w k dst : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (kFits : k < 2 ^ w) (dstFits : dst < 2 ^ w) :
    ∃ out : Store w, Exec tape (storeConstCell k dst) σ cursor 3 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w k)) := by
  let s1 := σ.writeWord 0 (BitVec.ofNat w k)
  have e1 : Exec tape (.prim (.wordConst 0 k)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 0 kFits
  obtain ⟨s2, e2, m2, _⟩ := storeRankArcControl_exec (σ := s1) (slot := dst) (tape := tape)
    (cursor := cursor) (value := BitVec.ofNat w k) 0 7 (by decide) dstFits (by simp [s1])
  exact ⟨s2, Exec.seqNormal e1 e2, by rw [m2]; rfl⟩

@[expose] public def leafInit (T : ℕ) : Stmt :=
  .seq (loadRankArcControl 6 7 (T + 5))
  (.seq (.loop 6 (leafBody T))
  (.seq (copyWordCell (T + 7) T)
  (.seq (storeConstCell 0 (T + 1))
  (.seq (copyWordCell (T + 8) (T + 5))
  (.seq (loadRankArcControl 6 7 (T + 5)) (.loop 6 (leafBody T)))))))

set_option maxHeartbeats 2000000 in
public theorem leafInit_exec {w T S E C L pad : ℕ} {hi : ℝ} {centers : List (ℝ × ℝ)} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (nonempty : centers ≠ [])
    (srcAbove : C + 2 * (centers.length + pad) ≤ S) (srcFits : S + 2 * centers.length + 1 < 2 ^ w)
    (lensAbove : T + 9 ≤ L)
    (endsAbove : L + (centers.length + pad) ≤ E) (centersAbove : E + (centers.length + pad) ≤ C)
    (fits : C + 2 * (centers.length + pad) + 1 < 2 ^ w)
    (cells : LeafCells σ.memory T S 2 E C L centers.length hi)
    (base : σ.memory (BitVec.ofNat w (T + 7)) = some (.word (BitVec.ofNat w S)))
    (padCell : σ.memory (BitVec.ofNat w (T + 8)) = some (.word (BitVec.ofNat w pad)))
    (source : SrcCenters σ.memory S 2 centers) :
    ∃ (k : ℕ) (out : Store w), Exec tape (leafInit T) σ cursor k (.normal out cursor) ∧
      BlockArray out.memory E C L 1
        ((centers ++ List.replicate pad (centers.headD (0, 0))).map fun p ↦ [(hi, p)]) ∧
      (∀ x, x < 2 ^ w → (x < T ∨ (T + 9 ≤ x ∧ x < L) ∨ (L + (centers.length + pad) ≤ x ∧ x < E) ∨
          (E + (centers.length + pad) ≤ x ∧ x < C) ∨ C + 2 * (centers.length + pad) ≤ x) →
        out.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x)) ∧
      k ≤ 65 * (centers.length + pad) + 17 := by
  obtain ⟨p0, more, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have hlen : (p0 :: more).length = more.length + 1 := rfl
  obtain ⟨s0, e0, r6, m0, _⟩ := loadRankArcControl_exec (σ := σ) (slot := T + 5) (tape := tape)
    (cursor := cursor) 6 7 (by omega) cells.count
  obtain ⟨k1, s1, run1, blocks1, cells1, keep1, cost1⟩ :=
    leafLoop_exec (tape := tape) (cursor := cursor) (hi := hi) (T := T) (step := 2) (by omega)
      (p0 :: more) s0 S E C L (by rw [m0]; exact cells) (by rw [m0]; exact source) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) r6
  have keep1T : ∀ i, (i = 7 ∨ i = 8) → s1.memory (BitVec.ofNat w (T + i)) = σ.memory (BitVec.ofNat w (T + i)) := by
    intro i hi'
    rw [keep1 (T + i) (by omega) (by omega), m0]
  obtain ⟨s2, e2, m2⟩ := copyWordCell_exec (σ := s1) (tape := tape) (cursor := cursor) (src := T + 7) (dst := T)
    (by omega) (by omega) (by rw [keep1T 7 (by omega)]; exact base)
  obtain ⟨s3, e3, m3⟩ := storeConstCell_exec (σ := s2) (tape := tape) (cursor := cursor) (k := 0)
    (dst := T + 1) (by omega) (by omega)
  obtain ⟨s4, e4, m4⟩ := copyWordCell_exec (σ := s3) (tape := tape) (cursor := cursor) (src := T + 8)
    (dst := T + 5) (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, cellUpdate_other]; rw [keep1T 8 (by omega)]; exact padCell)
  obtain ⟨s5, e5, r6', m5, _⟩ := loadRankArcControl_exec (σ := s4) (slot := T + 5)
    (value := BitVec.ofNat w pad) (tape := tape) (cursor := cursor) 6 7 (by omega)
    (by simp (disch := omega) only [m4, cellUpdate_same])
  have back5 : ∀ x, x < 2 ^ w → (x < T ∨ T + 6 ≤ x) →
      s5.memory (BitVec.ofNat w x) = s1.memory (BitVec.ofNat w x) := by
    intro x xFits h
    simp (disch := omega) only [m5, m4, m3, m2, cellUpdate_other]
  have cells5 : LeafCells s5.memory T S 0 (E + (more.length + 1)) (C + 2 * (more.length + 1))
      (L + (more.length + 1)) pad hi := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [m5, m4, m3, m2, cellUpdate_other, cellUpdate_same]
    · simp (disch := omega) only [m5, m4, m3, cellUpdate_other, cellUpdate_same]
    · simp (disch := omega) only [m5, m4, m3, m2, cellUpdate_other]; simpa using cells1.ends
    · simp (disch := omega) only [m5, m4, m3, m2, cellUpdate_other]; simpa using cells1.centers
    · simp (disch := omega) only [m5, m4, m3, m2, cellUpdate_other]; simpa using cells1.lens
    · simp (disch := omega) only [m5, m4, cellUpdate_same]
    · rw [back5 (T + 6) (by omega) (by omega)]; exact cells1.hi
  have src5 : SrcCenters s5.memory S 0 (List.replicate pad p0) := by
    obtain ⟨a, b, _⟩ := source
    refine SrcCenters.replicate ?_ ?_ pad
    · rw [back5 S (by omega) (by omega), keep1 S (by omega) (by omega), m0]; exact a
    · rw [back5 (S + 1) (by omega) (by omega), keep1 (S + 1) (by omega) (by omega), m0]; exact b
  obtain ⟨k2, out, run2, blocks2, _, keep2, cost2⟩ :=
    leafLoop_exec (tape := tape) (cursor := cursor) (hi := hi) (T := T) (step := 0) (by omega)
      (List.replicate pad p0) s5 S _ _ _ (by simpa using cells5) src5 (by simp; omega) (by simp; omega)
      (by omega)
      (by simp; omega) (by simp; omega) (by simp; omega) (by simpa using r6')
  refine ⟨2 + (k1 + (4 + (3 + (4 + (2 + k2))))), out,
    Exec.seqNormal e0 (Exec.seqNormal run1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
      (Exec.seqNormal e5 run2))))), ?_, ?_, ?_⟩
  · rw [List.map_append]
    refine BlockArray.append 1 _ _ E C L ?_ ?_
    · refine BlockArray.congr _ _ _ _ _ (fun e he ↦ by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp he; simp) (fun x hx ↦ ?_) blocks1
      simp only [List.length_map, List.length_cons, mul_one] at hx
      rw [keep2 x (by omega) (by simp; omega), back5 x (by omega) (by omega)]
    · simpa [List.length_map, mul_one, List.headD] using blocks2
  · intro x xFits h
    simp only [List.length_cons] at h
    rw [keep2 x xFits (by simp; omega), back5 x xFits (by omega), keep1 x xFits (by omega), m0]
  · simp only [List.length_replicate, List.length_cons] at cost1 cost2 ⊢
    omega

#print axioms storeRealIndirect_exec
#print axioms copyRealDeref_exec
#print axioms storeConstIndirect_exec
#print axioms leafBody_exec
#print axioms SrcCenters.congr
#print axioms SrcCenters.congr_above
#print axioms BlockArray.append
#print axioms leafLoop_exec
#print axioms leafInit_exec

end BaselineAudit
