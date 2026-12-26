module

public import MedianStackRamAudit
public import RedBlueArcScanRamAudit
public import EnvelopeRoundsRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def subCells (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot) (.seq (.prim (.wordBinary .sub 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem subCells_exec {w dst aSlot bSlot a b : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (aFits : aSlot < 2 ^ w) (bFits : bSlot < 2 ^ w) (dstFits : dst < 2 ^ w) (bLt : b < 2 ^ w)
    (le : b ≤ a)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : σ.memory (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) :
    ∃ out : Store w, Exec tape (subCells dst aSlot bSlot) σ cursor 7 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w (a - b))) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
    (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
  let s3 := s2.writeWord 0 (BitVec.ofNat w (a - b))
  have e3 : Exec tape (.prim (.wordBinary .sub 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .sub 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w b)
      (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
      (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ bLt le])
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := BitVec.ofNat w (a - b)) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, s3, m2, m1]

public theorem redRankWindow_consec {n : ℕ} :
    ∀ (m lo : ℕ), lo + m ≤ n →
      ((List.range' lo m).filterMap fun i ↦ if h : i < n then some (⟨i, h⟩ : Fin n) else none).length = m ∧
      ∀ t (h : t < ((List.range' lo m).filterMap
          fun i ↦ if h : i < n then some (⟨i, h⟩ : Fin n) else none).length),
        (((List.range' lo m).filterMap
          fun i ↦ if h : i < n then some (⟨i, h⟩ : Fin n) else none)[t]).val = lo + t
  | 0, lo, _ => ⟨rfl, fun t h ↦ by simp at h⟩
  | m + 1, lo, fit => by
    obtain ⟨len, get⟩ := redRankWindow_consec (n := n) m (lo + 1) (by omega)
    have head : lo < n := by omega
    simp only [List.range'_succ, List.filterMap_cons, head, ↓reduceDIte, List.length_cons, len]
    refine ⟨by simp, fun t h ↦ ?_⟩
    cases t with
    | zero => rfl
    | succ t =>
      exact (get t (by omega)).trans (by omega)

@[expose] public def medianPrep (M S : ℕ) : Stmt :=
  .seq (halveCell (M + 8) (M + 5))
  (.seq (bumpCell (M + 9) (M + 4) (M + 8) 1)
  (.seq (bumpCell (M + 10) (M + 2) (M + 9) 1)
  (.seq (derefRealCell (M + 10) 0 (S + 6))
  (.seq (copyWordCell (M + 6) (S + 1))
  (.seq (subCells (S + 2) (M + 7) (M + 6)) (addConstCell (S + 2) (S + 2) 1))))))

public theorem medianPrep_exec {w M S X start len lo hi : ℕ} {xm : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (mFits : M + 13 < 2 ^ w) (sFits : S + 6 < 2 ^ w)
    (apart : M + 14 ≤ S ∨ S + 7 ≤ M) (lenLt : len < 2 ^ w) (hiLt : hi < 2 ^ w) (le : lo ≤ hi)
    (xFits : X + (start + len / 2) < 2 ^ w)
    (xApart : X + (start + len / 2) < M + 8 ∨ M + 11 ≤ X + (start + len / 2))
    (xBase : σ.memory (BitVec.ofNat w (M + 2)) = some (.word (BitVec.ofNat w X)))
    (startCell : σ.memory (BitVec.ofNat w (M + 4)) = some (.word (BitVec.ofNat w start)))
    (lenCell : σ.memory (BitVec.ofNat w (M + 5)) = some (.word (BitVec.ofNat w len)))
    (loCell : σ.memory (BitVec.ofNat w (M + 6)) = some (.word (BitVec.ofNat w lo)))
    (hiCell : σ.memory (BitVec.ofNat w (M + 7)) = some (.word (BitVec.ofNat w hi)))
    (xCell : σ.memory (BitVec.ofNat w (X + (start + len / 2))) = some (.real xm)) :
    ∃ out : Store w, Exec tape (medianPrep M S) σ cursor 46 (.normal out cursor) ∧
      out.memory (BitVec.ofNat w (M + 8)) = some (.word (BitVec.ofNat w (len / 2))) ∧
      out.memory (BitVec.ofNat w (M + 9)) = some (.word (BitVec.ofNat w (start + len / 2))) ∧
      out.memory (BitVec.ofNat w (S + 1)) = some (.word (BitVec.ofNat w lo)) ∧
      out.memory (BitVec.ofNat w (S + 2)) = some (.word (BitVec.ofNat w (hi - lo + 1))) ∧
      out.memory (BitVec.ofNat w (S + 6)) = some (.real xm) ∧
      ∀ i, i < 2 ^ w → i ≠ M + 8 → i ≠ M + 9 → i ≠ M + 10 → i ≠ S + 1 → i ≠ S + 2 → i ≠ S + 6 →
        out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
  obtain ⟨s1, e1, m1⟩ := halveCell_exec (σ := σ) (tape := tape) (cursor := cursor) (dst := M + 8)
    (aSlot := M + 5) (by omega) (by omega) (by omega) lenLt lenCell
  obtain ⟨s2, e2, m2⟩ := bumpCell_exec (σ := s1) (tape := tape) (cursor := cursor) (dst := M + 9)
    (aSlot := M + 4) (bSlot := M + 8) (mult := 1) (a := start) (b := len / 2) (by omega) (by omega)
    (by omega) (by omega)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact startCell)
    (by simp (disch := omega) only [m1, cellUpdate_same])
  obtain ⟨s3, e3, m3⟩ := bumpCell_exec (σ := s2) (tape := tape) (cursor := cursor) (dst := M + 10)
    (aSlot := M + 2) (bSlot := M + 9) (mult := 1) (a := X) (b := start + len / 2) (by omega)
    (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact xBase)
    (by simp (disch := omega) only [m2, cellUpdate_same, one_mul])
  obtain ⟨s4, e4, m4⟩ := derefRealCell_exec (σ := s3) (tape := tape) (cursor := cursor)
    (ptrSlot := M + 10) (off := 0) (dst := S + 6) (p := X + (start + len / 2)) (x := xm) (by omega)
    (by omega) (by omega) (by simp (disch := omega) only [m3, cellUpdate_same, one_mul])
    (by simp (disch := omega) only [Nat.add_zero, m3, m2, m1, cellUpdate_other]; exact xCell)
  obtain ⟨s5, e5, m5⟩ := copyWordCell_exec (σ := s4) (tape := tape) (cursor := cursor)
    (src := M + 6) (dst := S + 1) (v := BitVec.ofNat w lo) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact loCell)
  obtain ⟨s6, e6, m6⟩ := subCells_exec (σ := s5) (tape := tape) (cursor := cursor) (dst := S + 2)
    (aSlot := M + 7) (bSlot := M + 6) (a := hi) (b := lo) (by omega) (by omega) (by omega) (by omega) le
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact hiCell)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact loCell)
  obtain ⟨s7, e7, m7⟩ := addConstCell_exec (σ := s6) (tape := tape) (cursor := cursor) (dst := S + 2)
    (aSlot := S + 2) (k := 1) (a := hi - lo) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m6, cellUpdate_same])
  refine ⟨s7, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 e7))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m7, m6, m5, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m7, cellUpdate_same]
  · simp (disch := omega) only [m7, m6, m5, m4, cellUpdate_other, cellUpdate_same]
  · intro i iFits h8 h9 h10 h1 h2 h6
    simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]

@[expose] public def medianPush (M S : ℕ) : Stmt :=
  .seq (bumpCell (M + 11) (M + 3) (M + 9) 1)
  (.seq (storeWordDeref (S + 5) (M + 11) 0)
  (.seq (addConstCell (M + 12) (M + 9) 1)
  (.seq (subConstCell (M + 13) (M + 5) 1)
  (.seq (halveCell (M + 13) (M + 13))
  (.seq (pushFrame M (M + 12) (M + 13) (S + 5) (M + 7))
    (pushFrame M (M + 4) (M + 8) (M + 6) (S + 5)))))))

public theorem medianPush_exec {w M S O sp count start len lo hi red : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (mFits : M + 13 < 2 ^ w) (sFits : S + 6 < 2 ^ w)
    (apart : M + 14 ≤ S ∨ S + 7 ≤ M) (lenLt : len < 2 ^ w) (nonempty : 0 < len)
    (spFits : sp + 8 < 2 ^ w) (outFits : O + (start + len / 2) < 2 ^ w)
    (outApart : (O + (start + len / 2) < M ∨ M + 14 ≤ O + (start + len / 2)) ∧
      (O + (start + len / 2) < S ∨ S + 7 ≤ O + (start + len / 2)))
    (stackApart : (sp + 8 ≤ M ∨ M + 14 ≤ sp) ∧ (sp + 8 ≤ S ∨ S + 7 ≤ sp) ∧
      (O + (start + len / 2) < sp ∨ sp + 8 ≤ O + (start + len / 2)))
    (spCell : σ.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w sp)))
    (countCell : σ.memory (BitVec.ofNat w (M + 1)) = some (.word (BitVec.ofNat w count)))
    (outBase : σ.memory (BitVec.ofNat w (M + 3)) = some (.word (BitVec.ofNat w O)))
    (startCell : σ.memory (BitVec.ofNat w (M + 4)) = some (.word (BitVec.ofNat w start)))
    (lenCell : σ.memory (BitVec.ofNat w (M + 5)) = some (.word (BitVec.ofNat w len)))
    (loCell : σ.memory (BitVec.ofNat w (M + 6)) = some (.word (BitVec.ofNat w lo)))
    (hiCell : σ.memory (BitVec.ofNat w (M + 7)) = some (.word (BitVec.ofNat w hi)))
    (halfCell : σ.memory (BitVec.ofNat w (M + 8)) = some (.word (BitVec.ofNat w (len / 2))))
    (midCell : σ.memory (BitVec.ofNat w (M + 9)) = some (.word (BitVec.ofNat w (start + len / 2))))
    (redCell : σ.memory (BitVec.ofNat w (S + 5)) = some (.word (BitVec.ofNat w red))) :
    ∃ out : Store w, Exec tape (medianPush M S) σ cursor 113 (.normal out cursor) ∧
      StackFrames out.memory sp
        [⟨start + len / 2 + 1, len - len / 2 - 1, red, hi⟩, ⟨start, len / 2, lo, red⟩] ∧
      out.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w (sp + 8))) ∧
      out.memory (BitVec.ofNat w (M + 1)) = some (.word (BitVec.ofNat w (count + 2))) ∧
      out.memory (BitVec.ofNat w (O + (start + len / 2))) = some (.word (BitVec.ofNat w red)) ∧
      ∀ i, i < 2 ^ w → i ≠ M → i ≠ M + 1 → i ≠ M + 11 → i ≠ M + 12 → i ≠ M + 13 →
        i ≠ O + (start + len / 2) → (i < sp ∨ sp + 8 ≤ i) →
        out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
  obtain ⟨oM, oS⟩ := outApart
  obtain ⟨sM, sS, sO⟩ := stackApart
  obtain ⟨s1, e1, m1⟩ := bumpCell_exec (σ := σ) (tape := tape) (cursor := cursor) (dst := M + 11)
    (aSlot := M + 3) (bSlot := M + 9) (mult := 1) (a := O) (b := start + len / 2) (by omega)
    (by omega) (by omega) (by omega) outBase midCell
  obtain ⟨s2, e2, m2⟩ := storeWordDeref_exec (σ := s1) (tape := tape) (cursor := cursor)
    (src := S + 5) (ptrSlot := M + 11) (off := 0) (p := O + (start + len / 2)) (by omega) (by omega)
    (by omega) (by simp (disch := omega) only [m1, cellUpdate_other]; exact redCell)
    (by simp (disch := omega) only [m1, cellUpdate_same, one_mul])
  obtain ⟨s3, e3, m3⟩ := addConstCell_exec (σ := s2) (tape := tape) (cursor := cursor) (dst := M + 12)
    (aSlot := M + 9) (k := 1) (a := start + len / 2) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, Nat.add_zero, cellUpdate_other]; exact midCell)
  obtain ⟨s4, e4, m4⟩ := subConstCell_exec (σ := s3) (tape := tape) (cursor := cursor) (dst := M + 13)
    (aSlot := M + 5) (k := 1) (a := len) (by omega) (by omega) (by omega) nonempty
    (by simp (disch := omega) only [m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact lenCell)
  obtain ⟨s5, e5, m5⟩ := halveCell_exec (σ := s4) (tape := tape) (cursor := cursor) (dst := M + 13)
    (aSlot := M + 13) (a := len - 1) (by omega) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m4, cellUpdate_same])
  have tail : (len - 1) / 2 = len - len / 2 - 1 := by omega
  obtain ⟨s6, e6, ⟨r1, r2, r3, r4, -⟩, sp6, count6, f6⟩ := pushFrame_exec (σ := s5) (tape := tape)
    (cursor := cursor) (M := M) (a := M + 12) (b := M + 13) (c := S + 5) (d := M + 7) (sp := sp)
    (count := count) (f := ⟨start + len / 2 + 1, len - len / 2 - 1, red, hi⟩) (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega⟩
    (fun i h1 h2 ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact spCell)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact countCell)
    (by simp (disch := omega) only [m5, m4, m3, cellUpdate_other, cellUpdate_same])
    (by simp (disch := omega) only [m5, cellUpdate_same, tail])
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact redCell)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact hiCell)
  obtain ⟨s7, e7, ⟨l1, l2, l3, l4, -⟩, sp7, count7, f7⟩ := pushFrame_exec (σ := s6) (tape := tape)
    (cursor := cursor) (M := M) (a := M + 4) (b := M + 8) (c := M + 6) (d := S + 5) (sp := sp + 4)
    (count := count + 1) (f := ⟨start, len / 2, lo, red⟩) (by omega) (by omega)
    ⟨by omega, by omega, by omega, by omega⟩
    (fun i h1 h2 ↦ ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩)
    sp6 count6
    (by rw [f6 (M + 4) (by omega) (by omega) (by omega) (by omega)]
        simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact startCell)
    (by rw [f6 (M + 8) (by omega) (by omega) (by omega) (by omega)]
        simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact halfCell)
    (by rw [f6 (M + 6) (by omega) (by omega) (by omega) (by omega)]
        simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact loCell)
    (by rw [f6 (S + 5) (by omega) (by omega) (by omega) (by omega)]
        simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact redCell)
  refine ⟨s7, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 e7))))), ?_, by simpa using sp7, by simpa using count7, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, l1, l2, l3, l4, trivial⟩
    · rw [f7 sp (by omega) (by omega) (by omega) (by omega)]; exact r1
    · rw [f7 (sp + 1) (by omega) (by omega) (by omega) (by omega)]; exact r2
    · rw [f7 (sp + 2) (by omega) (by omega) (by omega) (by omega)]; exact r3
    · rw [f7 (sp + 3) (by omega) (by omega) (by omega) (by omega)]; exact r4
  · rw [f7 _ outFits (by omega) (by omega) (by omega), f6 _ outFits (by omega) (by omega) (by omega)]
    simp (disch := omega) only [m5, m4, m3, m2, Nat.add_zero, cellUpdate_other, cellUpdate_same]
  · intro i iFits h0 h1 h11 h12 h13 hO hs
    rw [f7 _ iFits h0 h1 (by omega), f6 _ iFits h0 h1 (by omega)]
    simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]

#print axioms subCells_exec
#print axioms redRankWindow_consec
#print axioms medianPrep_exec
#print axioms medianPush_exec

end BaselineAudit
