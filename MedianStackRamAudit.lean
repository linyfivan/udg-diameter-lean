module

public import CellOpsDerefRamAudit
public import RedBlueMedianStackAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def StackFrames {w : ℕ} (memory : BitVec w → Option (Value w)) :
    ℕ → List MedianFrame → Prop
  | _, [] => True
  | base, f :: fs =>
      memory (BitVec.ofNat w base) = some (.word (BitVec.ofNat w f.start)) ∧
      memory (BitVec.ofNat w (base + 1)) = some (.word (BitVec.ofNat w f.len)) ∧
      memory (BitVec.ofNat w (base + 2)) = some (.word (BitVec.ofNat w f.lo)) ∧
      memory (BitVec.ofNat w (base + 3)) = some (.word (BitVec.ofNat w f.hi)) ∧
      StackFrames memory (base + 4) fs

public theorem StackFrames.congr {w : ℕ} {before after : BitVec w → Option (Value w)} :
    ∀ (fs : List MedianFrame) (base : ℕ),
      (∀ i, base ≤ i → i < base + 4 * fs.length → after (BitVec.ofNat w i) = before (BitVec.ofNat w i)) →
      StackFrames before base fs → StackFrames after base fs
  | [], _, _, _ => trivial
  | f :: fs, base, same, ⟨s, l, a, b, rest⟩ => by
    simp only [List.length_cons] at same
    exact ⟨(same base le_rfl (by omega)).trans s, (same (base + 1) (by omega) (by omega)).trans l,
      (same (base + 2) (by omega) (by omega)).trans a, (same (base + 3) (by omega) (by omega)).trans b,
      StackFrames.congr fs (base + 4) (fun i h1 h2 ↦ same i (by omega) (by omega)) rest⟩

public theorem StackFrames.append {w : ℕ} {memory : BitVec w → Option (Value w)} (f : MedianFrame) :
    ∀ (fs : List MedianFrame) (base : ℕ),
      StackFrames memory base (fs ++ [f]) ↔
        StackFrames memory base fs ∧ StackFrames memory (base + 4 * fs.length) [f]
  | [], base => by simp [StackFrames]
  | g :: fs, base => by
    simp only [List.cons_append, StackFrames, List.length_cons]
    rw [StackFrames.append f fs (base + 4), show base + 4 + 4 * fs.length = base + 4 * (fs.length + 1) by ring]
    simp only [StackFrames, and_true, and_assoc]

@[expose] public def pushFrame (M a b c d : ℕ) : Stmt :=
  .seq (storeWordDeref a M 0)
  (.seq (storeWordDeref b M 1)
  (.seq (storeWordDeref c M 2)
  (.seq (storeWordDeref d M 3)
  (.seq (addConstCell M M 4) (addConstCell (M + 1) (M + 1) 1)))))

public theorem pushFrame_exec {w M a b c d sp count : ℕ} {f : MedianFrame} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (mFits : M + 1 < 2 ^ w) (spFits : sp + 4 < 2 ^ w)
    (srcFits : a < 2 ^ w ∧ b < 2 ^ w ∧ c < 2 ^ w ∧ d < 2 ^ w)
    (apart : ∀ i, sp ≤ i → i < sp + 4 → i ≠ M ∧ i ≠ M + 1 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d)
    (spCell : σ.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w sp)))
    (countCell : σ.memory (BitVec.ofNat w (M + 1)) = some (.word (BitVec.ofNat w count)))
    (aCell : σ.memory (BitVec.ofNat w a) = some (.word (BitVec.ofNat w f.start)))
    (bCell : σ.memory (BitVec.ofNat w b) = some (.word (BitVec.ofNat w f.len)))
    (cCell : σ.memory (BitVec.ofNat w c) = some (.word (BitVec.ofNat w f.lo)))
    (dCell : σ.memory (BitVec.ofNat w d) = some (.word (BitVec.ofNat w f.hi))) :
    ∃ out : Store w, Exec tape (pushFrame M a b c d) σ cursor 40 (.normal out cursor) ∧
      StackFrames out.memory sp [f] ∧
      out.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w (sp + 4))) ∧
      out.memory (BitVec.ofNat w (M + 1)) = some (.word (BitVec.ofNat w (count + 1))) ∧
      ∀ i, i < 2 ^ w → i ≠ M → i ≠ M + 1 → (i < sp ∨ sp + 4 ≤ i) →
        out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
  obtain ⟨af, bf, cf, df⟩ := srcFits
  obtain ⟨a0, a1, aa, ab, ac, ad⟩ := apart sp le_rfl (by omega)
  obtain ⟨b0, b1, ba, bb, bc, bd⟩ := apart (sp + 1) (by omega) (by omega)
  obtain ⟨c0, c1, ca, cb, cc, cd⟩ := apart (sp + 2) (by omega) (by omega)
  obtain ⟨d0, d1, da, db, dc, dd⟩ := apart (sp + 3) (by omega) (by omega)
  obtain ⟨s1, e1, m1⟩ := storeWordDeref_exec (σ := σ) (tape := tape) (cursor := cursor) (src := a)
    (ptrSlot := M) (off := 0) (p := sp) af (by omega) (by omega) aCell spCell
  obtain ⟨s2, e2, m2⟩ := storeWordDeref_exec (σ := s1) (tape := tape) (cursor := cursor) (src := b)
    (ptrSlot := M) (off := 1) (p := sp) bf (by omega) (by omega)
    (by rw [m1, Nat.add_zero, cellUpdate_other _ _ bf (by omega) (Ne.symm a0 |> fun h ↦ by omega)]; exact bCell)
    (by rw [m1, Nat.add_zero, cellUpdate_other _ _ (by omega) (by omega) (by omega)]; exact spCell)
  obtain ⟨s3, e3, m3⟩ := storeWordDeref_exec (σ := s2) (tape := tape) (cursor := cursor) (src := c)
    (ptrSlot := M) (off := 2) (p := sp) cf (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, Nat.add_zero, cellUpdate_other]; exact cCell)
    (by simp (disch := omega) only [m2, m1, Nat.add_zero, cellUpdate_other]; exact spCell)
  obtain ⟨s4, e4, m4⟩ := storeWordDeref_exec (σ := s3) (tape := tape) (cursor := cursor) (src := d)
    (ptrSlot := M) (off := 3) (p := sp) df (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact dCell)
    (by simp (disch := omega) only [m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact spCell)
  obtain ⟨s5, e5, m5⟩ := addConstCell_exec (σ := s4) (tape := tape) (cursor := cursor) (dst := M)
    (aSlot := M) (k := 4) (a := sp) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact spCell)
  obtain ⟨s6, e6, m6⟩ := addConstCell_exec (σ := s5) (tape := tape) (cursor := cursor) (dst := M + 1)
    (aSlot := M + 1) (k := 1) (a := count) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]; exact countCell)
  refine ⟨s6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), ⟨?_, ?_, ?_, ?_, trivial⟩, ?_, ?_, ?_⟩
  · simp (disch := omega) only [m6, m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, m5, m4, m3, m2, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, m5, m4, m3, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, m5, m4, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, m5, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, cellUpdate_same]
  · intro i iFits h0 h1 h
    simp (disch := omega) only [m6, m5, m4, m3, m2, m1, Nat.add_zero, cellUpdate_other]

@[expose] public def popFrame (M : ℕ) : Stmt :=
  .seq (subConstCell (M + 1) (M + 1) 1)
  (.seq (subConstCell M M 4)
  (.seq (derefWordCell M 0 (M + 4))
  (.seq (derefWordCell M 1 (M + 5))
  (.seq (derefWordCell M 2 (M + 6)) (derefWordCell M 3 (M + 7))))))

public theorem popFrame_exec {w M sp count : ℕ} {f : MedianFrame} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (mFits : M + 7 < 2 ^ w) (spFits : sp + 4 < 2 ^ w)
    (apart : sp + 4 ≤ M ∨ M + 8 ≤ sp)
    (spCell : σ.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w (sp + 4))))
    (countCell : σ.memory (BitVec.ofNat w (M + 1)) = some (.word (BitVec.ofNat w (count + 1))))
    (frame : StackFrames σ.memory sp [f]) :
    ∃ out : Store w, Exec tape (popFrame M) σ cursor 40 (.normal out cursor) ∧
      out.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w sp)) ∧
      out.memory (BitVec.ofNat w (M + 1)) = some (.word (BitVec.ofNat w count)) ∧
      out.memory (BitVec.ofNat w (M + 4)) = some (.word (BitVec.ofNat w f.start)) ∧
      out.memory (BitVec.ofNat w (M + 5)) = some (.word (BitVec.ofNat w f.len)) ∧
      out.memory (BitVec.ofNat w (M + 6)) = some (.word (BitVec.ofNat w f.lo)) ∧
      out.memory (BitVec.ofNat w (M + 7)) = some (.word (BitVec.ofNat w f.hi)) ∧
      ∀ i, i < 2 ^ w → i ≠ M → i ≠ M + 1 → (i < M + 4 ∨ M + 8 ≤ i) →
        out.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) := by
  obtain ⟨fs, fl, fa, fb, _⟩ := frame
  obtain ⟨s1, e1, m1⟩ := subConstCell_exec (σ := σ) (tape := tape) (cursor := cursor) (dst := M + 1)
    (aSlot := M + 1) (k := 1) (a := count + 1) (by omega) (by omega) (by omega) (by omega) countCell
  obtain ⟨s2, e2, m2⟩ := subConstCell_exec (σ := s1) (tape := tape) (cursor := cursor) (dst := M)
    (aSlot := M) (k := 4) (a := sp + 4) (by omega) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact spCell)
  have spNow : s2.memory (BitVec.ofNat w M) = some (.word (BitVec.ofNat w sp)) := by
    simp (disch := omega) only [m2, cellUpdate_same, Nat.add_sub_cancel]
  obtain ⟨s3, e3, m3⟩ := derefWordCell_exec (σ := s2) (tape := tape) (cursor := cursor) (ptrSlot := M)
    (off := 0) (dst := M + 4) (p := sp) (by omega) (by omega) (by omega) spNow
    (by simp (disch := omega) only [Nat.add_zero, m2, m1, cellUpdate_other]; exact fs)
  obtain ⟨s4, e4, m4⟩ := derefWordCell_exec (σ := s3) (tape := tape) (cursor := cursor) (ptrSlot := M)
    (off := 1) (dst := M + 5) (p := sp) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m3, cellUpdate_other]; exact spNow)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact fl)
  obtain ⟨s5, e5, m5⟩ := derefWordCell_exec (σ := s4) (tape := tape) (cursor := cursor) (ptrSlot := M)
    (off := 2) (dst := M + 6) (p := sp) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, cellUpdate_other]; exact spNow)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact fa)
  obtain ⟨s6, e6, m6⟩ := derefWordCell_exec (σ := s5) (tape := tape) (cursor := cursor) (ptrSlot := M)
    (off := 3) (dst := M + 7) (p := sp) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, cellUpdate_other]; exact spNow)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact fb)
  refine ⟨s6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [m6, m5, m4, m3, cellUpdate_other]; exact spNow
  · simp (disch := omega) only [m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same, Nat.add_sub_cancel]
  · simp (disch := omega) only [m6, m5, m4, m3, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, m5, m4, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, m5, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m6, cellUpdate_same]
  · intro i iFits h0 h1 h
    simp (disch := omega) only [m6, m5, m4, m3, m2, m1, cellUpdate_other]

#print axioms StackFrames.congr
#print axioms StackFrames.append
#print axioms pushFrame_exec
#print axioms popFrame_exec

end BaselineAudit
