module

public import CellOpsRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure PairState where
  pL : ℕ
  qL : ℕ
  lenPtr : ℕ
  outE : ℕ
  outC : ℕ
  outLen : ℕ
  s : ℕ
  pairs : ℕ
  scrE : ℕ
  scrC : ℕ

public structure PairCells {w : ℕ} (memory : BitVec w → Option (Value w)) (Q : ℕ) (P : PairState)
    (lo R : ℝ) : Prop where
  pL : memory (BitVec.ofNat w Q) = some (.word (BitVec.ofNat w P.pL))
  qL : memory (BitVec.ofNat w (Q + 1)) = some (.word (BitVec.ofNat w P.qL))
  lenPtr : memory (BitVec.ofNat w (Q + 2)) = some (.word (BitVec.ofNat w P.lenPtr))
  outE : memory (BitVec.ofNat w (Q + 3)) = some (.word (BitVec.ofNat w P.outE))
  outC : memory (BitVec.ofNat w (Q + 4)) = some (.word (BitVec.ofNat w P.outC))
  outLen : memory (BitVec.ofNat w (Q + 5)) = some (.word (BitVec.ofNat w P.outLen))
  stride : memory (BitVec.ofNat w (Q + 6)) = some (.word (BitVec.ofNat w P.s))
  pairs : memory (BitVec.ofNat w (Q + 7)) = some (.word (BitVec.ofNat w P.pairs))
  scrE : memory (BitVec.ofNat w (Q + 8)) = some (.word (BitVec.ofNat w P.scrE))
  scrC : memory (BitVec.ofNat w (Q + 9)) = some (.word (BitVec.ofNat w P.scrC))
  lo : memory (BitVec.ofNat w (Q + 10)) = some (.real lo)
  radius : memory (BitVec.ofNat w (Q + 11)) = some (.real R)

@[expose] public def pairPrepare (W Q : ℕ) : Stmt :=
  .seq (copyRealCell (Q + 10) W)
  (.seq (copyRealCell (Q + 11) (W + 2))
  (.seq (copyWordCell (Q + 8) (W + 3))
  (.seq (copyWordCell (Q + 9) (W + 4))
  (.seq (copyWordCell Q (W + 5))
  (.seq (copyWordCell (Q + 1) (W + 6))
  (.seq (derefWordCell (Q + 2) 0 (W + 7))
  (.seq (bumpCell (W + 8) Q (Q + 6) 1)
  (.seq (bumpCell (W + 9) (Q + 1) (Q + 6) 2)
        (derefWordCell (Q + 2) 1 (W + 10))))))))))

public theorem pairPrepare_exec {w W Q nL nR : ℕ} {P : PairState} {lo R : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (layout : W + 11 ≤ Q) (fits : Q + 12 < 2 ^ w)
    (lenAbove : W + 11 ≤ P.lenPtr) (lenFits : P.lenPtr + 1 < 2 ^ w)
    (cells : PairCells σ.memory Q P lo R)
    (leftLen : σ.memory (BitVec.ofNat w P.lenPtr) = some (.word (BitVec.ofNat w nL)))
    (rightLen : σ.memory (BitVec.ofNat w (P.lenPtr + 1)) = some (.word (BitVec.ofNat w nR))) :
    ∃ out : Store w, Exec tape (pairPrepare W Q) σ cursor 55 (.normal out cursor) ∧
      out.memory (BitVec.ofNat w W) = some (.real lo) ∧
      out.memory (BitVec.ofNat w (W + 2)) = some (.real R) ∧
      out.memory (BitVec.ofNat w (W + 3)) = some (.word (BitVec.ofNat w P.scrE)) ∧
      out.memory (BitVec.ofNat w (W + 4)) = some (.word (BitVec.ofNat w P.scrC)) ∧
      out.memory (BitVec.ofNat w (W + 5)) = some (.word (BitVec.ofNat w P.pL)) ∧
      out.memory (BitVec.ofNat w (W + 6)) = some (.word (BitVec.ofNat w P.qL)) ∧
      out.memory (BitVec.ofNat w (W + 7)) = some (.word (BitVec.ofNat w nL)) ∧
      out.memory (BitVec.ofNat w (W + 8)) = some (.word (BitVec.ofNat w (P.pL + P.s))) ∧
      out.memory (BitVec.ofNat w (W + 9)) = some (.word (BitVec.ofNat w (P.qL + 2 * P.s))) ∧
      out.memory (BitVec.ofNat w (W + 10)) = some (.word (BitVec.ofNat w nR)) ∧
      ∀ a, a < 2 ^ w → (a < W ∨ W + 11 ≤ a) →
        out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
  have twoFits : 2 < 2 ^ w := by omega
  obtain ⟨s1, e1, m1⟩ := copyRealCell_exec (σ := σ) (tape := tape) (cursor := cursor)
    (src := Q + 10) (dst := W) (by omega) (by omega) cells.lo
  obtain ⟨s2, e2, m2⟩ := copyRealCell_exec (σ := s1) (tape := tape) (cursor := cursor)
    (src := Q + 11) (dst := W + 2) (by omega) (by omega)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.radius)
  obtain ⟨s3, e3, m3⟩ := copyWordCell_exec (σ := s2) (tape := tape) (cursor := cursor)
    (src := Q + 8) (dst := W + 3) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.scrE)
  obtain ⟨s4, e4, m4⟩ := copyWordCell_exec (σ := s3) (tape := tape) (cursor := cursor)
    (src := Q + 9) (dst := W + 4) (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.scrC)
  obtain ⟨s5, e5, m5⟩ := copyWordCell_exec (σ := s4) (tape := tape) (cursor := cursor)
    (src := Q) (dst := W + 5) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.pL)
  obtain ⟨s6, e6, m6⟩ := copyWordCell_exec (σ := s5) (tape := tape) (cursor := cursor)
    (src := Q + 1) (dst := W + 6) (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.qL)
  obtain ⟨s7, e7, m7⟩ := derefWordCell_exec (σ := s6) (tape := tape) (cursor := cursor)
    (ptrSlot := Q + 2) (off := 0) (dst := W + 7) (p := P.lenPtr) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.lenPtr)
    (by simp (disch := omega) only [Nat.add_zero, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact leftLen)
  obtain ⟨s8, e8, m8⟩ := bumpCell_exec (σ := s7) (tape := tape) (cursor := cursor)
    (dst := W + 8) (aSlot := Q) (bSlot := Q + 6) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.pL)
    (by simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.stride)
  obtain ⟨s9, e9, m9⟩ := bumpCell_exec (σ := s8) (tape := tape) (cursor := cursor)
    (dst := W + 9) (aSlot := Q + 1) (bSlot := Q + 6) (mult := 2) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.qL)
    (by simp (disch := omega) only [m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.stride)
  obtain ⟨s10, e10, m10⟩ := derefWordCell_exec (σ := s9) (tape := tape) (cursor := cursor)
    (ptrSlot := Q + 2) (off := 1) (dst := W + 10) (p := P.lenPtr) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.lenPtr)
    (by simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact rightLen)
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 (Exec.seqNormal e9 e10))))))))
  refine ⟨s10, run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, m5, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, m6, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, m7, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, m9, m8, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m10, m9, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m10, cellUpdate_same]
  · intro a aFits outside
    simp (disch := omega) only [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]

#print axioms pairPrepare_exec

end BaselineAudit
