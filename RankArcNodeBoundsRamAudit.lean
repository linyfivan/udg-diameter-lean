module

public import RankArcRangeGuardRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def loadRankArcRangeBounds (queryHeader : ℕ) : Stmt :=
  .seq (.prim (.wordConst 5 queryHeader))
    (.seq (.prim (.wordConst 6 1))
      (.seq (.prim (.load .word 0 5))
        (.seq (.prim (.wordBinary .add 5 5 6))
          (.seq (.prim (.load .word 1 5))
            (.seq (.prim (.load .word 2 4))
              (.seq (.prim (.wordBinary .add 5 4 6)) (.prim (.load .word 3 5))))))))

@[expose] public def guardRankArcNode (queryHeader : ℕ) : Stmt :=
  .seq (loadRankArcRangeBounds queryHeader) rankArcRangeGuard

public theorem guardRankArcNode_steps {w queryHeader nodeAddr lo hi nodeLo nodeHi : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (pointer : σ.reg 4 = some (.word (BitVec.ofNat w nodeAddr)))
    (headerFit : queryHeader + 1 < 2^w) (addressFit : nodeAddr + 1 < 2^w)
    (loFit : lo < 2^w) (hiFit : hi < 2^w) (nodeLoFit : nodeLo < 2^w) (nodeHiFit : nodeHi < 2^w)
    (lower : σ.memory (BitVec.ofNat w queryHeader) = some (.word (BitVec.ofNat w lo)))
    (upper : σ.memory (BitVec.ofNat w (queryHeader + 1)) = some (.word (BitVec.ofNat w hi)))
    (nodeLower : σ.memory (BitVec.ofNat w nodeAddr) = some (.word (BitVec.ofNat w nodeLo)))
    (nodeUpper : σ.memory (BitVec.ofNat w (nodeAddr + 1)) = some (.word (BitVec.ofNat w nodeHi))) :
    ∃ out, Exec tape (guardRankArcNode queryHeader) σ cursor 16 (.normal out cursor) ∧
      Steps (machineStep (guardRankArcNode queryHeader).toProgram)
        tape (σ.at 0) cursor 16 (out.at (guardRankArcNode queryHeader).size) cursor ∧
      (out.reg 6 = some (.word 0) ↔ hi ≤ lo ∨ hi ≤ nodeLo ∨ nodeHi ≤ lo) ∧
      (out.reg 7 = some (.word 1) ↔ lo ≤ nodeLo ∧ nodeHi ≤ hi) ∧
      out.memory = σ.memory ∧ (BitVec.ofNat w (nodeAddr + 1)).toNat = nodeAddr + 1 ∧
      out.reg 6 = some (comparisonWord w (decide (lo < hi ∧ nodeLo < hi ∧ lo < nodeHi))) ∧
      out.reg 7 = some (comparisonWord w (decide (lo ≤ nodeLo ∧ nodeHi ≤ hi))) := by
  have headerBase : queryHeader < 2^w := by omega
  have oneFit : 1 < 2^w := by omega
  let s1 := σ.writeWord 5 (BitVec.ofNat w queryHeader)
  let s2 := s1.writeWord 6 1
  let s3 := s2.writeWord 0 (BitVec.ofNat w lo)
  let s4 := s3.writeWord 5 (BitVec.ofNat w (queryHeader + 1))
  let s5 := s4.writeWord 1 (BitVec.ofNat w hi)
  let s6 := s5.writeWord 2 (BitVec.ofNat w nodeLo)
  let s7 := s6.writeWord 5 (BitVec.ofNat w (nodeAddr + 1))
  let loaded := s7.writeWord 3 (BitVec.ofNat w nodeHi)
  have c1 : Exec tape (.prim (.wordConst 5 queryHeader)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 5 headerBase
  have c2 : Exec tape (.prim (.wordConst 6 1)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.wordConst 6 oneFit
  have l1 : Exec tape (.prim (.load .word 0 5)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.loadWord 0 5 (by simp [s2, s1, Store.writeWord]) lower
  have m1 : Exec tape (.prim (.wordBinary .add 5 5 6)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w queryHeader) (b := BitVec.ofNat w 1)
      (by simp [s3, s2, s1, Store.writeWord]) (by simp [s3, s2, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have l2 : Exec tape (.prim (.load .word 1 5)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.loadWord 1 5 (by simp [s4]) upper
  have l3 : Exec tape (.prim (.load .word 2 4)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.loadWord 2 4 (by simpa [s5, s4, s3, s2, s1, Store.writeWord] using pointer) nodeLower
  have m2 : Exec tape (.prim (.wordBinary .add 5 4 6)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordBinary .add 5 4 6 (a := BitVec.ofNat w nodeAddr) (b := BitVec.ofNat w 1)
      (by simpa [s6, s5, s4, s3, s2, s1, Store.writeWord] using pointer)
      (by simp [s6, s5, s4, s3, s2, Store.writeWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have l4 : Exec tape (.prim (.load .word 3 5)) s7 cursor 1 (.normal loaded cursor) :=
    Exec.loadWord 3 5 (by simp [s7]) nodeUpper
  have loads : Exec tape (loadRankArcRangeBounds queryHeader) σ cursor 8 (.normal loaded cursor) :=
    Exec.seqNormal c1 (Exec.seqNormal c2 (Exec.seqNormal l1 (Exec.seqNormal m1
      (Exec.seqNormal l2 (Exec.seqNormal l3 (Exec.seqNormal m2 l4))))))
  obtain ⟨out, guard, _, intersects, contained, outside, whole, _, _, _, _, mem⟩ :=
    rankArcRangeGuard_steps (σ := loaded) (tape := tape) (cursor := cursor)
      (by simp [loaded, s7, s6, s5, s4, s3, Store.writeWord])
      (by simp [loaded, s7, s6, s5, Store.writeWord])
      (by simp [loaded, s7, s6, Store.writeWord])
      (by simp [loaded]) loFit hiFit nodeLoFit nodeHiFit oneFit
  have exec : Exec tape (guardRankArcNode queryHeader) σ cursor 16 (.normal out cursor) :=
    Exec.seqNormal loads guard
  refine ⟨out, exec, ?_, outside, whole, mem, (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt addressFit), intersects, contained⟩
  simpa [Reaches] using exec.compile_correct (guardRankArcNode queryHeader).toProgram 0
    (guardRankArcNode queryHeader).contains_toProgram

#print axioms guardRankArcNode_steps

end BaselineAudit
