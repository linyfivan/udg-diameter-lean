module

public import RamWordExec
import all IntervalSearchAudit
import all IntervalSelectProbeAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def rankArcRangeGuard : Stmt :=
  .seq (.prim (.wordBinary .lt 4 0 1))
    (.seq (.prim (.wordBinary .lt 5 2 1))
      (.seq (.prim (.wordBinary .and 6 4 5))
        (.seq (.prim (.wordBinary .lt 4 0 3))
          (.seq (.prim (.wordBinary .and 6 6 4))
            (.seq (.prim (.wordBinary .le 4 0 2))
              (.seq (.prim (.wordBinary .le 5 3 1))
                (.prim (.wordBinary .and 7 4 5))))))))

private theorem eval_range_flag_and {w : ℕ} (p q : Prop) [Decidable p] [Decidable q] :
    evalWordBinary (w := w) .and (.word (if p then 1 else 0)) (.word (if q then 1 else 0)) =
      some (.word (if p ∧ q then 1 else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [evalWordBinary, hp, hq]

public theorem rankArcRangeGuard_steps {w lo hi nodeLo nodeHi : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (lower : σ.reg 0 = some (.word (BitVec.ofNat w lo)))
    (upper : σ.reg 1 = some (.word (BitVec.ofNat w hi)))
    (nodeLower : σ.reg 2 = some (.word (BitVec.ofNat w nodeLo)))
    (nodeUpper : σ.reg 3 = some (.word (BitVec.ofNat w nodeHi)))
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w)
    (nodeLoFit : nodeLo < 2 ^ w) (nodeHiFit : nodeHi < 2 ^ w) (oneFit : 1 < 2 ^ w) :
    ∃ out : Store w, Exec tape rankArcRangeGuard σ cursor 8 (.normal out cursor) ∧
      Steps (machineStep rankArcRangeGuard.toProgram) tape (σ.at 0) cursor 8
        (out.at rankArcRangeGuard.size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide (lo < hi ∧ nodeLo < hi ∧ lo < nodeHi))) ∧
      out.reg 7 = some (comparisonWord w (decide (lo ≤ nodeLo ∧ nodeHi ≤ hi))) ∧
      (out.reg 6 = some (.word 0) ↔ hi ≤ lo ∨ hi ≤ nodeLo ∨ nodeHi ≤ lo) ∧
      (out.reg 7 = some (.word 1) ↔ lo ≤ nodeLo ∧ nodeHi ≤ hi) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = σ.reg 3 ∧ out.memory = σ.memory := by
  let s₁ := σ.writeWord 4 (if lo < hi then 1 else 0)
  let s₂ := s₁.writeWord 5 (if nodeLo < hi then 1 else 0)
  let s₃ := s₂.writeWord 6 (if lo < hi ∧ nodeLo < hi then 1 else 0)
  let s₄ := s₃.writeWord 4 (if lo < nodeHi then 1 else 0)
  let s₅ := s₄.writeWord 6 (if (lo < hi ∧ nodeLo < hi) ∧ lo < nodeHi then 1 else 0)
  let s₆ := s₅.writeWord 4 (if lo ≤ nodeLo then 1 else 0)
  let s₇ := s₆.writeWord 5 (if nodeHi ≤ hi then 1 else 0)
  let out := s₇.writeWord 7 (if lo ≤ nodeLo ∧ nodeHi ≤ hi then 1 else 0)
  have nonempty : Exec tape (.prim (.wordBinary .lt 4 0 1)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordBinary .lt 4 0 1 lower upper (eval_lt_nat loFit hiFit)
  have nodeBefore : Exec tape (.prim (.wordBinary .lt 5 2 1)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .lt 5 2 1 (by simpa [s₁, Store.writeWord] using nodeLower)
      (by simpa [s₁, Store.writeWord] using upper) (eval_lt_nat nodeLoFit hiFit)
  have firstAnd : Exec tape (.prim (.wordBinary .and 6 4 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .and 6 4 5 (by simp [s₂, s₁, Store.writeWord]) (by simp [s₂])
      (eval_range_flag_and (lo < hi) (nodeLo < hi))
  have queryBefore : Exec tape (.prim (.wordBinary .lt 4 0 3)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.wordBinary .lt 4 0 3 (by simpa [s₃, s₂, s₁, Store.writeWord] using lower)
      (by simpa [s₃, s₂, s₁, Store.writeWord] using nodeUpper) (eval_lt_nat loFit nodeHiFit)
  have intersect : Exec tape (.prim (.wordBinary .and 6 6 4)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.wordBinary .and 6 6 4 (by simp [s₄, s₃, Store.writeWord]) (by simp [s₄])
      (eval_range_flag_and (lo < hi ∧ nodeLo < hi) (lo < nodeHi))
  have lowerLe : Exec tape (.prim (.wordBinary .le 4 0 2)) s₅ cursor 1 (.normal s₆ cursor) :=
    Exec.wordBinary .le 4 0 2 (by simpa [s₅, s₄, s₃, s₂, s₁, Store.writeWord] using lower)
      (by simpa [s₅, s₄, s₃, s₂, s₁, Store.writeWord] using nodeLower) (eval_le_nat loFit nodeLoFit)
  have upperLe : Exec tape (.prim (.wordBinary .le 5 3 1)) s₆ cursor 1 (.normal s₇ cursor) :=
    Exec.wordBinary .le 5 3 1 (by simpa [s₆, s₅, s₄, s₃, s₂, s₁, Store.writeWord] using nodeUpper)
      (by simpa [s₆, s₅, s₄, s₃, s₂, s₁, Store.writeWord] using upper) (eval_le_nat nodeHiFit hiFit)
  have contained : Exec tape (.prim (.wordBinary .and 7 4 5)) s₇ cursor 1 (.normal out cursor) :=
    Exec.wordBinary .and 7 4 5 (by simp [s₇, s₆, Store.writeWord]) (by simp [s₇])
      (eval_range_flag_and (lo ≤ nodeLo) (nodeHi ≤ hi))
  have run : Exec tape rankArcRangeGuard σ cursor 8 (.normal out cursor) :=
    Exec.seqNormal nonempty (Exec.seqNormal nodeBefore (Exec.seqNormal firstAnd
      (Exec.seqNormal queryBefore (Exec.seqNormal intersect (Exec.seqNormal lowerLe
        (Exec.seqNormal upperLe contained))))))
  have intersectionFlag : out.reg 6 =
      some (comparisonWord w (decide (lo < hi ∧ nodeLo < hi ∧ lo < nodeHi))) := by
    simp [out, s₇, s₆, s₅, Store.writeWord, comparisonWord, and_assoc]
  have containmentFlag : out.reg 7 =
      some (comparisonWord w (decide (lo ≤ nodeLo ∧ nodeHi ≤ hi))) := by
    simp [out, comparisonWord]
  have widthNonzero : w ≠ 0 := by
    intro zero
    subst w
    simp at oneFit
  refine ⟨out, run, ?_, intersectionFlag, containmentFlag, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simpa [Reaches] using
      run.compile_correct rankArcRangeGuard.toProgram 0 rankArcRangeGuard.contains_toProgram
  · have disjoint : (hi ≤ lo ∨ hi ≤ nodeLo ∨ nodeHi ≤ lo) ↔
        ¬ (lo < hi ∧ nodeLo < hi ∧ lo < nodeHi) := by omega
    rw [intersectionFlag, disjoint]
    by_cases hit : lo < hi ∧ nodeLo < hi ∧ lo < nodeHi
    · simp [comparisonWord, hit, widthNonzero]
    · simp [comparisonWord, hit]
  · rw [containmentFlag]
    by_cases inside : lo ≤ nodeLo ∧ nodeHi ≤ hi
    · simp [comparisonWord, inside]
    · simp [comparisonWord, inside, widthNonzero]
  all_goals simp [out, s₇, s₆, s₅, s₄, s₃, s₂, s₁, Store.writeWord]

#print axioms rankArcRangeGuard_steps

end BaselineAudit
