module

public import LowerEnvelopeScanBodyAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def scanEnvelopeProgram (wantMin : Bool) (L : EnvelopeScanLayout) : Stmt :=
  .seq (scanFlag (envelopeSlots L.work)) (.loop 7 (scanBody wantMin (envelopeSlots L.work)))

public theorem scanLoop_exec {w : ℕ} {L : EnvelopeScanLayout} {wantMin : Bool} {R top : ℝ}
    {f g : ℝ → ℝ} {total : List (ℝ × (ℝ × ℝ))} {tape : BitTape} {cursor : ℕ}
    (space : EnvelopeScanSpace w L) (n : ℕ) :
    ∀ (ls rs : List (ℝ × (ℝ × ℝ))) (prev : ℝ) (emitted : List (ℝ × (ℝ × ℝ))) (pL qL pR qR : ℕ)
      (σ : Store w), ls.length + rs.length ≤ n →
      EnvelopeScanReady L wantMin R top f g total ls rs prev emitted pL qL pR qR σ.memory →
      (∃ v : BitVec w, σ.reg 7 = some (.word v) ∧ (v = 0 ↔ ls = [] ∨ rs = [])) →
      ∃ (k : ℕ) (out : Store w),
        Exec tape (.loop 7 (scanBody wantMin (envelopeSlots L.work))) σ cursor k (.normal out cursor) ∧
        k ≤ 206 * (ls.length + rs.length) + 1 ∧
        ArcRecordWords out.memory L.outEnds L.outCenters total ∧
        out.memory (BitVec.ofNat w (L.work + 3)) = some (.word (BitVec.ofNat w (L.outEnds + total.length))) ∧
        RankArcMemoryPreserved L.writes σ.memory out.memory := by
  induction n with
  | zero =>
    intro ls rs prev emitted pL qL pR qR σ size ready ⟨v, test, flag⟩
    have lsNil : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
    have zero : v = 0 := flag.mpr (Or.inl lsNil)
    subst lsNil zero
    have done : emitted = total := by simpa [scanLowerEnvelopes_nil_left] using ready.owed
    subst done
    exact ⟨1, σ, Exec.loopExit test, by omega, ready.outWords, ready.endCursor,
      RankArcMemoryPreserved.refl _ _⟩
  | succ n ih =>
    intro ls rs prev emitted pL qL pR qR σ size ready ⟨v, test, flag⟩
    by_cases stop : ls = [] ∨ rs = []
    · have zero : v = 0 := flag.mpr stop
      subst zero
      have done : emitted = total := by
        rcases stop with h | h <;> subst h <;>
          simpa [scanLowerEnvelopes_nil_left, scanLowerEnvelopes_nil_right] using ready.owed
      subst done
      exact ⟨1, σ, Exec.loopExit test, by omega, ready.outWords, ready.endCursor,
        RankArcMemoryPreserved.refl _ _⟩
    · have nonzero : v ≠ 0 := fun h ↦ stop (flag.mp h)
      obtain ⟨l, ls', rfl⟩ := List.exists_cons_of_ne_nil (fun h ↦ stop (Or.inl h))
      obtain ⟨r, rs', rfl⟩ := List.exists_cons_of_ne_nil (fun h ↦ stop (Or.inr h))
      obtain ⟨k1, mid, pL', qL', pR', qR', body, cost, ready', flag', kept⟩ :=
        scanBody_step (tape := tape) (cursor := cursor) space ready
      have shrink := scanAdvance_length l r ls' rs'
      obtain ⟨k2, out, loop, cost2, words, endCell, kept2⟩ :=
        ih _ _ _ _ _ _ _ _ mid (by simp only [List.length_cons] at size shrink ⊢; omega) ready' flag'
      refine ⟨k1 + 2 + k2, out, Exec.loopNormal test nonzero body loop, ?_, words, endCell,
        fun a aFits clean ↦ (kept2 a aFits clean).trans (kept a aFits clean)⟩
      have bound := Nat.mul_le_mul_left 206 shrink
      simp only [List.length_cons] at bound ⊢
      omega

set_option maxHeartbeats 1000000 in

public theorem scanEnvelopeProgram_steps {w : ℕ} {L : EnvelopeScanLayout} {wantMin : Bool}
    {R lo top : ℝ} {f g : ℝ → ℝ} {left right : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (space : EnvelopeScanSpace w L)
    (leftFit : left.length ≤ L.leftCap) (rightFit : right.length ≤ L.rightCap)
    (room : 2 * (left.length + right.length) ≤ L.outCap)
    (leftValid : arcEndListValid (representsLowerHeight R f) lo top left)
    (rightValid : arcEndListValid (representsLowerHeight R g) lo top right)
    (loCell : σ.memory (BitVec.ofNat w L.work) = some (.real lo))
    (radiusCell : σ.memory (BitVec.ofNat w (L.work + 2)) = some (.real R))
    (endCell : σ.memory (BitVec.ofNat w (L.work + 3)) = some (.word (BitVec.ofNat w L.outEnds)))
    (centerCell : σ.memory (BitVec.ofNat w (L.work + 4)) = some (.word (BitVec.ofNat w L.outCenters)))
    (leftEndCell : σ.memory (BitVec.ofNat w (L.work + 5)) = some (.word (BitVec.ofNat w L.leftEnds)))
    (leftCenterCell : σ.memory (BitVec.ofNat w (L.work + 6)) = some (.word (BitVec.ofNat w L.leftCenters)))
    (leftCountCell : σ.memory (BitVec.ofNat w (L.work + 7)) = some (.word (BitVec.ofNat w left.length)))
    (rightEndCell : σ.memory (BitVec.ofNat w (L.work + 8)) = some (.word (BitVec.ofNat w L.rightEnds)))
    (rightCenterCell : σ.memory (BitVec.ofNat w (L.work + 9)) = some (.word (BitVec.ofNat w L.rightCenters)))
    (rightCountCell : σ.memory (BitVec.ofNat w (L.work + 10)) = some (.word (BitVec.ofNat w right.length)))
    (leftWords : ArcRecordWords σ.memory L.leftEnds L.leftCenters left)
    (rightWords : ArcRecordWords σ.memory L.rightEnds L.rightCenters right) :
    let result := mergeLowerEnvelopeLists wantMin R lo left right
    let program := scanEnvelopeProgram wantMin L
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      ArcRecordWords out.memory L.outEnds L.outCenters result ∧
      out.memory (BitVec.ofNat w (L.work + 3)) = some (.word (BitVec.ofNat w (L.outEnds + result.length))) ∧
      arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo top result ∧
      result.length ≤ 2 * (left.length + right.length) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory ∧
      k ≤ 206 * (left.length + right.length) + 9 := by
  intro result program
  obtain ⟨w1, w2, w3, w4⟩ := space.inputsAboveWork
  obtain ⟨o1, o2, o3, o4⟩ := space.inputsBelowOut
  have o5 := space.outOrdered
  have oCF := space.outCentersFit
  have three := space.wordFits
  have eq : result = scanLowerEnvelopes wantMin R lo left right := mergeLowerEnvelopeLists_eq_scan _ _ _ _ _
  have ready : EnvelopeScanReady L wantMin R top f g result left right lo [] L.leftEnds L.leftCenters
      L.rightEnds L.rightCenters σ.memory :=
    ⟨loCell, radiusCell, by simpa using endCell, by simpa using centerCell, leftEndCell, leftCenterCell,
      leftCountCell, rightEndCell, rightCenterCell, rightCountCell, leftWords, rightWords, trivial,
      ⟨le_rfl, by omega, le_rfl, by omega⟩, ⟨le_rfl, by omega, le_rfl, by omega⟩, by simpa using room,
      leftValid, rightValid, by simpa using eq.symm⟩
  obtain ⟨s1, e1, m1, v, r7, flag⟩ := scanFlag_exec (S := envelopeSlots L.work) (tape := tape) (cursor := cursor)
    (nL := left.length) (nR := right.length) (by omega) (show L.work + 7 < 2 ^ w by omega)
    (show L.work + 10 < 2 ^ w by omega) (by omega) (by omega) leftCountCell rightCountCell
  rw [← m1] at ready
  obtain ⟨k, out, loop, cost, words, endOut, kept⟩ := scanLoop_exec (tape := tape) (cursor := cursor) space
    (left.length + right.length) left right lo [] L.leftEnds L.leftCenters L.rightEnds L.rightCenters s1
    le_rfl ready ⟨v, r7, by simpa [List.length_eq_zero_iff] using flag⟩
  have run : Exec tape program σ cursor (8 + k) (.normal out cursor) := Exec.seqNormal e1 loop
  obtain ⟨valid, size⟩ := mergeLowerEnvelopeLists_spec wantMin R lo top f g left right leftValid rightValid
  refine ⟨8 + k, out, run, ?_, words, endOut, valid, size, ?_, by omega⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · intro a aFits clean
    rw [kept a aFits clean, m1]

#print axioms scanLoop_exec
#print axioms scanEnvelopeProgram_steps

end BaselineAudit
