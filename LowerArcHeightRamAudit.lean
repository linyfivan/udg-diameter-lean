module

public import LowerCircularArcAudit
public import RedBlueArcRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def evaluateLowerArc : Stmt :=
  .seq (.prim (.realBinary .sub 4 1 2))
    (.seq (.prim (.realBinary .mul 4 4 4))
      (.seq (.prim (.realBinary .sub 4 0 4))
        (.seq (.prim (.realConst 5 0))
          (.seq (.prim (.realBinary .le 6 5 4))
            (.ite 6 (.prim (.wordConst 7 0))
              (.seq (.prim (.realUnary .sqrt 7 4)) (.prim (.realBinary .sub 7 3 7))))))))

public theorem evaluateLowerArc_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {R x a b : ℝ} (radius : σ.reg 0 = some (.real R)) (query : σ.reg 1 = some (.real x))
    (centerX : σ.reg 2 = some (.real a)) (centerY : σ.reg 3 = some (.real b))
    (width : 1 < 2 ^ w) :
    let feasible := 0 ≤ R - (x - a) ^ 2
    ∃ out : Store w,
      Exec tape evaluateLowerArc σ cursor 8 (.normal out cursor) ∧
      Steps (machineStep evaluateLowerArc.toProgram) tape (σ.at 0) cursor 8
        (out.at evaluateLowerArc.size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide feasible)) ∧
      (out.reg 6 = some (.word 1) ↔ feasible) ∧
      (feasible → out.reg 7 = some (.real (lowerCircularArc R a b x))) ∧
      (¬feasible → out.reg 7 = some (.word 0)) ∧
      out.memory = σ.memory ∧ out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 := by
  let diff := x - a
  let rad := R - diff ^ 2
  let s₁ := σ.writeRegisterValue 4 (.real diff)
  let s₂ := s₁.writeRegisterValue 4 (.real (diff ^ 2))
  let s₃ := s₂.writeRegisterValue 4 (.real rad)
  let s₄ := s₃.writeRegisterValue 5 (.real 0)
  let ready := s₄.writeRegisterValue 6 (comparisonWord w (decide (0 ≤ rad)))
  have diffStep : Exec tape (.prim (.realBinary .sub 4 1 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.realBinaryValue .sub 4 1 2 query centerX rfl
  have squareStep : Exec tape (.prim (.realBinary .mul 4 4 4)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.realBinaryValue .mul 4 4 4 (a := diff) (b := diff) (by simp [s₁]) (by simp [s₁])
      (by simp [evalRealBinary, pow_two])
  have radStep : Exec tape (.prim (.realBinary .sub 4 0 4)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.realBinaryValue .sub 4 0 4 (a := R) (b := diff ^ 2)
      (by simp [s₂, s₁, Store.writeRegisterValue, radius]) (by simp [s₂]) rfl
  have zeroStep : Exec tape (.prim (.realConst 5 0)) s₃ cursor 1 (.normal s₄ cursor) := by
    simpa [s₄] using (Exec.realConstant (σ := s₃) (tape := tape) (cursor := cursor) 5 0)
  have cmpStep : Exec tape (.prim (.realBinary .le 6 5 4)) s₄ cursor 1 (.normal ready cursor) :=
    Exec.realBinaryValue .le 6 5 4 (a := 0) (b := rad)
      (by simp [s₄]) (by simp [s₄, s₃, Store.writeRegisterValue]) rfl
  have complete {out : Store w}
      (tail : Exec tape (.ite 6 (.prim (.wordConst 7 0))
        (.seq (.prim (.realUnary .sqrt 7 4)) (.prim (.realBinary .sub 7 3 7))))
        ready cursor 3 (.normal out cursor)) :
      Exec tape evaluateLowerArc σ cursor 8 (.normal out cursor) ∧
        Steps (machineStep evaluateLowerArc.toProgram) tape (σ.at 0) cursor 8
          (out.at evaluateLowerArc.size) cursor := by
    have run : Exec tape evaluateLowerArc σ cursor 8 (.normal out cursor) :=
      Exec.seqNormal diffStep (Exec.seqNormal squareStep (Exec.seqNormal radStep
        (Exec.seqNormal zeroStep (Exec.seqNormal cmpStep tail))))
    refine ⟨run, ?_⟩
    simpa [Reaches] using run.compile_correct evaluateLowerArc.toProgram 0
      evaluateLowerArc.contains_toProgram
  have nonzero : (1 : BitVec w) ≠ 0 := by
    intro eq
    have val := congrArg BitVec.toNat eq
    change 1 % 2 ^ w = 0 at val
    rw [Nat.mod_eq_of_lt width] at val
    contradiction
  change ∃ out : Store w, _ ∧ _ ∧
    out.reg 6 = some (comparisonWord w (decide (0 ≤ rad))) ∧
    (out.reg 6 = some (.word 1) ↔ 0 ≤ rad) ∧
    ((0 ≤ rad) → out.reg 7 = some (.real (lowerCircularArc R a b x))) ∧
    (¬(0 ≤ rad) → out.reg 7 = some (.word 0)) ∧ _
  by_cases ok : 0 ≤ rad
  · let rooted := ready.writeRegisterValue 7 (.real (Real.sqrt rad))
    let out := rooted.writeRegisterValue 7 (.real (lowerCircularArc R a b x))
    have test : ready.reg 6 = some (.word 1) := by simp [ready, comparisonWord, ok]
    have sqrtStep : Exec tape (.prim (.realUnary .sqrt 7 4)) ready cursor 1 (.normal rooted cursor) :=
      Exec.realUnaryValue .sqrt 7 4 (a := rad)
        (by simp [ready, s₄, s₃, Store.writeRegisterValue]) (by simp [evalRealUnary, ok])
    have heightStep : Exec tape (.prim (.realBinary .sub 7 3 7)) rooted cursor 1 (.normal out cursor) :=
      Exec.realBinaryValue .sub 7 3 7 (a := b) (b := Real.sqrt rad)
        (by simp [rooted, ready, s₄, s₃, s₂, s₁, Store.writeRegisterValue, centerY])
        (by simp [rooted]) rfl
    obtain ⟨run, steps⟩ := complete (Exec.iteNonzero test nonzero (Exec.seqNormal sqrtStep heightStep))
    have flag : out.reg 6 = some (.word 1) := by
      simpa [out, rooted, Store.writeRegisterValue] using test
    refine ⟨out, run, steps, by simp [comparisonWord, ok, flag], by simp [ok, flag],
      fun _ ↦ by simp [out], fun no ↦ (no ok).elim, ?_⟩
    simp [out, rooted, ready, s₄, s₃, s₂, s₁, Store.writeRegisterValue]
  · let out := ready.writeWord 7 0
    have test : ready.reg 6 = some (.word 0) := by simp [ready, comparisonWord, ok]
    have clear : Exec tape (.prim (.wordConst 7 0)) ready cursor 1 (.normal out cursor) :=
      Exec.wordConst 7 (Nat.two_pow_pos w)
    obtain ⟨run, steps⟩ := complete (Exec.iteZeroNormal test clear)
    have flag : out.reg 6 = some (.word 0) := by simpa [out, Store.writeWord] using test
    refine ⟨out, run, steps, by simp [comparisonWord, ok, flag], ?_,
      fun yes ↦ (ok yes).elim, fun _ ↦ by simp [out], ?_⟩
    · rw [flag]
      constructor
      · intro eq
        have val : (0 : BitVec w) = 1 := Value.word.inj (Option.some.inj eq)
        exact (nonzero val.symm).elim
      · exact fun yes ↦ (ok yes).elim
    · simp [out, ready, s₄, s₃, s₂, s₁, Store.writeWord, Store.writeRegisterValue]

#print axioms evaluateLowerArc_steps

end BaselineAudit
