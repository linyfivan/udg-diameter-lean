module

public import RedBlueArcAudit
public import RamWordExec
import all RealRam

namespace UDG.Ram

@[expose] public def Store.writeRegisterValue {w : ℕ} (σ : Store w) (dst : Register)
    (value : Value w) : Store w :=
  {σ with reg := fun r ↦ if r = dst then some value else σ.reg r}

@[simp] public theorem Store.writeRegisterValue_same {w : ℕ} (σ : Store w)
    (dst : Register) (value : Value w) :
    (σ.writeRegisterValue dst value).reg dst = some value := by simp [Store.writeRegisterValue]

@[simp] public theorem Store.writeRegisterValue_memory {w : ℕ} (σ : Store w)
    (dst : Register) (value : Value w) :
    (σ.writeRegisterValue dst value).memory = σ.memory := rfl

namespace Exec

variable {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}

public theorem realConstant (dst : Register) (value : ℚ) :
    Exec tape (.prim (.realConst dst value)) σ cursor 1
      (.normal (σ.writeRegisterValue dst (.real (value : ℝ))) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRegisterValue, setReg]

public theorem realBinaryValue (op : RealBinaryOp) (dst left right : Register)
    {a b : ℝ} {value : Value w} (ha : σ.reg left = some (.real a)) (hb : σ.reg right = some (.real b))
    (eval : evalRealBinary op (.real a) (.real b) = some value) :
    Exec tape (.prim (.realBinary op dst left right)) σ cursor 1
      (.normal (σ.writeRegisterValue dst value) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRegisterValue, setReg, registerResult, ha, hb, eval]

public theorem realUnaryValue (op : RealUnaryOp) (dst src : Register)
    {a : ℝ} {value : Value w} (ha : σ.reg src = some (.real a))
    (eval : evalRealUnary op (.real a) = some value) :
    Exec tape (.prim (.realUnary op dst src)) σ cursor 1
      (.normal (σ.writeRegisterValue dst value) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRegisterValue, setReg, registerResult, ha, eval]

end Exec
end UDG.Ram

namespace BaselineAudit

open UDG.Ram

@[expose] public def evaluateRedArc : Stmt :=
  .seq (.prim (.realBinary .sub 3 0 1))
    (.seq (.prim (.realBinary .mul 3 3 3))
      (.seq (.prim (.realConst 4 1))
        (.seq (.prim (.realBinary .sub 3 4 3))
          (.seq (.prim (.realConst 5 0))
            (.seq (.prim (.realBinary .le 6 5 3))
              (.ite 6 (.prim (.wordConst 7 0))
                (.seq (.prim (.realUnary .sqrt 7 3)) (.prim (.realBinary .add 7 2 7)))))))))

public theorem evaluateRedArc_steps {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    {x a b : ℝ} (query : σ.reg 0 = some (.real x)) (redX : σ.reg 1 = some (.real a))
    (redY : σ.reg 2 = some (.real b)) (width : 1 < 2 ^ w) :
    let feasible := 0 ≤ 1 - (x - a) ^ 2
    ∃ out : Store w,
      Exec tape evaluateRedArc σ cursor 9 (.normal out cursor) ∧
      Steps (machineStep evaluateRedArc.toProgram) tape (σ.at 0) cursor 9
        (out.at evaluateRedArc.size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide feasible)) ∧
      (feasible → out.reg 7 = some (.real (unitArcHeight a b x))) ∧
      (¬feasible → out.reg 7 = some (.word 0)) ∧ out.memory = σ.memory ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 := by
  let diff := x - a
  let rad := 1 - diff ^ 2
  let s₁ := σ.writeRegisterValue 3 (.real diff)
  let s₂ := s₁.writeRegisterValue 3 (.real (diff ^ 2))
  let s₃ := s₂.writeRegisterValue 4 (.real 1)
  let s₄ := s₃.writeRegisterValue 3 (.real rad)
  let s₅ := s₄.writeRegisterValue 5 (.real 0)
  let ready := s₅.writeRegisterValue 6 (comparisonWord w (decide (0 ≤ rad)))
  have e₁ : Exec tape (.prim (.realBinary .sub 3 0 1)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.realBinaryValue .sub 3 0 1 query redX rfl
  have e₂ : Exec tape (.prim (.realBinary .mul 3 3 3)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.realBinaryValue .mul 3 3 3 (a := diff) (b := diff) (by simp [s₁]) (by simp [s₁]) (by simp [evalRealBinary, pow_two])
  have e₃ : Exec tape (.prim (.realConst 4 1)) s₂ cursor 1 (.normal s₃ cursor) := by
    simpa [s₃] using (Exec.realConstant (σ := s₂) (tape := tape) (cursor := cursor) 4 1)
  have e₄ : Exec tape (.prim (.realBinary .sub 3 4 3)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.realBinaryValue .sub 3 4 3 (a := 1) (b := diff ^ 2) (by simp [s₃]) (by simp [s₃, s₂, Store.writeRegisterValue]) rfl
  have e₅ : Exec tape (.prim (.realConst 5 0)) s₄ cursor 1 (.normal s₅ cursor) := by
    simpa [s₅] using (Exec.realConstant (σ := s₄) (tape := tape) (cursor := cursor) 5 0)
  have e₆ : Exec tape (.prim (.realBinary .le 6 5 3)) s₅ cursor 1 (.normal ready cursor) :=
    Exec.realBinaryValue .le 6 5 3 (a := 0) (b := rad) (by simp [s₅]) (by simp [s₅, s₄, Store.writeRegisterValue]) rfl
  have compile {out : Store w} (run : Exec tape evaluateRedArc σ cursor 9 (.normal out cursor)) :
      Steps (machineStep evaluateRedArc.toProgram) tape (σ.at 0) cursor 9
        (out.at evaluateRedArc.size) cursor := by
    simpa [Reaches] using run.compile_correct evaluateRedArc.toProgram 0 evaluateRedArc.contains_toProgram
  by_cases ok : 0 ≤ rad
  · let rooted := ready.writeRegisterValue 7 (.real (Real.sqrt rad))
    let out := rooted.writeRegisterValue 7 (.real (unitArcHeight a b x))
    have test : ready.reg 6 = some (.word 1) := by simp [ready, comparisonWord, ok]
    have nonzero : (1 : BitVec w) ≠ 0 := by
      intro h
      have eq := congrArg BitVec.toNat h
      change 1 % 2 ^ w = 0 at eq
      rw [Nat.mod_eq_of_lt width] at eq
      contradiction
    have sqrt : Exec tape (.prim (.realUnary .sqrt 7 3)) ready cursor 1 (.normal rooted cursor) :=
      Exec.realUnaryValue .sqrt 7 3 (a := rad) (by simp [ready, s₅, s₄, Store.writeRegisterValue])
        (by simp [evalRealUnary, ok])
    have above : Exec tape (.prim (.realBinary .add 7 2 7)) rooted cursor 1 (.normal out cursor) :=
      Exec.realBinaryValue .add 7 2 7 (a := b) (b := Real.sqrt rad)
        (by simpa [rooted, ready, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue] using redY)
        (by simp [rooted]) (by rfl)
    have run : Exec tape evaluateRedArc σ cursor 9 (.normal out cursor) :=
      Exec.seqNormal e₁ (Exec.seqNormal e₂ (Exec.seqNormal e₃ (Exec.seqNormal e₄
        (Exec.seqNormal e₅ (Exec.seqNormal e₆ (Exec.iteNonzero test nonzero (Exec.seqNormal sqrt above)))))))
    refine ⟨out, run, compile run, by simp [out, rooted, ready, Store.writeRegisterValue, rad, diff],
      fun _ ↦ by simp [out], fun no ↦ False.elim (no ok), rfl, ?_⟩
    simp [out, rooted, ready, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue]
  · let out := ready.writeWord 7 0
    have test : ready.reg 6 = some (.word 0) := by simp [ready, comparisonWord, ok]
    have clear : Exec tape (.prim (.wordConst 7 0)) ready cursor 1 (.normal out cursor) :=
      Exec.wordConst 7 (Nat.two_pow_pos w)
    have run : Exec tape evaluateRedArc σ cursor 9 (.normal out cursor) :=
      Exec.seqNormal e₁ (Exec.seqNormal e₂ (Exec.seqNormal e₃ (Exec.seqNormal e₄
        (Exec.seqNormal e₅ (Exec.seqNormal e₆ (Exec.iteZeroNormal test clear))))))
    refine ⟨out, run, compile run, by simp [out, ready, Store.writeWord, rad, diff],
      fun yes ↦ False.elim (ok yes), fun _ ↦ by simp [out], rfl, ?_⟩
    simp [out, ready, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord]

#print axioms evaluateRedArc_steps

end BaselineAudit
