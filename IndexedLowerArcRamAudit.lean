module

public import LowerArcHeightRamAudit
public import RedBlueIndexedArcAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def loadLowerArcCenter : Stmt :=
  .seq (.prim (.wordConst 5 2)) (.seq (.prim (.wordBinary .mul 4 3 5))
    (.seq (.prim (.wordBinary .add 4 2 4)) (.seq (.prim (.load .real 2 4))
      (.seq (.prim (.wordConst 5 1)) (.seq (.prim (.wordBinary .add 4 4 5))
        (.prim (.load .real 3 4)))))))

private theorem loadLowerArcCenter_exec {w n base : ℕ} {a b : Fin n → ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (i : Fin n) (array : RedCenterMemory base a b σ.memory)
    (pointer : σ.reg 2 = some (.word (BitVec.ofNat w base)))
    (rank : σ.reg 3 = some (.word (BitVec.ofNat w i.val))) :
    ∃ out, Exec tape loadLowerArcCenter σ cursor 7 (.normal out cursor) ∧
      out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧
      out.reg 2 = some (.real (a i)) ∧ out.reg 3 = some (.real (b i)) ∧
      out.memory = σ.memory := by
  let address := base + 2 * i.val
  have capacity := array.capacity
  have rankBound := i.isLt
  let s₁ := σ.writeWord 5 (BitVec.ofNat w 2)
  let s₂ := s₁.writeWord 4 (BitVec.ofNat w (2 * i.val))
  let s₃ := s₂.writeWord 4 (BitVec.ofNat w address)
  let s₄ := s₃.writeRegisterValue 2 (.real (a i))
  let s₅ := s₄.writeWord 5 (BitVec.ofNat w 1)
  let s₆ := s₅.writeWord 4 (BitVec.ofNat w (address + 1))
  let out := s₆.writeRegisterValue 3 (.real (b i))
  have c₂ : Exec tape (.prim (.wordConst 5 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordConst 5 (by omega)
  have offset : Exec tape (.prim (.wordBinary .mul 4 3 5)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.wordBinary .mul 4 3 5 (a := BitVec.ofNat w i.val) (b := BitVec.ofNat w 2)
      (by simpa [s₁, Store.writeWord] using rank) (by simp [s₁])
      (by simp [evalWordBinary, BitVec.ofNat_mul_ofNat, Nat.mul_comm])
  have firstAddress : Exec tape (.prim (.wordBinary .add 4 2 4)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .add 4 2 4 (a := BitVec.ofNat w base) (b := BitVec.ofNat w (2 * i.val))
      (by simpa [s₂, s₁, Store.writeWord] using pointer) (by simp [s₂])
      (by simp [address, evalWordBinary, BitVec.ofNat_add_ofNat])
  have readX : Exec tape (.prim (.load .real 2 4)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.loadRealValue 2 4 (addr := BitVec.ofNat w address) (by simp [s₃]) (array.xCells i)
  have c₁ : Exec tape (.prim (.wordConst 5 1)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.wordConst 5 (by omega)
  have nextAddress : Exec tape (.prim (.wordBinary .add 4 4 5)) s₅ cursor 1 (.normal s₆ cursor) :=
    Exec.wordBinary .add 4 4 5 (a := BitVec.ofNat w address) (b := BitVec.ofNat w 1)
      (by simp [s₅, s₄, s₃, Store.writeWord, Store.writeRegisterValue]) (by simp [s₅])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have readY : Exec tape (.prim (.load .real 3 4)) s₆ cursor 1 (.normal out cursor) :=
    Exec.loadRealValue 3 4 (addr := BitVec.ofNat w (address + 1)) (by simp [s₆]) (array.yCells i)
  refine ⟨out, Exec.seqNormal c₂ (Exec.seqNormal offset (Exec.seqNormal firstAddress
    (Exec.seqNormal readX (Exec.seqNormal c₁ (Exec.seqNormal nextAddress readY))))),
    ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, s₆, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord]

@[expose] public def evaluateIndexedLowerArc : Stmt := .seq loadLowerArcCenter evaluateLowerArc

public theorem evaluateIndexedLowerArc_steps {w n base : ℕ} {a b : Fin n → ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} {R x : ℝ} (i : Fin n)
    (array : RedCenterMemory base a b σ.memory) (radius : σ.reg 0 = some (.real R))
    (query : σ.reg 1 = some (.real x)) (pointer : σ.reg 2 = some (.word (BitVec.ofNat w base)))
    (rank : σ.reg 3 = some (.word (BitVec.ofNat w i.val))) :
    let feasible := 0 ≤ R - (x - a i) ^ 2
    ∃ out : Store w,
      Exec tape evaluateIndexedLowerArc σ cursor 15 (.normal out cursor) ∧
      Steps (machineStep evaluateIndexedLowerArc.toProgram) tape (σ.at 0) cursor 15
        (out.at evaluateIndexedLowerArc.size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide feasible)) ∧
      (out.reg 6 = some (.word 1) ↔ feasible) ∧
      (feasible → out.reg 7 = some (.real (lowerCircularArc R (a i) (b i) x))) ∧
      (¬feasible → out.reg 7 = some (.word 0)) ∧
      out.memory = σ.memory ∧ out.reg 0 = σ.reg 0 ∧ out.reg 1 = σ.reg 1 ∧
      out.reg 2 = some (.real (a i)) ∧ out.reg 3 = some (.real (b i)) := by
  have capacity := array.capacity
  have rankBound := i.isLt
  obtain ⟨loaded, read, inRadius, inQuery, centerX, centerY, memory⟩ :=
    loadLowerArcCenter_exec (tape := tape) (cursor := cursor) i array pointer rank
  obtain ⟨out, evaluate, _, guard, feasibleIff, valid, invalid, unchanged, keep₀, keep₁, keep₂, keep₃⟩ :=
    evaluateLowerArc_steps (tape := tape) (cursor := cursor) (inRadius.trans radius)
      (inQuery.trans query) centerX centerY (by omega)
  have run : Exec tape evaluateIndexedLowerArc σ cursor 15 (.normal out cursor) :=
    Exec.seqNormal read evaluate
  refine ⟨out, run, ?_, guard, feasibleIff, valid, invalid, unchanged.trans memory,
    keep₀.trans inRadius, keep₁.trans inQuery, keep₂.trans centerX, keep₃.trans centerY⟩
  simpa [Reaches] using run.compile_correct evaluateIndexedLowerArc.toProgram 0
    evaluateIndexedLowerArc.contains_toProgram

#print axioms evaluateIndexedLowerArc_steps

end BaselineAudit
