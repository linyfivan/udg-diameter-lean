module

public import ArcEndpointSearchRamAudit
public import IndexedLowerArcRamAudit
import all ArcEndpointSearchRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure SavedArcFieldHeader {w : ℕ} (header centerBase : ℕ) (R : ℝ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : header + 1 < 2 ^ w
  radiusCell : memory (BitVec.ofNat w header) = some (.real R)
  centerBaseCell : memory (BitVec.ofNat w (header + 1)) = some (.word (BitVec.ofNat w centerBase))

@[expose] public def prepareSavedArcField (header : ℕ) : Stmt :=
  .seq (.prim (.wordBinary .add 3 0 1))
    (.seq (.prim (.realConst 4 0))
      (.seq (.prim (.realBinary .add 1 2 4))
        (.seq (.prim (.wordConst 4 header))
          (.seq (.prim (.load .real 0 4))
            (.seq (.prim (.wordConst 4 (header + 1))) (.prim (.load .word 2 4)))))))

public theorem prepareSavedArcField_exec {w header centerBase rank endBase : ℕ} {R x : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (metadata : SavedArcFieldHeader header centerBase R σ.memory)
    (regs : RealCutRegisters σ rank 0 x endBase) :
    ∃ out : Store w, Exec tape (prepareSavedArcField header) σ cursor 7 (.normal out cursor) ∧
      out.reg 0 = some (.real R) ∧ out.reg 1 = some (.real x) ∧
      out.reg 2 = some (.word (BitVec.ofNat w centerBase)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w rank)) ∧ out.memory = σ.memory := by
  let s₁ := σ.writeWord 3 (BitVec.ofNat w rank)
  let s₂ := s₁.writeRegisterValue 4 (.real 0)
  let s₃ := s₂.writeRegisterValue 1 (.real x)
  let s₄ := s₃.writeWord 4 (BitVec.ofNat w header)
  let s₅ := s₄.writeRegisterValue 0 (.real R)
  let s₆ := s₅.writeWord 4 (BitVec.ofNat w (header + 1))
  let out := s₆.writeWord 2 (BitVec.ofNat w centerBase)
  have moveRank : Exec tape (.prim (.wordBinary .add 3 0 1)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.wordBinary .add 3 0 1 (a := BitVec.ofNat w rank) (b := 0) regs.lower
      (by simpa using regs.length) (by simp [evalWordBinary])
  have realZero : Exec tape (.prim (.realConst 4 0)) s₁ cursor 1 (.normal s₂ cursor) := by
    simpa [s₂] using (Exec.realConstant (σ := s₁) (tape := tape) (cursor := cursor) 4 0)
  have moveX : Exec tape (.prim (.realBinary .add 1 2 4)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.realBinaryValue .add 1 2 4 (a := x) (b := 0)
      (by simp [s₂, s₁, Store.writeRegisterValue, Store.writeWord, regs.queryReg]) (by simp [s₂])
      (by simp [evalRealBinary])
  have ptrRadius : Exec tape (.prim (.wordConst 4 header)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.wordConst 4 ((Nat.lt_succ_self header).trans metadata.capacity)
  have readRadius : Exec tape (.prim (.load .real 0 4)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.loadRealValue 0 4 (addr := BitVec.ofNat w header) (by simp [s₄]) metadata.radiusCell
  have ptrCenters : Exec tape (.prim (.wordConst 4 (header + 1))) s₅ cursor 1 (.normal s₆ cursor) :=
    Exec.wordConst 4 metadata.capacity
  have readCenters : Exec tape (.prim (.load .word 2 4)) s₆ cursor 1 (.normal out cursor) :=
    Exec.loadWord 2 4 (addr := BitVec.ofNat w (header + 1)) (by simp [s₆]) metadata.centerBaseCell
  refine ⟨out, Exec.seqNormal moveRank (Exec.seqNormal realZero (Exec.seqNormal moveX
    (Exec.seqNormal ptrRadius (Exec.seqNormal readRadius (Exec.seqNormal ptrCenters readCenters))))),
    ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, s₆, s₅, s₄, s₃, s₂, s₁, Store.writeRegisterValue, Store.writeWord]

@[expose] public def evaluateSavedArcField (header : ℕ) : Stmt :=
  .seq realCutSearch (.seq (prepareSavedArcField header) evaluateIndexedLowerArc)

public theorem evaluateSavedArcField_steps {w header centerBase endBase : ℕ}
    {R lo hi x : ℝ} {f : ℝ → ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (pieces : List (ℝ × (ℝ × ℝ)))
    (valid : arcEndListValid (representsLowerHeight R f) lo hi pieces)
    (positive : lo < hi) (point : x ∈ Icc lo hi)
    (endpoints : RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length σ.memory)
    (centers : RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1)
      (fun i ↦ (pieces.get i).2.2) σ.memory)
    (metadata : SavedArcFieldHeader header centerBase R σ.memory)
    (regs : RealCutRegisters σ 0 pieces.length x endBase) :
    ∃ (searchCost : ℕ) (i : Fin pieces.length) (out : Store w),
      Exec tape (evaluateSavedArcField header) σ cursor (searchCost + 22) (.normal out cursor) ∧
      Steps (machineStep (evaluateSavedArcField header).toProgram) tape (σ.at 0) cursor
        (searchCost + 22) (out.at (evaluateSavedArcField header).size) cursor ∧
      arcEndLookup x pieces = some (pieces.get i) ∧ x ≤ (pieces.get i).1 ∧
      (∀ j < i.val, arcSavedEndpoint pieces j < x) ∧
      out.reg 6 = some (.word 1) ∧ out.reg 7 = some (.real (f x)) ∧
      out.reg 0 = some (.real R) ∧ out.reg 1 = some (.real x) ∧ out.memory = σ.memory ∧
      searchCost + 22 ≤ 13 * Nat.clog 2 (pieces.length + 1) + 23 := by
  obtain ⟨rank, p, rankFit, atRank, lookup, stop, comparison⟩ :=
    arcEndLookup_index (representsLowerHeight R f) pieces valid positive point
  let i : Fin pieces.length := ⟨rank, rankFit⟩
  rw [getElem?_pos pieces rank rankFit] at atRank
  have selected : pieces.get i = p := Option.some.inj atRank
  obtain ⟨q, _, sameLookup, represented⟩ :=
    arcEndLookup_spec (representsLowerHeight R f) pieces valid positive point
  rw [lookup] at sameLookup
  have correct : representsLowerHeight R f (pieces.get i).2 x := by
    rw [selected, Option.some.inj sameLookup]
    exact represented
  have cutEq : (prefixCut (fun j ↦ decide (arcSavedEndpoint pieces j < x)) 0 pieces.length).1 = rank :=
    prefixCut_eq _ 0 pieces.length rank (Nat.zero_le _) (by simpa using rankFit.le)
      (fun j _ hi ↦ by
        rw [decide_eq_decide]
        exact comparison j (by simpa using hi))
  have capacity := centers.capacity
  obtain ⟨searchCost, found, search, searchRegs, _, searchMemory, searchBound⟩ :=
    realCutSearch_exec (tape := tape) (cursor := cursor) endpoints regs (by simp) (by omega) (by omega)
  rw [cutEq] at searchRegs
  obtain ⟨ready, setup, inRadius, inQuery, pointer, index, setupMemory⟩ :=
    prepareSavedArcField_exec (tape := tape) (cursor := cursor) (searchMemory ▸ metadata) searchRegs
  have readyMemory := setupMemory.trans searchMemory
  obtain ⟨out, eval, _, _, guard, value, _, evalMemory, keepsR, keepsX, _, _⟩ :=
    evaluateIndexedLowerArc_steps (tape := tape) (cursor := cursor) i (readyMemory ▸ centers)
      inRadius inQuery pointer index
  have run : Exec tape (evaluateSavedArcField header) σ cursor (searchCost + 22) (.normal out cursor) :=
    Exec.seqNormal search (Exec.seqNormal setup eval)
  have compiled : Steps (machineStep (evaluateSavedArcField header).toProgram) tape (σ.at 0) cursor
      (searchCost + 22) (out.at (evaluateSavedArcField header).size) cursor := by
    simpa [Reaches] using run.compile_correct (evaluateSavedArcField header).toProgram 0
      (evaluateSavedArcField header).contains_toProgram
  have finalHeight := value correct.1
  rw [correct.2] at finalHeight
  have digits : pieces.length < 2 ^ Nat.clog 2 (pieces.length + 1) :=
    (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  have probes := prefixCut_probes_le (fun j ↦ decide (arcSavedEndpoint pieces j < x)) 0
    pieces.length (Nat.clog 2 (pieces.length + 1)) digits
  rw [← selected] at lookup stop
  exact ⟨searchCost, i, out, run, compiled, lookup, stop,
    fun j earlier ↦ (comparison j (earlier.trans rankFit)).2 earlier,
    guard.mpr correct.1, finalHeight, keepsR.trans inRadius, keepsX.trans inQuery,
    evalMemory.trans readyMemory, by omega⟩

#print axioms prepareSavedArcField_exec
#print axioms evaluateSavedArcField_steps

end BaselineAudit
