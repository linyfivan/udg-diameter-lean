module

public import RankArcFieldAudit
public import SavedArcFieldRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def OptionalArcFieldMemory {w : ℕ} (header centerBase endBase : ℕ) (R : ℝ)
    (field : Option (List (ℝ × (ℝ × ℝ)))) (memory : BitVec w → Option (Value w)) : Prop :=
  match field with
  | none => True
  | some pieces =>
    RealCutMemory (arcSavedEndpoint pieces) endBase pieces.length memory ∧
    RedCenterMemory centerBase (fun i ↦ (pieces.get i).2.1) (fun i ↦ (pieces.get i).2.2) memory ∧
    SavedArcFieldHeader header centerBase R memory

@[expose] public def OptionalArcFieldResult {w : ℕ} (out : Store w) (value : WithTop ℝ) : Prop :=
  (value = ⊤ ∧ out.reg 6 = some (.word 0) ∧ out.reg 7 = some (.word 0)) ∨
  (∃ height : ℝ, value = (height : WithTop ℝ) ∧
    out.reg 6 = some (.word 1) ∧ out.reg 7 = some (.real height))

@[expose] public def evaluateOptionalArcField (header : ℕ) : Stmt :=
  .ite 1 (.seq (.prim (.wordConst 6 0)) (.prim (.wordConst 7 0))) (evaluateSavedArcField header)

public theorem evaluateOptionalArcField_top_steps {w header : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (empty : σ.reg 1 = some (.word 0)) :
    ∃ out : Store w,
      Exec tape (evaluateOptionalArcField header) σ cursor 4 (.normal out cursor) ∧
      Steps (machineStep (evaluateOptionalArcField header).toProgram) tape (σ.at 0) cursor 4
        (out.at (evaluateOptionalArcField header).size) cursor ∧
      out.reg 6 = some (.word 0) ∧ out.reg 7 = some (.word 0) ∧ out.memory = σ.memory ∧
      ∀ r : Register, r ≠ 6 → r ≠ 7 → out.reg r = σ.reg r := by
  let tagged := σ.writeWord 6 0
  let out := tagged.writeWord 7 0
  have tag : Exec tape (.prim (.wordConst 6 0)) σ cursor 1 (.normal tagged cursor) :=
    Exec.wordConst 6 (Nat.two_pow_pos w)
  have clear : Exec tape (.prim (.wordConst 7 0)) tagged cursor 1 (.normal out cursor) :=
    Exec.wordConst 7 (Nat.two_pow_pos w)
  have run : Exec tape (evaluateOptionalArcField header) σ cursor 4 (.normal out cursor) :=
    Exec.iteZeroNormal empty (Exec.seqNormal tag clear)
  refine ⟨out, run, ?_, by simp [out, tagged, Store.writeWord], by simp [out], rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct (evaluateOptionalArcField header).toProgram 0
      (evaluateOptionalArcField header).contains_toProgram
  · intro r tagReg payloadReg
    simp [out, tagged, Store.writeWord, tagReg, payloadReg]

public theorem evaluateOptionalArcField_steps {w header centerBase endBase : ℕ}
    {R lo hi x : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi) (point : x ∈ Icc lo hi)
    (memory : OptionalArcFieldMemory header centerBase endBase R field σ.memory)
    (regs : RealCutRegisters σ 0 (arcFieldPieceCount field) x endBase) :
    ∃ (k : ℕ) (out : Store w),
      Exec tape (evaluateOptionalArcField header) σ cursor k (.normal out cursor) ∧
      Steps (machineStep (evaluateOptionalArcField header).toProgram) tape (σ.at 0) cursor k
        (out.at (evaluateOptionalArcField header).size) cursor ∧
      OptionalArcFieldResult out (target x) ∧ out.memory = σ.memory ∧
      (match field with
       | none => k = 4
       | some _ => out.reg 0 = some (.real R) ∧ out.reg 1 = some (.real x)) ∧
      k ≤ 13 * Nat.clog 2 (arcFieldPieceCount field + 1) + 24 := by
  cases field with
  | none =>
    have empty : σ.reg 1 = some (.word 0) := by simpa [arcFieldPieceCount] using regs.length
    obtain ⟨out, run, steps, tag, payload, unchanged, _⟩ :=
      evaluateOptionalArcField_top_steps (header := header) (tape := tape) (cursor := cursor) empty
    exact ⟨4, out, run, steps, Or.inl ⟨represents x, tag, payload⟩, unchanged, rfl, by omega⟩
  | some pieces =>
    obtain ⟨height, _, valid, computes⟩ := represents
    obtain ⟨endpoints, centers, metadata⟩ := memory
    have finiteRegs : RealCutRegisters σ 0 pieces.length x endBase := by
      simpa [arcFieldPieceCount] using regs
    have nonempty : pieces.length ≠ 0 := by
      intro lengthZero
      cases pieces with
      | nil => exact positive.ne valid
      | cons p tail => simp at lengthZero
    have capacity := centers.capacity
    have fits : pieces.length < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w pieces.length ≠ 0 := by
      intro zero
      apply nonempty
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using congrArg BitVec.toNat zero
    obtain ⟨searchCost, _, out, finite, _, _, _, _, tag, payload, radius, query, unchanged, bound⟩ :=
      evaluateSavedArcField_steps (tape := tape) (cursor := cursor)
        pieces valid positive point endpoints centers metadata finiteRegs
    have run : Exec tape (evaluateOptionalArcField header) σ cursor (searchCost + 23) (.normal out cursor) :=
      Exec.iteNonzero finiteRegs.length nonzero finite
    refine ⟨searchCost + 23, out, run, ?_, Or.inr ⟨height x, computes x, tag, payload⟩,
      unchanged, ⟨radius, query⟩, ?_⟩
    · simpa [Reaches] using run.compile_correct (evaluateOptionalArcField header).toProgram 0
        (evaluateOptionalArcField header).contains_toProgram
    · simpa [arcFieldPieceCount, Nat.add_assoc] using Nat.add_le_add_right bound 1

#print axioms evaluateOptionalArcField_top_steps
#print axioms evaluateOptionalArcField_steps

end BaselineAudit
