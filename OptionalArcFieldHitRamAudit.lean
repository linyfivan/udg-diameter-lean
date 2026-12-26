module

public import OptionalArcFieldRamAudit
public import ArcFieldHitRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def queryOptionalArcField (header querySlot : ℕ) : Stmt :=
  .seq (evaluateOptionalArcField header)
    (.seq (.prim (.wordConst 4 querySlot))
      (.seq (.prim (.load .real 5 4)) arcFieldHitFromHeight))

public theorem queryOptionalArcField_steps {w header querySlot centerBase endBase : ℕ}
    {R lo hi x query : ℝ} {target : ℝ → WithTop ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (field : Option (List (ℝ × (ℝ × ℝ))))
    (represents : arcFieldRepresents R lo hi field target) (positive : lo < hi) (point : x ∈ Icc lo hi)
    (memory : OptionalArcFieldMemory header centerBase endBase R field σ.memory)
    (regs : RealCutRegisters σ 0 (arcFieldPieceCount field) x endBase)
    (queryFits : querySlot < 2 ^ w) (oneFits : 1 < 2 ^ w)
    (queryCell : σ.memory (BitVec.ofNat w querySlot) = some (.real query)) :
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (queryOptionalArcField header querySlot) σ cursor steps (.normal out cursor) ∧
      Steps (machineStep (queryOptionalArcField header querySlot).toProgram)
        tape (σ.at 0) cursor steps (out.at (queryOptionalArcField header querySlot).size) cursor ∧
      out.reg 6 = some (comparisonWord w (decide (target x ≤ (query : WithTop ℝ)))) ∧
      out.memory = σ.memory ∧ steps ≤ 13 * Nat.clog 2 (arcFieldPieceCount field + 1) + 29 := by
  obtain ⟨first, decoded, eval, _, result, unchanged, _, bound⟩ :=
    evaluateOptionalArcField_steps (tape := tape) (cursor := cursor) field represents positive point memory regs
  let slot := BitVec.ofNat w querySlot
  let addressed := decoded.writeWord 4 slot
  let loaded := addressed.writeRegisterValue 5 (.real query)
  have address : Exec tape (.prim (.wordConst 4 querySlot)) decoded cursor 1 (.normal addressed cursor) :=
    Exec.wordConst 4 queryFits
  have read : Exec tape (.prim (.load .real 5 4)) addressed cursor 1 (.normal loaded cursor) :=
    Exec.loadRealValue 5 4 (addr := slot) (by simp [addressed])
      (by simpa [addressed, unchanged, slot] using queryCell)
  have representation : ∃ h : Option ℝ, target x = (h.map fun r ↦ (r : WithTop ℝ)).getD ⊤ ∧
      loaded.reg 6 = some (comparisonWord w h.isSome) ∧
      ∀ r, h = some r → loaded.reg 7 = some (.real r) := by
    rcases result with ⟨top, tag, _⟩ | ⟨r, finite, tag, height⟩
    · refine ⟨none, top, ?_, fun _ no ↦ by cases no⟩
      simpa [loaded, addressed, Store.writeRegisterValue, Store.writeWord, comparisonWord] using tag
    · refine ⟨some r, finite, ?_, ?_⟩
      · simpa [loaded, addressed, Store.writeRegisterValue, Store.writeWord, comparisonWord] using tag
      · intro z eq
        obtain rfl := Option.some.inj eq
        simpa [loaded, addressed, Store.writeRegisterValue, Store.writeWord] using height
  obtain ⟨h, value, tag, payload⟩ := representation
  obtain ⟨last, out, compare, _, hit, mem, finalCost⟩ :=
    arcFieldHitFromHeight_steps (tape := tape) (cursor := cursor) h query oneFits tag payload
      (fun _ _ ↦ by simp [loaded])
  have run : Exec tape (queryOptionalArcField header querySlot) σ cursor (first + (1 + (1 + last))) (.normal out cursor) :=
    Exec.seqNormal eval (Exec.seqNormal address (Exec.seqNormal read compare))
  refine ⟨_, out, run, ?_, ?_, mem.trans unchanged, by omega⟩
  · simpa [Reaches] using run.compile_correct (queryOptionalArcField header querySlot).toProgram 0
      (queryOptionalArcField header querySlot).contains_toProgram
  · rw [value]
    exact hit

#print axioms queryOptionalArcField_steps

end BaselineAudit
