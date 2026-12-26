module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def rankArcTerminalFlag : Stmt :=
  .seq (.prim (.wordConst 3 0))
    (.seq (.prim (.wordBinary .eq 3 0 3)) (.prim (.wordBinary .or 7 7 3)))

public theorem rankArcTerminalFlag_steps {w count : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (contained : Bool) (fits : count < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w count)))
    (wholeReg : σ.reg 7 = some (comparisonWord w contained)) :
    ∃ out, Exec tape rankArcTerminalFlag σ cursor 3 (.normal out cursor) ∧
      Steps (machineStep rankArcTerminalFlag.toProgram) tape (σ.at 0) cursor 3
        (out.at rankArcTerminalFlag.size) cursor ∧
      out.reg 7 = some (comparisonWord w (contained || decide (count = 0))) ∧
      out.memory = σ.memory ∧ ∀ r : Register, r ≠ 3 → r ≠ 7 → out.reg r = σ.reg r := by
  let zeroed := σ.writeWord 3 0
  let checked := zeroed.writeWord 3 (if count = 0 then 1 else 0)
  let out := checked.writeWord 7 (if contained || decide (count = 0) then 1 else 0)
  have zero : Exec tape (.prim (.wordConst 3 0)) σ cursor 1 (.normal zeroed cursor) :=
    Exec.wordConst 3 (Nat.two_pow_pos w)
  have wordZero : BitVec.ofNat w count = 0 ↔ count = 0 := by
    constructor
    · intro eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] using congrArg BitVec.toNat eq
    · rintro rfl
      rfl
  have compared : Exec tape (.prim (.wordBinary .eq 3 0 3)) zeroed cursor 1 (.normal checked cursor) :=
    Exec.wordBinary .eq 3 0 3 (a := BitVec.ofNat w count) (b := 0)
      (by simpa [zeroed, Store.writeWord] using countReg) (by simp [zeroed])
      (by
        simp only [evalWordBinary, comparisonWord, beq_iff_eq,
          Option.some.injEq, Value.word.injEq]
        exact if_congr wordZero rfl rfl)
  have combined : Exec tape (.prim (.wordBinary .or 7 7 3)) checked cursor 1 (.normal out cursor) :=
    Exec.wordBinary .or 7 7 3 (a := if contained then 1 else 0) (b := if count = 0 then 1 else 0)
      (by simpa [checked, zeroed, Store.writeWord, comparisonWord] using wholeReg) (by simp [checked])
      (by cases contained <;> by_cases h : count = 0 <;> simp [evalWordBinary, h])
  have run : Exec tape rankArcTerminalFlag σ cursor 3 (.normal out cursor) :=
    Exec.seqNormal zero (Exec.seqNormal compared combined)
  refine ⟨out, run, ?_, by simp [out, comparisonWord], rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct rankArcTerminalFlag.toProgram 0
      rankArcTerminalFlag.contains_toProgram
  · intro r notScratch notResult
    simp [out, checked, zeroed, Store.writeWord, notScratch, notResult]

#print axioms rankArcTerminalFlag_steps

end BaselineAudit
