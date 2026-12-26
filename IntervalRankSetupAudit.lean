module

public import IntervalRankBridgeAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareRankFromCursor : Stmt :=
  .seq (.prim (.wordConst 0 0))
    (.seq (.prim (.wordBinary .sub 1 2 3))
      (.seq (.prim (.wordConst 4 3))
        (.seq (.prim (.wordBinary .div 1 1 4)) (.prim (.wordBinary .or 2 3 3)))))

public theorem prepareRankFromCursor_exec {w p count : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (fits : p + 3 * count < 2 ^ w) (threeFits : 3 < 2 ^ w)
    (endReg : σ.reg 2 = some (.word (BitVec.ofNat w (p + 3 * count))))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape prepareRankFromCursor σ cursor 5 (.normal out cursor) ∧
      out.reg 0 = some (.word 0) ∧ out.reg 1 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w p)) ∧ out.memory = σ.memory := by
  let a := σ.writeWord 0 0
  let b := a.writeWord 1 (BitVec.ofNat w (3 * count))
  let c := b.writeWord 4 (BitVec.ofNat w 3)
  let d := c.writeWord 1 (BitVec.ofNat w count)
  let out := d.writeWord 2 (BitVec.ofNat w p)
  have first : Exec tape (.prim (.wordConst 0 0)) σ cursor 1 (.normal a cursor) :=
    Exec.wordConst 0 (Nat.two_pow_pos w)
  have second : Exec tape (.prim (.wordBinary .sub 1 2 3)) a cursor 1 (.normal b cursor) := by
    apply Exec.wordBinary .sub 1 2 3 (a := BitVec.ofNat w (p + 3 * count)) (b := BitVec.ofNat w p)
    · simpa [a, Store.writeWord] using endReg
    · simpa [a, Store.writeWord] using baseReg
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (p + 3 * count) p (by omega) (by omega)
  have third : Exec tape (.prim (.wordConst 4 3)) b cursor 1 (.normal c cursor) :=
    Exec.wordConst 4 threeFits
  have division : evalWordBinary .div (.word (BitVec.ofNat w (3 * count)))
      (.word (BitVec.ofNat w 3)) = some (.word (BitVec.ofNat w count)) := by
    have nz : BitVec.ofNat w 3 ≠ 0 := by
      intro h
      simpa [Nat.mod_eq_of_lt threeFits] using congrArg BitVec.toNat h
    have widthFit : 3 * count < 2 ^ w := by omega
    have countFit : count < 2 ^ w := by omega
    simp only [evalWordBinary, nz, ite_false, Option.some.injEq, Value.word.injEq]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat w (3 * count) / BitVec.ofNat w 3).toNat =
      (BitVec.ofNat w count).toNat
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt widthFit, Nat.mod_eq_of_lt threeFits, Nat.mod_eq_of_lt countFit]
    exact Nat.mul_div_cancel_left count (by decide : 0 < (3 : ℕ))
  have fourth : Exec tape (.prim (.wordBinary .div 1 1 4)) c cursor 1 (.normal d cursor) :=
    Exec.wordBinary .div 1 1 4 (by simp [c, b, Store.writeWord]) (by simp [c]) division
  have br : d.reg 3 = some (.word (BitVec.ofNat w p)) := by
    simpa [d, c, b, a, Store.writeWord] using baseReg
  have last : Exec tape (.prim (.wordBinary .or 2 3 3)) d cursor 1 (.normal out cursor) :=
    Exec.wordBinary .or 2 3 3 br br (by simp [evalWordBinary])
  refine ⟨out, Exec.seqNormal first (Exec.seqNormal second
    (Exec.seqNormal third (Exec.seqNormal fourth last))), ?_, ?_, ?_, rfl⟩
  all_goals simp [out, d, c, b, a, Store.writeWord]

public theorem prepareRankFromCursor_steps {w p count : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (fits : p + 3 * count < 2 ^ w) (threeFits : 3 < 2 ^ w)
    (endReg : σ.reg 2 = some (.word (BitVec.ofNat w (p + 3 * count))))
    (baseReg : σ.reg 3 = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w,
      Steps (machineStep prepareRankFromCursor.toProgram) tape (σ.at 0) cursor 5
        (out.at prepareRankFromCursor.size) cursor ∧
      out.reg 0 = some (.word 0) ∧ out.reg 1 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w p)) ∧ out.memory = σ.memory := by
  obtain ⟨out, exec, z, n, b, mem⟩ := prepareRankFromCursor_exec fits threeFits endReg baseReg
  refine ⟨out, ?_, z, n, b, mem⟩
  simpa [Reaches] using exec.compile_correct prepareRankFromCursor.toProgram 0
    prepareRankFromCursor.contains_toProgram

#print axioms prepareRankFromCursor_steps

end BaselineAudit
