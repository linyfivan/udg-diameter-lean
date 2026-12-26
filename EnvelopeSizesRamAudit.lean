module

public import WordClogAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def envelopeSizes : Stmt :=
  .seq (.prim (.wordConst 5 1)) (.seq wordClogProgram (.prim (.wordBinary .shiftLeft 2 5 1)))

public theorem envelopeSizes_exec {w n : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (width : 1 < w) (positive : 0 < n) (nFit : n < 2 ^ w) (powFit : 2 ^ Nat.clog 2 n < 2 ^ w)
    (input : σ.reg 0 = some (.word (BitVec.ofNat w n))) :
    ∃ out : Store w,
      Exec tape envelopeSizes σ cursor (4 * Nat.clog 2 n + 5) (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (Nat.clog 2 n))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (2 ^ Nat.clog 2 n))) ∧
      out.reg 5 = some (.word 1) ∧
      (∀ r : Register, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 5 → out.reg r = σ.reg r) ∧
      out.memory = σ.memory := by
  have oneFits : 1 < 2 ^ w := by omega
  have wLt : w < 2 ^ w := Nat.lt_two_pow_self
  have twoFits : 2 < 2 ^ w :=
    Nat.lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) width : 2 ^ 2 ≤ 2 ^ w)
  let s1 := σ.writeWord 5 (BitVec.ofNat w 1)
  have e1 : Exec tape (.prim (.wordConst 5 1)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 5 oneFits
  obtain ⟨s2, e2, _, r1, frame, mem⟩ := wordClogProgram_exec (σ := s1) (tape := tape) (cursor := cursor)
    width positive nFit (by simpa [s1, Store.writeWord] using input) (by simp only [s1, Store.writeWord_reg_same]; rfl)
  have r5 : s2.reg 5 = some (.word (BitVec.ofNat w 1)) := by
    rw [frame 5 (by decide) (by decide)]; simp [s1]
  have dLt : Nat.clog 2 n < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ Nat.clog 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have shifted : (BitVec.ofNat w 1).shiftLeft (BitVec.ofNat w (Nat.clog 2 n)).toNat =
      BitVec.ofNat w (2 ^ Nat.clog 2 n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat (Nat.clog 2 n), Nat.mod_eq_of_lt (by omega : Nat.clog 2 n < 2 ^ w)]
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt oneFits, Nat.shiftLeft_eq, Nat.mod_eq_of_lt powFit,
      Nat.mod_eq_of_lt twoFits]
  let s3 := s2.writeWord 2 (BitVec.ofNat w (2 ^ Nat.clog 2 n))
  have e3 : Exec tape (.prim (.wordBinary .shiftLeft 2 5 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .shiftLeft 2 5 1 r5 r1 (by
      simp only [evalWordBinary]
      rw [ite_eq_left (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact dLt), shifted])
  refine ⟨s3, ?_, by simp [s3, Store.writeWord, r1], by simp [s3], ?_, ?_, ?_⟩
  · have run := Exec.seqNormal e1 (Exec.seqNormal e2 e3)
    rwa [show 1 + (4 * Nat.clog 2 n + 3 + 1) = 4 * Nat.clog 2 n + 5 by omega] at run
  · rw [show s3.reg 5 = s2.reg 5 by simp [s3, Store.writeWord], r5]; rfl
  · intro r h0 h1 h2 h5
    rw [show s3.reg r = s2.reg r by simp [s3, Store.writeWord, h2], frame r h0 h1]
    simp [s1, Store.writeWord, h5]
  · simp [s3, mem, s1]

#print axioms envelopeSizes_exec

end BaselineAudit
