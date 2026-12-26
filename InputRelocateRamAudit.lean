module

public import CellOpsRamAudit
import all RealRam

namespace BaselineAudit

open UDG.Ram Set

@[expose] public noncomputable def inputCoord {n : ℕ} (point : UDG.Spec.Input n) (j : ℕ) : ℝ :=
  if h : j / 2 < n then (if j % 2 = 0 then (point ⟨j / 2, h⟩).1 else (point ⟨j / 2, h⟩).2) else 0

public structure InputAt {w n : ℕ} (memory : BitVec w → Option (Value w)) (base : ℕ)
    (point : UDG.Spec.Input n) : Prop where
  size : memory (BitVec.ofNat w base) = some (.word (BitVec.ofNat w n))
  coords : ∀ j, j < 2 * n → memory (BitVec.ofNat w (base + 1 + j)) = some (.real (inputCoord point j))

public theorem initialState_inputAt {w n : ℕ} {point : UDG.Spec.Input n} {s : MachineState w}
    (init : initialState w point = some s) : InputAt s.memory 0 point := by
  unfold initialState at init
  split_ifs at init with fits
  cases init
  refine ⟨by simp, fun j hj ↦ ?_⟩
  have lt : 1 + j < 2 ^ w := by omega
  have half : j / 2 < n := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, Nat.zero_add]
  simp only [show 1 + j ≠ 0 by omega, ↓reduceIte, show 1 + j - 1 = j by omega, half, ↓reduceDIte,
    inputCoord]
  split <;> rfl

@[expose] public def copyRealStep : Stmt :=
  .seq (.prim (.load .real 0 1))
    (.seq (.prim (.store 2 0))
      (.seq (.prim (.wordBinary .add 1 1 3))
        (.seq (.prim (.wordBinary .add 2 2 3)) (.prim (.wordBinary .sub 6 6 3)))))

public theorem copyRealLoop_exec {w : ℕ} {tape : BitTape} {cursor : ℕ} :
    ∀ (c : ℕ) (v : ℕ → ℝ) (σ : Store w) (src dst : ℕ), dst + c < 2 ^ w → src + c ≤ dst →
      (∀ j, j < c → σ.memory (BitVec.ofNat w (src + j)) = some (.real (v j))) →
      σ.reg 1 = some (.word (BitVec.ofNat w src)) → σ.reg 2 = some (.word (BitVec.ofNat w dst)) →
      σ.reg 3 = some (.word (BitVec.ofNat w 1)) → σ.reg 6 = some (.word (BitVec.ofNat w c)) →
      ∃ (k : ℕ) (out : Store w), Exec tape (.loop 6 copyRealStep) σ cursor k (.normal out cursor) ∧
        (∀ j, j < c → out.memory (BitVec.ofNat w (dst + j)) = some (.real (v j))) ∧
        (∀ a, a < 2 ^ w → (a < dst ∨ dst + c ≤ a) →
          out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a)) ∧
        (∀ r : Register, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 → out.reg r = σ.reg r) ∧ k = 7 * c + 1
  | 0, _, σ, _, _, _, _, _, _, _, _, r6 =>
    ⟨1, σ, Exec.loopExit (by simpa using r6), fun j hj ↦ absurd hj (by omega), fun _ _ _ ↦ rfl,
      fun _ _ _ _ _ ↦ rfl, rfl⟩
  | c + 1, v, σ, src, dst, fits, apart, cells, r1, r2, r3, r6 => by
    have oneFits : 1 < 2 ^ w := by omega
    let s1 := σ.writeRegisterValue 0 (.real (v 0))
    have e1 : Exec tape (.prim (.load .real 0 1)) σ cursor 1 (.normal s1 cursor) :=
      Exec.loadRealValue 0 1 r1 (by simpa using cells 0 (by omega))
    have e2 := Exec.storeRealValue (σ := s1) (tape := tape) (cursor := cursor) 2 0
      (pointer := BitVec.ofNat w dst) (value := v 0)
      (by simp [s1, Store.writeRegisterValue, r2]) (by simp [s1])
    let s2 := s1.writeRealCell (BitVec.ofNat w dst) (v 0)
    let s3 := s2.writeWord 1 (BitVec.ofNat w (src + 1))
    have e3 : Exec tape (.prim (.wordBinary .add 1 1 3)) s2 cursor 1 (.normal s3 cursor) :=
      Exec.wordBinary .add 1 1 3 (a := BitVec.ofNat w src) (b := BitVec.ofNat w 1)
        (by simp [s2, s1, Store.writeRealCell, Store.writeRegisterValue, r1])
        (by simp [s2, s1, Store.writeRealCell, Store.writeRegisterValue, r3])
        (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
    let s4 := s3.writeWord 2 (BitVec.ofNat w (dst + 1))
    have e4 : Exec tape (.prim (.wordBinary .add 2 2 3)) s3 cursor 1 (.normal s4 cursor) :=
      Exec.wordBinary .add 2 2 3 (a := BitVec.ofNat w dst) (b := BitVec.ofNat w 1)
        (by simp [s3, s2, s1, Store.writeWord, Store.writeRealCell, Store.writeRegisterValue, r2])
        (by simp [s3, s2, s1, Store.writeWord, Store.writeRealCell, Store.writeRegisterValue, r3])
        (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
    let s5 := s4.writeWord 6 (BitVec.ofNat w c)
    have e5 : Exec tape (.prim (.wordBinary .sub 6 6 3)) s4 cursor 1 (.normal s5 cursor) :=
      Exec.wordBinary .sub 6 6 3 (a := BitVec.ofNat w (c + 1)) (b := BitVec.ofNat w 1)
        (by simp [s4, s3, s2, s1, Store.writeWord, Store.writeRealCell, Store.writeRegisterValue, r6])
        (by simp [s4, s3, s2, s1, Store.writeWord, Store.writeRealCell, Store.writeRegisterValue, r3])
        (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega)]; simp)
    have m5 : s5.memory = cellUpdate σ.memory dst (.real (v 0)) := by
      funext i
      simp [s5, s4, s3, s2, s1, Store.writeRealCell, cellUpdate]
    have reg5 : ∀ r : Register, r ≠ 0 → r ≠ 1 → r ≠ 2 → r ≠ 6 → s5.reg r = σ.reg r := by
      intro r h0 h1 h2 h6
      simp [s5, s4, s3, s2, s1, Store.writeWord, Store.writeRealCell, Store.writeRegisterValue, h0, h1, h2, h6]
    obtain ⟨k, out, run, copied, kept, regs, cost⟩ :=
      copyRealLoop_exec c (fun j ↦ v (j + 1)) s5 (src + 1) (dst + 1) (by omega) (by omega)
        (fun j hj ↦ by
          rw [m5, cellUpdate_other _ _ (by omega) (by omega) (by omega)]
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using cells (j + 1) (by omega))
        (by simp [s5, s4, s3, Store.writeWord]) (by simp [s5, s4, Store.writeWord])
        (by rw [reg5 3 (by decide) (by decide) (by decide) (by decide)]; exact r3) (by simp [s5])
    have nonzero : BitVec.ofNat w (c + 1) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show c + 1 < 2 ^ w by omega)] at this
    have body : Exec tape copyRealStep σ cursor 5 (.normal s5 cursor) :=
      Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5)))
    refine ⟨5 + 2 + k, out, Exec.loopNormal (v := BitVec.ofNat w (c + 1)) r6 nonzero body run, ?_, ?_, ?_,
      by omega⟩
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, kept dst (by omega) (Or.inl (by omega)), m5, cellUpdate_same]
      | succ j =>
        rw [show dst + (j + 1) = dst + 1 + j by omega]
        exact copied j (by omega)
    · intro a aFits h
      rw [kept a aFits (by omega), m5, cellUpdate_other _ _ aFits (by omega) (by omega)]
    · intro r h0 h1 h2 h6
      rw [regs r h0 h1 h2 h6, reg5 r h0 h1 h2 h6]

@[expose] public def relocateInput (K R0 : ℕ) : Stmt :=
  .seq (.prim (.wordConst 1 0))
  (.seq (.prim (.load .word 4 1))
  (.seq (.prim (.wordConst 3 1))
  (.seq (.prim (.wordConst 5 K))
  (.seq (.prim (.wordBinary .add 5 5 4))
  (.seq (.prim (.wordBinary .add 5 5 4))
  (.seq (.prim (.wordBinary .add 5 5 3))
  (.seq (.prim (.wordConst 7 0))
  (.seq (.prim (.wordBinary .add 2 5 7))
  (.seq (.prim (.store 2 4))
  (.seq (.prim (.wordBinary .add 6 4 4))
  (.seq (.prim (.wordBinary .add 1 1 3))
  (.seq (.prim (.wordBinary .add 2 2 3))
  (.seq (.loop 6 copyRealStep)
  (.seq (.prim (.wordConst 7 R0)) (.prim (.store 7 5))))))))))))))))

set_option maxHeartbeats 2000000 in
public theorem relocateInput_exec {w n K R0 : ℕ} {point : UDG.Spec.Input n} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (input : InputAt σ.memory 0 point) (fits : K + 4 * n + 2 < 2 ^ w)
    (low : R0 < K) :
    ∃ (k : ℕ) (out : Store w), Exec tape (relocateInput K R0) σ cursor k (.normal out cursor) ∧
      InputAt out.memory (K + 2 * n + 1) point ∧
      out.memory (BitVec.ofNat w R0) = some (.word (BitVec.ofNat w (K + 2 * n + 1))) ∧
      (∀ a, a < 2 ^ w → a ≠ R0 → (a < K + 2 * n + 1 ∨ K + 4 * n + 2 ≤ a) →
        out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a)) ∧
      k = 14 * n + 16 := by
  have oneFits : 1 < 2 ^ w := by omega
  let X := K + 2 * n + 1
  let s1 := σ.writeWord 1 (BitVec.ofNat w 0)
  have e1 : Exec tape (.prim (.wordConst 1 0)) σ cursor 1 (.normal s1 cursor) := Exec.wordConst 1 (by omega)
  let s2 := s1.writeWord 4 (BitVec.ofNat w n)
  have e2 : Exec tape (.prim (.load .word 4 1)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadWord 4 1 (addr := BitVec.ofNat w 0) (by simp [s1]) (by simpa [s1] using input.size)
  let s3 := s2.writeWord 3 (BitVec.ofNat w 1)
  have e3 : Exec tape (.prim (.wordConst 3 1)) s2 cursor 1 (.normal s3 cursor) := Exec.wordConst 3 oneFits
  let s4 := s3.writeWord 5 (BitVec.ofNat w K)
  have e4 : Exec tape (.prim (.wordConst 5 K)) s3 cursor 1 (.normal s4 cursor) := Exec.wordConst 5 (by omega)
  let s5 := s4.writeWord 5 (BitVec.ofNat w (K + n))
  have e5 : Exec tape (.prim (.wordBinary .add 5 5 4)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordBinary .add 5 5 4 (a := BitVec.ofNat w K) (b := BitVec.ofNat w n) (by simp [s4])
      (by simp [s4, s3, s2, Store.writeWord]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s6 := s5.writeWord 5 (BitVec.ofNat w (K + n + n))
  have e6 : Exec tape (.prim (.wordBinary .add 5 5 4)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.wordBinary .add 5 5 4 (a := BitVec.ofNat w (K + n)) (b := BitVec.ofNat w n) (by simp [s5])
      (by simp [s5, s4, s3, s2, Store.writeWord]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s7 := s6.writeWord 5 (BitVec.ofNat w X)
  have e7 : Exec tape (.prim (.wordBinary .add 5 5 3)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordBinary .add 5 5 3 (a := BitVec.ofNat w (K + n + n)) (b := BitVec.ofNat w 1) (by simp [s6])
      (by simp [s6, s5, s4, s3, Store.writeWord])
      (by simp only [evalWordBinary, BitVec.ofNat_add_ofNat]; congr 3; simp only [X]; omega)
  let s8 := s7.writeWord 7 (BitVec.ofNat w 0)
  have e8 : Exec tape (.prim (.wordConst 7 0)) s7 cursor 1 (.normal s8 cursor) := Exec.wordConst 7 (by omega)
  let s9 := s8.writeWord 2 (BitVec.ofNat w X)
  have e9 : Exec tape (.prim (.wordBinary .add 2 5 7)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.wordBinary .add 2 5 7 (a := BitVec.ofNat w X) (b := BitVec.ofNat w 0)
      (by simp [s8, s7, Store.writeWord]) (by simp [s8]) (by simp [evalWordBinary])
  let s10 := s9.writeCellWord (BitVec.ofNat w X) (BitVec.ofNat w n)
  have e10 : Exec tape (.prim (.store 2 4)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.storeWord 2 4 (by simp [s9]) (by simp [s9, s8, s7, s6, s5, s4, s3, s2, Store.writeWord])
  let s11 := s10.writeWord 6 (BitVec.ofNat w (2 * n))
  have e11 : Exec tape (.prim (.wordBinary .add 6 4 4)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.wordBinary .add 6 4 4 (a := BitVec.ofNat w n) (b := BitVec.ofNat w n)
      (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, Store.writeWord, Store.writeCellWord])
      (by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, Store.writeWord, Store.writeCellWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul])
  let s12 := s11.writeWord 1 (BitVec.ofNat w 1)
  have e12 : Exec tape (.prim (.wordBinary .add 1 1 3)) s11 cursor 1 (.normal s12 cursor) :=
    Exec.wordBinary .add 1 1 3 (a := BitVec.ofNat w 0) (b := BitVec.ofNat w 1)
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.writeWord, Store.writeCellWord])
      (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, Store.writeWord, Store.writeCellWord])
      (by simp [evalWordBinary])
  let s13 := s12.writeWord 2 (BitVec.ofNat w (X + 1))
  have e13 : Exec tape (.prim (.wordBinary .add 2 2 3)) s12 cursor 1 (.normal s13 cursor) :=
    Exec.wordBinary .add 2 2 3 (a := BitVec.ofNat w X) (b := BitVec.ofNat w 1)
      (by simp [s12, s11, s10, s9, Store.writeWord, Store.writeCellWord])
      (by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, Store.writeWord, Store.writeCellWord])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have m13 : s13.memory = cellUpdate σ.memory X (.word (BitVec.ofNat w n)) := by
    funext i
    simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.writeWord, Store.writeCellWord,
      cellUpdate]
  obtain ⟨kc, s14, loop, copied, kept, regs, cost⟩ :=
    copyRealLoop_exec (tape := tape) (cursor := cursor) (2 * n) (inputCoord point) s13 1 (X + 1)
      (by omega) (by omega)
      (fun j hj ↦ by
        rw [m13, cellUpdate_other _ _ (by omega) (by omega) (by omega)]
        simpa [Nat.zero_add] using input.coords j hj)
      (by simp [s13, s12, Store.writeWord]) (by simp [s13])
      (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, Store.writeWord, Store.writeCellWord])
      (by simp [s13, s12, s11, Store.writeWord, Store.writeCellWord])
  let s15 := s14.writeWord 7 (BitVec.ofNat w R0)
  have e15 : Exec tape (.prim (.wordConst 7 R0)) s14 cursor 1 (.normal s15 cursor) := Exec.wordConst 7 (by omega)
  have r5 : s15.reg 5 = some (.word (BitVec.ofNat w X)) := by
    simp only [s15, Store.writeWord]
    rw [ite_eq_right (by decide), regs 5 (by decide) (by decide) (by decide) (by decide)]
    simp [s13, s12, s11, s10, s9, s8, s7, Store.writeWord, Store.writeCellWord]
  have e16 : Exec tape (.prim (.store 7 5)) s15 cursor 1
      (.normal (s15.writeCellWord (BitVec.ofNat w R0) (BitVec.ofNat w X)) cursor) :=
    Exec.storeWord 7 5 (by simp [s15]) r5
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5
    (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 (Exec.seqNormal e9 (Exec.seqNormal e10
      (Exec.seqNormal e11 (Exec.seqNormal e12 (Exec.seqNormal e13 (Exec.seqNormal loop
        (Exec.seqNormal e15 e16))))))))))))))
  have finalMem : ∀ a, a < 2 ^ w → a ≠ R0 →
      (s15.writeCellWord (BitVec.ofNat w R0) (BitVec.ofNat w X)).memory (BitVec.ofNat w a) =
        s14.memory (BitVec.ofNat w a) := by
    intro a aFits ne
    simp [s15, Store.writeWord, Store.writeCellWord,
      show BitVec.ofNat w a ≠ BitVec.ofNat w R0 from fun h ↦ ne (by
        have := congrArg BitVec.toNat h
        simpa [Nat.mod_eq_of_lt aFits, Nat.mod_eq_of_lt (show R0 < 2 ^ w by omega)] using this)]
  refine ⟨_, _, run, ⟨?_, fun j hj ↦ ?_⟩, by simp [Store.writeCellWord, X], ?_, by omega⟩
  · rw [finalMem X (by omega) (by omega), kept X (by omega) (Or.inl (by omega)), m13, cellUpdate_same]
  · rw [finalMem _ (by omega) (by omega), show X + 1 + j = (X + 1) + j by rfl]
    exact copied j hj
  · intro a aFits ne h
    rw [finalMem a aFits ne, kept a aFits (by omega), m13, cellUpdate_other _ _ aFits (by omega) (by omega)]

#print axioms initialState_inputAt
#print axioms copyRealLoop_exec
#print axioms relocateInput_exec

end BaselineAudit
