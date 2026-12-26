module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def radixDigit (i x : ℕ) : ℕ := x / 2 ^ i % 2

private theorem radixDigit_lt (i x : ℕ) : radixDigit i x < 2 :=
  Nat.mod_lt _ (by decide)

private theorem radixKey_succ (i x : ℕ) :
    x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * radixDigit i x :=
  Nat.mod_pow_succ

@[expose] public def radixPass (i : ℕ) (xs : List ℕ) : List ℕ :=
  let zero := fun x ↦ decide (radixDigit i x = 0)
  xs.filter zero ++ xs.filter (fun x ↦ !zero x)

public theorem radixPass_perm (i : ℕ) (xs : List ℕ) : (radixPass i xs).Perm xs :=
  List.filter_append_perm _ _

public theorem radixPass_pairwise (i : ℕ) {xs : List ℕ}
    (h : xs.Pairwise (fun a b ↦ a % 2 ^ i ≤ b % 2 ^ i)) :
    (radixPass i xs).Pairwise (fun a b ↦ a % 2 ^ (i + 1) ≤ b % 2 ^ (i + 1)) := by
  unfold radixPass
  apply List.pairwise_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · apply (h.filter _).imp_of_mem
    intro a b ha hb lower
    have da : radixDigit i a = 0 := by simpa using (List.mem_filter.mp ha).2
    have db : radixDigit i b = 0 := by simpa using (List.mem_filter.mp hb).2
    simpa only [radixKey_succ, da, db, Nat.mul_zero, Nat.add_zero] using lower
  · apply (h.filter _).imp_of_mem
    intro a b ha hb lower
    have da : radixDigit i a = 1 := by
      have ne : radixDigit i a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
      have lt := radixDigit_lt i a
      omega
    have db : radixDigit i b = 1 := by
      have ne : radixDigit i b ≠ 0 := by simpa using (List.mem_filter.mp hb).2
      have lt := radixDigit_lt i b
      omega
    simpa only [radixKey_succ, da, db, Nat.mul_one] using
      Nat.add_le_add_right lower (2 ^ i)
  · intro a ha b hb
    have da : radixDigit i a = 0 := by simpa using (List.mem_filter.mp ha).2
    have db : radixDigit i b = 1 := by
      have ne : radixDigit i b ≠ 0 := by simpa using (List.mem_filter.mp hb).2
      have lt := radixDigit_lt i b
      omega
    have small := Nat.mod_lt a (Nat.two_pow_pos i)
    simp only [radixKey_succ, da, db, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    omega

@[expose] public def radixSortPositions : ℕ → List ℕ → List ℕ
  | 0, xs => xs
  | i + 1, xs => radixPass i (radixSortPositions i xs)

public theorem radixSortPositions_perm (w : ℕ) (xs : List ℕ) :
    (radixSortPositions w xs).Perm xs := by
  induction w with
  | zero => exact List.Perm.refl _
  | succ i ih => exact (radixPass_perm i _).trans ih

public theorem radixSortPositions_pairwise (w : ℕ) (xs : List ℕ) :
    (radixSortPositions w xs).Pairwise (fun a b ↦ a % 2 ^ w ≤ b % 2 ^ w) := by
  induction w with
  | zero =>
    apply List.pairwise_iff_forall_sublist.mpr
    intro a b _
    simp [Nat.mod_one]
  | succ i ih => exact radixPass_pairwise i ih

public theorem radixSortPositions_correct (w : ℕ) {xs : List ℕ}
    (fits : ∀ x ∈ xs, x < 2 ^ w) (distinct : xs.Nodup) :
    (radixSortPositions w xs).Perm xs ∧ (radixSortPositions w xs).Pairwise (· < ·) := by
  have perm := radixSortPositions_perm w xs
  have nodup := perm.nodup_iff.mpr distinct
  have sorted := radixSortPositions_pairwise w xs
  refine ⟨perm, ?_⟩
  apply (sorted.and (List.nodup_iff_pairwise_ne.mp nodup)).imp_of_mem
  intro a b ha hb hab
  have fa := fits a (perm.mem_iff.mp ha)
  have fb := fits b (perm.mem_iff.mp hb)
  exact lt_of_le_of_ne (by simpa [Nat.mod_eq_of_lt fa, Nat.mod_eq_of_lt fb] using hab.1) hab.2

@[expose] public def radixDigitProgram : Stmt :=
  .seq (.prim (.wordBinary .shiftRight 7 6 4)) (.prim (.wordBinary .and 7 7 5))

public theorem radixDigitProgram_exec {w i x : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (input : x < 2 ^ w)
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i)))
    (maskReg : σ.reg 5 = some (.word 1))
    (valueReg : σ.reg 6 = some (.word (BitVec.ofNat w x))) :
    Exec tape radixDigitProgram σ cursor 2
      (.normal (σ.writeWord 7 (BitVec.ofNat w (radixDigit i x))) cursor) := by
  have width : w < 2 ^ w := Nat.lt_two_pow_self
  have indexFit := shift.trans width
  have oneFit : 1 < 2 ^ w := by omega
  let shifted := (BitVec.ofNat w x).ushiftRight i
  let s := σ.writeWord 7 shifted
  have stage : Exec tape (.prim (.wordBinary .shiftRight 7 6 4)) σ cursor 1 (.normal s cursor) := by
    apply Exec.wordBinary .shiftRight 7 6 4 valueReg shiftReg
    simp [evalWordBinary, Nat.mod_eq_of_lt indexFit, shift, shifted]
  have digit : shifted.and 1 = BitVec.ofNat w (radixDigit i x) := by
    apply BitVec.eq_of_toNat_eq
    have fit : x / 2 ^ i % 2 < 2 ^ w :=
      (radixDigit_lt i x).trans_le (by omega)
    simp [shifted, Nat.shiftRight_eq_div_pow, radixDigit, Nat.mod_eq_of_lt input,
      show 1 % 2 ^ w = 1 from Nat.mod_eq_of_lt oneFit, Nat.mod_eq_of_lt fit]
  have masked : Exec tape (.prim (.wordBinary .and 7 7 5)) s cursor 1
      (.normal (s.writeWord 7 (BitVec.ofNat w (radixDigit i x))) cursor) := by
    apply Exec.wordBinary .and 7 7 5 (a := shifted) (b := 1)
    · simp [s]
    · simpa [s, Store.writeWord] using maskReg
    · simpa only [evalWordBinary, Option.some.injEq, Value.word.injEq] using digit
  simpa [radixDigitProgram, s] using Exec.seqNormal stage masked

@[expose] public def radixAppend (dst : Register) : Stmt :=
  .seq (.prim (.store dst 6)) (.prim (.wordBinary .add dst dst 5))

private theorem radixAppend_exec {w p x : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (dst : Register)
    (pointer : σ.reg dst = some (.word (BitVec.ofNat w p)))
    (mask : σ.reg 5 = some (.word 1))
    (value : σ.reg 6 = some (.word (BitVec.ofNat w x))) :
    Exec tape (radixAppend dst) σ cursor 2
      (.normal ((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w x)).writeWord
        dst (BitVec.ofNat w (p + 1))) cursor) := by
  let s := σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w x)
  have save : Exec tape (.prim (.store dst 6)) σ cursor 1 (.normal s cursor) :=
    Exec.storeWord dst 6 pointer value
  have step : Exec tape (.prim (.wordBinary .add dst dst 5)) s cursor 1
      (.normal (s.writeWord dst (BitVec.ofNat w (p + 1))) cursor) :=
    Exec.wordBinary .add dst dst 5 (a := BitVec.ofNat w p) (b := 1)
      (by simpa [s, Store.writeCellWord] using pointer)
      (by simpa [s, Store.writeCellWord] using mask)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  exact Exec.seqNormal save step

@[expose] public def radixScatterEntry : Stmt :=
  .seq radixDigitProgram (.ite 7 (radixAppend 2) (radixAppend 3))

public theorem radixScatterEntry_steps {w i x low high : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (input : x < 2 ^ w)
    (lowReg : σ.reg 2 = some (.word (BitVec.ofNat w low)))
    (highReg : σ.reg 3 = some (.word (BitVec.ofNat w high)))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i)))
    (maskReg : σ.reg 5 = some (.word 1))
    (valueReg : σ.reg 6 = some (.word (BitVec.ofNat w x))) :
    let zero := radixDigit i x = 0
    let dst : Register := if zero then 2 else 3
    let p := if zero then low else high
    let s := σ.writeWord 7 (BitVec.ofNat w (radixDigit i x))
    let out := (s.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w x)).writeWord
      dst (BitVec.ofNat w (p + 1))
    Exec tape radixScatterEntry σ cursor (if zero then 6 else 5) (.normal out cursor) := by
  dsimp only
  let s := σ.writeWord 7 (BitVec.ofNat w (radixDigit i x))
  have read := radixDigitProgram_exec (tape := tape) (cursor := cursor)
    shift input shiftReg maskReg valueReg
  have mask : s.reg 5 = some (.word 1) := by simpa [s, Store.writeWord] using maskReg
  have value : s.reg 6 = some (.word (BitVec.ofNat w x)) := by
    simpa [s, Store.writeWord] using valueReg
  by_cases zero : radixDigit i x = 0
  · have take : s.reg 7 = some (.word 0) := by simp [s, zero]
    have append := radixAppend_exec (tape := tape) (cursor := cursor) 2
      (by simpa [s, Store.writeWord] using lowReg) mask value
    simpa only [radixScatterEntry, s, zero, ite_true] using
      Exec.seqNormal read (Exec.iteZeroNormal (y := radixAppend 3) take append)
  · have nonzero : BitVec.ofNat w (radixDigit i x) ≠ 0 := by
      have fit : radixDigit i x < 2 ^ w :=
        (radixDigit_lt i x).trans_le (by have h := Nat.lt_two_pow_self (n := w); omega)
      intro eq
      exact zero (by simpa [Nat.mod_eq_of_lt fit] using congrArg BitVec.toNat eq)
    have take : s.reg 7 = some (.word (BitVec.ofNat w (radixDigit i x))) := by simp [s]
    have append := radixAppend_exec (tape := tape) (cursor := cursor) 3
      (by simpa [s, Store.writeWord] using highReg) mask value
    simpa only [radixScatterEntry, s, zero, ite_false] using
      Exec.seqNormal read (Exec.iteNonzero (x := radixAppend 2) take nonzero append)

@[expose] public def radixScatterBody : Stmt :=
  .seq (.prim (.load .word 6 1)) (.seq radixScatterEntry
    (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .sub 0 0 5))))

public theorem radixScatterBody_exec {w i x input low high remaining : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w (remaining + 1))))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (lowReg : σ.reg 2 = some (.word (BitVec.ofNat w low)))
    (highReg : σ.reg 3 = some (.word (BitVec.ofNat w high)))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i)))
    (maskReg : σ.reg 5 = some (.word 1))
    (entry : σ.memory (BitVec.ofNat w input) = some (.word (BitVec.ofNat w x))) :
    let zero := radixDigit i x = 0
    let addr := BitVec.ofNat w (if zero then low else high)
    ∃ out : Store w,
      Exec tape radixScatterBody σ cursor (if zero then 9 else 8) (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (input + 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (if zero then low + 1 else low))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (if zero then high else high + 1))) ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧
      out.memory = (σ.writeCellWord addr (BitVec.ofNat w x)).memory := by
  dsimp only
  let zero := radixDigit i x = 0
  let dst : Register := if zero then 2 else 3
  let p := if zero then low else high
  let s := σ.writeWord 6 (BitVec.ofNat w x)
  let t := ((s.writeWord 7 (BitVec.ofNat w (radixDigit i x))).writeCellWord
    (BitVec.ofNat w p) (BitVec.ofNat w x)).writeWord dst (BitVec.ofNat w (p + 1))
  let u := t.writeWord 1 (BitVec.ofNat w (input + 1))
  let out := u.writeWord 0 (BitVec.ofNat w remaining)
  have read : Exec tape (.prim (.load .word 6 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 6 1 inputReg entry
  have append : Exec tape radixScatterEntry s cursor (if zero then 6 else 5) (.normal t cursor) :=
    radixScatterEntry_steps shift fits (by simpa [s, Store.writeWord] using lowReg)
      (by simpa [s, Store.writeWord] using highReg)
      (by simpa [s, Store.writeWord] using shiftReg)
      (by simpa [s, Store.writeWord] using maskReg) (by simp [s])
  have preserved (r : Register) (h0 : r ≠ 6) (h7 : r ≠ 7) (h2 : r ≠ 2) (h3 : r ≠ 3) :
      t.reg r = σ.reg r := by
    have d : r ≠ dst := by dsimp [dst]; split <;> assumption
    simp [t, s, Store.writeWord, Store.writeCellWord, d, h0, h7]
  have advance : Exec tape (.prim (.wordBinary .add 1 1 5)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w input) (b := 1)
      ((preserved 1 (by decide) (by decide) (by decide) (by decide)).trans inputReg)
      ((preserved 5 (by decide) (by decide) (by decide) (by decide)).trans maskReg)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) u cursor 1 (.normal out cursor) := by
    have cap := Nat.lt_two_pow_self (n := w)
    have oneFit : 1 < 2 ^ w := by omega
    apply Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := 1)
    · simpa [u, Store.writeWord] using
        (preserved 0 (by decide) (by decide) (by decide) (by decide)).trans countReg
    · simpa [u, Store.writeWord] using
        (preserved 5 (by decide) (by decide) (by decide) (by decide)).trans maskReg
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 oneFit (by omega)
  refine ⟨out, ?_, by simp [out], by simp [out, u, Store.writeWord], ?_, ?_, ?_, ?_, ?_⟩
  · have exec := Exec.seqNormal read (Exec.seqNormal append (Exec.seqNormal advance dec))
    have cost : (if zero then 9 else 8) = 1 + ((if zero then 6 else 5) + (1 + 1)) := by
      split <;> rfl
    change Exec tape radixScatterBody σ cursor (if zero then 9 else 8) (.normal out cursor)
    exact cost.symm ▸ exec
  · by_cases h : radixDigit i x = 0 <;>
      simp [out, u, t, dst, p, s, zero, h, lowReg, Store.writeWord, Store.writeCellWord]
  · by_cases h : radixDigit i x = 0 <;>
      simp [out, u, t, dst, p, s, zero, h, highReg, Store.writeWord, Store.writeCellWord]
  · simpa [out, u, Store.writeWord] using preserved 4 (by decide) (by decide) (by decide) (by decide)
  · simpa [out, u, Store.writeWord] using preserved 5 (by decide) (by decide) (by decide) (by decide)
  · rfl

#print axioms radixPass_pairwise
#print axioms radixSortPositions_correct
#print axioms radixDigitProgram_exec
#print axioms radixScatterEntry_steps
#print axioms radixScatterBody_exec

end BaselineAudit
