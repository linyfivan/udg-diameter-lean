module

public import BernoulliSamplerAudit
public import ReadBitAudit
public import RamWordExec
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

namespace UDG.Ram

open UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def bernRound : Stmt :=
  .seq (.prim (.wordBinary .add 1 1 1))
    (.seq (.prim (.wordBinary .lt 3 1 2))
      (.seq (.ite 3 (.seq (.prim (.wordBinary .sub 1 1 2)) (.prim (.wordConst 4 1))) (.prim (.wordConst 4 0)))
        (.seq (.prim (.readBit 5)) (.prim (.wordBinary .eq 7 4 5)))))

@[expose] public def bernoulliProgram : Stmt :=
  .seq (.prim (.wordConst 7 1)) (.loop 7 bernRound)

@[expose] public def bitWord (w : ℕ) (b : Bool) : BitVec w := if b then 1 else 0

public theorem one_ne_zero_bitvec {w : ℕ} (oneFits : 1 < 2 ^ w) : (1 : BitVec w) ≠ 0 := by
  intro zero
  have := congrArg BitVec.toNat zero
  simp [Nat.mod_eq_of_lt oneFits] at this

public theorem bitWord_injective {w : ℕ} (oneFits : 1 < 2 ^ w) {a b : Bool}
    (h : bitWord w a = bitWord w b) : a = b := by
  have ne := one_ne_zero_bitvec oneFits
  cases a <;> cases b <;> simp_all [bitWord]

private theorem bitWord_beq {w : ℕ} (oneFits : 1 < 2 ^ w) (a b : Bool) :
    (bitWord w a == bitWord w b) = (a == b) := by
  have hw : w ≠ 0 := by rintro rfl; simp at oneFits
  cases a <;> cases b <;> simp [bitWord, hw]

public theorem bernRound_exec {w m r : ℕ} {σ : Store w} {tape : BitTape} {c : ℕ}
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w)
    (rReg : σ.reg 1 = some (.word (BitVec.ofNat w r))) (mReg : σ.reg 2 = some (.word (BitVec.ofNat w m))) :
    ∃ (k : ℕ) (out : Store w), Exec tape bernRound σ c k (.normal out (c + 1)) ∧ k ≤ 8 ∧
      out.reg 1 = some (.word (BitVec.ofNat w (bernStep m r))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w m)) ∧
      out.reg 4 = some (.word (bitWord w (bernDigit m r 0))) ∧
      out.reg 7 = some (comparisonWord w (bernDigit m r 0 == tape c)) ∧
      out.memory = σ.memory ∧
      (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → out.reg x = σ.reg x) := by
  have oneFits : 1 < 2 ^ w := by omega
  have twoR : 2 * r < 2 ^ w := by omega
  have mFits : m < 2 ^ w := by omega
  let s1 := σ.writeWord 1 (BitVec.ofNat w (2 * r))
  have e1 : Exec tape (.prim (.wordBinary .add 1 1 1)) σ c 1 (.normal s1 c) :=
    Exec.wordBinary .add 1 1 1 (a := BitVec.ofNat w r) (b := BitVec.ofNat w r) rReg rReg
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat, two_mul])
  have s1r1 : s1.reg 1 = some (.word (BitVec.ofNat w (2 * r))) := by simp [s1]
  have s1r2 : s1.reg 2 = some (.word (BitVec.ofNat w m)) := by simp [s1, Store.writeWord, mReg]
  let s2 := s1.writeWord 3 (bitWord w (decide (2 * r < m)))
  have e2 : Exec tape (.prim (.wordBinary .lt 3 1 2)) s1 c 1 (.normal s2 c) :=
    Exec.wordBinary .lt 3 1 2 s1r1 s1r2
      (by simp [evalWordBinary, comparisonWord, bitWord, BitVec.ult, Nat.mod_eq_of_lt twoR,
        Nat.mod_eq_of_lt mFits])
  have s2r1 : s2.reg 1 = some (.word (BitVec.ofNat w (2 * r))) := by simp [s2, Store.writeWord, s1r1]
  have s2r2 : s2.reg 2 = some (.word (BitVec.ofNat w m)) := by simp [s2, Store.writeWord, s1r2]
  have digit0 : bernDigit m r 0 = decide (m ≤ 2 * r) := bernDigit_zero m r

  have branch : ∃ (k3 : ℕ) (s4 : Store w),
      Exec tape (.ite 3 (.seq (.prim (.wordBinary .sub 1 1 2)) (.prim (.wordConst 4 1)))
        (.prim (.wordConst 4 0))) s2 c k3 (.normal s4 c) ∧ k3 ≤ 4 ∧
      s4.reg 1 = some (.word (BitVec.ofNat w (bernStep m r))) ∧
      s4.reg 2 = some (.word (BitVec.ofNat w m)) ∧
      s4.reg 4 = some (.word (bitWord w (bernDigit m r 0))) ∧ s4.memory = σ.memory ∧
      (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → s4.reg x = σ.reg x) := by
    by_cases h : m ≤ 2 * r
    · have test : s2.reg 3 = some (.word 0) := by
        simp [s2, bitWord, show ¬ 2 * r < m by omega]
      let s3 := s2.writeWord 1 (BitVec.ofNat w (2 * r - m))
      have e3 : Exec tape (.prim (.wordBinary .sub 1 1 2)) s2 c 1 (.normal s3 c) :=
        Exec.wordBinary .sub 1 1 2 s2r1 s2r2
          (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ mFits h])
      let s4 := s3.writeWord 4 (BitVec.ofNat w 1)
      have e4 : Exec tape (.prim (.wordConst 4 1)) s3 c 1 (.normal s4 c) := Exec.wordConst 4 oneFits
      refine ⟨_, s4, Exec.iteZeroNormal test (Exec.seqNormal e3 e4), le_refl _, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s4, s3, Store.writeWord, bernStep, h]
      · simp [s4, s3, Store.writeWord, s2r2]
      · simp [s4, digit0, h, bitWord]
      · simp [s4, s3, s2, s1]
      · intro x h1 h3 h4
        simp [s4, s3, s2, s1, Store.writeWord, h1, h3, h4]
    · have test : s2.reg 3 = some (.word 1) := by
        simp [s2, bitWord, show 2 * r < m by omega]
      let s4 := s2.writeWord 4 (BitVec.ofNat w 0)
      have e4 : Exec tape (.prim (.wordConst 4 0)) s2 c 1 (.normal s4 c) := Exec.wordConst 4 (by omega)
      refine ⟨_, s4, Exec.iteNonzero (x := .seq (.prim (.wordBinary .sub 1 1 2)) (.prim (.wordConst 4 1)))
        test (one_ne_zero_bitvec oneFits) e4, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp [s4, Store.writeWord, s2r1, bernStep, h]
      · simp [s4, Store.writeWord, s2r2]
      · simp [s4, digit0, h, bitWord]
      · simp [s4, s2, s1]
      · intro x h1 h3 h4
        simp [s4, s2, s1, Store.writeWord, h1, h3, h4]
  obtain ⟨k3, s4, e3, c3, s4r1, s4r2, s4r4, s4mem, s4frame⟩ := branch
  let s5 := s4.afterReadBit 5 (tape c)
  have e5 : Exec tape (.prim (.readBit 5)) s4 c 1 (.normal s5 (c + 1)) := Exec.readBit s4 5 tape c
  have s5r4 : s5.reg 4 = some (.word (bitWord w (bernDigit m r 0))) := by
    simp [s5, Store.afterReadBit, s4r4]
  have s5r5 : s5.reg 5 = some (.word (bitWord w (tape c))) := by
    simp [s5, Store.afterReadBit, bitWord]
  let s6 := s5.writeWord 7 (bitWord w (bernDigit m r 0 == tape c))
  have e6 : Exec tape (.prim (.wordBinary .eq 7 4 5)) s5 (c + 1) 1 (.normal s6 (c + 1)) :=
    Exec.wordBinary .eq 7 4 5 s5r4 s5r5
      (by simp only [evalWordBinary, bitWord_beq oneFits]; rfl)
  refine ⟨_, s6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e5 e6))),
    by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s6, s5, Store.writeWord, Store.afterReadBit, s4r1]
  · simp [s6, s5, Store.writeWord, Store.afterReadBit, s4r2]
  · simp [s6, Store.writeWord, s5r4]
  · simp [s6, comparisonWord, bitWord]
  · simp [s6, s5, Store.afterReadBit, s4mem]
  · intro x h1 h3 h4 h5 h7
    simp [s6, s5, Store.writeWord, Store.afterReadBit, h5, h7, s4frame x h1 h3 h4]

public theorem bernLoop_exec {w m : ℕ} {tape : BitTape} (pos : 0 < m) (fits : 2 * m < 2 ^ w) :
    ∀ (i r : ℕ) (σ : Store w) (c : ℕ), r ≤ m →
      σ.reg 1 = some (.word (BitVec.ofNat w r)) → σ.reg 2 = some (.word (BitVec.ofNat w m)) →
      σ.reg 7 = some (.word 1) →
      (∀ j < i, tape (c + j) = bernDigit m r j) → tape (c + i) = !bernDigit m r i →
      ∃ (k : ℕ) (out : Store w), Exec tape (.loop 7 bernRound) σ c k (.normal out (c + i + 1)) ∧
        k ≤ 10 * i + 11 ∧ out.reg 4 = some (.word (bitWord w (bernDigit m r i))) ∧
        out.memory = σ.memory ∧
        (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → out.reg x = σ.reg x) := by
  have oneFits : 1 < 2 ^ w := by omega
  intro i
  induction i with
  | zero =>
    intro r σ c le rReg mReg flag _ here
    obtain ⟨k, out, run, cost, _, _, r4, r7, mem, frame⟩ := bernRound_exec (tape := tape) (c := c) pos le fits rReg mReg
    have differ : (bernDigit m r 0 == tape c) = false := by
      simp only [Nat.add_zero] at here
      rw [here]
      cases bernDigit m r 0 <;> rfl
    rw [differ] at r7
    exact ⟨k + 2 + 1, out, Exec.loopNormal flag (one_ne_zero_bitvec oneFits) run (Exec.loopExit r7),
      by omega, r4, mem, frame⟩
  | succ i ih =>
    intro r σ c le rReg mReg flag before here
    obtain ⟨k, out, run, cost, r1, r2, _, r7, mem, frame⟩ := bernRound_exec (tape := tape) (c := c) pos le fits rReg mReg
    have agree : (bernDigit m r 0 == tape c) = true := by
      have := before 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [this]
      cases bernDigit m r 0 <;> rfl
    rw [agree] at r7
    obtain ⟨k', out', loop, cost', r4', mem', frame'⟩ := ih (bernStep m r) out (c + 1) (bernStep_le le) r1 r2 r7
      (fun j hj ↦ by
        rw [← bernDigit_succ, Nat.add_right_comm c 1 j, Nat.add_assoc]
        simpa [Nat.add_comm 1 j] using before (j + 1) (by omega))
      (by rw [← bernDigit_succ, Nat.add_assoc, Nat.add_comm 1 i]; exact here)
    rw [← bernDigit_succ] at r4'
    refine ⟨k + 2 + k', out', ?_, by omega, r4', mem'.trans mem,
      fun x a b d e g ↦ (frame' x a b d e g).trans (frame x a b d e g)⟩
    have eq : c + 1 + i + 1 = c + (i + 1) + 1 := by omega
    rw [← eq]
    exact Exec.loopNormal flag (one_ne_zero_bitvec oneFits) run loop

public theorem bernoulliProgram_exec {w m r : ℕ} {σ : Store w} {tape : BitTape} {c i : ℕ}
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w)
    (rReg : σ.reg 1 = some (.word (BitVec.ofNat w r))) (mReg : σ.reg 2 = some (.word (BitVec.ofNat w m)))
    (before : ∀ j < i, tape (c + j) = bernDigit m r j) (here : tape (c + i) = !bernDigit m r i) :
    ∃ (k : ℕ) (out : Store w), Exec tape bernoulliProgram σ c k (.normal out (c + i + 1)) ∧
      k ≤ 10 * i + 12 ∧ out.reg 4 = some (.word (bitWord w (bernDigit m r i))) ∧
      out.memory = σ.memory ∧
      (∀ x, x ≠ 1 → x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 7 → out.reg x = σ.reg x) := by
  have oneFits : 1 < 2 ^ w := by omega
  let s := σ.writeWord 7 (BitVec.ofNat w 1)
  have e : Exec tape (.prim (.wordConst 7 1)) σ c 1 (.normal s c) := Exec.wordConst 7 oneFits
  obtain ⟨k, out, loop, cost, r4, mem, frame⟩ := bernLoop_exec (tape := tape) pos fits i r s c le
    (by simp [s, Store.writeWord, rReg]) (by simp [s, Store.writeWord, mReg]) (by simp [s]) before here
  exact ⟨1 + k, out, Exec.seqNormal e loop, by omega, r4, by simpa [s] using mem,
    fun x a b d e g ↦ (frame x a b d e g).trans (by simp [s, Store.writeWord, g])⟩

public theorem bernoulliProgram_ae_terminates {w m r : ℕ} (σ : Store w) (pos : 0 < m) (le : r ≤ m)
    (fits : 2 * m < 2 ^ w)
    (rReg : σ.reg 1 = some (.word (BitVec.ofNat w r))) (mReg : σ.reg 2 = some (.word (BitVec.ofNat w m))) :
    ∀ᵐ tape ∂fairTape, ∃ k final cursor, Exec tape bernoulliProgram σ 0 k (.normal final cursor) := by
  filter_upwards [ae_exists_bernStop m r] with tape ⟨i, before, here⟩
  obtain ⟨k, out, run, _⟩ := bernoulliProgram_exec (tape := tape) (c := 0) pos le fits rReg mReg
    (fun j hj ↦ by simpa using before j hj) (by simpa using here)
  exact ⟨k, out, _, run⟩

public theorem bernoulliProgram_law {w m r : ℕ} (σ : Store w) (pos : 0 < m) (le : r ≤ m)
    (fits : 2 * m < 2 ^ w)
    (rReg : σ.reg 1 = some (.word (BitVec.ofNat w r))) (mReg : σ.reg 2 = some (.word (BitVec.ofNat w m))) :
    fairTape {tape | ∃ k final cursor, Exec tape bernoulliProgram σ 0 k (.normal final cursor) ∧
      final.reg 4 = some (.word 1)} = ENNReal.ofReal ((r : ℝ) / m) := by
  have oneFits : 1 < 2 ^ w := by omega
  let ones := {tape : BitTape | ∃ k final cursor, Exec tape bernoulliProgram σ 0 k (.normal final cursor) ∧
      final.reg 4 = some (.word 1)}
  let hit (i : ℕ) : Set BitTape := if bernDigit m r i then bernStopSet m r i else ∅
  have runAt (i : ℕ) (tape : BitTape) (h : tape ∈ bernStopSet m r i) :
      ∃ k out, Exec tape bernoulliProgram σ 0 k (.normal out (0 + i + 1)) ∧
        out.reg 4 = some (.word (bitWord w (bernDigit m r i))) := by
    obtain ⟨k, out, run, _, r4, _⟩ := bernoulliProgram_exec (tape := tape) (c := 0) pos le fits rReg mReg
      (fun j hj ↦ by simpa using h.1 j hj) (by simpa using h.2)
    exact ⟨k, out, run, r4⟩
  have inter : ones ∩ (⋃ i, bernStopSet m r i) = ⋃ i, hit i := by
    ext tape
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨k, final, cursor, run, one⟩, i, hi⟩
      obtain ⟨k', out, run', r4⟩ := runAt i tape hi
      have same := (Outcome.normal.inj (run.deterministic run').2).1
      subst same
      rw [one] at r4
      have digit : bernDigit m r i = true := by
        have := bitWord_injective oneFits (b := true) (Value.word.inj (Option.some.inj r4)).symm
        exact this
      exact ⟨i, by simp [hit, digit, hi]⟩
    · rintro ⟨i, hi⟩
      by_cases digit : bernDigit m r i
      · simp only [hit, digit, ite_true] at hi
        obtain ⟨k, out, run, r4⟩ := runAt i tape hi
        exact ⟨⟨k, out, _, run, by simpa [bitWord, digit] using r4⟩, i, hi⟩
      · simp [hit, digit] at hi
  have conull : fairTape (⋃ i, bernStopSet m r i)ᶜ = 0 := by
    rw [← ae_iff.mp (ae_exists_bernStop m r)]
    congr 1
    ext tape
    simp
  have hitMeas (i : ℕ) : MeasurableSet (hit i) := by
    unfold hit
    split
    · exact measurableSet_bernStopSet m r i
    · exact MeasurableSet.empty
  have hitDisjoint : Pairwise (Function.onFun Disjoint hit) := by
    intro i j ne
    have := bernStopSet_disjoint m r ne
    by_cases a : bernDigit m r i <;> by_cases b : bernDigit m r j <;>
      simp_all [hit, Function.onFun]
  change fairTape ones = _
  rw [← measure_inter_conull conull, inter, measure_iUnion hitDisjoint hitMeas, ← bernDigits_tsum pos le]
  congr 1
  funext i
  by_cases d : bernDigit m r i <;> simp [hit, d, fairTape_bernStopSet]

public theorem bernoulliProgram_expected_steps {w m r : ℕ} (σ : Store w) (pos : 0 < m) (le : r ≤ m)
    (fits : 2 * m < 2 ^ w)
    (rReg : σ.reg 1 = some (.word (BitVec.ofNat w r))) (mReg : σ.reg 2 = some (.word (BitVec.ofNat w m))) :
    ∃ cost : BitTape → ℝ≥0∞, Measurable cost ∧ (∫⁻ tape, cost tape ∂fairTape) = 22 ∧
      ∀ᵐ tape ∂fairTape, ∀ k final cursor, Exec tape bernoulliProgram σ 0 k (.normal final cursor) →
        (k : ℝ≥0∞) ≤ cost tape := by
  let cost : BitTape → ℝ≥0∞ := fun tape ↦
    ∑' i, (bernStopSet m r i).indicator (fun _ ↦ ((10 * i + 12 : ℕ) : ℝ≥0∞)) tape
  have meas : Measurable cost :=
    Measurable.tsum fun i ↦ measurable_const.indicator (measurableSet_bernStopSet m r i)
  refine ⟨cost, meas, ?_, ?_⟩
  · rw [lintegral_tsum fun i ↦ (measurable_const.indicator (measurableSet_bernStopSet m r i)).aemeasurable,
      ← bernCost_tsum]
    congr 1
    funext i
    rw [lintegral_indicator_const (measurableSet_bernStopSet m r i), fairTape_bernStopSet, mul_comm]
  · filter_upwards [ae_exists_bernStop m r] with tape ⟨i, hi⟩
    intro k final cursor run
    obtain ⟨k', out, run', cost', _, _⟩ := bernoulliProgram_exec (tape := tape) (c := 0) pos le fits rReg mReg
      (fun j hj ↦ by simpa using hi.1 j hj) (by simpa using hi.2)
    have same := (run.deterministic run').1
    subst same
    calc (k : ℝ≥0∞) ≤ ((10 * i + 12 : ℕ) : ℝ≥0∞) := by exact_mod_cast cost'
      _ = (bernStopSet m r i).indicator (fun _ ↦ ((10 * i + 12 : ℕ) : ℝ≥0∞)) tape := by
        rw [Set.indicator_of_mem hi]
      _ ≤ cost tape := ENNReal.le_tsum (f := fun i ↦
          (bernStopSet m r i).indicator (fun _ ↦ ((10 * i + 12 : ℕ) : ℝ≥0∞)) tape) i

#print axioms bernRound_exec
#print axioms bernLoop_exec
#print axioms bernoulliProgram_exec
#print axioms bernoulliProgram_ae_terminates
#print axioms bernoulliProgram_law
#print axioms bernoulliProgram_expected_steps

end UDG.Ram
