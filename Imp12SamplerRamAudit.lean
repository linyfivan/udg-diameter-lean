module

public import Imp12TapeAudit
public import BernoulliSamplerRamAudit

namespace ImproveAudit

open UDG.Spec UDG.Ram MeasureTheory
open scoped ENNReal

@[expose] public def smpBit (x : Bool) : ℕ := if x then 1 else 0

@[expose] public def smpPartial (tape : BitTape) (c i : ℕ) : ℕ :=
  ∑ t ∈ Finset.range i, smpBit (tape (c + t)) * 2 ^ t

public theorem smpBit_le (x : Bool) : smpBit x ≤ 1 := by cases x <;> simp [smpBit]

public theorem smpPartial_succ (tape : BitTape) (c i : ℕ) :
    smpPartial tape c (i + 1) = smpPartial tape c i + smpBit (tape (c + i)) * 2 ^ i := by
  simp [smpPartial, Finset.sum_range_succ]

public theorem smpPartial_lt (tape : BitTape) (c : ℕ) : ∀ i, smpPartial tape c i < 2 ^ i
  | 0 => by simp [smpPartial]
  | i + 1 => by
    rw [smpPartial_succ, pow_succ]
    have := smpPartial_lt tape c i
    have hb := smpBit_le (tape (c + i))
    nlinarith

public theorem blockVal_shiftTape_eq (b c : ℕ) (tape : BitTape) :
    blockVal b (shiftTape c tape) = smpPartial tape c b := by
  unfold blockVal bitsEquiv smpPartial
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, id_eq, finFunctionFinEquiv_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : tape (c + i) <;> simp [tapePrefix, shiftTape, h, smpBit] <;> rfl

public theorem smp_bitWord (w : ℕ) (x : Bool) :
    (if x then (1 : BitVec w) else 0) = BitVec.ofNat w (smpBit x) := by
  cases x <;> rfl

public theorem smp_ofNat_ne_zero {w a : ℕ} (pos : 0 < a) (fits : a < 2 ^ w) :
    BitVec.ofNat w a ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  simp [Nat.mod_eq_of_lt fits] at this
  omega

public theorem smp_ofNat_inj {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

public theorem smp_pow_lt {w b : ℕ} (hbw : b < w) : 2 ^ b < 2 ^ w :=
  Nat.pow_lt_pow_right (by norm_num) hbw

@[expose] public def smpBitBody : Stmt :=
  .seq (.prim (.readBit 6))
  (.seq (.prim (.wordBinary .mul 6 6 4))
  (.seq (.prim (.wordBinary .add 3 3 6))
  (.seq (.prim (.wordBinary .add 4 4 4))
        (.prim (.wordBinary .sub 5 5 0)))))

public theorem smpBitLoop_exec {w b : ℕ} {tape : BitTape} {c : ℕ} (hbw : b < w) :
    ∀ (r i : ℕ) (σ : Store w), i + r = b →
      σ.reg 0 = some (.word (BitVec.ofNat w 1)) →
      σ.reg 3 = some (.word (BitVec.ofNat w (smpPartial tape c i))) →
      σ.reg 4 = some (.word (BitVec.ofNat w (2 ^ i))) →
      σ.reg 5 = some (.word (BitVec.ofNat w r)) →
      ∃ out : Store w, Exec tape (.loop 5 smpBitBody) σ (c + i) (7 * r + 1) (.normal out (c + b)) ∧
        out.reg 3 = some (.word (BitVec.ofNat w (smpPartial tape c b))) ∧
        out.memory = σ.memory ∧
        (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → out.reg x = σ.reg x) := by
  have hpow : 2 ^ b < 2 ^ w := smp_pow_lt hbw
  have hbW : b < 2 ^ w := lt_of_lt_of_le hbw (Nat.lt_two_pow_self).le
  intro r
  induction r with
  | zero =>
    intro i σ hi r0 r3 r4 r5
    have hib : i = b := by omega
    subst hib
    exact ⟨σ, Exec.loopExit (by rw [r5]; rfl), r3, rfl, fun _ _ _ _ _ => rfl⟩
  | succ r ih =>
    intro i σ hi r0 r3 r4 r5
    have hiw : 2 ^ (i + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpi : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [pow_succ]; ring
    let x := tape (c + i)
    let s1 := σ.afterReadBit 6 x
    have e1 : Exec tape (.prim (.readBit 6)) σ (c + i) 1 (.normal s1 (c + i + 1)) :=
      Exec.readBit σ 6 tape (c + i)
    have s1r6 : s1.reg 6 = some (.word (BitVec.ofNat w (smpBit x))) := by
      rw [show s1.reg 6 = some (.word (if x then 1 else 0)) from rfl, smp_bitWord]
    have s1r4 : s1.reg 4 = some (.word (BitVec.ofNat w (2 ^ i))) := by
      simp [s1, Store.afterReadBit, r4]
    let s2 := s1.writeWord 6 (BitVec.ofNat w (smpBit x * 2 ^ i))
    have e2 : Exec tape (.prim (.wordBinary .mul 6 6 4)) s1 (c + i + 1) 1 (.normal s2 (c + i + 1)) :=
      Exec.wordBinary .mul 6 6 4 s1r6 s1r4 (by
        show some (Value.word (BitVec.ofNat w (smpBit x) * BitVec.ofNat w (2 ^ i))) = _
        rw [BitVec.ofNat_mul_ofNat])
    have s2r3 : s2.reg 3 = some (.word (BitVec.ofNat w (smpPartial tape c i))) := by
      simp [s2, s1, Store.writeWord, Store.afterReadBit, r3]
    let s3 := s2.writeWord 3 (BitVec.ofNat w (smpPartial tape c (i + 1)))
    have e3 : Exec tape (.prim (.wordBinary .add 3 3 6)) s2 (c + i + 1) 1 (.normal s3 (c + i + 1)) :=
      Exec.wordBinary .add 3 3 6 (b := BitVec.ofNat w (smpBit x * 2 ^ i)) s2r3 (by simp [s2])
        (by
          show some (Value.word (BitVec.ofNat w (smpPartial tape c i) + BitVec.ofNat w (smpBit x * 2 ^ i))) = _
          rw [BitVec.ofNat_add_ofNat, smpPartial_succ])
    have s3r4 : s3.reg 4 = some (.word (BitVec.ofNat w (2 ^ i))) := by
      simp [s3, s2, Store.writeWord, s1r4]
    let s4 := s3.writeWord 4 (BitVec.ofNat w (2 ^ (i + 1)))
    have e4 : Exec tape (.prim (.wordBinary .add 4 4 4)) s3 (c + i + 1) 1 (.normal s4 (c + i + 1)) :=
      Exec.wordBinary .add 4 4 4 s3r4 s3r4 (by
        show some (Value.word (BitVec.ofNat w (2 ^ i) + BitVec.ofNat w (2 ^ i))) = _
        rw [BitVec.ofNat_add_ofNat, hpi])
    have s4r5 : s4.reg 5 = some (.word (BitVec.ofNat w (r + 1))) := by
      simp [s4, s3, s2, s1, Store.writeWord, Store.afterReadBit, r5]
    have s4r0 : s4.reg 0 = some (.word (BitVec.ofNat w 1)) := by
      simp [s4, s3, s2, s1, Store.writeWord, Store.afterReadBit, r0]
    let s5 := s4.writeWord 5 (BitVec.ofNat w r)
    have e5 : Exec tape (.prim (.wordBinary .sub 5 5 0)) s4 (c + i + 1) 1 (.normal s5 (c + i + 1)) :=
      Exec.wordBinary .sub 5 5 0 s4r5 s4r0
        (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]; simp)
    obtain ⟨out, run, o3, omem, oframe⟩ := ih (i + 1) s5 (by omega)
      (by simp [s5, s4, s3, s2, s1, Store.writeWord, Store.afterReadBit, r0])
      (by simp [s5, s4, s3, Store.writeWord])
      (by simp [s5, s4, Store.writeWord])
      (by simp [s5])
    refine ⟨out, ?_, o3, ?_, ?_⟩
    · have body : Exec tape smpBitBody σ (c + i) 5 (.normal s5 (c + (i + 1))) := by
        have := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5)))
        rw [show c + (i + 1) = c + i + 1 by omega]
        exact this
      have := Exec.loopNormal (t := 5) (body := smpBitBody) r5
        (smp_ofNat_ne_zero (by omega) (by omega)) body run
      rw [show 7 * (r + 1) + 1 = 5 + 2 + (7 * r + 1) by ring]
      exact this
    · rw [omem]; simp [s5, s4, s3, s2, s1, Store.afterReadBit]
    · intro y h3 h4 h5 h6
      rw [oframe y h3 h4 h5 h6]
      simp [s5, s4, s3, s2, s1, Store.writeWord, Store.afterReadBit, h3, h4, h5, h6]

@[expose] public def smpBlockBody : Stmt :=
  .seq (.prim (.wordConst 3 0))
  (.seq (.prim (.wordConst 4 1))
  (.seq (.prim (.wordBinary .add 5 2 3))
  (.seq (.loop 5 smpBitBody)
        (.prim (.wordBinary .le 7 1 3)))))

public structure SmpRegs {w : ℕ} (σ : Store w) (M b : ℕ) : Prop where
  one : σ.reg 0 = some (.word (BitVec.ofNat w 1))
  bound : σ.reg 1 = some (.word (BitVec.ofNat w M))
  width : σ.reg 2 = some (.word (BitVec.ofNat w b))

public theorem SmpRegs.of_frame {w M b : ℕ} {σ out : Store w} (h : SmpRegs σ M b)
    (frame : ∀ x : Register, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → out.reg x = σ.reg x) :
    SmpRegs out M b :=
  ⟨by rw [frame 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.one,
   by rw [frame 1 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.bound,
   by rw [frame 2 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h.width⟩

public theorem smpBlock_exec {w M b : ℕ} {tape : BitTape} {c : ℕ} {σ : Store w}
    (hbw : b < w) (hMw : M < 2 ^ w) (regs : SmpRegs σ M b) :
    ∃ out : Store w, Exec tape smpBlockBody σ c (7 * b + 5) (.normal out (c + b)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (smpPartial tape c b))) ∧
      out.reg 7 = some (.word (if M ≤ smpPartial tape c b then 1 else 0)) ∧
      out.memory = σ.memory ∧
      (∀ x : Register, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → out.reg x = σ.reg x) := by
  have hpow : 2 ^ b < 2 ^ w := smp_pow_lt hbw
  have oneFits : 1 < 2 ^ w := by
    have : 0 < b + 1 := by omega
    have := Nat.one_lt_two_pow_iff.mpr (show w ≠ 0 by omega)
    exact this
  have hvW : smpPartial tape c b < 2 ^ w := (smpPartial_lt tape c b).trans hpow
  let s1 := σ.writeWord 3 (BitVec.ofNat w 0)
  have e1 : Exec tape (.prim (.wordConst 3 0)) σ c 1 (.normal s1 c) := Exec.wordConst 3 (by omega)
  let s2 := s1.writeWord 4 (BitVec.ofNat w 1)
  have e2 : Exec tape (.prim (.wordConst 4 1)) s1 c 1 (.normal s2 c) := Exec.wordConst 4 oneFits
  let s3 := s2.writeWord 5 (BitVec.ofNat w b)
  have s2r2 : s2.reg 2 = some (.word (BitVec.ofNat w b)) := by
    simp [s2, s1, Store.writeWord, regs.width]
  have e3 : Exec tape (.prim (.wordBinary .add 5 2 3)) s2 c 1 (.normal s3 c) :=
    Exec.wordBinary .add 5 2 3 (a := BitVec.ofNat w b) (b := BitVec.ofNat w 0) s2r2
      (by simp [s2, s1, Store.writeWord]) (by
        show some (Value.word (BitVec.ofNat w b + BitVec.ofNat w 0)) = _
        rw [BitVec.ofNat_add_ofNat, Nat.add_zero])
  obtain ⟨s4, e4, r3, mem4, frame4⟩ := smpBitLoop_exec (tape := tape) (c := c) hbw b 0 s3 (by omega)
    (by simp [s3, s2, s1, Store.writeWord, regs.one])
    (by simp [s3, s2, s1, Store.writeWord, smpPartial])
    (by simp [s3, s2, Store.writeWord])
    (by simp [s3])
  have s4r1 : s4.reg 1 = some (.word (BitVec.ofNat w M)) := by
    rw [frame4 1 (by decide) (by decide) (by decide) (by decide)]
    simp [s3, s2, s1, Store.writeWord, regs.bound]
  let s5 := s4.writeWord 7 (if M ≤ smpPartial tape c b then 1 else 0)
  have e5 : Exec tape (.prim (.wordBinary .le 7 1 3)) s4 (c + b) 1 (.normal s5 (c + b)) :=
    Exec.wordBinary .le 7 1 3 s4r1 r3 (by
      show some (comparisonWord w ((BitVec.ofNat w M).ule (BitVec.ofNat w (smpPartial tape c b)))) = _
      rw [BitVec.ule_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMw,
        Nat.mod_eq_of_lt hvW]
      by_cases h : M ≤ smpPartial tape c b <;> simp [comparisonWord, h])
  refine ⟨s5, ?_, ?_, by simp [s5], ?_, ?_⟩
  · have := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal
      (by simpa using e4) e5)))
    rw [show 7 * b + 5 = 1 + (1 + (1 + ((7 * b + 1) + 1))) by ring]
    exact this
  · simp [s5, Store.writeWord, r3]
  · simp [s5, mem4, s3, s2, s1]
  · intro x h3 h4 h5 h6 h7
    simp only [s5, Store.writeWord, h7, ite_false]
    rw [frame4 x h3 h4 h5 h6]
    simp [s3, s2, s1, Store.writeWord, h3, h4, h5]

public theorem shiftTape_shiftTape_smp (s t : ℕ) (tape : BitTape) :
    shiftTape s (shiftTape t tape) = shiftTape (t + s) tape := by
  funext i; simp [shiftTape, Nat.add_assoc]

public theorem smpBlockLoop_exec {w M b v : ℕ} {tape : BitTape} (hbw : b < w) (hMw : M < 2 ^ w)
    (hv : v < M) :
    ∀ (j c : ℕ) (σ : Store w), SmpRegs σ M b → σ.reg 7 = some (.word (BitVec.ofNat w 1)) →
      shiftTape c tape ∈ hitSet M b v j →
      ∃ out : Store w, Exec tape (.loop 7 smpBlockBody) σ c ((j + 1) * (7 * b + 7) + 1)
          (.normal out (c + (j + 1) * b)) ∧
        out.reg 3 = some (.word (BitVec.ofNat w v)) ∧ out.memory = σ.memory ∧
        (∀ x : Register, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → out.reg x = σ.reg x) := by
  have oneFits : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr (by omega)
  intro j
  induction j with
  | zero =>
    intro c σ regs r7 hit
    have hval : smpPartial tape c b = v := by
      rw [← blockVal_shiftTape_eq]; exact hit
    obtain ⟨s, run, r3, r7', mem, frame⟩ := smpBlock_exec (tape := tape) (c := c) hbw hMw regs
    rw [hval] at r3 r7'
    simp only [show ¬ M ≤ v by omega, ↓reduceIte] at r7'
    refine ⟨s, ?_, r3, mem, frame⟩
    have := Exec.loopNormal (t := 7) r7 (smp_ofNat_ne_zero (by omega) oneFits) run
      (Exec.loopExit (body := smpBlockBody) r7')
    simpa [show (0 + 1) * (7 * b + 7) + 1 = 7 * b + 5 + 2 + 1 by ring] using this
  | succ j ih =>
    intro c σ regs r7 hit
    have hrej : M ≤ smpPartial tape c b := by
      rw [← blockVal_shiftTape_eq]; exact hit.1
    have hnext : shiftTape (c + b) tape ∈ hitSet M b v j := by
      rw [← shiftTape_shiftTape_smp]; exact hit.2
    obtain ⟨s, run, _, r7', mem, frame⟩ := smpBlock_exec (tape := tape) (c := c) hbw hMw regs
    simp only [hrej, ↓reduceIte] at r7'
    obtain ⟨out, loop, o3, omem, oframe⟩ := ih (c + b) s (regs.of_frame frame) r7' hnext
    refine ⟨out, ?_, o3, omem.trans mem, fun x a d e g h => (oframe x a d e g h).trans
      (frame x a d e g h)⟩
    have := Exec.loopNormal (t := 7) r7 (smp_ofNat_ne_zero (by omega) oneFits) run loop
    rw [show c + (j + 1 + 1) * b = c + b + (j + 1) * b by ring,
      show (j + 1 + 1) * (7 * b + 7) + 1 = 7 * b + 5 + 2 + ((j + 1) * (7 * b + 7) + 1) by ring]
    exact this

public theorem smpBlockLoop_none {w M b : ℕ} {tape : BitTape} (hbw : b < w) (hMw : M < 2 ^ w) :
    ∀ (k c : ℕ) (σ : Store w) (out : Outcome w), SmpRegs σ M b →
      σ.reg 7 = some (.word (BitVec.ofNat w 1)) →
      (∀ j, M ≤ smpPartial tape (c + j * b) b) →
      ¬ Exec tape (.loop 7 smpBlockBody) σ c k out := by
  have oneFits : 1 < 2 ^ w := Nat.one_lt_two_pow_iff.mpr (by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c σ out regs r7 hall h
    obtain ⟨s, run, _, r7', _, frame⟩ := smpBlock_exec (tape := tape) (c := c) hbw hMw regs
    have hrej : M ≤ smpPartial tape c b := by simpa using hall 0
    simp only [hrej, ↓reduceIte] at r7'
    cases h with
    | loopExit h0 =>
      rw [r7] at h0
      exact smp_ofNat_ne_zero (w := w) (a := 1) (by omega) oneFits
        (Value.word.inj (Option.some.inj h0))
    | @loopNormal _ _ _ σ₁ _ c₁ k₁ k₂ _ _ _ _ hbody hloop =>
      obtain ⟨hk, ho⟩ := run.deterministic hbody
      cases ho
      exact ih k₂ (by omega) (c + b) s _ (regs.of_frame frame) r7'
        (fun j => by
          have := hall (j + 1)
          rwa [show c + (j + 1) * b = c + b + j * b by ring] at this) hloop
    | loopReturned _ _ hbody =>
      exact absurd (run.deterministic hbody).2 (by simp)

@[expose] public def smpSetup (C : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 C))
  (.seq (.prim (.load .word 1 0))
  (.seq (.prim (.wordConst 0 (C + 1)))
  (.seq (.prim (.load .word 2 0))
  (.seq (.prim (.wordConst 0 1))
        (.prim (.wordConst 7 1))))))

@[expose] public def smpStore (C : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 (C + 2))) (.prim (.store 0 3))

@[expose] public def smpUniformProgram (C : ℕ) : Stmt :=
  .seq (smpSetup C) (.seq (.loop 7 smpBlockBody) (smpStore C))

public structure SmpParams {w : ℕ} (m : BitVec w → Option (Value w)) (C M b : ℕ) : Prop where
  bound : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w M))
  width : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w b))

@[expose] public def smpPoke {w : ℕ} (m : BitVec w → Option (Value w)) (a x : ℕ) :
    BitVec w → Option (Value w) :=
  fun i => if i = BitVec.ofNat w a then some (.word (BitVec.ofNat w x)) else m i

public theorem smpSetup_exec {w C M b : ℕ} {tape : BitTape} {c : ℕ} {σ : Store w}
    (hC : C + 2 < 2 ^ w) (params : SmpParams σ.memory C M b) :
    ∃ s : Store w, Exec tape (smpSetup C) σ c 6 (.normal s c) ∧ SmpRegs s M b ∧
      s.reg 7 = some (.word (BitVec.ofNat w 1)) ∧ s.memory = σ.memory := by
  let s1 := σ.writeWord 0 (BitVec.ofNat w C)
  have e1 : Exec tape (.prim (.wordConst 0 C)) σ c 1 (.normal s1 c) := Exec.wordConst 0 (by omega)
  let s2 := s1.writeWord 1 (BitVec.ofNat w M)
  have e2 : Exec tape (.prim (.load .word 1 0)) s1 c 1 (.normal s2 c) :=
    Exec.loadWord 1 0 (addr := BitVec.ofNat w C) (by simp [s1]) (by simpa [s1] using params.bound)
  let s3 := s2.writeWord 0 (BitVec.ofNat w (C + 1))
  have e3 : Exec tape (.prim (.wordConst 0 (C + 1))) s2 c 1 (.normal s3 c) :=
    Exec.wordConst 0 (by omega)
  let s4 := s3.writeWord 2 (BitVec.ofNat w b)
  have e4 : Exec tape (.prim (.load .word 2 0)) s3 c 1 (.normal s4 c) :=
    Exec.loadWord 2 0 (addr := BitVec.ofNat w (C + 1)) (by simp [s3])
      (by simpa [s3, s2, s1] using params.width)
  let s5 := s4.writeWord 0 (BitVec.ofNat w 1)
  have e5 : Exec tape (.prim (.wordConst 0 1)) s4 c 1 (.normal s5 c) := Exec.wordConst 0 (by omega)
  let s6 := s5.writeWord 7 (BitVec.ofNat w 1)
  have e6 : Exec tape (.prim (.wordConst 7 1)) s5 c 1 (.normal s6 c) := Exec.wordConst 7 (by omega)
  refine ⟨s6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), ⟨?_, ?_, ?_⟩, by simp [s6], by simp [s6, s5, s4, s3, s2, s1]⟩
  · simp [s6, s5, Store.writeWord]
  · simp [s6, s5, s4, s3, s2, Store.writeWord]
  · simp [s6, s5, s4, Store.writeWord]

public theorem smpStore_exec {w C v : ℕ} {tape : BitTape} {c : ℕ} {σ : Store w}
    (hC : C + 2 < 2 ^ w) (r3 : σ.reg 3 = some (.word (BitVec.ofNat w v))) :
    ∃ s : Store w, Exec tape (smpStore C) σ c 2 (.normal s c) ∧
      s.memory = smpPoke σ.memory (C + 2) v ∧ s.reg 3 = σ.reg 3 := by
  let s1 := σ.writeWord 0 (BitVec.ofNat w (C + 2))
  have e1 : Exec tape (.prim (.wordConst 0 (C + 2))) σ c 1 (.normal s1 c) := Exec.wordConst 0 hC
  have e2 := Exec.storeWord (tape := tape) (cursor := c) (σ := s1) 0 3
    (addr := BitVec.ofNat w (C + 2)) (v := BitVec.ofNat w v) (by simp [s1])
    (by simpa [s1, Store.writeWord] using r3)
  exact ⟨_, Exec.seqNormal e1 e2, rfl, by simp [s1, Store.writeCellWord, Store.writeWord]⟩

private theorem smp_cost_le (j b : ℕ) (hb : b = 0 → j = 0) :
    (j + 1) * (7 * b + 7) + 9 ≤ 14 * ((j + 1) * b) + 16 := by
  rcases Nat.eq_zero_or_pos b with h | h
  · have := hb h; subst h; subst this; norm_num
  · nlinarith

public theorem smpUniform_exec {w C M b : ℕ} {v : Fin M} {k : ℕ} {tape : BitTape} {c : ℕ}
    {σ : Store w} (hbw : b < w) (hMb : M ≤ 2 ^ b) (hC : C + 2 < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hd : drawUniform M b (shiftTape c tape) = some (v, k)) :
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (smpUniformProgram C) σ c steps (.normal out (c + k)) ∧
      out.memory = smpPoke σ.memory (C + 2) v ∧
      out.reg 3 = some (.word (BitVec.ofNat w v)) ∧
      (∃ j, k = (j + 1) * b ∧ steps = (j + 1) * (7 * b + 7) + 9 ∧
        shiftTape c tape ∈ hitSet M b v j) ∧
      steps ≤ 14 * k + 16 := by
  have hMw : M < 2 ^ w := lt_of_le_of_lt hMb (smp_pow_lt hbw)
  obtain ⟨j, hit, hk⟩ := (drawUniform_eq_some_iff v k _).mp hd
  obtain ⟨s, e1, regs, r7, mem1⟩ := smpSetup_exec (tape := tape) (c := c) hC params
  obtain ⟨s', e2, r3, mem2, _⟩ := smpBlockLoop_exec (tape := tape) hbw hMw v.isLt j c s regs r7 hit
  obtain ⟨s'', e3, mem3, r3'⟩ := smpStore_exec (tape := tape) (c := c + (j + 1) * b) hC r3
  refine ⟨6 + (((j + 1) * (7 * b + 7) + 1) + 2), s'', ?_, ?_, r3'.trans r3, ⟨j, hk.symm, by ring, hit⟩,
    ?_⟩
  · rw [← hk]; exact Exec.seqNormal e1 (Exec.seqNormal e2 e3)
  · rw [mem3, mem2, mem1]
  · rw [← hk]
    have hb0 : b = 0 → j = 0 := by
      intro hb; subst hb
      by_contra hj
      have h1 := ((mem_hitSet_iff M 0 v j _).mp hit).1 0 (by omega)
      have h2 := blockVal_lt 0 (shiftTape (0 * 0) (shiftTape c tape))
      have h3 := v.isLt
      rw [pow_zero] at h2
      omega
    have := smp_cost_le j b hb0
    omega

public theorem smpUniform_none {w C M b : ℕ} {tape : BitTape} {c : ℕ} {σ : Store w}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hC : C + 2 < 2 ^ w) (params : SmpParams σ.memory C M b)
    (hd : drawUniform M b (shiftTape c tape) = none) :
    ∀ (steps : ℕ) (out : Outcome w), ¬ Exec tape (smpUniformProgram C) σ c steps out := by
  have hMw : M < 2 ^ w := lt_of_le_of_lt hMb (smp_pow_lt hbw)
  have hall : ∀ j, M ≤ smpPartial tape (c + j * b) b := by
    intro j
    have := (drawUniform_eq_none_iff _).mp hd j
    rwa [blockAt, shiftTape_shiftTape_smp, blockVal_shiftTape_eq] at this
  obtain ⟨s, e1, regs, r7, _⟩ := smpSetup_exec (tape := tape) (c := c) hC params
  intro steps out h
  cases h with
  | seqNormal h1 h2 =>
    obtain ⟨_, ho⟩ := e1.deterministic h1
    cases ho
    cases h2 with
    | seqNormal h3 _ => exact smpBlockLoop_none hbw hMw _ c s _ regs r7 hall h3
    | seqReturned h3 => exact smpBlockLoop_none hbw hMw _ c s _ regs r7 hall h3
  | seqReturned h1 => exact absurd (e1.deterministic h1).2 (by simp)

public theorem shiftTape_zero_smp (tape : BitTape) : shiftTape 0 tape = tape := by
  funext i; simp [shiftTape]

open Classical in

@[expose] public noncomputable def smpExecEval {w : ℕ} (st : Stmt) (σ : Store w)
    (F : Store w → BitTape → ℝ≥0∞) (tape : BitTape) : ℝ≥0∞ :=
  if h : ∃ p : ℕ × Store w × ℕ, Exec tape st σ 0 p.1 (.normal p.2.1 p.2.2) then
    F h.choose.2.1 (shiftTape h.choose.2.2 tape)
  else 0

public theorem smpExecEval_of_exec {w : ℕ} {st : Stmt} {σ out : Store w}
    {F : Store w → BitTape → ℝ≥0∞} {tape : BitTape} {k c' : ℕ}
    (run : Exec tape st σ 0 k (.normal out c')) :
    smpExecEval st σ F tape = F out (shiftTape c' tape) := by
  unfold smpExecEval
  split_ifs with h
  · obtain ⟨_, ho⟩ := run.deterministic h.choose_spec
    injection ho with h1 h2
    rw [← h1, ← h2]
  · exact absurd ⟨(k, out, c'), run⟩ h

public theorem smpExecEval_of_none {w : ℕ} {st : Stmt} {σ : Store w}
    {F : Store w → BitTape → ℝ≥0∞} {tape : BitTape}
    (none : ∀ k (out : Outcome w), ¬ Exec tape st σ 0 k out) :
    smpExecEval st σ F tape = 0 := by
  unfold smpExecEval
  split_ifs with h
  · obtain ⟨p, run⟩ := h
    exact absurd run (none _ _)
  · rfl

section O2

variable {w C M b : ℕ} {σ : Store w}

public theorem smpUniform_steps_le_bits (hbw : b < w) (hMb : M ≤ 2 ^ b) (hC : C + 2 < 2 ^ w)
    (params : SmpParams σ.memory C M b) {tape : BitTape} {c steps : ℕ} {out : Outcome w}
    (h : Exec tape (smpUniformProgram C) σ c steps out) :
    (steps : ℝ≥0∞) ≤ 14 * drawBits M b (shiftTape c tape) + 16 := by
  cases hd : drawUniform M b (shiftTape c tape) with
  | none => exact absurd h (smpUniform_none hbw hMb hC params hd steps out)
  | some p =>
    obtain ⟨v, k⟩ := p
    obtain ⟨steps', out', run, _, _, _, hle⟩ := smpUniform_exec hbw hMb hC params hd
    obtain ⟨hk, _⟩ := run.deterministic h
    subst hk
    rw [drawBits, hd]
    simp only [Option.elim]
    exact_mod_cast hle

public theorem smpUniform_steps_eq_trials (hbw : b < w) (hMb : M ≤ 2 ^ b) (hC : C + 2 < 2 ^ w)
    (params : SmpParams σ.memory C M b) {tape : BitTape} {c steps : ℕ} {out : Outcome w}
    (h : Exec tape (smpUniformProgram C) σ c steps out) :
    (steps : ℝ≥0∞) = (7 * b + 7) * trials M b (shiftTape c tape) + 9 := by
  cases hd : drawUniform M b (shiftTape c tape) with
  | none => exact absurd h (smpUniform_none hbw hMb hC params hd steps out)
  | some p =>
    obtain ⟨v, k⟩ := p
    obtain ⟨steps', out', run, _, _, ⟨j, _, hs, hit⟩, _⟩ := smpUniform_exec hbw hMb hC params hd
    obtain ⟨hk, _⟩ := run.deterministic h
    subst hk
    rw [trials_eq_of_mem_hitSet v.isLt hit, hs]
    push_cast
    ring

public theorem smpUniform_ae_terminates (hM : 0 < M) (hbw : b < w) (hMb : M ≤ 2 ^ b)
    (hC : C + 2 < 2 ^ w) (params : SmpParams σ.memory C M b) :
    ∀ᵐ tape ∂fairTape, ∃ (steps : ℕ) (out : Store w) (c' : ℕ),
      Exec tape (smpUniformProgram C) σ 0 steps (.normal out c') := by
  filter_upwards [ae_drawUniform_isSome hM hMb] with tape hs
  obtain ⟨⟨v, k⟩, hd⟩ := Option.isSome_iff_exists.mp hs
  rw [← shiftTape_zero_smp tape] at hd
  obtain ⟨steps, out, run, _⟩ := smpUniform_exec hbw hMb hC params hd
  exact ⟨steps, out, _, run⟩

public theorem smpUniform_expected_steps (hM : 0 < M) (hbw : b < w) (hMb : M ≤ 2 ^ b)
    (hC : C + 2 < 2 ^ w) (params : SmpParams σ.memory C M b) :
    ∃ cost : BitTape → ℝ≥0∞, Measurable cost ∧
      ∫⁻ tape, cost tape ∂fairTape = 14 * (b * ((2 : ℝ≥0∞) ^ b / M)) + 16 ∧
      ∀ tape (steps : ℕ) (out : Outcome w), Exec tape (smpUniformProgram C) σ 0 steps out →
        (steps : ℝ≥0∞) ≤ cost tape := by
  refine ⟨fun tape => 14 * drawBits M b tape + 16,
    ((measurable_drawBits M b).const_mul 14).add_const 16, ?_, ?_⟩
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (measurable_drawBits M b),
      lintegral_drawBits hM hMb, lintegral_const, measure_univ, mul_one]
  · intro tape steps out h
    have := smpUniform_steps_le_bits hbw hMb hC params h
    rwa [shiftTape_zero_smp] at this

public theorem smpUniform_expected_steps_exact (hbw : b < w) (hMb : M ≤ 2 ^ b)
    (hC : C + 2 < 2 ^ w) (params : SmpParams σ.memory C M b) :
    ∃ cost : BitTape → ℝ≥0∞, Measurable cost ∧
      ∫⁻ tape, cost tape ∂fairTape = (7 * b + 7) * ((2 : ℝ≥0∞) ^ b / M) + 9 ∧
      ∀ tape (steps : ℕ) (out : Outcome w), Exec tape (smpUniformProgram C) σ 0 steps out →
        (steps : ℝ≥0∞) = cost tape := by
  have hmt : Measurable (trials M b) := by
    unfold trials
    exact measurable_const.add (Measurable.tsum fun k =>
      (measurable_one : Measurable (1 : BitTape → ℝ≥0∞)).indicator (measurableSet_rejSet M b (k + 1)))
  refine ⟨fun tape => (7 * b + 7) * trials M b tape + 9, (hmt.const_mul _).add_const 9, ?_, ?_⟩
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmt,
      lintegral_trials_eq M b hMb, lintegral_const, measure_univ, mul_one]
  · intro tape steps out h
    have := smpUniform_steps_eq_trials hbw hMb hC params h
    rwa [shiftTape_zero_smp] at this

public theorem smpUniform_law (hbw : b < w) (hMb : M ≤ 2 ^ b) (hC : C + 2 < 2 ^ w)
    (params : SmpParams σ.memory C M b) {G : Fin M → BitTape → ℝ≥0∞} (hG : ∀ v, Measurable (G v))
    {F : Store w → BitTape → ℝ≥0∞}
    (hF : ∀ (v : Fin M) (out : Store w) t, out.memory = smpPoke σ.memory (C + 2) v → F out t = G v t) :
    ∫⁻ tape, smpExecEval (smpUniformProgram C) σ F tape ∂fairTape =
      (M : ℝ≥0∞)⁻¹ * ∑ v, ∫⁻ t, G v t ∂fairTape := by
  rw [← lintegral_drawEval hMb hG]
  refine lintegral_congr fun tape => ?_
  have hd0 : ∀ o, drawUniform M b tape = o → drawUniform M b (shiftTape 0 tape) = o := by
    intro o h; rwa [shiftTape_zero_smp]
  unfold drawEval
  cases hd : drawUniform M b tape with
  | none =>
    exact smpExecEval_of_none (smpUniform_none hbw hMb hC params (hd0 _ hd))
  | some p =>
    obtain ⟨v, k⟩ := p
    obtain ⟨_, out, run, mem, _⟩ := smpUniform_exec hbw hMb hC params (hd0 _ hd)
    rw [smpExecEval_of_exec run, Nat.zero_add]
    exact hF v out _ mem

end O2

#print axioms blockVal_shiftTape_eq
#print axioms smpBitLoop_exec
#print axioms smpBlock_exec
#print axioms smpBlockLoop_exec
#print axioms smpBlockLoop_none
#print axioms smpSetup_exec
#print axioms smpStore_exec
#print axioms smpUniform_exec
#print axioms smpUniform_none
#print axioms smpExecEval_of_exec
#print axioms smpExecEval_of_none
#print axioms smpUniform_steps_le_bits
#print axioms smpUniform_steps_eq_trials
#print axioms smpUniform_ae_terminates
#print axioms smpUniform_expected_steps
#print axioms smpUniform_expected_steps_exact
#print axioms smpUniform_law

public theorem smpPoke_same {w : ℕ} (m : BitVec w → Option (Value w)) (a x : ℕ) :
    smpPoke m a x (BitVec.ofNat w a) = some (.word (BitVec.ofNat w x)) := by
  simp [smpPoke]

public theorem smpPoke_other {w a a' : ℕ} (m : BitVec w → Option (Value w)) (x : ℕ)
    (ha' : a' < 2 ^ w) (ha : a < 2 ^ w) (ne : a' ≠ a) :
    smpPoke m a x (BitVec.ofNat w a') = m (BitVec.ofNat w a') := by
  have hne : BitVec.ofNat w a' ≠ BitVec.ofNat w a := fun e => ne (smp_ofNat_inj ha' ha e)
  simp [smpPoke, hne]

@[expose] public def SmpArray {w M : ℕ} (m : BitVec w → Option (Value w)) (p : ℕ)
    (l : List (Fin M)) : Prop :=
  ∀ i (hi : i < l.length), m (BitVec.ofNat w (p + i)) = some (.word (BitVec.ofNat w (l[i] : ℕ)))

public structure SmpPreInv {w M : ℕ} (m m0 : BitVec w → Option (Value w)) (C p N : ℕ)
    (h : List (Fin M)) : Prop where
  count : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (N - h.length)))
  ptr : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (p + h.length)))
  arr : SmpArray m p h
  frame : ∀ a, a < 2 ^ w → a ≠ C + 2 → a ≠ C + 3 → a ≠ C + 4 → (a < p ∨ p + h.length ≤ a) →
    m (BitVec.ofNat w a) = m0 (BitVec.ofNat w a)

public theorem SmpPreInv.params {w M b C p N : ℕ} {m m0 : BitVec w → Option (Value w)}
    {h : List (Fin M)} (inv : SmpPreInv m m0 C p N h) (hp : C + 5 ≤ p) (hpw : p < 2 ^ w)
    (params : SmpParams m0 C M b) : SmpParams m C M b :=
  ⟨by rw [inv.frame C (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]; exact params.bound,
   by rw [inv.frame (C + 1) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))];
      exact params.width⟩

@[expose] public def smpPreDrawTail (C : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 (C + 4)))
  (.seq (.prim (.load .word 1 0))
  (.seq (.prim (.store 1 3))
  (.seq (.prim (.wordConst 2 1))
  (.seq (.prim (.wordBinary .add 1 1 2))
  (.seq (.prim (.store 0 1))
  (.seq (.prim (.wordConst 0 (C + 3)))
  (.seq (.prim (.load .word 7 0))
  (.seq (.prim (.wordBinary .sub 7 7 2))
        (.prim (.store 0 7))))))))))

@[expose] public def smpPreDrawBody (C : ℕ) : Stmt := .seq (smpUniformProgram C) (smpPreDrawTail C)

@[expose] public def smpPreDrawProgram (C : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 (C + 3)))
  (.seq (.prim (.load .word 7 0))
        (.loop 7 (smpPreDrawBody C)))

section O3

variable {w C M b p N : ℕ}

private theorem smpTail_exec {tape : BitTape} {c : ℕ} {σ : Store w}
    {m0 : BitVec w → Option (Value w)} {h : List (Fin M)} {v : Fin M} {n : ℕ}
    (hMw : M < 2 ^ w) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w) (hn : h.length + (n + 1) = N)
    (inv : SmpPreInv σ.memory m0 C p N h)
    (r3 : σ.reg 3 = some (.word (BitVec.ofNat w v))) :
    ∃ out : Store w, Exec tape (smpPreDrawTail C) σ c 10 (.normal out c) ∧
      SmpPreInv out.memory m0 C p N (h ++ [v]) ∧
      out.reg 7 = some (.word (BitVec.ofNat w n)) := by
  set t := h.length with ht
  have vM : (v : ℕ) < M := v.isLt
  have pw : p + t < 2 ^ w := by omega
  let s1 := σ.writeWord 0 (BitVec.ofNat w (C + 4))
  have e1 : Exec tape (.prim (.wordConst 0 (C + 4))) σ c 1 (.normal s1 c) :=
    Exec.wordConst 0 (by omega)
  let s2 := s1.writeWord 1 (BitVec.ofNat w (p + t))
  have e2 : Exec tape (.prim (.load .word 1 0)) s1 c 1 (.normal s2 c) :=
    Exec.loadWord 1 0 (addr := BitVec.ofNat w (C + 4)) (by simp [s1])
      (by simpa [s1] using inv.ptr)
  let s3 := s2.writeCellWord (BitVec.ofNat w (p + t)) (BitVec.ofNat w v)
  have e3 : Exec tape (.prim (.store 1 3)) s2 c 1 (.normal s3 c) :=
    Exec.storeWord 1 3 (by simp [s2]) (by simpa [s2, s1, Store.writeWord] using r3)
  let s4 := s3.writeWord 2 (BitVec.ofNat w 1)
  have e4 : Exec tape (.prim (.wordConst 2 1)) s3 c 1 (.normal s4 c) := Exec.wordConst 2 (by omega)
  let s5 := s4.writeWord 1 (BitVec.ofNat w (p + t + 1))
  have e5 : Exec tape (.prim (.wordBinary .add 1 1 2)) s4 c 1 (.normal s5 c) :=
    Exec.wordBinary .add 1 1 2 (a := BitVec.ofNat w (p + t)) (b := BitVec.ofNat w 1)
      (by simp [s4, s3, s2, Store.writeWord, Store.writeCellWord]) (by simp [s4])
      (by
        show some (Value.word (BitVec.ofNat w (p + t) + BitVec.ofNat w 1)) = _
        rw [BitVec.ofNat_add_ofNat])
  let s6 := s5.writeCellWord (BitVec.ofNat w (C + 4)) (BitVec.ofNat w (p + t + 1))
  have e6 : Exec tape (.prim (.store 0 1)) s5 c 1 (.normal s6 c) :=
    Exec.storeWord 0 1 (by simp [s5, s4, s3, s2, s1, Store.writeWord, Store.writeCellWord])
      (by simp [s5])
  let s7 := s6.writeWord 0 (BitVec.ofNat w (C + 3))
  have e7 : Exec tape (.prim (.wordConst 0 (C + 3))) s6 c 1 (.normal s7 c) :=
    Exec.wordConst 0 (by omega)
  have mem6 : s6.memory = smpPoke (smpPoke σ.memory (p + t) v) (C + 4) (p + t + 1) := by
    rfl
  let s8 := s7.writeWord 7 (BitVec.ofNat w (n + 1))
  have e8 : Exec tape (.prim (.load .word 7 0)) s7 c 1 (.normal s8 c) :=
    Exec.loadWord 7 0 (addr := BitVec.ofNat w (C + 3)) (by simp [s7]) (by
      show s6.memory _ = _
      rw [mem6, smpPoke_other _ _ (by omega) (by omega) (by omega),
        smpPoke_other _ _ (by omega) (by omega) (by omega), inv.count]
      congr 3; omega)
  let s9 := s8.writeWord 7 (BitVec.ofNat w n)
  have e9 : Exec tape (.prim (.wordBinary .sub 7 7 2)) s8 c 1 (.normal s9 c) :=
    Exec.wordBinary .sub 7 7 2 (a := BitVec.ofNat w (n + 1)) (b := BitVec.ofNat w 1) (by simp [s8])
      (by simp [s8, s7, s6, s5, s4, Store.writeWord, Store.writeCellWord])
      (by
        show some (Value.word (BitVec.ofNat w (n + 1) - BitVec.ofNat w 1)) = _
        rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), Nat.add_sub_cancel])
  let s10 := s9.writeCellWord (BitVec.ofNat w (C + 3)) (BitVec.ofNat w n)
  have e10 : Exec tape (.prim (.store 0 7)) s9 c 1 (.normal s10 c) :=
    Exec.storeWord 0 7 (by simp [s9, s8, s7, Store.writeWord]) (by simp [s9])
  have mem10 : s10.memory = smpPoke (smpPoke (smpPoke σ.memory (p + t) v) (C + 4) (p + t + 1)) (C + 3) n := by
    rw [← mem6]
    rfl
  refine ⟨s10, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
      (Exec.seqNormal e9 e10)))))))), ⟨?_, ?_, ?_, ?_⟩, by simp [s10, s9, Store.writeCellWord]⟩
  · rw [mem10, smpPoke_same]; simp only [List.length_append, List.length_singleton]
    congr 3; omega
  · rw [mem10, smpPoke_other _ _ (by omega) (by omega) (by omega), smpPoke_same]
    simp only [List.length_append, List.length_singleton]
    congr 3
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [mem10, smpPoke_other _ _ (by omega) (by omega) (by omega),
      smpPoke_other _ _ (by omega) (by omega) (by omega)]
    rcases Nat.lt_or_ge i t with hit | hit
    · rw [smpPoke_other _ _ (by omega) (by omega) (by omega)]
      have := inv.arr i hit
      rw [List.getElem_append_left hit]
      exact this
    · have hi' : i = t := by omega
      subst hi'
      rw [smpPoke_same, List.getElem_append_right (by omega)]
      simp
  · intro a ha a2 a3 a4 win
    simp only [List.length_append, List.length_singleton] at win
    rw [mem10, smpPoke_other _ _ ha (by omega) a3, smpPoke_other _ _ ha (by omega) a4,
      smpPoke_other _ _ ha (by omega) (by omega)]
    exact inv.frame a ha a2 a3 a4 (by omega)

private theorem SmpPreInv.poke_scratch {m m0 : BitVec w → Option (Value w)} {h : List (Fin M)}
    (inv : SmpPreInv m m0 C p N h) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w) (hlen : h.length ≤ N)
    (x : ℕ) : SmpPreInv (smpPoke m (C + 2) x) m0 C p N h where
  count := by rw [smpPoke_other _ _ (by omega) (by omega) (by omega)]; exact inv.count
  ptr := by rw [smpPoke_other _ _ (by omega) (by omega) (by omega)]; exact inv.ptr
  arr := fun i hi => by rw [smpPoke_other _ _ (by omega) (by omega) (by omega)]; exact inv.arr i hi
  frame := fun a ha a2 a3 a4 win => by
    rw [smpPoke_other _ _ ha (by omega) a2]; exact inv.frame a ha a2 a3 a4 win

private theorem smpBody_exec {tape : BitTape} {c : ℕ} {σ : Store w}
    {m0 : BitVec w → Option (Value w)} {h : List (Fin M)} {v : Fin M} {k n : ℕ}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams m0 C M b) (hn : h.length + (n + 1) = N)
    (inv : SmpPreInv σ.memory m0 C p N h)
    (hd : drawUniform M b (shiftTape c tape) = some (v, k)) :
    ∃ (steps : ℕ) (out : Store w), Exec tape (smpPreDrawBody C) σ c steps (.normal out (c + k)) ∧
      SmpPreInv out.memory m0 C p N (h ++ [v]) ∧ out.reg 7 = some (.word (BitVec.ofNat w n)) ∧
      steps ≤ 14 * k + 26 := by
  have hMw : M < 2 ^ w := lt_of_le_of_lt hMb (smp_pow_lt hbw)
  obtain ⟨s1, o1, run1, mem1, r3, _, hle⟩ := smpUniform_exec hbw hMb (by omega)
    (inv.params hp (by omega) params) hd
  have inv1 : SmpPreInv o1.memory m0 C p N h := by
    rw [mem1]; exact inv.poke_scratch hp hfit (by omega) v
  obtain ⟨o2, run2, inv2, r7⟩ := smpTail_exec (tape := tape) (c := c + k) hMw hp hfit hn inv1 r3
  exact ⟨s1 + 10, o2, Exec.seqNormal run1 run2, inv2, r7, by omega⟩

private theorem smp_driver_succ {tape : BitTape} {h : List (Fin M)} {n : ℕ}
    (hlt : h.length < N) :
    driver M b (fun l => decide (l.length < N)) (n + 1) h tape =
      (drawUniform M b tape).bind fun q =>
        (driver M b (fun l => decide (l.length < N)) n (h ++ [q.1]) (shiftTape q.2 tape)).map
          fun r => (r.1, q.2 + r.2) := by
  simp only [driver, decide_eq_true hlt, ite_true]

private theorem smpLoop_exec {tape : BitTape} {m0 : BitVec w → Option (Value w)}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams m0 C M b) :
    ∀ (n : ℕ) (h : List (Fin M)) (σ : Store w) (c : ℕ) (l : List (Fin M)) (k : ℕ),
      h.length + n = N → SmpPreInv σ.memory m0 C p N h →
      σ.reg 7 = some (.word (BitVec.ofNat w n)) →
      driver M b (fun l => decide (l.length < N)) n h (shiftTape c tape) = some (l, k) →
      ∃ (steps : ℕ) (out : Store w),
        Exec tape (.loop 7 (smpPreDrawBody C)) σ c steps (.normal out (c + k)) ∧
        SmpPreInv out.memory m0 C p N l ∧ l.length = N ∧ steps ≤ 14 * k + 28 * n + 1 := by
  intro n
  induction n with
  | zero =>
    intro h σ c l k hn inv r7 hd
    simp only [driver, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact ⟨1, σ, Exec.loopExit (by rw [r7]; rfl), inv, by omega, by omega⟩
  | succ n ih =>
    intro h σ c l k hn inv r7 hd
    rw [smp_driver_succ (by omega)] at hd
    cases hd1 : drawUniform M b (shiftTape c tape) with
    | none => simp [hd1] at hd
    | some q =>
      obtain ⟨v, k1⟩ := q
      cases hd2 : driver M b (fun l => decide (l.length < N)) n (h ++ [v])
          (shiftTape k1 (shiftTape c tape)) with
      | none => simp [hd1, hd2] at hd
      | some r =>
        obtain ⟨l', k2⟩ := r
        simp only [hd1, hd2, Option.bind_some, Option.map_some, Option.some.injEq,
          Prod.mk.injEq] at hd
        obtain ⟨hl, hk⟩ := hd
        subst hl hk
        obtain ⟨s1, o1, run1, inv1, r7', hle1⟩ :=
          smpBody_exec hbw hMb hp hfit params (by omega) inv hd1
        rw [shiftTape_shiftTape_smp] at hd2
        obtain ⟨s2, o2, run2, inv2, hlen, hle2⟩ :=
          ih (h ++ [v]) o1 (c + k1) l' k2 (by simp; omega) inv1 r7' hd2
        refine ⟨s1 + 2 + s2, o2, ?_, inv2, hlen, by omega⟩
        rw [show c + (k1 + k2) = c + k1 + k2 by omega]
        exact Exec.loopNormal r7 (smp_ofNat_ne_zero (by omega) (by omega)) run1 run2

private theorem smpLoop_none {tape : BitTape} {m0 : BitVec w → Option (Value w)}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams m0 C M b) :
    ∀ (n : ℕ) (h : List (Fin M)) (σ : Store w) (c : ℕ),
      h.length + n = N → SmpPreInv σ.memory m0 C p N h →
      σ.reg 7 = some (.word (BitVec.ofNat w n)) →
      driver M b (fun l => decide (l.length < N)) n h (shiftTape c tape) = none →
      ∀ (steps : ℕ) (out : Outcome w), ¬ Exec tape (.loop 7 (smpPreDrawBody C)) σ c steps out := by
  intro n
  induction n with
  | zero =>
    intro h σ c hn inv r7 hd
    simp [driver] at hd
  | succ n ih =>
    intro h σ c hn inv r7 hd steps out hex
    have nz : BitVec.ofNat w (n + 1) ≠ 0 := smp_ofNat_ne_zero (by omega) (by omega)
    rw [smp_driver_succ (by omega)] at hd
    cases hd1 : drawUniform M b (shiftTape c tape) with
    | none =>
      have params' := inv.params hp (by omega) params
      have noO2 := smpUniform_none (tape := tape) (c := c) (σ := σ) hbw hMb (by omega) params' hd1
      cases hex with
      | loopExit h0 => rw [r7] at h0; exact nz (Value.word.inj (Option.some.inj h0))
      | loopNormal _ _ hbody _ =>
        cases hbody with
        | seqNormal h1 _ => exact noO2 _ _ h1
      | loopReturned _ _ hbody =>
        cases hbody with
        | seqNormal h1 _ => exact noO2 _ _ h1
        | seqReturned h1 => exact noO2 _ _ h1
    | some q =>
      obtain ⟨v, k1⟩ := q
      have hd2 : driver M b (fun l => decide (l.length < N)) n (h ++ [v])
          (shiftTape (c + k1) tape) = none := by
        rw [← shiftTape_shiftTape_smp]
        cases hd2 : driver M b (fun l => decide (l.length < N)) n (h ++ [v])
            (shiftTape k1 (shiftTape c tape)) with
        | none => rfl
        | some r => simp [hd1, hd2] at hd
      obtain ⟨s1, o1, run1, inv1, r7', _⟩ :=
        smpBody_exec hbw hMb hp hfit params (by omega) inv hd1
      cases hex with
      | loopExit h0 => rw [r7] at h0; exact nz (Value.word.inj (Option.some.inj h0))
      | loopNormal _ _ hbody hloop =>
        obtain ⟨_, ho⟩ := run1.deterministic hbody
        cases ho
        exact ih (h ++ [v]) o1 (c + k1) (by simp; omega) inv1 r7' hd2 _ _ hloop
      | loopReturned _ _ hbody =>
        exact absurd (run1.deterministic hbody).2 (by simp)

private theorem smpPreInv_init {m : BitVec w → Option (Value w)}
    (hcount : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p))) :
    SmpPreInv m m C p N ([] : List (Fin M)) :=
  ⟨by simpa using hcount, by simpa using hptr, fun i hi => absurd hi (by simp),
    fun _ _ _ _ _ _ => rfl⟩

private theorem smpPreSetup_exec {tape : BitTape} {c : ℕ} {σ : Store w}
    (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N))) :
    ∃ s1 s : Store w, Exec tape (.prim (.wordConst 0 (C + 3))) σ c 1 (.normal s1 c) ∧
      Exec tape (.prim (.load .word 7 0)) s1 c 1 (.normal s c) ∧
      s.memory = σ.memory ∧ s.reg 7 = some (.word (BitVec.ofNat w N)) := by
  let s1 := σ.writeWord 0 (BitVec.ofNat w (C + 3))
  have e1 : Exec tape (.prim (.wordConst 0 (C + 3))) σ c 1 (.normal s1 c) :=
    Exec.wordConst 0 (by omega)
  have e2 := Exec.loadWord (tape := tape) (cursor := c) (σ := s1) 7 0
    (addr := BitVec.ofNat w (C + 3)) (by simp [s1]) (by simpa [s1] using hcount)
  exact ⟨s1, _, e1, e2, by simp [s1], by simp⟩

public theorem smpPreDraw_exec {tape : BitTape} {c : ℕ} {σ : Store w} {l : List (Fin M)} {k : ℕ}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p)))
    (hd : driver M b (fun l => decide (l.length < N)) N [] (shiftTape c tape) = some (l, k)) :
    ∃ (steps : ℕ) (out : Store w),
      Exec tape (smpPreDrawProgram C) σ c steps (.normal out (c + k)) ∧
      l.length = N ∧ SmpArray out.memory p l ∧ SmpPreInv out.memory σ.memory C p N l ∧
      steps ≤ 14 * k + 28 * N + 3 := by
  obtain ⟨s1, s, e1, e2, mem, r7⟩ := smpPreSetup_exec (tape := tape) (c := c) hp hfit hcount
  have inv0 : SmpPreInv s.memory σ.memory C p N ([] : List (Fin M)) := by
    rw [mem]; exact smpPreInv_init hcount hptr
  obtain ⟨st, out, run, inv, hlen, hle⟩ :=
    smpLoop_exec hbw hMb hp hfit params N [] s c l k (by simp) inv0 r7 hd
  exact ⟨1 + (1 + st), out, Exec.seqNormal e1 (Exec.seqNormal e2 run), hlen, inv.arr, inv, by omega⟩

public theorem smpPreDraw_none {tape : BitTape} {c : ℕ} {σ : Store w}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p)))
    (hd : driver M b (fun l => decide (l.length < N)) N [] (shiftTape c tape) = none) :
    ∀ (steps : ℕ) (out : Outcome w), ¬ Exec tape (smpPreDrawProgram C) σ c steps out := by
  obtain ⟨s1, s, e1, e2, mem, r7⟩ := smpPreSetup_exec (tape := tape) (c := c) hp hfit hcount
  have inv0 : SmpPreInv s.memory σ.memory C p N ([] : List (Fin M)) := by
    rw [mem]; exact smpPreInv_init hcount hptr
  intro steps out hex
  cases hex with
  | seqNormal h1 h2 =>
    obtain ⟨_, ho⟩ := e1.deterministic h1
    cases ho
    cases h2 with
    | seqNormal h3 h4 =>
      obtain ⟨_, ho⟩ := e2.deterministic h3
      cases ho
      exact smpLoop_none hbw hMb hp hfit params N [] s c (by simp) inv0 r7 hd _ _ h4
    | seqReturned h3 => exact absurd (e2.deterministic h3).2 (by simp)
  | seqReturned h1 => exact absurd (e1.deterministic h1).2 (by simp)

public theorem smpPreDraw_steps_le_bits {tape : BitTape} {c : ℕ} {σ : Store w}
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p)))
    {steps : ℕ} {out : Outcome w} (hex : Exec tape (smpPreDrawProgram C) σ c steps out) :
    (steps : ℝ≥0∞) ≤
      14 * driverBits M b (fun l => decide (l.length < N)) N [] (shiftTape c tape) +
        (28 * N + 3 : ℕ) := by
  cases hd : driver M b (fun l => decide (l.length < N)) N [] (shiftTape c tape) with
  | none => exact absurd hex (smpPreDraw_none hbw hMb hp hfit params hcount hptr hd steps out)
  | some r =>
    obtain ⟨l, k⟩ := r
    obtain ⟨st, o, run, _, _, _, hle⟩ := smpPreDraw_exec hbw hMb hp hfit params hcount hptr hd
    obtain ⟨hk, _⟩ := run.deterministic hex
    subst hk
    rw [driverBits, hd]
    simp only [Option.elim]
    have : st ≤ 14 * k + (28 * N + 3) := by omega
    exact_mod_cast this

public theorem smpPreDraw_ae_terminates {σ : Store w} (hM : 0 < M)
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p))) :
    ∀ᵐ tape ∂fairTape, ∃ (steps : ℕ) (out : Store w) (c' : ℕ),
      Exec tape (smpPreDrawProgram C) σ 0 steps (.normal out c') := by
  filter_upwards [ae_driver_isSome (next := fun l => decide (l.length < N)) hM hMb N []]
    with tape hs
  obtain ⟨⟨l, k⟩, hd⟩ := Option.isSome_iff_exists.mp hs
  rw [← shiftTape_zero_smp tape] at hd
  obtain ⟨steps, out, run, _⟩ := smpPreDraw_exec hbw hMb hp hfit params hcount hptr hd
  exact ⟨steps, out, _, run⟩

public theorem smpPreDraw_expected_steps {σ : Store w} (hM : 0 < M)
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p))) :
    ∃ cost : BitTape → ℝ≥0∞, Measurable cost ∧
      ∫⁻ tape, cost tape ∂fairTape ≤
        (N : ℝ≥0∞) * (14 * (b * ((2 : ℝ≥0∞) ^ b / M))) + (28 * N + 3 : ℕ) ∧
      ∀ tape (steps : ℕ) (out : Outcome w), Exec tape (smpPreDrawProgram C) σ 0 steps out →
        (steps : ℝ≥0∞) ≤ cost tape := by
  have hm := measurable_driverBits (M := M) (b := b) (next := fun l => decide (l.length < N)) N []
  refine ⟨fun tape => 14 * driverBits M b (fun l => decide (l.length < N)) N [] tape +
    (28 * N + 3 : ℕ), (hm.const_mul 14).add_const _, ?_, ?_⟩
  · rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm, lintegral_const,
      measure_univ, mul_one]
    have key : 14 * ∫⁻ t, driverBits M b (fun l => decide (l.length < N)) N [] t ∂fairTape ≤
        (N : ℝ≥0∞) * (14 * (b * ((2 : ℝ≥0∞) ^ b / M))) := by
      calc 14 * ∫⁻ t, driverBits M b (fun l => decide (l.length < N)) N [] t ∂fairTape
          ≤ 14 * ((N : ℝ≥0∞) * (b * ((2 : ℝ≥0∞) ^ b / M))) := by
            gcongr; exact lintegral_driverBits_le hM hMb N []
        _ = (N : ℝ≥0∞) * (14 * (b * ((2 : ℝ≥0∞) ^ b / M))) := by ring
    exact add_le_add key le_rfl
  · intro tape steps out hex
    have := smpPreDraw_steps_le_bits hbw hMb hp hfit params hcount hptr hex
    rwa [shiftTape_zero_smp] at this

public theorem smpPreDraw_law {σ : Store w} (hM : 0 < M)
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p)))
    {H : List (Fin M) → BitTape → ℝ≥0∞} (hH : ∀ l, Measurable (H l))
    {F : Store w → BitTape → ℝ≥0∞}
    (hF : ∀ (l : List (Fin M)) (out : Store w) t, l.length = N → SmpArray out.memory p l →
      F out t = H l t) :
    ∫⁻ tape, smpExecEval (smpPreDrawProgram C) σ F tape ∂fairTape =
      ((M : ℝ≥0∞) ^ N)⁻¹ * ∑ ω : Fin N → Fin M, ∫⁻ t, H (List.ofFn ω) t ∂fairTape := by
  rw [← lintegral_driverEval_fixed hM hMb hH N]
  refine lintegral_congr fun tape => ?_
  unfold driverEval
  cases hd : driver M b (fun l => decide (l.length < N)) N [] tape with
  | none =>
    rw [← shiftTape_zero_smp tape] at hd
    exact smpExecEval_of_none (smpPreDraw_none hbw hMb hp hfit params hcount hptr hd)
  | some r =>
    obtain ⟨l, k⟩ := r
    rw [← shiftTape_zero_smp tape] at hd
    obtain ⟨_, out, run, hlen, harr, _, _⟩ := smpPreDraw_exec hbw hMb hp hfit params hcount hptr hd
    rw [smpExecEval_of_exec run, Nat.zero_add]
    exact hF l out _ hlen harr

public theorem smpPreDraw_uavg {σ : Store w} (hM : 0 < M)
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (hp : C + 5 ≤ p) (hfit : p + N < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w N)))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p)))
    (D S : ℕ) (hN : N = D * S) (z : Fin M) {G : (Fin D → Fin S → Fin M) → ℝ}
    (hG : ∀ t, 0 ≤ G t) {F : Store w → ℝ≥0∞}
    (hF : ∀ (l : List (Fin M)) (out : Store w), l.length = N → SmpArray out.memory p l →
      F out = ENNReal.ofReal (G (decodeTape D S z l))) :
    ∫⁻ tape, smpExecEval (smpPreDrawProgram C) σ (fun out _ => F out) tape ∂fairTape =
      ENNReal.ofReal (uavg G) := by
  subst hN
  rw [← lintegral_ofReal_fullTape_eq_uavg hM hMb D S z hG]
  refine lintegral_congr fun tape => ?_
  cases hd : driver M b (fun l => decide (l.length < D * S)) (D * S) [] tape with
  | none =>
    rw [← shiftTape_zero_smp tape] at hd
    exact smpExecEval_of_none (smpPreDraw_none hbw hMb hp hfit params hcount hptr hd)
  | some r =>
    obtain ⟨l, k⟩ := r
    rw [← shiftTape_zero_smp tape] at hd
    obtain ⟨_, out, run, hlen, harr, _, _⟩ := smpPreDraw_exec hbw hMb hp hfit params hcount hptr hd
    rw [smpExecEval_of_exec run]
    exact hF l out hlen harr

end O3

@[expose] public def smpReadTable {w M : ℕ} (m : BitVec w → Option (Value w)) (p D S : ℕ)
    (z : Fin M) : Fin D → Fin S → Fin M :=
  fun i j => match m (BitVec.ofNat w (p + (finProdFinEquiv (i, j) : ℕ))) with
    | some (.word x) => if hx : x.toNat < M then ⟨x.toNat, hx⟩ else z
    | _ => z

public theorem smpReadTable_eq_decodeTape {w M p D S : ℕ} {m : BitVec w → Option (Value w)}
    {l : List (Fin M)} (z : Fin M) (hMw : M < 2 ^ w) (harr : SmpArray m p l)
    (hlen : l.length = D * S) :
    smpReadTable m p D S z = decodeTape D S z l := by
  funext i j
  have hq : (finProdFinEquiv (i, j) : ℕ) < l.length := by rw [hlen]; exact (finProdFinEquiv (i, j)).isLt
  have hlt : (l[(finProdFinEquiv (i, j) : ℕ)] : ℕ) < 2 ^ w :=
    (l[(finProdFinEquiv (i, j) : ℕ)]).isLt.trans hMw
  unfold smpReadTable decodeTape
  rw [harr _ hq, List.getElem?_eq_getElem hq, Option.getD_some]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Fin.is_lt, ↓reduceDIte]

public theorem smpPreDraw_uavg_table {w C M b p : ℕ} {σ : Store w} (hM : 0 < M)
    (hbw : b < w) (hMb : M ≤ 2 ^ b) (D S : ℕ) (hp : C + 5 ≤ p) (hfit : p + D * S < 2 ^ w)
    (params : SmpParams σ.memory C M b)
    (hcount : σ.memory (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (D * S))))
    (hptr : σ.memory (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w p)))
    (z : Fin M) {G : (Fin D → Fin S → Fin M) → ℝ} (hG : ∀ t, 0 ≤ G t) :
    ∫⁻ tape, smpExecEval (smpPreDrawProgram C) σ
        (fun out _ => ENNReal.ofReal (G (smpReadTable out.memory p D S z))) tape ∂fairTape =
      ENNReal.ofReal (uavg G) :=
  smpPreDraw_uavg hM hbw hMb hp hfit params hcount hptr D S rfl z hG fun l out hlen harr => by
    rw [smpReadTable_eq_decodeTape z (lt_of_le_of_lt hMb (smp_pow_lt hbw)) harr hlen]

#print axioms smpPreDraw_exec
#print axioms smpPreDraw_none
#print axioms smpPreDraw_steps_le_bits
#print axioms smpPreDraw_ae_terminates
#print axioms smpPreDraw_expected_steps
#print axioms smpPreDraw_law
#print axioms smpPreDraw_uavg
#print axioms smpReadTable_eq_decodeTape
#print axioms smpPreDraw_uavg_table

#print axioms smpBit_le
#print axioms smpPartial_succ
#print axioms smpPartial_lt
#print axioms smp_bitWord
#print axioms smp_ofNat_ne_zero
#print axioms smp_ofNat_inj
#print axioms smp_pow_lt
#print axioms SmpRegs.of_frame
#print axioms shiftTape_shiftTape_smp
#print axioms shiftTape_zero_smp
#print axioms smpPoke_same
#print axioms smpPoke_other
#print axioms SmpPreInv.params

end ImproveAudit
