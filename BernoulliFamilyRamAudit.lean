module

public import BernoulliFamilyAudit
public import BernoulliSamplerRamAudit

namespace UDG.Ram

open UDG.Spec MeasureTheory
open scoped ENNReal

@[expose] public def bernFamilyBody (work : ℕ) : Stmt :=
  .seq (.prim (.wordConst 0 work))
  (.seq (.prim (.load .word 1 0))
  (.seq bernoulliProgram
  (.seq (.prim (.wordConst 0 (work + 1)))
  (.seq (.prim (.load .word 3 0))
  (.seq (.prim (.store 3 4))
  (.seq (.prim (.wordConst 5 1))
  (.seq (.prim (.wordBinary .add 3 3 5))
  (.seq (.prim (.store 0 3))
        (.prim (.wordBinary .sub 6 6 5))))))))))

@[expose] public def bernFamilyProgram (work : ℕ) : Stmt := .loop 6 (bernFamilyBody work)

public structure BernFamilyState {w : ℕ} (σ : Store w) (m r work p n : ℕ) : Prop where
  mReg : σ.reg 2 = some (.word (BitVec.ofNat w m))
  count : σ.reg 6 = some (.word (BitVec.ofNat w n))
  rCell : σ.memory (BitVec.ofNat w work) = some (.word (BitVec.ofNat w r))
  pCell : σ.memory (BitVec.ofNat w (work + 1)) = some (.word (BitVec.ofNat w p))

public theorem ofNat_eq_ofNat_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

public theorem ofNat_ne_ofNat_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b :=
  fun e ↦ h (ofNat_eq_ofNat_lt ha hb e)

public theorem bernFamilyBody_exec {w m r work p n i : ℕ} {σ : Store w} {tape : BitTape} {c : ℕ}
    (pos : 0 < m) (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p)
    (room : p + n + 1 < 2 ^ w) (st : BernFamilyState σ m r work p (n + 1))
    (hi : shiftTape c tape ∈ bernStopSet m r i) :
    ∃ (k : ℕ) (out : Store w), Exec tape (bernFamilyBody work) σ c k (.normal out (c + i + 1)) ∧
      k ≤ 10 * i + 21 ∧ out.reg 2 = σ.reg 2 ∧ out.reg 6 = some (.word (BitVec.ofNat w n)) ∧
      out.memory = fun a ↦
        if a = BitVec.ofNat w (work + 1) then some (.word (BitVec.ofNat w (p + 1)))
        else if a = BitVec.ofNat w p then some (.word (bitWord w (bernDigit m r i)))
        else σ.memory a := by
  have oneFits : 1 < 2 ^ w := by omega
  have workFits : work + 1 < 2 ^ w := by omega
  let s1 := σ.writeWord 0 (BitVec.ofNat w work)
  have e1 : Exec tape (.prim (.wordConst 0 work)) σ c 1 (.normal s1 c) := Exec.wordConst 0 (by omega)
  let s2 := s1.writeWord 1 (BitVec.ofNat w r)
  have e2 : Exec tape (.prim (.load .word 1 0)) s1 c 1 (.normal s2 c) :=
    Exec.loadWord 1 0 (addr := BitVec.ofNat w work) (by simp [s1]) (by simpa [s1] using st.rCell)
  obtain ⟨k3, s3, e3, c3, r4, mem3, frame⟩ := bernoulliProgram_exec (σ := s2) (tape := tape) (c := c)
    (i := i) pos le fits (by simp [s2]) (by simp [s2, s1, Store.writeWord, st.mReg])
    (fun j hj ↦ hi.1 j hj) hi.2
  have keep (x : Register) (h0 : x ≠ 0) (h1 : x ≠ 1) (h3 : x ≠ 3) (h4 : x ≠ 4) (h5 : x ≠ 5)
      (h7 : x ≠ 7) : s3.reg x = σ.reg x := by
    rw [frame x h1 h3 h4 h5 h7]
    simp [s2, s1, Store.writeWord, h0, h1]
  have mem3' : s3.memory = σ.memory := by rw [mem3]; simp [s2, s1]
  let s4 := s3.writeWord 0 (BitVec.ofNat w (work + 1))
  have e4 : Exec tape (.prim (.wordConst 0 (work + 1))) s3 (c + i + 1) 1 (.normal s4 (c + i + 1)) :=
    Exec.wordConst 0 workFits
  let s5 := s4.writeWord 3 (BitVec.ofNat w p)
  have e5 : Exec tape (.prim (.load .word 3 0)) s4 (c + i + 1) 1 (.normal s5 (c + i + 1)) :=
    Exec.loadWord 3 0 (addr := BitVec.ofNat w (work + 1)) (by simp [s4]) (by simpa [s4, mem3'] using st.pCell)
  let bit := bitWord w (bernDigit m r i)
  let s6 := s5.writeCellWord (BitVec.ofNat w p) bit
  have s5r4 : s5.reg 4 = some (.word bit) := by simp [s5, s4, Store.writeWord, r4, bit]
  have e6 : Exec tape (.prim (.store 3 4)) s5 (c + i + 1) 1 (.normal s6 (c + i + 1)) :=
    Exec.storeWord 3 4 (by simp [s5]) s5r4
  let s7 := s6.writeWord 5 (BitVec.ofNat w 1)
  have e7 : Exec tape (.prim (.wordConst 5 1)) s6 (c + i + 1) 1 (.normal s7 (c + i + 1)) :=
    Exec.wordConst 5 oneFits
  let s8 := s7.writeWord 3 (BitVec.ofNat w (p + 1))
  have s7r3 : s7.reg 3 = some (.word (BitVec.ofNat w p)) := by
    simp [s7, s6, s5, Store.writeWord, Store.writeCellWord]
  have e8 : Exec tape (.prim (.wordBinary .add 3 3 5)) s7 (c + i + 1) 1 (.normal s8 (c + i + 1)) :=
    Exec.wordBinary .add 3 3 5 (a := BitVec.ofNat w p) (b := BitVec.ofNat w 1) s7r3 (by simp [s7])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  let s9 := s8.writeCellWord (BitVec.ofNat w (work + 1)) (BitVec.ofNat w (p + 1))
  have s8r0 : s8.reg 0 = some (.word (BitVec.ofNat w (work + 1))) := by
    simp [s8, s7, s6, s5, s4, Store.writeWord, Store.writeCellWord]
  have e9 : Exec tape (.prim (.store 0 3)) s8 (c + i + 1) 1 (.normal s9 (c + i + 1)) :=
    Exec.storeWord 0 3 s8r0 (by simp [s8])
  let s10 := s9.writeWord 6 (BitVec.ofNat w n)
  have s9s3 (x : Register) (h0 : x ≠ 0) (h3 : x ≠ 3) (h5 : x ≠ 5) : s9.reg x = s3.reg x := by
    simp [s9, s8, s7, s6, s5, s4, Store.writeWord, Store.writeCellWord, h0, h3, h5]
  have s9r6 : s9.reg 6 = some (.word (BitVec.ofNat w (n + 1))) := by
    rw [s9s3 6 (by decide) (by decide) (by decide),
      keep 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact st.count
  have s9r5 : s9.reg 5 = some (.word (BitVec.ofNat w 1)) := by
    simp [s9, s8, s7, Store.writeWord, Store.writeCellWord]
  have e10 : Exec tape (.prim (.wordBinary .sub 6 6 5)) s9 (c + i + 1) 1 (.normal s10 (c + i + 1)) :=
    Exec.wordBinary .sub 6 6 5 (a := BitVec.ofNat w (n + 1)) (b := BitVec.ofNat w 1) s9r6 s9r5
      (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega)]; simp)
  refine ⟨_, s10, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
      (Exec.seqNormal e9 e10)))))))), by omega, ?_, by simp [s10], ?_⟩
  · have : s10.reg 2 = s9.reg 2 := by simp [s10, Store.writeWord]
    rw [this, s9s3 2 (by decide) (by decide) (by decide),
      keep 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · funext a
    simp [s10, s9, s8, s7, s6, s5, s4, Store.writeWord, Store.writeCellWord, mem3', bit]

public theorem bernFamily_exec {w m r work : ℕ} {tape : BitTape} (pos : 0 < m) (le : r ≤ m)
    (fits : 2 * m < 2 ^ w) :
    ∀ (bs : List Bool) (σ : Store w) (c p : ℕ), work + 2 ≤ p → p + bs.length < 2 ^ w →
      BernFamilyState σ m r work p bs.length → shiftTape c tape ∈ bernEvent m r bs →
      ∃ (k : ℕ) (out : Store w) (c' : ℕ), Exec tape (bernFamilyProgram work) σ c k (.normal out c') ∧
        (k : ℝ≥0∞) ≤ bernFamilyCost m r 11 1 bs.length (shiftTape c tape) ∧
        (∀ j (h : j < bs.length),
          out.memory (BitVec.ofNat w (p + j)) = some (.word (bitWord w bs[j]))) ∧
        out.memory (BitVec.ofNat w (work + 1)) = some (.word (BitVec.ofNat w (p + bs.length))) ∧
        (∀ a : BitVec w, a ≠ BitVec.ofNat w (work + 1) →
          (∀ j < bs.length, a ≠ BitVec.ofNat w (p + j)) → out.memory a = σ.memory a)
  | [], σ, c, p, _, _, st, _ => by
    refine ⟨1, σ, c, Exec.loopExit (by simpa using st.count), by simp [bernFamilyCost],
      fun j h ↦ absurd h (by simp), by simpa using st.pCell, fun a _ _ ↦ rfl⟩
  | b :: bs, σ, c, p, apart, room, st, mem => by
    simp only [List.length_cons] at room
    rw [bernEvent, Set.mem_iUnion] at mem
    obtain ⟨i, ⟨hi, hb⟩, rest⟩ := mem
    have hb' : bernDigit m r i = b := hb
    have rest' : shiftTape (c + i + 1) tape ∈ bernEvent m r bs := by
      rw [Nat.add_assoc, ← shiftTape_shiftTape]
      exact rest
    obtain ⟨k1, mid, body, cost1, mReg', count', memEq⟩ :=
      bernFamilyBody_exec (tape := tape) (c := c) (n := bs.length) pos le fits apart (by omega) st hi
    have workP : BitVec.ofNat w work ≠ BitVec.ofNat w p := ofNat_ne_ofNat_lt (by omega) (by omega) (by omega)
    have workW : BitVec.ofNat w work ≠ BitVec.ofNat w (work + 1) :=
      ofNat_ne_ofNat_lt (by omega) (by omega) (by omega)
    have pW : BitVec.ofNat w p ≠ BitVec.ofNat w (work + 1) := ofNat_ne_ofNat_lt (by omega) (by omega) (by omega)
    have st' : BernFamilyState mid m r work (p + 1) bs.length :=
      ⟨by rw [mReg']; exact st.mReg, count', by rw [memEq]; simp [workP, workW, st.rCell],
        by rw [memEq]; simp⟩
    obtain ⟨k2, out, c', loop, cost2, outs, ptr, kept⟩ :=
      bernFamily_exec pos le fits bs mid (c + i + 1) (p + 1) (by omega) (by omega) st' rest'
    have nonzero : BitVec.ofNat w (bs.length + 1) ≠ 0 := by
      intro h
      have := ofNat_eq_ofNat_lt (a := bs.length + 1) (b := 0) (by omega) (Nat.two_pow_pos w) h
      omega
    refine ⟨k1 + 2 + k2, out, c', Exec.loopNormal (v := BitVec.ofNat w (bs.length + 1)) st.count
      nonzero body loop, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, bernFamilyCost_succ_of_mem hi, shiftTape_shiftTape, ← Nat.add_assoc]
      have split : ((k1 + 2 + k2 : ℕ) : ℝ≥0∞) = ((k1 + 2 : ℕ) : ℝ≥0∞) + k2 := by push_cast; ring
      rw [split]
      exact add_le_add (by exact_mod_cast (by omega : k1 + 2 ≤ 10 * i + 12 + 11)) cost2
    · intro j h
      cases j with
      | zero =>
        rw [Nat.add_zero, kept _ pW (fun j' hj' eq ↦ by
          have := ofNat_eq_ofNat_lt (by omega) (by omega) eq
          omega), memEq]
        simp [pW, hb']
      | succ j =>
        rw [show p + (j + 1) = p + 1 + j by omega]
        simpa using outs j (by simpa using h)
    · rw [ptr, List.length_cons, show p + 1 + bs.length = p + (bs.length + 1) by omega]
    · intro a aW avoid
      rw [kept a aW (fun j hj ↦ by
        have := avoid (j + 1) (by simp; omega)
        rwa [show p + (j + 1) = p + 1 + j by omega] at this), memEq]
      have ne : a ≠ BitVec.ofNat w p := by simpa using avoid 0 (by simp)
      simp [ne, aW]

public theorem bernFamilyProgram_ae_terminates {w m r work p n : ℕ} (σ : Store w) (pos : 0 < m)
    (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p) (room : p + n < 2 ^ w)
    (st : BernFamilyState σ m r work p n) :
    ∀ᵐ tape ∂fairTape, ∃ k final cursor,
      Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) := by
  filter_upwards [ae_exists_bernEvent m r n] with tape ⟨bs, len, mem⟩
  subst len
  obtain ⟨k, out, c', run, _⟩ :=
    bernFamily_exec (tape := tape) pos le fits bs σ 0 p apart room st (by rwa [shiftTape_zero])
  exact ⟨k, out, c', run⟩

public theorem bernFamilyProgram_law {w m r work p n : ℕ} (σ : Store w) (pos : 0 < m) (le : r ≤ m)
    (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p) (room : p + n < 2 ^ w)
    (st : BernFamilyState σ m r work p n) (bs : List Bool) (len : bs.length = n) :
    fairTape {tape | ∃ k final cursor, Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) ∧
      ∀ j (h : j < bs.length),
        final.memory (BitVec.ofNat w (p + j)) = some (.word (bitWord w bs[j]))} =
      (bs.map (bernProb m r)).prod := by
  have oneFits : 1 < 2 ^ w := by omega
  rw [← fairTape_bernEvent m r bs]
  refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  filter_upwards [ae_exists_bernEvent m r n] with tape ⟨bs', len', mem'⟩
  subst len
  obtain ⟨k', out', c'', run', _, outs', _⟩ := bernFamily_exec (tape := tape) pos le fits bs' σ 0 p
    apart (by omega) (by rw [len']; exact st) (by rwa [shiftTape_zero])
  constructor
  · rintro ⟨k, final, cursor, run, outs⟩
    have same := (Outcome.normal.inj (run.deterministic run').2).1
    subst same
    have eq : bs = bs' := List.ext_getElem len'.symm fun j h1 h2 ↦
      bitWord_injective oneFits (Value.word.inj (Option.some.inj ((outs j h1).symm.trans (outs' j h2))))
    subst eq
    simpa [shiftTape_zero] using mem'
  · intro mem
    obtain ⟨k, out, c', run, _, outs, _⟩ := bernFamily_exec (tape := tape) pos le fits bs σ 0 p apart room st
      (by rwa [shiftTape_zero])
    exact ⟨k, out, c', run, outs⟩

public theorem bernFamilyProgram_expected_steps {w m r work p n : ℕ} (σ : Store w) (pos : 0 < m)
    (le : r ≤ m) (fits : 2 * m < 2 ^ w) (apart : work + 2 ≤ p) (room : p + n < 2 ^ w)
    (st : BernFamilyState σ m r work p n) :
    ∃ cost : BitTape → ℝ≥0∞, Measurable cost ∧ (∫⁻ tape, cost tape ∂fairTape) = 33 * n + 1 ∧
      ∀ᵐ tape ∂fairTape, ∀ k final cursor,
        Exec tape (bernFamilyProgram work) σ 0 k (.normal final cursor) → (k : ℝ≥0∞) ≤ cost tape := by
  refine ⟨bernFamilyCost m r 11 1 n, measurable_bernFamilyCost m r 11 1 n, ?_, ?_⟩
  · rw [lintegral_bernFamilyCost]
    norm_num
  · filter_upwards [ae_exists_bernEvent m r n] with tape ⟨bs, len, mem⟩
    intro k final cursor run
    subst len
    obtain ⟨k', out, c', run', cost, _⟩ :=
      bernFamily_exec (tape := tape) pos le fits bs σ 0 p apart room st (by rwa [shiftTape_zero])
    rw [(run.deterministic run').1]
    simpa [shiftTape_zero] using cost

#print axioms bernFamilyBody_exec
#print axioms bernFamily_exec
#print axioms bernFamilyProgram_ae_terminates
#print axioms bernFamilyProgram_law
#print axioms bernFamilyProgram_expected_steps

end UDG.Ram
