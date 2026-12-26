module

public import IntervalBlockReconstructAudit
import all IntervalSelectLoopAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def loadRowWord (dst : Register) (address : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 address)) (.prim (.load .word dst 7))

private theorem loadRowWord_exec {w address : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (dst : Register) {value : BitVec w} (fit : address < 2 ^ w)
    (word : σ.memory (BitVec.ofNat w address) = some (.word value)) :
    Exec tape (loadRowWord dst address) σ cursor 2
      (.normal ((σ.writeWord 7 (BitVec.ofNat w address)).writeWord dst value) cursor) := by
  have first := Exec.wordConst (σ := σ) (tape := tape) (cursor := cursor) 7 fit
  have next := Exec.loadWord (σ := σ.writeWord 7 (BitVec.ofNat w address)) (tape := tape)
    (cursor := cursor) dst 7 (by simp) word
  exact Exec.seqNormal first next

@[expose] public def loadRowBlockField (dst : Register) (offset : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 offset))
    (.seq (.prim (.wordBinary .add 7 6 7)) (.prim (.load .word dst 7)))

private theorem loadRowBlockField_exec {w address offset : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (dst : Register) {value : BitVec w}
    (pointer : σ.reg 6 = some (.word (BitVec.ofNat w address))) (fit : address + offset < 2 ^ w)
    (word : σ.memory (BitVec.ofNat w (address + offset)) = some (.word value)) :
    Exec tape (loadRowBlockField dst offset) σ cursor 3
      (.normal ((σ.writeWord 7 (BitVec.ofNat w (address + offset))).writeWord dst value) cursor) := by
  let s := σ.writeWord 7 (BitVec.ofNat w offset)
  let t := σ.writeWord 7 (BitVec.ofNat w (address + offset))
  have first : Exec tape (.prim (.wordConst 7 offset)) σ cursor 1 (.normal s cursor) :=
    Exec.wordConst 7 (by omega)
  have next : Exec tape (.prim (.wordBinary .add 7 6 7)) s cursor 1 (.normal t cursor) := by
    simpa only [s, t, Store.writeWord_twice] using
      (Exec.wordBinary (σ := s) (tape := tape) (cursor := cursor) .add 7 6 7
        (a := BitVec.ofNat w address) (b := BitVec.ofNat w offset)
        (by simpa [s, Store.writeWord] using pointer) (by simp [s])
        (by simp [evalWordBinary, BitVec.ofNat_add_ofNat]))
  have last : Exec tape (.prim (.load .word dst 7)) t cursor 1
      (.normal (t.writeWord dst value) cursor) :=
    Exec.loadWord dst 7 (by simp [t]) word
  exact Exec.seqNormal first (Exec.seqNormal next last)

@[expose] public def prepareRowBlock : Stmt :=
  .seq (loadRowWord 3 2) (.seq (storeProbeSlot 2 18) (.seq (loadRowWord 6 0)
    (.seq (loadRowBlockField 0 2) (.seq (storeProbeSlot 0 19)
      (.seq (loadRowBlockField 0 3) (.seq (storeProbeSlot 0 20)
        (.seq (loadRowBlockField 1 0) (.seq (loadRowBlockField 2 1)
          (.seq (loadRowWord 0 3) (.seq (loadRowWord 5 4) (loadRowWord 6 5)))))))))))

public structure RowBlockInput {w : ℕ} (desc base size data table lo hi dlo dhi : ℕ)
    (mem : BitVec w → Option (Value w)) : Prop where
  pointer : mem 0 = some (.word (BitVec.ofNat w desc))
  base : mem 2 = some (.word (BitVec.ofNat w base))
  size : mem 3 = some (.word (BitVec.ofNat w size))
  data : mem 4 = some (.word (BitVec.ofNat w data))
  table : mem 5 = some (.word (BitVec.ofNat w table))
  sourceLo : mem (BitVec.ofNat w desc) = some (.word (BitVec.ofNat w lo))
  sourceHi : mem (BitVec.ofNat w (desc + 1)) = some (.word (BitVec.ofNat w hi))
  destLo : mem (BitVec.ofNat w (desc + 2)) = some (.word (BitVec.ofNat w dlo))
  destHi : mem (BitVec.ofNat w (desc + 3)) = some (.word (BitVec.ofNat w dhi))

public theorem prepareRowBlock_exec {w desc base size data table lo hi dlo dhi p : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (reserved : 26 ≤ base) (baseFit : base < 2 ^ w)
    (descAfter : base ≤ desc) (descFit : desc + 3 < 2 ^ w)
    (input : RowBlockInput desc base size data table lo hi dlo dhi σ.memory)
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p))) :
    ∃ out : Store w, Exec tape prepareRowBlock σ cursor 31 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w size)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w lo)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w hi)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w base)) ∧
      out.reg 5 = some (.word (BitVec.ofNat w data)) ∧
      out.reg 6 = some (.word (BitVec.ofNat w table)) ∧
      out.memory (BitVec.ofNat w (base - 18)) = some (.word (BitVec.ofNat w p)) ∧
      out.memory (BitVec.ofNat w (base - 19)) = some (.word (BitVec.ofNat w dlo)) ∧
      out.memory (BitVec.ofNat w (base - 20)) = some (.word (BitVec.ofNat w dhi)) ∧
      (∀ addr, addr ≠ BitVec.ofNat w (base - 18) → addr ≠ BitVec.ofNat w (base - 19) →
        addr ≠ BitVec.ofNat w (base - 20) → out.memory addr = σ.memory addr) := by
  let slot (off : ℕ) := BitVec.ofNat w (base - off)
  let header (state : Store w) (dst : Register) (address value : ℕ) :=
    (state.writeWord 7 (BitVec.ofNat w address)).writeWord dst (BitVec.ofNat w value)
  let field (state : Store w) (dst : Register) (offset value : ℕ) :=
    (state.writeWord 7 (BitVec.ofNat w (desc + offset))).writeWord dst (BitVec.ofNat w value)
  let save (state : Store w) (off value : ℕ) :=
    ((state.writeWord 4 (BitVec.ofNat w off)).writeWord 7 (slot off)).writeCellWord
      (slot off) (BitVec.ofNat w value)
  let s₁ := header σ 3 2 base
  let s₂ := save s₁ 18 p
  let s₃ := header s₂ 6 0 desc
  let s₄ := field s₃ 0 2 dlo
  let s₅ := save s₄ 19 dlo
  let s₆ := field s₅ 0 3 dhi
  let s₇ := save s₆ 20 dhi
  let s₈ := field s₇ 1 0 lo
  let s₉ := field s₈ 2 1 hi
  let s₁₀ := header s₉ 0 3 size
  let s₁₁ := header s₁₀ 5 4 data
  let out := header s₁₁ 6 5 table
  have apart {addr off : ℕ} (addrFit : addr < 2 ^ w) (hne : addr ≠ base - off) :
      BitVec.ofNat w addr ≠ slot off := by
    intro h
    exact hne (by simpa [slot, Nat.mod_eq_of_lt addrFit,
      Nat.mod_eq_of_lt ((Nat.sub_le base off).trans_lt baseFit)] using congrArg BitVec.toNat h)
  have fieldApart (i off : ℕ) (iFit : desc + i < 2 ^ w) (pos : 0 < off) :
      BitVec.ofNat w (desc + i) ≠ slot off := apart iFit (by omega)
  have headerApart (i off : ℕ) (small : i ≤ 5) (bounded : off ≤ 20) :
      BitVec.ofNat w i ≠ slot off := apart (by omega) (by omega)
  have step₁ : Exec tape (loadRowWord 3 2) σ cursor 2 (.normal s₁ cursor) :=
    loadRowWord_exec 3 (by omega) input.base
  have step₂ : Exec tape (storeProbeSlot 2 18) s₁ cursor 3 (.normal s₂ cursor) :=
    storeProbeSlot_exec 2 (by decide) (by decide) (by simp [s₁, header])
      (by simpa [s₁, header, Store.writeWord] using output) (by omega) baseFit
  have step₃ : Exec tape (loadRowWord 6 0) s₂ cursor 2 (.normal s₃ cursor) := by
    apply loadRowWord_exec 6 (by omega)
    simpa [s₂, save, s₁, header, Store.writeCellWord,
      headerApart 0 18 (by decide) (by decide)] using input.pointer
  have step₄ : Exec tape (loadRowBlockField 0 2) s₃ cursor 3 (.normal s₄ cursor) := by
    apply loadRowBlockField_exec 0 (by simp [s₃, header]) (by omega)
    simpa [s₃, s₂, s₁, save, header, Store.writeCellWord,
      fieldApart 2 18 (by omega) (by decide)] using input.destLo
  have step₅ : Exec tape (storeProbeSlot 0 19) s₄ cursor 3 (.normal s₅ cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide)
      (by simp [s₄, s₃, s₂, s₁, field, save, header, Store.writeWord, Store.writeCellWord])
      (by simp [s₄, field]) (by omega) baseFit
  have step₆ : Exec tape (loadRowBlockField 0 3) s₅ cursor 3 (.normal s₆ cursor) := by
    apply loadRowBlockField_exec 0
      (by simp [s₅, s₄, s₃, save, field, header, Store.writeCellWord, Store.writeWord]) descFit
    simpa [s₅, s₄, s₃, s₂, s₁, save, field, header, Store.writeCellWord,
      fieldApart 3 18 descFit (by decide), fieldApart 3 19 descFit (by decide)] using input.destHi
  have step₇ : Exec tape (storeProbeSlot 0 20) s₆ cursor 3 (.normal s₇ cursor) :=
    storeProbeSlot_exec 0 (by decide) (by decide)
      (by simp [s₆, s₅, s₄, s₃, s₂, s₁, field, save, header, Store.writeWord, Store.writeCellWord])
      (by simp [s₆, field]) (by omega) baseFit
  have wsaved (addr : BitVec w) (a : addr ≠ slot 18) (b : addr ≠ slot 19) (c : addr ≠ slot 20) :
      s₇.memory addr = σ.memory addr := by
    simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, save, field, header, Store.writeCellWord, a, b, c]
  have descWord (i : ℕ) (fit : desc + i < 2 ^ w) :
      s₇.memory (BitVec.ofNat w (desc + i)) = σ.memory (BitVec.ofNat w (desc + i)) :=
    wsaved _ (fieldApart i 18 fit (by decide)) (fieldApart i 19 fit (by decide))
      (fieldApart i 20 fit (by decide))
  have fixedWord (i : ℕ) (fit : i ≤ 5) : s₇.memory (BitVec.ofNat w i) = σ.memory (BitVec.ofNat w i) :=
    wsaved _ (headerApart i 18 fit (by decide)) (headerApart i 19 fit (by decide))
      (headerApart i 20 fit (by decide))
  have next : s₇.reg 6 = some (.word (BitVec.ofNat w desc)) := by
    simp [s₇, s₆, s₅, s₄, s₃, field, save, header, Store.writeWord, Store.writeCellWord]
  have step₈ : Exec tape (loadRowBlockField 1 0) s₇ cursor 3 (.normal s₈ cursor) := by
    apply loadRowBlockField_exec 1 next (by omega)
    rw [descWord 0 (by omega), Nat.add_zero]
    exact input.sourceLo
  have step₉ : Exec tape (loadRowBlockField 2 1) s₈ cursor 3 (.normal s₉ cursor) := by
    apply loadRowBlockField_exec 2 (by simpa [s₈, field, Store.writeWord] using next) (by omega)
    exact (descWord 1 (by omega)).trans input.sourceHi
  have step₁₀ : Exec tape (loadRowWord 0 3) s₉ cursor 2 (.normal s₁₀ cursor) :=
    loadRowWord_exec 0 (by omega) ((fixedWord 3 (by decide)).trans input.size)
  have step₁₁ : Exec tape (loadRowWord 5 4) s₁₀ cursor 2 (.normal s₁₁ cursor) :=
    loadRowWord_exec 5 (by omega) ((fixedWord 4 (by decide)).trans input.data)
  have step₁₂ : Exec tape (loadRowWord 6 5) s₁₁ cursor 2 (.normal out cursor) :=
    loadRowWord_exec 6 (by omega) ((fixedWord 5 (by decide)).trans input.table)
  have run := Exec.seqNormal step₁ (Exec.seqNormal step₂ (Exec.seqNormal step₃
    (Exec.seqNormal step₄ (Exec.seqNormal step₅ (Exec.seqNormal step₆ (Exec.seqNormal step₇
      (Exec.seqNormal step₈ (Exec.seqNormal step₉ (Exec.seqNormal step₁₀
        (Exec.seqNormal step₁₁ step₁₂))))))))))
  have a : slot 18 ≠ slot 19 := apart ((Nat.sub_le _ _).trans_lt baseFit) (by omega)
  have b : slot 18 ≠ slot 20 := apart ((Nat.sub_le _ _).trans_lt baseFit) (by omega)
  have c : slot 19 ≠ slot 20 := apart ((Nat.sub_le _ _).trans_lt baseFit) (by omega)
  refine ⟨out, run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, wsaved⟩
  case' refine_7 => change out.memory (slot 18) = some (.word (BitVec.ofNat w p))
  case' refine_8 => change out.memory (slot 19) = some (.word (BitVec.ofNat w dlo))
  case' refine_9 => change out.memory (slot 20) = some (.word (BitVec.ofNat w dhi))
  all_goals
    simp (config := { failIfUnchanged := false }) only [out, s₁₁, s₁₀, s₉, s₈, s₇, s₆, s₅,
      s₄, s₃, s₂, s₁, header, field, save, Store.writeWord, Store.writeCellWord]
    simp_all

@[expose] public def advanceRowBlock : Stmt :=
  .seq (loadRowWord 6 0) (.seq (.prim (.wordConst 4 4))
    (.seq (.prim (.wordBinary .add 6 6 4)) (.seq (.prim (.store 7 6))
      (.seq (loadRowWord 0 1) (.seq (.prim (.wordConst 5 1))
        (.seq (.prim (.wordBinary .sub 0 0 5)) (.prim (.store 7 0))))))))

public theorem advanceRowBlock_exec {w desc remaining : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (descFit : desc + 4 < 2 ^ w) (countFit : remaining + 1 < 2 ^ w)
    (pointer : σ.memory 0 = some (.word (BitVec.ofNat w desc)))
    (count : σ.memory 1 = some (.word (BitVec.ofNat w (remaining + 1)))) :
    ∃ out : Store w, Exec tape advanceRowBlock σ cursor 10 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w remaining)) ∧ out.reg 2 = σ.reg 2 ∧
      out.memory 0 = some (.word (BitVec.ofNat w (desc + 4))) ∧
      out.memory 1 = some (.word (BitVec.ofNat w remaining)) ∧
      (∀ addr, addr ≠ 0 → addr ≠ 1 → out.memory addr = σ.memory addr) := by
  let s := (σ.writeWord 7 0).writeWord 6 (BitVec.ofNat w desc)
  let t := s.writeWord 4 (BitVec.ofNat w 4)
  let u := t.writeWord 6 (BitVec.ofNat w (desc + 4))
  let v := u.writeCellWord 0 (BitVec.ofNat w (desc + 4))
  let r := (v.writeWord 7 1).writeWord 0 (BitVec.ofNat w (remaining + 1))
  let q := r.writeWord 5 1
  let a := q.writeWord 0 (BitVec.ofNat w remaining)
  let out := a.writeCellWord 1 (BitVec.ofNat w remaining)
  have oneFit : 1 < 2 ^ w := (Nat.succ_le_succ (Nat.zero_le remaining)).trans_lt countFit
  have oneNe : (1 : BitVec w) ≠ 0 := by
    intro h
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFit] using congrArg BitVec.toNat h
  have h₁ : Exec tape (loadRowWord 6 0) σ cursor 2 (.normal s cursor) :=
    loadRowWord_exec 6 (Nat.two_pow_pos _) pointer
  have h₂ : Exec tape (.prim (.wordConst 4 4)) s cursor 1 (.normal t cursor) :=
    Exec.wordConst 4 (by omega)
  have h₃ : Exec tape (.prim (.wordBinary .add 6 6 4)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .add 6 6 4
      (a := BitVec.ofNat w desc) (b := BitVec.ofNat w 4)
      (by simp [t, s, Store.writeWord]) (by simp [t])
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₄ : Exec tape (.prim (.store 7 6)) u cursor 1 (.normal v cursor) :=
    Exec.storeWord 7 6 (by simp [u, t, s, Store.writeWord]) (by simp [u])
  have h₅ : Exec tape (loadRowWord 0 1) v cursor 2 (.normal r cursor) :=
    loadRowWord_exec 0 oneFit (by
      change (if (1 : BitVec w) = 0 then some (.word (BitVec.ofNat w (desc + 4)))
        else σ.memory 1) = _
      rwa [ite_eq_right oneNe])
  have h₆ : Exec tape (.prim (.wordConst 5 1)) r cursor 1 (.normal q cursor) :=
    Exec.wordConst 5 oneFit
  have h₇ : Exec tape (.prim (.wordBinary .sub 0 0 5)) q cursor 1 (.normal a cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (remaining + 1)) (b := BitVec.ofNat w 1)
      (by simp [q, r, Store.writeWord]) (by simp [q]) (by
      simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (remaining + 1) 1 oneFit (by omega))
  have h₈ : Exec tape (.prim (.store 7 0)) a cursor 1 (.normal out cursor) :=
    Exec.storeWord 7 0 (by simp [a, q, r, Store.writeWord]) (by simp [a])
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄
    (Exec.seqNormal h₅ (Exec.seqNormal h₆ (Exec.seqNormal h₇ h₈)))))),
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [out, a, Store.writeCellWord]
  · simp [out, a, q, r, v, u, t, s, Store.writeCellWord, Store.writeWord]
  · simp only [out, a, q, r, v, Store.writeCellWord, Store.writeWord_memory,
      ite_eq_right (Ne.symm oneNe), ite_true]
  · simp [out, Store.writeCellWord]
  · intro address notPointer notCount
    simp only [out, a, q, r, v, u, t, s, Store.writeCellWord, Store.writeWord_memory,
      ite_eq_right notPointer, ite_eq_right notCount]

#print axioms prepareRowBlock_exec
#print axioms advanceRowBlock_exec

end BaselineAudit
