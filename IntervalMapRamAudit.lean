module

public import RamWordExec

namespace BaselineAudit

open UDG.Ram

@[expose] public def mapPositionBody : Stmt :=
  .seq (.prim (.wordConst 7 1))
    (.seq (.prim (.wordBinary .sub 0 0 7))
      (.seq (.prim (.wordBinary .add 4 1 0))
        (.seq (.prim (.load .word 5 4))
          (.seq (.prim (.wordBinary .add 5 2 5))
            (.seq (.prim (.load .word 6 5)) (.prim (.store 4 6)))))))

@[expose] public def mapPositionsProgram : Stmt := .loop 0 mapPositionBody

private theorem mapPositionBody_exec {w data table j x y : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w (j + 1))))
    (dataReg : σ.reg 1 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 2 = some (.word (BitVec.ofNat w table)))
    (oneFit : 1 < 2 ^ w)
    (source : σ.memory (BitVec.ofNat w (data + j)) = some (.word (BitVec.ofNat w x)))
    (dest : σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w y))) :
    ∃ out : Store w, Exec tape mapPositionBody σ cursor 7 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w j)) ∧ out.reg 1 = σ.reg 1 ∧
      out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧
      out.memory = (σ.writeCellWord (BitVec.ofNat w (data + j)) (BitVec.ofNat w y)).memory := by
  let a := σ.writeWord 7 (BitVec.ofNat w 1)
  let b := a.writeWord 0 (BitVec.ofNat w j)
  let c := b.writeWord 4 (BitVec.ofNat w (data + j))
  let d := c.writeWord 5 (BitVec.ofNat w x)
  let e := d.writeWord 5 (BitVec.ofNat w (table + x))
  let f := e.writeWord 6 (BitVec.ofNat w y)
  let out := f.writeCellWord (BitVec.ofNat w (data + j)) (BitVec.ofNat w y)
  have ea : Exec tape (.prim (.wordConst 7 1)) σ cursor 1 (.normal a cursor) :=
    Exec.wordConst 7 oneFit
  have eb : Exec tape (.prim (.wordBinary .sub 0 0 7)) a cursor 1 (.normal b cursor) := by
    apply Exec.wordBinary .sub 0 0 7 (a := BitVec.ofNat w (j + 1)) (b := BitVec.ofNat w 1)
    · simpa [a, Store.writeWord] using countReg
    · simp [a]
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (j + 1) 1 oneFit (by omega)
  have ec : Exec tape (.prim (.wordBinary .add 4 1 0)) b cursor 1 (.normal c cursor) :=
    Exec.wordBinary .add 4 1 0 (a := BitVec.ofNat w data) (b := BitVec.ofNat w j)
      (by simpa [b, a, Store.writeWord] using dataReg)
      (by simp [b]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have ed : Exec tape (.prim (.load .word 5 4)) c cursor 1 (.normal d cursor) :=
    Exec.loadWord 5 4 (addr := BitVec.ofNat w (data + j))
      (by simp [c]) (by simpa [c, b, a] using source)
  have ee : Exec tape (.prim (.wordBinary .add 5 2 5)) d cursor 1 (.normal e cursor) :=
    Exec.wordBinary .add 5 2 5 (a := BitVec.ofNat w table) (b := BitVec.ofNat w x)
      (by simpa [d, c, b, a, Store.writeWord] using tableReg)
      (by simp [d]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have ef : Exec tape (.prim (.load .word 6 5)) e cursor 1 (.normal f cursor) :=
    Exec.loadWord 6 5 (addr := BitVec.ofNat w (table + x))
      (by simp [e]) (by simpa [e, d, c, b, a] using dest)
  have eg : Exec tape (.prim (.store 4 6)) f cursor 1 (.normal out cursor) :=
    Exec.storeWord 4 6 (by simp [f, e, d, c, Store.writeWord]) (by simp [f])
  refine ⟨out, Exec.seqNormal ea (Exec.seqNormal eb (Exec.seqNormal ec
    (Exec.seqNormal ed (Exec.seqNormal ee (Exec.seqNormal ef eg))))), ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, f, e, d, c, b, a, Store.writeCellWord, Store.writeWord]

private theorem mapWord_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : a ≠ b) : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact h (by simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    using congrArg BitVec.toNat eq)

public theorem mapPositionsProgram_exec {w data table domain remaining : ℕ}
    {source dest : ℕ → ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w remaining)))
    (dataReg : σ.reg 1 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 2 = some (.word (BitVec.ofNat w table)))
    (domainFit : table + domain ≤ 2 ^ w) (dataFit : data + remaining < 2 ^ w)
    (disjoint : data + remaining ≤ table ∨ table + domain ≤ data)
    (sources : ∀ j < remaining, source j < domain ∧
      σ.memory (BitVec.ofNat w (data + j)) = some (.word (BitVec.ofNat w (source j))))
    (tableWords : ∀ x < domain,
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x)))) :
    ∃ out : Store w, Exec tape mapPositionsProgram σ cursor (9 * remaining + 1) (.normal out cursor) ∧
      out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧ out.reg 3 = σ.reg 3 ∧
      (∀ j < remaining, out.memory (BitVec.ofNat w (data + j)) =
        some (.word (BitVec.ofNat w (dest (source j))))) ∧
      (∀ addr, (∀ j < remaining, addr ≠ BitVec.ofNat w (data + j)) →
        out.memory addr = σ.memory addr) := by
  induction remaining generalizing σ with
  | zero =>
    exact ⟨σ, Exec.loopExit countReg, rfl, rfl, rfl, fun j hj ↦ (Nat.not_lt_zero j hj).elim,
      fun _ _ ↦ rfl⟩
  | succ n ih =>
    have h := sources n (Nat.lt_succ_self _)
    obtain ⟨s, step, count, sd, st, sb, memory⟩ :=
      mapPositionBody_exec (tape := tape) (cursor := cursor)
        countReg dataReg tableReg (by omega) h.2 (tableWords _ h.1)
    have unchanged (addr : BitVec w) (ne : addr ≠ BitVec.ofNat w (data + n)) :
        s.memory addr = σ.memory addr := by
      simp [memory, Store.writeCellWord, ne]
    have ss (j : ℕ) (hj : j < n) : source j < domain ∧
        s.memory (BitVec.ofNat w (data + j)) = some (.word (BitVec.ofNat w (source j))) := by
      rw [unchanged _ (mapWord_ne (by omega) (by omega) (by omega))]
      exact sources j (by omega)
    have sw (x : ℕ) (hx : x < domain) :
        s.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x))) := by
      rw [unchanged _ (mapWord_ne (by omega) (by omega) (by omega))]
      exact tableWords x hx
    obtain ⟨out, rest, od, ot, ob, entries, frame⟩ :=
      ih count (sd.trans dataReg) (st.trans tableReg) (by omega) (by omega) ss sw
    have nonzero : BitVec.ofNat w (n + 1) ≠ 0 :=
      mapWord_ne (b := 0) (by omega) (Nat.two_pow_pos w) (by omega)
    refine ⟨out, ?_, od.trans sd, ot.trans st, ob.trans sb, ?_, ?_⟩
    · rw [show 9 * (n + 1) + 1 = 7 + 2 + (9 * n + 1) by omega]
      exact Exec.loopNormal countReg nonzero step rest
    · intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lower | eq
      · exact entries j lower
      · subst j
        rw [frame _ (fun i hi ↦ mapWord_ne (by omega) (by omega) (by omega)), memory]
        simp [Store.writeCellWord]
    · intro addr outside
      exact (frame addr (fun j hj ↦ outside j (by omega))).trans
        (unchanged addr (outside n (Nat.lt_succ_self _)))

public theorem mapPositionsProgram_steps {w data table domain count : ℕ}
    {source dest : ℕ → ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w count)))
    (dataReg : σ.reg 1 = some (.word (BitVec.ofNat w data)))
    (tableReg : σ.reg 2 = some (.word (BitVec.ofNat w table)))
    (domainFit : table + domain ≤ 2 ^ w) (dataFit : data + count < 2 ^ w)
    (disjoint : data + count ≤ table ∨ table + domain ≤ data)
    (sources : ∀ j < count, source j < domain ∧
      σ.memory (BitVec.ofNat w (data + j)) = some (.word (BitVec.ofNat w (source j))))
    (tableWords : ∀ x < domain, dest x < 2 ^ w ∧
      σ.memory (BitVec.ofNat w (table + x)) = some (.word (BitVec.ofNat w (dest x)))) :
    ∃ out : Store w,
      Steps (machineStep mapPositionsProgram.toProgram) tape (σ.at 0) cursor (9 * count + 1)
        (out.at mapPositionsProgram.size) cursor ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧
      (∀ j < count, ∃ word : BitVec w, out.memory (BitVec.ofNat w (data + j)) = some (.word word) ∧
        word.toNat = dest (source j)) ∧
      (∀ addr, (∀ j < count, addr ≠ BitVec.ofNat w (data + j)) →
        out.memory addr = σ.memory addr) := by
  obtain ⟨out, exec, od, ot, _, entries, frame⟩ :=
    mapPositionsProgram_exec (tape := tape) (cursor := cursor)
      countReg dataReg tableReg domainFit dataFit disjoint sources (fun x hx ↦ (tableWords x hx).2)
  refine ⟨out, ?_, od, ot, ?_, frame⟩
  · simpa [Reaches] using exec.compile_correct mapPositionsProgram.toProgram 0
      mapPositionsProgram.contains_toProgram
  intro j hj
  exact ⟨_, entries j hj, by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (tableWords _ (sources j hj).1).1]⟩

#print axioms mapPositionsProgram_steps

end BaselineAudit
