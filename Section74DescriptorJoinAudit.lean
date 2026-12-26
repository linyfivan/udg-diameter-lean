module

public import Section74SignatureIndexAudit
import all Section74DescriptorRamAudit
import all IntervalRowRamAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def prepareSignatureDescriptors : Stmt :=
  .seq (loadRowWord 1 10) (.seq (loadRowWord 0 11)
    (.seq (.prim (.wordConst 4 3)) (.seq (.prim (.wordBinary .sub 0 0 1))
      (.seq (.prim (.wordBinary .div 0 0 4)) (.seq (loadRowWord 2 12)
        (.seq (loadRowWord 3 13) (.prim (.wordConst 5 1))))))))

private theorem prepareSignatureDescriptors_exec {w i p table count : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (headerFit : 13 < 2 ^ w) (fit : i + 3 * count < 2 ^ w)
    (inputCell : σ.memory 10 = some (.word (BitVec.ofNat w i)))
    (endCell : σ.memory 11 = some (.word (BitVec.ofNat w (i + 3 * count))))
    (outputCell : σ.memory 12 = some (.word (BitVec.ofNat w p)))
    (tableCell : σ.memory 13 = some (.word (BitVec.ofNat w table))) :
    ∃ out : Store w, Exec tape prepareSignatureDescriptors σ cursor 12 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w i)) ∧ out.reg 2 = some (.word (BitVec.ofNat w p)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w table)) ∧ out.reg 5 = some (.word 1) ∧
      out.memory = σ.memory := by
  let a := (σ.writeWord 7 (BitVec.ofNat w 10)).writeWord 1 (BitVec.ofNat w i)
  let b := (a.writeWord 7 (BitVec.ofNat w 11)).writeWord 0 (BitVec.ofNat w (i + 3 * count))
  let c := b.writeWord 4 (BitVec.ofNat w 3)
  let d := c.writeWord 0 (BitVec.ofNat w (3 * count))
  let e := d.writeWord 0 (BitVec.ofNat w count)
  let f := (e.writeWord 7 (BitVec.ofNat w 12)).writeWord 2 (BitVec.ofNat w p)
  let g := (f.writeWord 7 (BitVec.ofNat w 13)).writeWord 3 (BitVec.ofNat w table)
  let out := g.writeWord 5 1
  have threeFit : 3 < 2 ^ w := by omega
  have h₁ : Exec tape (loadRowWord 1 10) σ cursor 2 (.normal a cursor) :=
    loadRowWord_exec 1 (by omega) inputCell
  have h₂ : Exec tape (loadRowWord 0 11) a cursor 2 (.normal b cursor) :=
    loadRowWord_exec 0 (by omega) endCell
  have h₃ : Exec tape (.prim (.wordConst 4 3)) b cursor 1 (.normal c cursor) :=
    Exec.wordConst 4 threeFit
  have h₄ : Exec tape (.prim (.wordBinary .sub 0 0 1)) c cursor 1 (.normal d cursor) := by
    apply Exec.wordBinary .sub 0 0 1 (a := BitVec.ofNat w (i + 3 * count)) (b := BitVec.ofNat w i)
    · simp [c, b, Store.writeWord]
    · simp [c, b, a, Store.writeWord]
    · simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
      simpa using BitVec.ofNat_sub_ofNat_of_le (i + 3 * count) i (by omega) (by omega)
  have div : evalWordBinary .div (.word (BitVec.ofNat w (3 * count)))
      (.word (BitVec.ofNat w 3)) = some (.word (BitVec.ofNat w count)) := by
    have nz : BitVec.ofNat w 3 ≠ 0 := by
      intro h
      simpa [Nat.mod_eq_of_lt threeFit] using congrArg BitVec.toNat h
    have mulFit : 3 * count < 2 ^ w := by omega
    have countFit : count < 2 ^ w := by omega
    simp only [evalWordBinary, nz, ite_false, Option.some.injEq, Value.word.injEq]
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat w (3 * count) / BitVec.ofNat w 3).toNat = (BitVec.ofNat w count).toNat
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mulFit,
      Nat.mod_eq_of_lt threeFit, Nat.mod_eq_of_lt countFit]
    exact Nat.mul_div_cancel_left count (by decide : 0 < (3 : ℕ))
  have h₅ : Exec tape (.prim (.wordBinary .div 0 0 4)) d cursor 1 (.normal e cursor) :=
    Exec.wordBinary .div 0 0 4 (by simp [d]) (by simp [d, c, Store.writeWord]) div
  have h₆ : Exec tape (loadRowWord 2 12) e cursor 2 (.normal f cursor) :=
    loadRowWord_exec 2 (by omega) outputCell
  have h₇ : Exec tape (loadRowWord 3 13) f cursor 2 (.normal g cursor) :=
    loadRowWord_exec 3 headerFit tableCell
  have h₈ : Exec tape (.prim (.wordConst 5 1)) g cursor 1 (.normal out cursor) :=
    Exec.wordConst 5 (by omega)
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄
    (Exec.seqNormal h₅ (Exec.seqNormal h₆ (Exec.seqNormal h₇ h₈)))))),
    ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, g, f, e, d, c, b, a, Store.writeWord]

@[expose] public def indexAndEmitDescriptors : Stmt :=
  .seq scatterSignaturePairs (.seq prepareSignatureDescriptors emitDescriptorsProgram)

public theorem indexAndEmitDescriptors_steps {w i j p table classes : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (source : List SignatureRun) (target : List (ℕ × RowBlock))
    (srcWords : SignatureRunWords σ.memory i source) (dstWords : TargetRunWords σ.memory j target)
    (unique : (source.map SignatureRun.key).Nodup)
    (keysFit : ∀ r ∈ source, r.key < classes)
    (matched : ∀ key b, (key, b) ∈ target →
      ∃ r ∈ source, r.key = key ∧ r.start = b.sourceLo ∧ r.stop = b.sourceHi)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w source.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (inputCell : σ.memory 10 = some (.word (BitVec.ofNat w j)))
    (endCell : σ.memory 11 = some (.word (BitVec.ofNat w (j + 3 * target.length))))
    (outputCell : σ.memory 12 = some (.word (BitVec.ofNat w p)))
    (tableCell : σ.memory 13 = some (.word (BitVec.ofNat w table)))
    (tableStart : 14 ≤ table) (tableFit : table + 2 * classes ≤ 2 ^ w)
    (srcFit : i + 3 * source.length < 2 ^ w) (dstFit : j + 3 * target.length < 2 ^ w)
    (outFit : p + 4 * target.length < 2 ^ w)
    (srcApart : i + 3 * source.length ≤ table ∨ table + 2 * classes ≤ i)
    (dstApart : j + 3 * target.length ≤ table ∨ table + 2 * classes ≤ j)
    (outApart : j + 3 * target.length ≤ p ∨ p + 4 * target.length ≤ j)
    (tableApart : table + 2 * classes ≤ p ∨ p + 4 * target.length ≤ table) :
    let cost := 15 * source.length + 23 * target.length + 14
    ∃ out : Store w,
      Exec tape indexAndEmitDescriptors σ cursor cost (.normal out cursor) ∧
      Steps (machineStep indexAndEmitDescriptors.toProgram) tape (σ.at 0) cursor cost
        (out.at indexAndEmitDescriptors.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 4 * target.length))) ∧
      RowDescriptorWords out.memory p (target.map Prod.snd) ∧
      (∀ addr, OutsidePositions p (4 * target.length) addr →
        (∀ r ∈ source, addr ≠ BitVec.ofNat w (table + 2 * r.key) ∧
          addr ≠ BitVec.ofNat w (table + 2 * r.key + 1)) → out.memory addr = σ.memory addr) := by
  obtain ⟨indexed, index, _, _, sourceCells, indexFrame⟩ :=
    scatterSignaturePairs_steps (tape := tape) (cursor := cursor) source srcWords unique keysFit
      count input base one srcFit tableFit srcApart
  have keep {a : ℕ} (fit : a < 2 ^ w)
      (outside : a < table ∨ table + 2 * classes ≤ a) :
      indexed.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
    apply indexFrame
    intro r hr
    have keyFit := keysFit r hr
    have apart (off : ℕ) (h : off ≤ 1) : BitVec.ofNat w a ≠ BitVec.ofNat w (table + 2 * r.key + off) := by
      intro eq
      have addrFit : table + 2 * r.key + off < 2 ^ w := by omega
      have hEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt addrFit] at hEq
      omega
    exact ⟨apart 0 (by decide), apart 1 (by decide)⟩
  have header (a : ℕ) (small : a ≤ 13) :
      indexed.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) :=
    keep (by omega) (Or.inl (by omega))
  have targetWords : TargetRunWords indexed.memory j target :=
    targetRunWords_frame dstWords (fun a lo hi ↦ keep (by omega) (by omega))
  obtain ⟨ready, setup, countReg, inputReg, outputReg, tableReg, oneReg, mem⟩ :=
    prepareSignatureDescriptors_exec (tape := tape) (cursor := cursor) (by omega) dstFit
      ((header 10 (by decide)).trans inputCell) ((header 11 (by decide)).trans endCell)
      ((header 12 (by decide)).trans outputCell) ((header 13 (by decide)).trans tableCell)
  have joined (key : ℕ) (b : RowBlock) (h : (key, b) ∈ target) :
      key < classes ∧
        ready.memory (BitVec.ofNat w (table + 2 * key)) = some (.word (BitVec.ofNat w b.sourceLo)) ∧
        ready.memory (BitVec.ofNat w (table + 2 * key + 1)) = some (.word (BitVec.ofNat w b.sourceHi)) := by
    obtain ⟨r, hr, hk, lo, hi⟩ := matched key b h
    rw [← hk, ← lo, ← hi, mem]
    exact ⟨keysFit r hr, sourceCells r hr⟩
  obtain ⟨out, emit, _, endReg, words, emitFrame⟩ :=
    emitDescriptorsProgram_steps (tape := tape) (cursor := cursor) target (by rw [mem]; exact targetWords)
      joined countReg inputReg outputReg tableReg oneReg dstFit outFit tableFit outApart tableApart
  have total : (15 * source.length + 1) + (12 + (23 * target.length + 1)) =
      15 * source.length + 23 * target.length + 14 := by omega
  have history : Exec tape indexAndEmitDescriptors σ cursor
      (15 * source.length + 23 * target.length + 14) (.normal out cursor) :=
    total ▸ Exec.seqNormal index (Exec.seqNormal setup emit)
  refine ⟨out, history, ?_, endReg, words, ?_⟩
  · simpa [Reaches] using history.compile_correct indexAndEmitDescriptors.toProgram 0
      indexAndEmitDescriptors.contains_toProgram
  · intro addr outside sparse
    rw [emitFrame addr outside, mem, indexFrame addr sparse]

#print axioms indexAndEmitDescriptors_steps

end BaselineAudit
