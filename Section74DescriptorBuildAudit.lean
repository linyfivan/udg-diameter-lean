module

public import Section74DescriptorJoinAudit
import all IntervalRowRamAudit
import all Section74DescriptorRamAudit
import all IntervalRowRankAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def targetSignatureRecords (target : List (ℕ × RowBlock)) : List SignatureRun :=
  target.map (fun (key, b) ↦ ⟨key, b.destLo, b.destHi⟩)

private theorem targetSignatureRecords_words {w j : ℕ} (target : List (ℕ × RowBlock))
    {mem : BitVec w → Option (Value w)}
    (words : SignatureRunWords mem j (targetSignatureRecords target)) :
    TargetRunWords mem j target := by
  induction target generalizing j with
  | nil => trivial
  | cons entry tail ih =>
    obtain ⟨id, lo, hi, rest⟩ := words
    exact ⟨id, lo, hi, ih rest⟩

@[expose] public def saveTargetAndPrepareSource : Stmt :=
  .seq (.prim (.wordConst 7 11)) (.seq (.prim (.store 7 2))
    (.seq (loadRowWord 0 14) (.seq (loadRowWord 1 15)
      (.seq (loadRowWord 2 8) (.prim (.wordConst 5 1))))))

private theorem saveTargetAndPrepareSource_exec {w finish n a i : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (fit : 15 < 2 ^ w) (endReg : σ.reg 2 = some (.word (BitVec.ofNat w finish)))
    (countCell : σ.memory 14 = some (.word (BitVec.ofNat w n)))
    (inputCell : σ.memory 15 = some (.word (BitVec.ofNat w a)))
    (outputCell : σ.memory 8 = some (.word (BitVec.ofNat w i))) :
    ∃ out : Store w, Exec tape saveTargetAndPrepareSource σ cursor 9 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w n)) ∧ out.reg 1 = some (.word (BitVec.ofNat w a)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w i)) ∧ out.reg 5 = some (.word 1) ∧
      out.memory 11 = some (.word (BitVec.ofNat w finish)) ∧
      (∀ addr, addr ≠ 11 → out.memory addr = σ.memory addr) := by
  let s := σ.writeWord 7 (BitVec.ofNat w 11)
  let t := s.writeCellWord 11 (BitVec.ofNat w finish)
  let u := (t.writeWord 7 (BitVec.ofNat w 14)).writeWord 0 (BitVec.ofNat w n)
  let v := (u.writeWord 7 (BitVec.ofNat w 15)).writeWord 1 (BitVec.ofNat w a)
  let q := (v.writeWord 7 (BitVec.ofNat w 8)).writeWord 2 (BitVec.ofNat w i)
  let out := q.writeWord 5 1
  have distinct {k : ℕ} (hf : k ≤ 15) (neq : k ≠ 11) :
      BitVec.ofNat w k ≠ (11 : BitVec w) := by
    intro h
    change BitVec.ofNat w k = BitVec.ofNat w 11 at h
    exact neq (by simpa [Nat.mod_eq_of_lt (hf.trans_lt fit),
      Nat.mod_eq_of_lt (by omega : 11 < 2 ^ w)] using congrArg BitVec.toNat h)
  have frame (addr : BitVec w) (ne : addr ≠ 11) : t.memory addr = σ.memory addr := by
    change (if addr = (11 : BitVec w) then _ else _) = _
    simp only [ite_eq_right ne, s, Store.writeWord_memory]
  have h₁ : Exec tape (.prim (.wordConst 7 11)) σ cursor 1 (.normal s cursor) :=
    Exec.wordConst 7 (by omega)
  have h₂ : Exec tape (.prim (.store 7 2)) s cursor 1 (.normal t cursor) :=
    Exec.storeWord 7 2 (by simp [s]) (by simpa [s, Store.writeWord] using endReg)
  have h₃ : Exec tape (loadRowWord 0 14) t cursor 2 (.normal u cursor) :=
    loadRowWord_exec 0 (by omega) ((frame _ (distinct (by decide) (by decide))).trans countCell)
  have h₄ : Exec tape (loadRowWord 1 15) u cursor 2 (.normal v cursor) :=
    loadRowWord_exec 1 fit ((frame _ (distinct (by decide) (by decide))).trans inputCell)
  have h₅ : Exec tape (loadRowWord 2 8) v cursor 2 (.normal q cursor) :=
    loadRowWord_exec 2 (by omega) ((frame _ (distinct (by decide) (by decide))).trans outputCell)
  have h₆ : Exec tape (.prim (.wordConst 5 1)) q cursor 1 (.normal out cursor) :=
    Exec.wordConst 5 (by omega)
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃
    (Exec.seqNormal h₄ (Exec.seqNormal h₅ h₆)))), ?_, ?_, ?_, ?_, ?_, frame⟩
  all_goals simp [out, q, v, u, t, s, Store.writeCellWord, Store.writeWord]

@[expose] public def prepareSourceSignatureIndex : Stmt :=
  .seq prepareRowCoalesce (.prim (.wordBinary .or 3 2 2))

private theorem prepareSourceSignatureIndex_exec {w i table count : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (headerFit : 9 < 2 ^ w) (capacity : i + 3 * count < 2 ^ w)
    (endReg : σ.reg 2 = some (.word (BitVec.ofNat w (i + 3 * count))))
    (inputCell : σ.memory 8 = some (.word (BitVec.ofNat w i)))
    (tableCell : σ.memory 9 = some (.word (BitVec.ofNat w table))) :
    ∃ out : Store w, Exec tape prepareSourceSignatureIndex σ cursor 9 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w count)) ∧ out.reg 1 = some (.word (BitVec.ofNat w i)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w table)) ∧ out.reg 5 = some (.word 1) ∧
      out.memory = σ.memory := by
  obtain ⟨mid, setup, ct, input, tableReg, one, mem⟩ :=
    prepareRowCoalesce_exec (tape := tape) (cursor := cursor) headerFit capacity endReg inputCell tableCell
  let out := mid.writeWord 3 (BitVec.ofNat w table)
  have copy : Exec tape (.prim (.wordBinary .or 3 2 2)) mid cursor 1 (.normal out cursor) :=
    Exec.wordBinary .or 3 2 2 tableReg tableReg (by simp [evalWordBinary])
  refine ⟨out, Exec.seqNormal setup copy, ?_, ?_, ?_, ?_, mem⟩
  all_goals simp [out, Store.writeWord, ct, input, one]

@[expose] public def scanAndBuildDescriptors : Stmt :=
  .seq signatureScanProgram (.seq saveTargetAndPrepareSource
    (.seq signatureScanProgram (.seq prepareSourceSignatureIndex indexAndEmitDescriptors)))

public theorem scanAndBuildDescriptors_steps {w a b i j table p classes : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (sourceKeys targetKeys : List ℕ) (target : List (ℕ × RowBlock))
    (targetRuns : signatureRuns targetKeys = targetSignatureRecords target)
    (sourceUnique : ((signatureRuns sourceKeys).map SignatureRun.key).Nodup)
    (sourceIds : ∀ r ∈ signatureRuns sourceKeys, r.key < classes)
    (matched : ∀ k record, (k, record) ∈ target →
      ∃ r ∈ signatureRuns sourceKeys, r.key = k ∧ r.start = record.sourceLo ∧ r.stop = record.sourceHi)
    (sourceWords : PositionWords a sourceKeys σ.memory)
    (targetWords : PositionWords b targetKeys σ.memory)
    (sourceFit : ∀ k ∈ sourceKeys, k < 2 ^ w)
    (targetFit : ∀ k ∈ targetKeys, k < 2 ^ w)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w targetKeys.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w b)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w j))) (one : σ.reg 5 = some (.word 1))
    (srcTriples : σ.memory 8 = some (.word (BitVec.ofNat w i)))
    (srcTable : σ.memory 9 = some (.word (BitVec.ofNat w table)))
    (dstTriples : σ.memory 10 = some (.word (BitVec.ofNat w j)))
    (descriptorBase : σ.memory 12 = some (.word (BitVec.ofNat w p)))
    (dstTable : σ.memory 13 = some (.word (BitVec.ofNat w table)))
    (srcCount : σ.memory 14 = some (.word (BitVec.ofNat w sourceKeys.length)))
    (srcBase : σ.memory 15 = some (.word (BitVec.ofNat w a)))
    (header : 16 ≤ a) (keyLayout : a + sourceKeys.length ≤ b)
    (srcLayout : b + targetKeys.length ≤ i) (dstLayout : i + 3 * sourceKeys.length ≤ j)
    (tableLayout : j + 3 * targetKeys.length ≤ table)
    (outLayout : table + 2 * classes ≤ p) (capacity : p + 4 * target.length < 2 ^ w) :
    let s := (signatureRuns sourceKeys).length
    let steps := signatureScanSteps targetKeys + signatureScanSteps sourceKeys +
      15 * s + 23 * target.length + 32
    ∃ out : Store w,
      Exec tape scanAndBuildDescriptors σ cursor steps (.normal out cursor) ∧
      Steps (machineStep scanAndBuildDescriptors.toProgram) tape (σ.at 0) cursor steps
        (out.at scanAndBuildDescriptors.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 4 * target.length))) ∧
      RowDescriptorWords out.memory p (target.map Prod.snd) ∧
      (∀ addr, addr ≠ 11 → OutsidePositions i (3 * s) addr →
        OutsidePositions j (3 * target.length) addr → OutsidePositions table (2 * classes) addr →
        OutsidePositions p (4 * target.length) addr → out.memory addr = σ.memory addr) := by
  let s := (signatureRuns sourceKeys).length
  have runLength (keys : List ℕ) : (signatureRuns keys).length ≤ keys.length := by
    cases keys with
    | nil => exact Nat.le_refl 0
    | cons k ks => exact signatureRunsFrom_length ⟨k, 0, 1⟩ ks
  have sBound : s ≤ sourceKeys.length := runLength sourceKeys
  have lenTarget : (signatureRuns targetKeys).length = target.length := by
    simp [targetRuns, targetSignatureRecords]
  have tBound : target.length ≤ targetKeys.length := lenTarget ▸ runLength targetKeys
  have addrVal {x : ℕ} (fit : x < 2 ^ w) : (BitVec.ofNat w x).toNat = x := by
    simp [Nat.mod_eq_of_lt fit]
  have noHeader {x : ℕ} (fit : x < 2 ^ w) (ne : x ≠ 11) : BitVec.ofNat w x ≠ (11 : BitVec w) := by
    intro eq
    change BitVec.ofNat w x = BitVec.ofNat w 11 at eq
    have h := congrArg BitVec.toNat eq
    rw [addrVal fit, addrVal (by omega : 11 < 2 ^ w)] at h
    exact ne h
  obtain ⟨scanned, scanTarget, _, targetEnd, targetResult, targetFrame⟩ :=
    signatureScanProgram_steps (tape := tape) (cursor := cursor) count input output one
      targetFit (by omega) (by omega) (Or.inl (by omega)) targetWords
  rw [lenTarget] at targetEnd targetFrame
  have targetMem (x : ℕ) (fit : x < 2 ^ w) (below : x < j) :
      scanned.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x) :=
    targetFrame _ (Or.inl (by rwa [addrVal fit]))
  obtain ⟨ready, setup, ct, src, dst, unit, endCell, setupFrame⟩ :=
    saveTargetAndPrepareSource_exec (tape := tape) (cursor := cursor) (by omega) targetEnd
      ((targetMem 14 (by omega) (by omega)).trans srcCount)
      ((targetMem 15 (by omega) (by omega)).trans srcBase)
      ((targetMem 8 (by omega) (by omega)).trans srcTriples)
  have sourceReady : PositionWords a sourceKeys ready.memory := by
    intro k hk
    have fit : a + k < 2 ^ w := by omega
    rw [setupFrame _ (noHeader fit (by omega)), targetMem _ fit (by omega)]
    exact sourceWords k hk
  obtain ⟨built, scanSource, _, sourceEnd, sourceResult, sourceFrame⟩ :=
    signatureScanProgram_steps (tape := tape) (cursor := cursor) ct src dst unit
      sourceFit (by omega) (by omega) (Or.inl (by omega)) sourceReady
  have headerKeep (x : ℕ) (small : x ≤ 15) (ne : x ≠ 11) :
      built.memory (BitVec.ofNat w x) = σ.memory (BitVec.ofNat w x) := by
    have fit : x < 2 ^ w := by omega
    rw [sourceFrame _ (Or.inl (by rw [addrVal fit]; omega)), setupFrame _ (noHeader fit ne)]
    exact targetMem x fit (by omega)
  have endKeep : built.memory 11 = some (.word (BitVec.ofNat w (j + 3 * target.length))) := by
    change built.memory (BitVec.ofNat w 11) = _
    rw [sourceFrame _ (Or.inl (by rw [addrVal (by omega : 11 < 2 ^ w)]; omega))]
    exact endCell
  have sourceEnd' : built.reg 2 = some (.word (BitVec.ofNat w (i + 3 * s))) := sourceEnd
  obtain ⟨indexed, prepare, ic, ir, it, io, mem⟩ :=
    prepareSourceSignatureIndex_exec (tape := tape) (cursor := cursor)
      (by omega) (by omega) sourceEnd'
      ((headerKeep 8 (by decide) (by decide)).trans srcTriples)
      ((headerKeep 9 (by decide) (by decide)).trans srcTable)
  have dstBuilt : TargetRunWords built.memory j target := by
    apply targetRunWords_frame (before := scanned.memory)
    · apply targetSignatureRecords_words
      rw [← targetRuns]
      exact targetResult
    · intro x hl hh
      have xf : x < 2 ^ w := by omega
      rw [sourceFrame _ (Or.inr (by
        rw [addrVal xf]
        change i + 3 * s ≤ x
        omega)), setupFrame _ (noHeader xf (by omega))]
  obtain ⟨out, join, _, final, words, joinFrame⟩ :=
    indexAndEmitDescriptors_steps (tape := tape) (cursor := cursor)
      (signatureRuns sourceKeys) target (by rw [mem]; exact sourceResult)
      (by rw [mem]; exact dstBuilt) sourceUnique sourceIds matched ic ir it io
      (by rw [mem]; exact (headerKeep 10 (by decide) (by decide)).trans dstTriples)
      (by rw [mem]; exact endKeep)
      (by rw [mem]; exact (headerKeep 12 (by decide) (by decide)).trans descriptorBase)
      (by rw [mem]; exact (headerKeep 13 (by decide) (by decide)).trans dstTable)
      (by omega) (by omega) (by change i + 3 * s < 2 ^ w; omega) (by omega) capacity
      (Or.inl (by change i + 3 * s ≤ table; omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl outLayout)
  have run := Exec.seqNormal scanTarget (Exec.seqNormal setup
    (Exec.seqNormal scanSource (Exec.seqNormal prepare join)))
  have exactCost : signatureScanSteps targetKeys + (9 + (signatureScanSteps sourceKeys +
      (9 + (15 * s + 23 * target.length + 14)))) =
      signatureScanSteps targetKeys + signatureScanSteps sourceKeys + 15 * s + 23 * target.length + 32 := by
    omega
  have exec : Exec tape scanAndBuildDescriptors σ cursor _ (.normal out cursor) := exactCost ▸ run
  refine ⟨out, exec, ?_, final, words, ?_⟩
  · simpa [Reaches] using exec.compile_correct scanAndBuildDescriptors.toProgram 0
      scanAndBuildDescriptors.contains_toProgram
  · intro addr hs hi hj ht hp
    have sparse : ∀ r ∈ signatureRuns sourceKeys,
        addr ≠ BitVec.ofNat w (table + 2 * r.key) ∧
        addr ≠ BitVec.ofNat w (table + 2 * r.key + 1) := by
      intro r hr
      have h := sourceIds r hr
      have away (off : ℕ) (offFit : off ≤ 1) :
          addr ≠ BitVec.ofNat w (table + 2 * r.key + off) := by
        intro eq
        unfold OutsidePositions at ht
        rw [eq, addrVal (by omega)] at ht
        omega
      exact ⟨away 0 (by decide), away 1 (by decide)⟩
    rw [joinFrame addr hp sparse, mem, sourceFrame addr hi, setupFrame addr hs, targetFrame addr hj]

#print axioms scanAndBuildDescriptors_steps

end BaselineAudit
