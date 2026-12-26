module

public import Section74SignatureScanAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def SignatureRunWords {w : ℕ} (mem : BitVec w → Option (Value w)) :
    ℕ → List SignatureRun → Prop
  | _, [] => True
  | p, r :: rs =>
    mem (BitVec.ofNat w p) = some (.word (BitVec.ofNat w r.key)) ∧
    mem (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w r.start)) ∧
    mem (BitVec.ofNat w (p + 2)) = some (.word (BitVec.ofNat w r.stop)) ∧
    SignatureRunWords mem (p + 3) rs

private theorem signatureAddr {w a : ℕ} (fit : a < 2 ^ w) :
    (BitVec.ofNat w a).toNat = a := by simp [Nat.mod_eq_of_lt fit]

private theorem storeSignatureRun_frame {w p : ℕ} {σ : Store w} {r : SignatureRun}
    (fit : p + 2 < 2 ^ w) (addr : BitVec w) (outside : OutsidePositions p 3 addr) :
    (storeSignatureRun σ p r).memory addr = σ.memory addr := by
  have apart {a : ℕ} (low : p ≤ a) (high : a ≤ p + 2) : addr ≠ BitVec.ofNat w a := by
    intro eq
    unfold OutsidePositions at outside
    rw [eq, signatureAddr (by omega)] at outside
    omega
  simp [storeSignatureRun, Store.writeCellWord, apart (a := p) (by omega) (by omega),
    apart (a := p + 1) (by omega) (by omega), apart (a := p + 2) (by omega) (by omega)]

private theorem storeSignatureRun_words {w p : ℕ} {σ : Store w} {r : SignatureRun}
    (fit : p + 2 < 2 ^ w) :
    SignatureRunWords (storeSignatureRun σ p r).memory p [r] := by
  have apart {a b : ℕ} (ha : a ≤ p + 2) (hb : b ≤ p + 2) (neq : a ≠ b) :
      BitVec.ofNat w a ≠ BitVec.ofNat w b := by
    intro eq
    apply neq
    have h := congrArg BitVec.toNat eq
    rwa [signatureAddr (by omega), signatureAddr (by omega)] at h
  simp [SignatureRunWords, storeSignatureRun, Store.writeCellWord,
    apart (a := p) (b := p + 1) (by omega) (by omega) (by omega),
    apart (a := p) (b := p + 2) (by omega) (by omega) (by omega),
    apart (a := p + 1) (b := p + 2) (by omega) (by omega) (by omega)]

@[expose] public def signatureRunScanLoop : Stmt := .loop 0 signatureRunScanBody

@[expose] public def signaturePendingProgram : Stmt :=
  .seq signatureRunScanLoop emitSignatureRun

public theorem signaturePendingProgram_exec {w i p : ℕ} {keys : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (r : SignatureRun)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w keys.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (key : σ.reg 3 = some (.word (BitVec.ofNat w r.key)))
    (start : σ.reg 4 = some (.word (BitVec.ofNat w r.start)))
    (stop : σ.reg 6 = some (.word (BitVec.ofNat w r.stop))) (one : σ.reg 5 = some (.word 1))
    (keyFit : r.key < 2 ^ w) (fits : ∀ v ∈ keys, v < 2 ^ w)
    (inputFit : i + keys.length < 2 ^ w)
    (outputFit : p + 3 * (keys.length + 1) < 2 ^ w)
    (disjoint : i + keys.length ≤ p ∨ p + 3 * (keys.length + 1) ≤ i)
    (entries : PositionWords i keys σ.memory) :
    let rs := signatureRunsFrom r keys
    ∃ (mid out : Store w) (k : ℕ),
      Exec tape signatureRunScanLoop σ cursor k (.normal mid cursor) ∧
      Exec tape emitSignatureRun mid cursor 6 (.normal out cursor) ∧
      k + 6 = 9 * keys.length + 7 * rs.length ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * rs.length))) ∧
      SignatureRunWords out.memory p rs ∧
      (∀ addr, OutsidePositions p (3 * rs.length) addr → out.memory addr = σ.memory addr) := by
  induction keys generalizing i p σ r with
  | nil =>
    refine ⟨σ, storeSignatureRun σ p r, 1, Exec.loopExit count,
      emitSignatureRun_exec r output key start stop one, rfl, rfl, ?_, ?_⟩
    · exact storeSignatureRun_words (by simp at outputFit; omega)
    · exact storeSignatureRun_frame (by simp at outputFit; omega)
  | cons v vs ih =>
    have length : (v :: vs).length = vs.length + 1 := rfl
    rw [length] at inputFit outputFit disjoint
    obtain ⟨cell, tail⟩ := positionWords_cons.mp entries
    have vFit := fits v (by simp)
    have oneFit : 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (v :: vs).length ≠ 0 := by
      have fit : vs.length + 1 < 2 ^ w := by omega
      intro eq
      simpa [length, Nat.mod_eq_of_lt fit] using congrArg BitVec.toNat eq
    obtain ⟨s, body, ct, inp, ptr, cur, low, unit, upper, mem⟩ :=
      signatureRunScanBody_exec (tape := tape) (cursor := cursor) r count input output
        key start stop one oneFit keyFit vFit cell
    have tailFit : ∀ x ∈ vs, x < 2 ^ w := fun x hx ↦ fits x (by simp [hx])
    by_cases same : v = r.key
    · simp only [same, ite_true] at body ptr low mem
      let pending : SignatureRun := ⟨v, r.start, r.stop + 1⟩
      obtain ⟨mid, out, k, loop, flush, cost, final, words, frame⟩ :=
        ih pending ct inp ptr cur low upper (unit.trans one) vFit tailFit (by omega)
          (by omega) (by omega) (by rw [mem]; exact tail)
      have eq : signatureRunsFrom r (v :: vs) = signatureRunsFrom pending vs := by
        simp [signatureRunsFrom, same, pending]
      refine ⟨mid, out, 7 + 2 + k, Exec.loopNormal count nonzero body loop, flush, ?_,
        ?_, ?_, ?_⟩
      · rw [eq, length]
        omega
      · simpa only [eq] using final
      · simpa only [eq] using words
      · intro addr outside
        rw [eq] at outside
        exact (frame addr outside).trans (congrFun mem addr)
    · simp only [same, ite_false] at body ptr low mem
      let pending : SignatureRun := ⟨v, r.stop, r.stop + 1⟩
      have tailWords : PositionWords (i + 1) vs s.memory := by
        intro j hj
        rw [mem, storeSignatureRun_frame (by omega)]
        · exact tail j hj
        · have fit : i + 1 + j < 2 ^ w := by omega
          simp only [OutsidePositions, signatureAddr fit]
          omega
      obtain ⟨mid, out, k, loop, flush, cost, final, words, frame⟩ :=
        ih pending ct inp ptr cur low upper (unit.trans one) vFit tailFit (by omega)
          (by omega) (by omega) tailWords
      have eq : signatureRunsFrom r (v :: vs) = r :: signatureRunsFrom pending vs := by
        simp [signatureRunsFrom, same, pending]
      have keep (a : ℕ) (ha : a ≤ 2) :
          out.memory (BitVec.ofNat w (p + a)) = s.memory (BitVec.ofNat w (p + a)) := by
        apply frame
        exact Or.inl (by rw [signatureAddr (by omega)]; omega)
      have sw : SignatureRunWords s.memory p [r] := by
        rw [mem]
        exact storeSignatureRun_words (by omega)
      obtain ⟨first, second, third, _⟩ := sw
      refine ⟨mid, out, 14 + 2 + k, Exec.loopNormal count nonzero body loop, flush, ?_,
        ?_, ?_, ?_⟩
      · rw [eq, length, List.length_cons]
        omega
      · rw [eq, List.length_cons]
        rw [show p + 3 * ((signatureRunsFrom pending vs).length + 1) =
          p + 3 + 3 * (signatureRunsFrom pending vs).length by omega]
        exact final
      · rw [eq]
        exact ⟨(keep 0 (by decide)).trans first, (keep 1 (by decide)).trans second,
          (keep 2 (by decide)).trans third, words⟩
      · intro addr outside
        rw [eq, List.length_cons] at outside
        have first : OutsidePositions p 3 addr := outside.imp id (fun h ↦ by omega)
        have last : OutsidePositions (p + 3) (3 * (signatureRunsFrom pending vs).length) addr :=
          outside.imp (fun h ↦ by omega) (fun h ↦ by omega)
        exact (frame addr last).trans ((congrFun mem addr).trans
          (storeSignatureRun_frame (by omega) addr first))

@[expose] public def initializeSignatureScan : Stmt :=
  .seq (.prim (.load .word 3 1)) (.seq (.prim (.wordConst 4 0))
    (.seq (.prim (.wordBinary .or 6 5 5)) (.seq (.prim (.wordBinary .add 1 1 5))
      (.prim (.wordBinary .sub 0 0 5)))))

private theorem initializeSignatureScan_exec {w i key left : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (count : σ.reg 0 = some (.word (BitVec.ofNat w (left + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i))) (one : σ.reg 5 = some (.word 1))
    (oneFit : 1 < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w i) = some (.word (BitVec.ofNat w key))) :
    ∃ out : Store w, Exec tape initializeSignatureScan σ cursor 5 (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w left)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (i + 1))) ∧ out.reg 2 = σ.reg 2 ∧
      out.reg 3 = some (.word (BitVec.ofNat w key)) ∧ out.reg 4 = some (.word 0) ∧
      out.reg 5 = σ.reg 5 ∧ out.reg 6 = some (.word 1) ∧ out.memory = σ.memory := by
  let s := σ.writeWord 3 (BitVec.ofNat w key)
  let t := s.writeWord 4 0
  let u := t.writeWord 6 1
  let v := u.writeWord 1 (BitVec.ofNat w (i + 1))
  let out := v.writeWord 0 (BitVec.ofNat w left)
  have h₁ : Exec tape (.prim (.load .word 3 1)) σ cursor 1 (.normal s cursor) :=
    Exec.loadWord 3 1 input cell
  have h₂ : Exec tape (.prim (.wordConst 4 0)) s cursor 1 (.normal t cursor) :=
    Exec.wordConst 4 (Nat.two_pow_pos w)
  have unit : t.reg 5 = some (.word 1) := by simpa [t, s, Store.writeWord] using one
  have h₃ : Exec tape (.prim (.wordBinary .or 6 5 5)) t cursor 1 (.normal u cursor) :=
    Exec.wordBinary .or 6 5 5 unit unit (by simp [evalWordBinary])
  have h₄ : Exec tape (.prim (.wordBinary .add 1 1 5)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w i) (b := 1)
      (by simpa [u, t, s, Store.writeWord] using input)
      (by simpa [u, Store.writeWord] using unit)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₅ : Exec tape (.prim (.wordBinary .sub 0 0 5)) v cursor 1 (.normal out cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (left + 1)) (b := BitVec.ofNat w 1)
      (by simpa [v, u, t, s, Store.writeWord] using count)
      (by simpa [v, u, Store.writeWord] using unit) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (left + 1) 1 oneFit (by omega))
  refine ⟨out, Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃ (Exec.seqNormal h₄ h₅))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  all_goals simp [out, v, u, t, s, Store.writeWord]

@[expose] public def signatureScanProgram : Stmt :=
  .ite 0 (.prim (.wordConst 0 0)) (.seq initializeSignatureScan signaturePendingProgram)

@[expose] public def signatureScanSteps : List ℕ → ℕ
  | [] => 3
  | v :: vs => 9 * vs.length + 7 * (signatureRuns (v :: vs)).length + 6

public theorem signatureScanProgram_steps {w i p : ℕ} {keys : List ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w keys.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p))) (one : σ.reg 5 = some (.word 1))
    (fits : ∀ v ∈ keys, v < 2 ^ w) (inputFit : i + keys.length < 2 ^ w)
    (outputFit : p + 3 * keys.length < 2 ^ w)
    (disjoint : i + keys.length ≤ p ∨ p + 3 * keys.length ≤ i)
    (entries : PositionWords i keys σ.memory) :
    let rs := signatureRuns keys
    ∃ out : Store w,
      Exec tape signatureScanProgram σ cursor (signatureScanSteps keys) (.normal out cursor) ∧
      Steps (machineStep signatureScanProgram.toProgram) tape (σ.at 0) cursor (signatureScanSteps keys)
        (out.at signatureScanProgram.size) cursor ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + 3 * rs.length))) ∧
      SignatureRunWords out.memory p rs ∧
      (∀ addr, OutsidePositions p (3 * rs.length) addr → out.memory addr = σ.memory addr) := by
  cases keys with
  | nil =>
    let out := σ.writeWord 0 0
    have exec : Exec tape signatureScanProgram σ cursor 3 (.normal out cursor) :=
      Exec.iteZeroNormal count (Exec.wordConst 0 (Nat.two_pow_pos w))
    refine ⟨out, exec, ?_, ?_, trivial, fun _ _ ↦ rfl⟩
    · simpa [Reaches, signatureScanSteps] using exec.compile_correct signatureScanProgram.toProgram 0
        signatureScanProgram.contains_toProgram
    · simpa [out, signatureRuns, Store.writeWord] using output
  | cons v vs =>
    have len : (v :: vs).length = vs.length + 1 := rfl
    rw [len] at inputFit outputFit disjoint
    have oneFit : 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (v :: vs).length ≠ 0 := by
      have fit : vs.length + 1 < 2 ^ w := by omega
      intro eq
      simpa [len, Nat.mod_eq_of_lt fit] using congrArg BitVec.toNat eq
    obtain ⟨cell, tail⟩ := positionWords_cons.mp entries
    obtain ⟨ready, init, countReg, inputReg, outputReg, key, lower, unit, upper, readyMem⟩ :=
      initializeSignatureScan_exec (tape := tape) (cursor := cursor) count input one oneFit cell
    obtain ⟨mid, out, k, loop, flush, cost, final, words, frame⟩ :=
      signaturePendingProgram_exec (tape := tape) (cursor := cursor) ⟨v, 0, 1⟩ countReg inputReg
        (outputReg.trans output) key lower upper (unit.trans one) (fits v (by simp))
        (fun x hx ↦ fits x (by simp [hx])) (by omega) outputFit (by omega) (by rw [readyMem]; exact tail)
    have run : Exec tape signatureScanProgram σ cursor (5 + (k + 6) + 1) (.normal out cursor) :=
      Exec.iteNonzero (x := .prim (.wordConst 0 0)) count nonzero
        (Exec.seqNormal init (Exec.seqNormal loop flush))
    have total : 5 + (k + 6) + 1 = signatureScanSteps (v :: vs) := by
      change _ = 9 * vs.length + 7 * (signatureRunsFrom ⟨v, 0, 1⟩ vs).length + 6
      omega
    have exec := total ▸ run
    refine ⟨out, exec, ?_, final, words, fun addr outside ↦
      (frame addr outside).trans (congrFun readyMem addr)⟩
    simpa [Reaches] using exec.compile_correct signatureScanProgram.toProgram 0
      signatureScanProgram.contains_toProgram

#print axioms signaturePendingProgram_exec
#print axioms signatureScanProgram_steps

end BaselineAudit
