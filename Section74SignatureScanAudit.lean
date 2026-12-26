module

public import Section74DescriptorRamAudit

namespace BaselineAudit

open UDG.Ram

public structure SignatureRun where
  key : ℕ
  start : ℕ
  stop : ℕ

@[expose] public def emitSignatureRun : Stmt :=
  .seq (.prim (.store 2 3)) (.seq (.prim (.wordBinary .add 2 2 5))
    (.seq (.prim (.store 2 4)) (.seq (.prim (.wordBinary .add 2 2 5))
      (.seq (.prim (.store 2 6)) (.prim (.wordBinary .add 2 2 5))))))

@[expose] public def storeSignatureRun {w : ℕ} (σ : Store w) (p : ℕ) (r : SignatureRun) : Store w :=
  (((σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w r.key)).writeCellWord
      (BitVec.ofNat w (p + 1)) (BitVec.ofNat w r.start)).writeCellWord
      (BitVec.ofNat w (p + 2)) (BitVec.ofNat w r.stop)).writeWord 2 (BitVec.ofNat w (p + 3))

public theorem emitSignatureRun_exec {w p : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (r : SignatureRun) (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (key : σ.reg 3 = some (.word (BitVec.ofNat w r.key)))
    (start : σ.reg 4 = some (.word (BitVec.ofNat w r.start)))
    (stop : σ.reg 6 = some (.word (BitVec.ofNat w r.stop)))
    (one : σ.reg 5 = some (.word 1)) :
    Exec tape emitSignatureRun σ cursor 6 (.normal (storeSignatureRun σ p r) cursor) := by
  let s := σ.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w r.key)
  let t := s.writeWord 2 (BitVec.ofNat w (p + 1))
  let u := t.writeCellWord (BitVec.ofNat w (p + 1)) (BitVec.ofNat w r.start)
  let v := u.writeWord 2 (BitVec.ofNat w (p + 2))
  let a := v.writeCellWord (BitVec.ofNat w (p + 2)) (BitVec.ofNat w r.stop)
  have h₁ : Exec tape (.prim (.store 2 3)) σ cursor 1 (.normal s cursor) :=
    Exec.storeWord 2 3 output key
  have h₂ : Exec tape (.prim (.wordBinary .add 2 2 5)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .add 2 2 5 output one (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₃ : Exec tape (.prim (.store 2 4)) t cursor 1 (.normal u cursor) :=
    Exec.storeWord 2 4 (by simp [t]) (by simpa [t, s, Store.writeWord, Store.writeCellWord] using start)
  have h₄ : Exec tape (.prim (.wordBinary .add 2 2 5)) u cursor 1 (.normal v cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w (p + 1)) (b := 1)
      (by simp [u, t, Store.writeCellWord])
      (by simpa [u, t, s, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₅ : Exec tape (.prim (.store 2 6)) v cursor 1 (.normal a cursor) :=
    Exec.storeWord 2 6 (by simp [v])
      (by simpa [v, u, t, s, Store.writeWord, Store.writeCellWord] using stop)
  have h₆ : Exec tape (.prim (.wordBinary .add 2 2 5)) a cursor 1
      (.normal (a.writeWord 2 (BitVec.ofNat w (p + 3))) cursor) :=
    Exec.wordBinary .add 2 2 5 (a := BitVec.ofNat w (p + 2)) (b := 1)
      (by simp [a, v, Store.writeCellWord])
      (by simpa [a, v, u, t, s, Store.writeCellWord, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have run := Exec.seqNormal h₁ (Exec.seqNormal h₂ (Exec.seqNormal h₃
    (Exec.seqNormal h₄ (Exec.seqNormal h₅ h₆))))
  simpa +contextual [emitSignatureRun, storeSignatureRun, a, v, u, t, s,
    Store.writeWord, Store.writeCellWord] using run

@[expose] public def advanceSignatureScan : Stmt :=
  .seq (.prim (.wordBinary .add 1 1 5)) (.seq (.prim (.wordBinary .add 6 6 5))
    (.prim (.wordBinary .sub 0 0 5)))

private theorem advanceSignatureScan_exec {w i hi left : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (count : σ.reg 0 = some (.word (BitVec.ofNat w (left + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (stop : σ.reg 6 = some (.word (BitVec.ofNat w hi))) (one : σ.reg 5 = some (.word 1))
    (oneFit : 1 < 2 ^ w) :
    let out := ((σ.writeWord 1 (BitVec.ofNat w (i + 1))).writeWord 6
      (BitVec.ofNat w (hi + 1))).writeWord 0 (BitVec.ofNat w left)
    Exec tape advanceSignatureScan σ cursor 3 (.normal out cursor) := by
  let s := σ.writeWord 1 (BitVec.ofNat w (i + 1))
  let t := s.writeWord 6 (BitVec.ofNat w (hi + 1))
  have h₁ : Exec tape (.prim (.wordBinary .add 1 1 5)) σ cursor 1 (.normal s cursor) :=
    Exec.wordBinary .add 1 1 5 input one (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₂ : Exec tape (.prim (.wordBinary .add 6 6 5)) s cursor 1 (.normal t cursor) :=
    Exec.wordBinary .add 6 6 5 (a := BitVec.ofNat w hi) (b := 1)
      (by simpa [s, Store.writeWord] using stop) (by simpa [s, Store.writeWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have h₃ : Exec tape (.prim (.wordBinary .sub 0 0 5)) t cursor 1
      (.normal (t.writeWord 0 (BitVec.ofNat w left)) cursor) :=
    Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (left + 1)) (b := BitVec.ofNat w 1)
      (by simpa [t, s, Store.writeWord] using count) (by simpa [t, s, Store.writeWord] using one) (by
        simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
        simpa using BitVec.ofNat_sub_ofNat_of_le (left + 1) 1 oneFit (by omega))
  exact Exec.seqNormal h₁ (Exec.seqNormal h₂ h₃)

@[expose] public def signatureRunScanBody : Stmt :=
  .seq (.prim (.load .word 7 1)) (.seq (.prim (.wordBinary .xor 7 7 3))
    (.ite 7 advanceSignatureScan
      (.seq emitSignatureRun (.seq (.prim (.wordBinary .or 4 6 6))
        (.seq (.prim (.wordBinary .xor 3 7 3)) advanceSignatureScan)))))

public theorem signatureRunScanBody_exec {w i p left next : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (r : SignatureRun)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w (left + 1))))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w i)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (key : σ.reg 3 = some (.word (BitVec.ofNat w r.key)))
    (start : σ.reg 4 = some (.word (BitVec.ofNat w r.start)))
    (stop : σ.reg 6 = some (.word (BitVec.ofNat w r.stop))) (one : σ.reg 5 = some (.word 1))
    (oneFit : 1 < 2 ^ w) (keyFit : r.key < 2 ^ w) (nextFit : next < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w i) = some (.word (BitVec.ofNat w next))) :
    ∃ out : Store w, Exec tape signatureRunScanBody σ cursor
        (if next = r.key then 7 else 14) (.normal out cursor) ∧
      out.reg 0 = some (.word (BitVec.ofNat w left)) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (i + 1))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (if next = r.key then p else p + 3))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w next)) ∧
      out.reg 4 = some (.word (BitVec.ofNat w (if next = r.key then r.start else r.stop))) ∧
      out.reg 5 = σ.reg 5 ∧ out.reg 6 = some (.word (BitVec.ofNat w (r.stop + 1))) ∧
      out.memory = if next = r.key then σ.memory else (storeSignatureRun σ p r).memory := by
  let read := σ.writeWord 7 (BitVec.ofNat w next)
  let difference := BitVec.ofNat w next ^^^ BitVec.ofNat w r.key
  let checked := σ.writeWord 7 difference
  let advanced (s : Store w) :=
    ((s.writeWord 1 (BitVec.ofNat w (i + 1))).writeWord 6
      (BitVec.ofNat w (r.stop + 1))).writeWord 0 (BitVec.ofNat w left)
  have load : Exec tape (.prim (.load .word 7 1)) σ cursor 1 (.normal read cursor) :=
    Exec.loadWord 7 1 input cell
  have test : Exec tape (.prim (.wordBinary .xor 7 7 3)) read cursor 1 (.normal checked cursor) := by
    have h := Exec.wordBinary (tape := tape) (cursor := cursor) .xor 7 7 3
      (σ := read) (a := BitVec.ofNat w next) (b := BitVec.ofNat w r.key) (result := difference)
      (by simp [read]) (by simpa [read, Store.writeWord] using key)
      (by simp [evalWordBinary, difference])
    simpa only [read, checked, Store.writeWord_twice] using h
  by_cases same : next = r.key
  · have advance : Exec tape advanceSignatureScan checked cursor 3 (.normal (advanced checked) cursor) :=
      advanceSignatureScan_exec (by simpa [checked, Store.writeWord] using count)
        (by simpa [checked, Store.writeWord] using input) (by simpa [checked, Store.writeWord] using stop)
        (by simpa [checked, Store.writeWord] using one) oneFit
    have zero : checked.reg 7 = some (.word 0) := by simp [checked, difference, same]
    have run : Exec tape signatureRunScanBody σ cursor 7 (.normal (advanced checked) cursor) :=
      Exec.seqNormal load (Exec.seqNormal test (Exec.iteZeroNormal zero advance))
    refine ⟨advanced checked, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [same, ite_true] using run
    all_goals simp [advanced, checked, Store.writeWord, same, output, key, start]
  · have nonzero : difference ≠ 0 := by
      intro z
      have eq := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.mp z)
      exact same (by simpa [Nat.mod_eq_of_lt keyFit, Nat.mod_eq_of_lt nextFit] using eq)
    let emitted := storeSignatureRun checked p r
    let shifted := emitted.writeWord 4 (BitVec.ofNat w r.stop)
    let recovered := shifted.writeWord 3 (BitVec.ofNat w next)
    have emit : Exec tape emitSignatureRun checked cursor 6 (.normal emitted cursor) :=
      emitSignatureRun_exec r (by simpa [checked, Store.writeWord] using output)
        (by simpa [checked, Store.writeWord] using key) (by simpa [checked, Store.writeWord] using start)
        (by simpa [checked, Store.writeWord] using stop) (by simpa [checked, Store.writeWord] using one)
    have stopReg : emitted.reg 6 = some (.word (BitVec.ofNat w r.stop)) := by
      simpa [emitted, storeSignatureRun, checked, Store.writeCellWord, Store.writeWord] using stop
    have shift : Exec tape (.prim (.wordBinary .or 4 6 6)) emitted cursor 1 (.normal shifted cursor) :=
      Exec.wordBinary .or 4 6 6 stopReg stopReg (by simp [evalWordBinary])
    have recover : Exec tape (.prim (.wordBinary .xor 3 7 3)) shifted cursor 1 (.normal recovered cursor) :=
      Exec.wordBinary .xor 3 7 3 (a := difference) (b := BitVec.ofNat w r.key)
        (by simp [shifted, emitted, storeSignatureRun, checked, Store.writeCellWord, Store.writeWord])
        (by simpa [shifted, emitted, storeSignatureRun, checked, Store.writeCellWord, Store.writeWord] using key)
        (by simp [evalWordBinary, difference])
    have advance : Exec tape advanceSignatureScan recovered cursor 3 (.normal (advanced recovered) cursor) := by
      apply advanceSignatureScan_exec _ _ _ _ oneFit
      · simpa [recovered, shifted, emitted, storeSignatureRun, checked, Store.writeCellWord, Store.writeWord] using count
      · simpa [recovered, shifted, emitted, storeSignatureRun, checked, Store.writeCellWord, Store.writeWord] using input
      · simpa [recovered, shifted, Store.writeWord] using stopReg
      · simpa [recovered, shifted, emitted, storeSignatureRun, checked, Store.writeCellWord, Store.writeWord] using one
    have run : Exec tape signatureRunScanBody σ cursor 14 (.normal (advanced recovered) cursor) :=
      Exec.seqNormal load (Exec.seqNormal test (Exec.iteNonzero (x := advanceSignatureScan)
        (by simp [checked]) nonzero (Exec.seqNormal emit (Exec.seqNormal shift (Exec.seqNormal recover advance)))))
    refine ⟨advanced recovered, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [same, ite_false] using run
    all_goals simp [advanced, recovered, shifted, emitted, storeSignatureRun, checked,
      Store.writeCellWord, Store.writeWord, same]

@[expose] public def signatureRunsFrom (r : SignatureRun) : List ℕ → List SignatureRun
  | [] => [r]
  | v :: vs =>
    if v = r.key then signatureRunsFrom { r with stop := r.stop + 1 } vs
    else r :: signatureRunsFrom ⟨v, r.stop, r.stop + 1⟩ vs

@[expose] public def signatureRuns : List ℕ → List SignatureRun
  | [] => []
  | v :: vs => signatureRunsFrom ⟨v, 0, 1⟩ vs

public theorem signatureRunsFrom_length (r : SignatureRun) (keys : List ℕ) :
    (signatureRunsFrom r keys).length ≤ keys.length + 1 := by
  induction keys generalizing r with
  | nil => simp [signatureRunsFrom]
  | cons v vs ih =>
    simp only [signatureRunsFrom, List.length_cons]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

@[expose] public def expandSignatureRuns (runs : List SignatureRun) : List ℕ :=
  runs.flatMap (fun r ↦ List.replicate (r.stop - r.start) r.key)

public theorem expandSignatureRuns_from (r : SignatureRun) (keys : List ℕ) (bounds : r.start ≤ r.stop) :
    expandSignatureRuns (signatureRunsFrom r keys) =
      List.replicate (r.stop - r.start) r.key ++ keys := by
  induction keys generalizing r with
  | nil => simp [signatureRunsFrom, expandSignatureRuns]
  | cons v rest ih =>
    simp only [signatureRunsFrom]
    split
    · rename_i same
      subst v
      rw [ih _ (by dsimp; omega)]
      simp only
      rw [show r.stop + 1 - r.start = (r.stop - r.start) + 1 by omega,
        List.replicate_succ', List.append_assoc, List.singleton_append]
    · rw [expandSignatureRuns, List.flatMap_cons]
      change List.replicate (r.stop - r.start) r.key ++
        expandSignatureRuns (signatureRunsFrom ⟨v, r.stop, r.stop + 1⟩ rest) = _
      rw [ih _ (by dsimp; omega)]
      simp

public theorem expandSignatureRuns_scan (keys : List ℕ) :
    expandSignatureRuns (signatureRuns keys) = keys := by
  cases keys with
  | nil => rfl
  | cons v vs =>
    exact expandSignatureRuns_from ⟨v, 0, 1⟩ vs (Nat.zero_le 1)

#print axioms emitSignatureRun_exec
#print axioms signatureRunScanBody_exec
#print axioms expandSignatureRuns_scan

end BaselineAudit
