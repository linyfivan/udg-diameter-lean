module

public import Section74DenseLabelRamAudit
import all Section74SignatureLabelsAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def numberDenseKeys : Stmt := .loop 0 numberDenseKey

@[expose] public def numberDenseKeysSteps (s : DenseLabelState) : List ℕ → ℕ
  | [] => 1
  | k :: ks => (if s.labels k = none then 12 else 9) + 2 +
    numberDenseKeysSteps (s.insert k) ks

public theorem numberDenseKeysSteps_le (s : DenseLabelState) (keys : List ℕ) :
    numberDenseKeysSteps s keys ≤ 14 * keys.length + 1 := by
  induction keys generalizing s with
  | nil => simp [numberDenseKeysSteps]
  | cons k ks ih =>
    have tail := ih (s.insert k)
    simp only [numberDenseKeysSteps, List.length_cons]
    split <;> omega

private theorem denseAddress_ne {w a b : ℕ} (af : a < 2 ^ w) (bf : b < 2 ^ w) (neq : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact neq (by simpa [Nat.mod_eq_of_lt af, Nat.mod_eq_of_lt bf] using congrArg BitVec.toNat eq)

public theorem numberDenseKeys_steps {w a p table capacity : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (s : DenseLabelState) (keys : List ℕ)
    (valid : s.Valid) (entries : DenseLabelWords table capacity s σ.memory)
    (inputWords : PositionWords a keys σ.memory)
    (count : σ.reg 0 = some (.word (BitVec.ofNat w keys.length)))
    (input : σ.reg 1 = some (.word (BitVec.ofNat w a)))
    (output : σ.reg 2 = some (.word (BitVec.ofNat w p)))
    (base : σ.reg 3 = some (.word (BitVec.ofNat w table))) (one : σ.reg 5 = some (.word 1))
    (next : σ.reg 6 = some (.word (BitVec.ofNat w s.next)))
    (keysFit : ∀ k ∈ keys, k < capacity) (tableFit : table + capacity ≤ 2 ^ w)
    (outFit : p + keys.length < 2 ^ w) (nextFit : s.next + keys.length < 2 ^ w)
    (beforeOut : a + keys.length ≤ p) (beforeTable : p + keys.length ≤ table) :
    let final := s.collect keys
    let labels := keys.map (fun k ↦ (final.labels k).getD 0)
    ∃ out : Store w,
      Exec tape numberDenseKeys σ cursor (numberDenseKeysSteps s keys) (.normal out cursor) ∧
      Steps (machineStep numberDenseKeys.toProgram) tape (σ.at 0) cursor (numberDenseKeysSteps s keys)
        (out.at numberDenseKeys.size) cursor ∧
      out.reg 1 = some (.word (BitVec.ofNat w (a + keys.length))) ∧
      out.reg 2 = some (.word (BitVec.ofNat w (p + keys.length))) ∧
      out.reg 6 = some (.word (BitVec.ofNat w final.next)) ∧
      DenseLabelWords table capacity final out.memory ∧
      PositionWords p labels out.memory ∧
      (∀ addr, OutsidePositions p keys.length addr → OutsidePositions table capacity addr →
        out.memory addr = σ.memory addr) := by
  induction keys generalizing a p s σ with
  | nil =>
    have exec : Exec tape numberDenseKeys σ cursor 1 (.normal σ cursor) :=
      Exec.loopExit count
    refine ⟨σ, exec, ?_, by simpa using input, by simpa using output, next,
      entries, ?_, fun _ _ _ ↦ rfl⟩
    · simpa [Reaches, numberDenseKeysSteps] using
        exec.compile_correct numberDenseKeys.toProgram 0 numberDenseKeys.contains_toProgram
    · intro j hj
      simp at hj
  | cons k ks ih =>
    have len : (k :: ks).length = ks.length + 1 := rfl
    rw [len] at outFit nextFit beforeOut beforeTable
    obtain ⟨word, tail⟩ := positionWords_cons.mp inputWords
    have kfit := keysFit k (by simp)
    obtain ⟨mid, label, step, assigned, ct, inp, ptr, tab, unit, counter, written, memory, frame⟩ :=
      numberDenseKey_exec (tape := tape) (cursor := cursor) s valid entries count input output base one
        next word kfit tableFit (by omega) (by omega) (Or.inl (by omega))
    let t := s.insert k
    have tValid : t.Valid := DenseLabelState.insert_valid valid k
    have tFit : t.next + ks.length < 2 ^ w := by
      have h : t.next ≤ s.next + 1 := s.insert_next_le k
      omega
    have tailInput : PositionWords (a + 1) ks mid.memory := by
      intro j hj
      have fit : a + 1 + j < 2 ^ w := by omega
      rw [frame _ (denseAddress_ne fit (by omega) (by omega))
        (Or.inr (denseAddress_ne fit (by omega) (by omega)))]
      exact tail j hj
    obtain ⟨out, loop, _, endIn, endOut, nextOut, finalTable, words, tailFrame⟩ :=
      ih t tValid memory tailInput ct inp ptr (tab.trans base) (unit.trans one) counter
        (fun x hx ↦ keysFit x (by simp [hx])) (by omega) tFit (by omega) (by omega)
    have countFit : ks.length + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (k :: ks).length ≠ 0 := by
      intro eq
      simpa [len, Nat.mod_eq_of_lt countFit] using congrArg BitVec.toNat eq
    have exec : Exec tape numberDenseKeys σ cursor (numberDenseKeysSteps s (k :: ks))
        (.normal out cursor) := Exec.loopNormal count nonzero step loop
    obtain ⟨_, _, retained, _⟩ := t.collect_spec ks tValid
    have stable := retained k label assigned
    have headWord : out.memory (BitVec.ofNat w p) = some (.word (BitVec.ofNat w label)) := by
      rw [tailFrame]
      · exact written
      · exact Or.inl (by simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ w)])
      · exact Or.inl (by simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ w)]; omega)
    refine ⟨out, exec, ?_, ?_, ?_, nextOut, finalTable, ?_, ?_⟩
    · simpa [Reaches] using exec.compile_correct numberDenseKeys.toProgram 0
        numberDenseKeys.contains_toProgram
    · rw [len, show a + (ks.length + 1) = a + 1 + ks.length by omega]
      exact endIn
    · rw [len, show p + (ks.length + 1) = p + 1 + ks.length by omega]
      exact endOut
    · change PositionWords p (((t.collect ks).labels k).getD 0 ::
        ks.map (fun k ↦ ((t.collect ks).labels k).getD 0)) out.memory
      rw [stable, Option.getD_some]
      exact positionWords_cons.mpr ⟨headWord, words⟩
    · intro addr outside outsideTable
      rw [len] at outside
      have notOut : addr ≠ BitVec.ofNat w p := by
        intro eq
        rw [eq] at outside
        unfold OutsidePositions at outside
        simp [Nat.mod_eq_of_lt (by omega : p < 2 ^ w)] at outside
      have notEntry : addr ≠ BitVec.ofNat w (table + k) := by
        intro eq
        rw [eq] at outsideTable
        unfold OutsidePositions at outsideTable
        simp [Nat.mod_eq_of_lt (by omega : table + k < 2 ^ w)] at outsideTable
        omega
      have tailOutside : OutsidePositions (p + 1) ks.length addr :=
        outside.imp (fun h ↦ by omega) (fun h ↦ by omega)
      exact (tailFrame addr tailOutside outsideTable).trans (frame addr notOut (Or.inr notEntry))

@[expose] public def clearDenseLabelWord : Stmt :=
  .seq (.prim (.store 1 6)) (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .sub 0 0 5)))

@[expose] public def clearDenseLabelTable : Stmt := .loop 0 clearDenseLabelWord

public theorem clearDenseLabelTable_steps {w table capacity : ℕ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (count : σ.reg 0 = some (.word (BitVec.ofNat w capacity)))
    (pointer : σ.reg 1 = some (.word (BitVec.ofNat w table)))
    (zero : σ.reg 6 = some (.word 0)) (one : σ.reg 5 = some (.word 1))
    (fit : table + capacity < 2 ^ w) :
    ∃ out : Store w,
      Exec tape clearDenseLabelTable σ cursor (5 * capacity + 1) (.normal out cursor) ∧
      Steps (machineStep clearDenseLabelTable.toProgram) tape (σ.at 0) cursor (5 * capacity + 1)
        (out.at clearDenseLabelTable.size) cursor ∧
      out.reg 1 = some (.word (BitVec.ofNat w (table + capacity))) ∧
      out.reg 5 = σ.reg 5 ∧ out.reg 6 = σ.reg 6 ∧
      DenseLabelWords table capacity DenseLabelState.empty out.memory ∧
      (∀ addr, OutsidePositions table capacity addr → out.memory addr = σ.memory addr) := by
  induction capacity generalizing table σ with
  | zero =>
    have exec : Exec tape clearDenseLabelTable σ cursor 1 (.normal σ cursor) :=
      Exec.loopExit count
    refine ⟨σ, exec, ?_, by simpa using pointer, rfl, rfl, ?_, fun _ _ ↦ rfl⟩
    · simpa [Reaches] using exec.compile_correct clearDenseLabelTable.toProgram 0
        clearDenseLabelTable.contains_toProgram
    · intro j hj
      omega
  | succ n ih =>
    let written := σ.writeCellWord (BitVec.ofNat w table) 0
    let advanced := written.writeWord 1 (BitVec.ofNat w (table + 1))
    let mid := advanced.writeWord 0 (BitVec.ofNat w n)
    have write : Exec tape (.prim (.store 1 6)) σ cursor 1 (.normal written cursor) :=
      Exec.storeWord 1 6 pointer zero
    have advance : Exec tape (.prim (.wordBinary .add 1 1 5)) written cursor 1 (.normal advanced cursor) :=
      Exec.wordBinary .add 1 1 5 pointer one (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
    have dec : Exec tape (.prim (.wordBinary .sub 0 0 5)) advanced cursor 1 (.normal mid cursor) :=
      Exec.wordBinary .sub 0 0 5 (a := BitVec.ofNat w (n + 1)) (b := BitVec.ofNat w 1)
        (by simpa [advanced, written, Store.writeWord, Store.writeCellWord] using count)
        (by simpa [advanced, written, Store.writeWord, Store.writeCellWord] using one) (by
          simp only [evalWordBinary, Option.some.injEq, Value.word.injEq]
          simpa using BitVec.ofNat_sub_ofNat_of_le (n + 1) 1 (by omega) (by omega))
    have step : Exec tape clearDenseLabelWord σ cursor 3 (.normal mid cursor) :=
      Exec.seqNormal write (Exec.seqNormal advance dec)
    have keep5 : mid.reg 5 = σ.reg 5 := by
      simp [mid, advanced, written, Store.writeWord, Store.writeCellWord]
    have keep6 : mid.reg 6 = σ.reg 6 := by
      simp [mid, advanced, written, Store.writeWord, Store.writeCellWord]
    obtain ⟨out, loop, _, finish, r5, r6, words, frame⟩ :=
      ih (table := table + 1) (σ := mid) (by simp [mid])
        (by simp [mid, advanced, Store.writeWord])
        (keep6.trans zero) (keep5.trans one) (by omega)
    have nfit : n + 1 < 2 ^ w := by omega
    have nonzero : BitVec.ofNat w (n + 1) ≠ 0 := by
      intro eq
      simpa [Nat.mod_eq_of_lt nfit] using congrArg BitVec.toNat eq
    have exec : Exec tape clearDenseLabelTable σ cursor (5 * (n + 1) + 1) (.normal out cursor) := by
      rw [show 5 * (n + 1) + 1 = 3 + 2 + (5 * n + 1) by omega]
      exact Exec.loopNormal count nonzero step loop
    refine ⟨out, exec, ?_, ?_, r5.trans keep5, r6.trans keep6, ?_, ?_⟩
    · simpa [Reaches] using exec.compile_correct clearDenseLabelTable.toProgram 0
        clearDenseLabelTable.contains_toProgram
    · rw [show table + (n + 1) = table + 1 + n by omega]
      exact finish
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, frame]
        · simp [mid, advanced, written, Store.writeCellWord, denseLabelWord, DenseLabelState.empty]
        · exact Or.inl (by simp [Nat.mod_eq_of_lt (by omega : table < 2 ^ w)])
      | succ j =>
        rw [show table + (j + 1) = table + 1 + j by omega]
        exact words j (by omega)
    · intro addr outside
      have nextOutside : OutsidePositions (table + 1) n addr := outside.imp
        (fun h ↦ by omega) (fun h ↦ by omega)
      have different : addr ≠ BitVec.ofNat w table := by
        intro eq
        rw [eq] at outside
        unfold OutsidePositions at outside
        simp [Nat.mod_eq_of_lt (by omega : table < 2 ^ w)] at outside
      rw [frame addr nextOutside]
      simp [mid, advanced, written, Store.writeCellWord, different]

#print axioms numberDenseKeys_steps
#print axioms clearDenseLabelTable_steps

end BaselineAudit
