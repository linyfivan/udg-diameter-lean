module

public import IntervalRadixAudit

namespace BaselineAudit

open UDG.Ram

@[expose] public def PositionWords {w : ℕ} (base : ℕ) (xs : List ℕ)
    (memory : BitVec w → Option (Value w)) : Prop :=
  ∀ j (hj : j < xs.length), memory (BitVec.ofNat w (base + j)) =
    some (.word (BitVec.ofNat w xs[j]))

public theorem positionWords_cons {w base x : ℕ} {xs : List ℕ}
    {mem : BitVec w → Option (Value w)} :
    PositionWords base (x :: xs) mem ↔
      mem (BitVec.ofNat w base) = some (.word (BitVec.ofNat w x)) ∧
        PositionWords (base + 1) xs mem := by
  constructor
  · intro h
    constructor
    · exact h 0 (by simp)
    · intro j hj
      have entry := h (j + 1) (by simpa using hj)
      change mem (BitVec.ofNat w (base + (j + 1))) =
        some (.word (BitVec.ofNat w xs[j])) at entry
      rwa [show base + 1 + j = base + (j + 1) by omega]
  · rintro ⟨head, tail⟩ (j | j) hj
    · simpa using head
    · simpa [Nat.add_assoc, Nat.add_comm 1 j] using tail j (by simpa using hj)

public theorem positionWords_append {w base : ℕ} {xs ys : List ℕ}
    {mem : BitVec w → Option (Value w)}
    (left : PositionWords base xs mem) (right : PositionWords (base + xs.length) ys mem) :
    PositionWords base (xs ++ ys) mem := by
  induction xs generalizing base with
  | nil => simpa using right
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := positionWords_cons.mp left
    apply positionWords_cons.mpr
    refine ⟨head, ih tail ?_⟩
    simpa only [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm base 1 xs.length] using right

private theorem positionWords_frame {w base : ℕ} {xs : List ℕ}
    {mem updated : BitVec w → Option (Value w)} (h : PositionWords base xs mem)
    (frame : ∀ j < xs.length, updated (BitVec.ofNat w (base + j)) =
      mem (BitVec.ofNat w (base + j))) : PositionWords base xs updated := by
  intro j hj
  exact (frame j hj).trans (h j hj)

private theorem scatterWord_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (ne : a ≠ b) : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact ne (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

@[expose] public def zeroPositions (i : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun x ↦ decide (radixDigit i x = 0))

@[expose] public def onePositions (i : ℕ) (xs : List ℕ) : List ℕ :=
  xs.filter (fun x ↦ !decide (radixDigit i x = 0))

public theorem radixPass_eq_append (i : ℕ) (xs : List ℕ) :
    radixPass i xs = zeroPositions i xs ++ onePositions i xs := rfl

@[expose] public def radixScatterProgram : Stmt := .loop 0 radixScatterBody

@[expose] public def OutsidePositions {w : ℕ} (base count : ℕ) (addr : BitVec w) : Prop :=
  addr.toNat < base ∨ base + count ≤ addr.toNat

public theorem radixScatterProgram_exec {w i input output : ℕ}
    {xs : List ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : ∀ x ∈ xs, x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w xs.length)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (lowReg : σ.reg 2 = some (.word (BitVec.ofNat w output)))
    (highReg : σ.reg 3 = some (.word (BitVec.ofNat w (output + (zeroPositions i xs).length))))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i))) (maskReg : σ.reg 5 = some (.word 1))
    (inputFit : input + xs.length < 2 ^ w) (outputFit : output + xs.length < 2 ^ w)
    (disjoint : input + xs.length ≤ output ∨ output + xs.length ≤ input)
    (entries : PositionWords input xs σ.memory) :
    ∃ out : Store w,
      Exec tape radixScatterProgram σ cursor
        (10 * xs.length + (zeroPositions i xs).length + 1) (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (input + xs.length))) ∧
      out.reg 3 = some (.word (BitVec.ofNat w (output + xs.length))) ∧
      out.reg 4 = σ.reg 4 ∧ out.reg 5 = σ.reg 5 ∧
      PositionWords output (radixPass i xs) out.memory ∧
      (∀ addr, OutsidePositions output xs.length addr → out.memory addr = σ.memory addr) := by

  suffices scatter : ∀ (ys : List ℕ) (a b c : ℕ) (s : Store w),
      (∀ x ∈ ys, x < 2 ^ w) →
      s.reg 0 = some (.word (BitVec.ofNat w ys.length)) →
      s.reg 1 = some (.word (BitVec.ofNat w a)) → s.reg 2 = some (.word (BitVec.ofNat w b)) →
      s.reg 3 = some (.word (BitVec.ofNat w c)) →
      s.reg 4 = some (.word (BitVec.ofNat w i)) → s.reg 5 = some (.word 1) →
      a + ys.length < 2 ^ w → b + (zeroPositions i ys).length ≤ c →
      c + (onePositions i ys).length < 2 ^ w →
      (a + ys.length ≤ b ∨ c + (onePositions i ys).length ≤ a) → PositionWords a ys s.memory →
      ∃ t : Store w,
        Exec tape radixScatterProgram s cursor
          (10 * ys.length + (zeroPositions i ys).length + 1) (.normal t cursor) ∧
        t.reg 1 = some (.word (BitVec.ofNat w (a + ys.length))) ∧
        t.reg 3 = some (.word (BitVec.ofNat w (c + (onePositions i ys).length))) ∧
        t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 ∧
        PositionWords b (zeroPositions i ys) t.memory ∧ PositionWords c (onePositions i ys) t.memory ∧
        (∀ addr, OutsidePositions b (zeroPositions i ys).length addr →
          OutsidePositions c (onePositions i ys).length addr → t.memory addr = s.memory addr) by
    have lengthEq : (zeroPositions i xs).length + (onePositions i xs).length = xs.length := by
      simpa only [radixPass_eq_append, List.length_append] using (radixPass_perm i xs).length_eq
    obtain ⟨out, run, ri, ro, rd, rm, low, high, frame⟩ := scatter xs input output
      (output + (zeroPositions i xs).length) σ fits countReg inputReg lowReg highReg shiftReg maskReg
      inputFit le_rfl (by omega) (by omega) entries
    refine ⟨out, run, ri, ?_, rd, rm, ?_, ?_⟩
    · have addrEq : output + (zeroPositions i xs).length + (onePositions i xs).length =
          output + xs.length := by omega
      simpa only [addrEq] using ro
    · rw [radixPass_eq_append]
      exact positionWords_append low high
    · intro addr outside
      unfold OutsidePositions at *
      exact frame addr (by omega) (by omega)
  intro ys
  induction ys with
  | nil =>
    intro a b c s fits count ar _ cr _ _ _ _ _ _ _
    exact ⟨s, Exec.loopExit count, ar, cr, rfl, rfl, fun j hj => (Nat.not_lt_zero j hj).elim,
      fun j hj => (Nat.not_lt_zero j hj).elim, fun _ _ _ ↦ rfl⟩
  | cons x ys ih =>
    intro a b c s fits count source low high digit mask fitA lowLe fitC separate entries
    obtain ⟨first, tail⟩ := positionWords_cons.mp entries
    obtain ⟨mid, body, nextCount, nextSource, nextLow, nextHigh, nextDigit, nextMask, written⟩ :=
      radixScatterBody_exec (tape := tape) (cursor := cursor)
        shift (fits x (by simp)) count source low high digit mask first
    have nonzero : BitVec.ofNat w (ys.length + 1) ≠ 0 :=
      scatterWord_ne (b := 0) (by simp at fitA; omega) (Nat.two_pow_pos _) (by omega)
    have tailFits : ∀ y ∈ ys, y < 2 ^ w := fun y hy ↦ fits y (List.mem_cons_of_mem _ hy)
    have sumA : a + (x :: ys).length = a + 1 + ys.length := by simp; omega
    rw [sumA] at fitA separate
    by_cases zero : radixDigit i x = 0
    · simp only [zero, ite_true] at body nextLow nextHigh written
      have loList : zeroPositions i (x :: ys) = x :: zeroPositions i ys := by simp [zeroPositions, zero]
      have hiList : onePositions i (x :: ys) = onePositions i ys := by simp [onePositions, zero]
      rw [loList] at lowLe
      rw [hiList] at fitC separate
      simp only [List.length_cons] at lowLe
      have bFit : b < 2 ^ w := by omega
      have bNat : (BitVec.ofNat w b).toNat = b := by simp [Nat.mod_eq_of_lt bFit]
      have unchanged (addr : BitVec w) (hne : addr ≠ BitVec.ofNat w b) :
          mid.memory addr = s.memory addr := by simp [written, Store.writeCellWord, hne]
      have nextEntries : PositionWords (a + 1) ys mid.memory :=
        positionWords_frame tail fun j hj ↦ unchanged _
          (scatterWord_ne (by omega) bFit (by omega))
      obtain ⟨out, rest, ri, ro, rd, rm, lows, highs, frame⟩ := ih (a + 1) (b + 1) c mid tailFits nextCount nextSource
        nextLow nextHigh (nextDigit.trans digit) (nextMask.trans mask) fitA (by omega) fitC
        (by omega) nextEntries
      refine ⟨out, ?_, sumA.symm ▸ ri, ?_, rd.trans nextDigit, rm.trans nextMask, ?_, ?_, ?_⟩
      · rw [loList, List.length_cons, List.length_cons]
        have cost : 10 * (ys.length + 1) + ((zeroPositions i ys).length + 1) + 1 =
            9 + 2 + (10 * ys.length + (zeroPositions i ys).length + 1) := by omega
        rw [cost]
        exact Exec.loopNormal count nonzero body rest
      · rwa [hiList]
      · rw [loList, positionWords_cons]
        refine ⟨?_, lows⟩
        rw [frame _ (Or.inl (by rw [bNat]; omega)) (Or.inl (by rw [bNat]; omega)), written]
        simp [Store.writeCellWord]
      · rwa [hiList]
      · intro addr outsideLow outsideHigh
        rw [loList] at outsideLow
        rw [hiList] at outsideHigh
        unfold OutsidePositions at outsideLow outsideHigh
        have ne : addr ≠ BitVec.ofNat w b := by intro eq; rw [eq, bNat] at outsideLow; simp at outsideLow
        exact (frame addr (by unfold OutsidePositions; simp at outsideLow; omega) outsideHigh).trans
          (unchanged _ ne)
    · simp only [zero, ite_false] at body nextLow nextHigh written
      have loList : zeroPositions i (x :: ys) = zeroPositions i ys := by simp [zeroPositions, zero]
      have hiList : onePositions i (x :: ys) = x :: onePositions i ys := by simp [onePositions, zero]
      rw [loList] at lowLe
      rw [hiList] at fitC separate
      simp only [List.length_cons] at fitC separate
      have cFit : c < 2 ^ w := by omega
      have cNat : (BitVec.ofNat w c).toNat = c := by simp [Nat.mod_eq_of_lt cFit]
      have unchanged (addr : BitVec w) (hne : addr ≠ BitVec.ofNat w c) :
          mid.memory addr = s.memory addr := by simp [written, Store.writeCellWord, hne]
      have nextEntries : PositionWords (a + 1) ys mid.memory :=
        positionWords_frame tail fun j hj ↦ unchanged _
          (scatterWord_ne (by omega) cFit (by omega))
      obtain ⟨out, rest, ri, ro, rd, rm, lows, highs, frame⟩ := ih (a + 1) b (c + 1) mid tailFits nextCount nextSource
        nextLow nextHigh (nextDigit.trans digit) (nextMask.trans mask) fitA (by omega) (by omega)
        (by omega) nextEntries
      refine ⟨out, ?_, sumA.symm ▸ ri, ?_, rd.trans nextDigit, rm.trans nextMask, ?_, ?_, ?_⟩
      · rw [loList, List.length_cons]
        have cost : 10 * (ys.length + 1) + (zeroPositions i ys).length + 1 =
            8 + 2 + (10 * ys.length + (zeroPositions i ys).length + 1) := by omega
        rw [cost]
        exact Exec.loopNormal count nonzero body rest
      · simpa only [hiList, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm c 1] using ro
      · rwa [loList]
      · rw [hiList, positionWords_cons]
        refine ⟨?_, highs⟩
        rw [frame _ (Or.inr (by rw [cNat]; omega)) (Or.inl (by rw [cNat]; omega)), written]
        simp [Store.writeCellWord]
      · intro addr outsideLow outsideHigh
        rw [loList] at outsideLow
        rw [hiList] at outsideHigh
        unfold OutsidePositions at outsideLow outsideHigh
        have ne : addr ≠ BitVec.ofNat w c := by intro eq; rw [eq, cNat] at outsideHigh; simp at outsideHigh
        exact (frame addr outsideLow (by unfold OutsidePositions; simp at outsideHigh; omega)).trans
          (unchanged _ ne)

public theorem radixScatterProgram_steps {w i input output : ℕ}
    {xs : List ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (shift : i < w) (fits : ∀ x ∈ xs, x < 2 ^ w)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w xs.length)))
    (inputReg : σ.reg 1 = some (.word (BitVec.ofNat w input)))
    (lowReg : σ.reg 2 = some (.word (BitVec.ofNat w output)))
    (highReg : σ.reg 3 = some (.word (BitVec.ofNat w (output + (zeroPositions i xs).length))))
    (shiftReg : σ.reg 4 = some (.word (BitVec.ofNat w i))) (maskReg : σ.reg 5 = some (.word 1))
    (inputFit : input + xs.length < 2 ^ w) (outputFit : output + xs.length < 2 ^ w)
    (disjoint : input + xs.length ≤ output ∨ output + xs.length ≤ input)
    (entries : PositionWords input xs σ.memory) :
    ∃ out : Store w,
      Steps (machineStep radixScatterProgram.toProgram) tape (σ.at 0) cursor
        (10 * xs.length + (zeroPositions i xs).length + 1) (out.at radixScatterProgram.size) cursor ∧
      PositionWords output (radixPass i xs) out.memory ∧
      (∀ addr, OutsidePositions output xs.length addr → out.memory addr = σ.memory addr) := by
  obtain ⟨out, run, _, _, _, _, values, frame⟩ := radixScatterProgram_exec shift fits countReg inputReg lowReg
    highReg shiftReg maskReg inputFit outputFit disjoint entries
  refine ⟨out, ?_, values, frame⟩
  simpa [Reaches] using run.compile_correct radixScatterProgram.toProgram 0
    radixScatterProgram.contains_toProgram

#print axioms radixScatterProgram_exec
#print axioms radixScatterProgram_steps

end BaselineAudit
