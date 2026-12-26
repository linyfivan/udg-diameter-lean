module

public import RealCutProbeRamAudit
import all RealRam

namespace UDG.Ram

@[expose] public def Store.writeRealCell {w : ℕ} (σ : Store w) (address : BitVec w) (value : ℝ) : Store w :=
  {σ with memory := fun i ↦ if i = address then some (.real value) else σ.memory i}

public theorem Exec.storeRealValue {w : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (address src : Register) {pointer : BitVec w} {value : ℝ}
    (addressReg : σ.reg address = some (.word pointer)) (srcReg : σ.reg src = some (.real value)) :
    Exec tape (.prim (.store address src)) σ cursor 1
      (.normal (σ.writeRealCell pointer value) cursor) := by
  refine Exec.prim (by trivial) ?_
  simp [machineStep, Store.at, Store.writeRealCell, addressReg, srcReg]

end UDG.Ram

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def emitArcFieldSegment : Stmt :=
  .seq (.prim (.store 0 2))
    (.seq (.prim (.store 1 3))
      (.seq (.prim (.wordBinary .add 1 1 5))
        (.seq (.prim (.store 1 4))
          (.seq (.prim (.wordBinary .add 1 1 5)) (.prim (.wordBinary .add 0 0 5))))))

public theorem emitArcFieldSegment_steps {w endpoint center : ℕ} {stop a b : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (endReg : σ.reg 0 = some (.word (BitVec.ofNat w endpoint)))
    (centerReg : σ.reg 1 = some (.word (BitVec.ofNat w center)))
    (stopReg : σ.reg 2 = some (.real stop)) (abscissa : σ.reg 3 = some (.real a))
    (ordinate : σ.reg 4 = some (.real b)) (one : σ.reg 5 = some (.word 1))
    (endpointFits : endpoint + 1 < 2 ^ w) (centerFits : center + 2 < 2 ^ w) :
    ∃ out : Store w,
      Exec tape emitArcFieldSegment σ cursor 6 (.normal out cursor) ∧
      Steps (machineStep emitArcFieldSegment.toProgram) tape (σ.at 0) cursor 6
        (out.at emitArcFieldSegment.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + 1))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 2))) ∧
      (BitVec.ofNat w (endpoint + 1)).toNat = endpoint + 1 ∧
      (BitVec.ofNat w (center + 2)).toNat = center + 2 ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (center + 1) then some (.real b)
        else if address = BitVec.ofNat w center then some (.real a)
        else if address = BitVec.ofNat w endpoint then some (.real stop)
        else σ.memory address) ∧
      ∀ r : Register, r ≠ 0 → r ≠ 1 → out.reg r = σ.reg r := by
  let s₁ := σ.writeRealCell (BitVec.ofNat w endpoint) stop
  let s₂ := s₁.writeRealCell (BitVec.ofNat w center) a
  let s₃ := s₂.writeWord 1 (BitVec.ofNat w (center + 1))
  let s₄ := s₃.writeRealCell (BitVec.ofNat w (center + 1)) b
  let s₅ := s₄.writeWord 1 (BitVec.ofNat w (center + 2))
  let out := s₅.writeWord 0 (BitVec.ofNat w (endpoint + 1))
  have putStop : Exec tape (.prim (.store 0 2)) σ cursor 1 (.normal s₁ cursor) :=
    Exec.storeRealValue 0 2 endReg stopReg
  have putX : Exec tape (.prim (.store 1 3)) s₁ cursor 1 (.normal s₂ cursor) :=
    Exec.storeRealValue 1 3 (by simpa [s₁, Store.writeRealCell] using centerReg)
      (by simpa [s₁, Store.writeRealCell] using abscissa)
  have firstInc : Exec tape (.prim (.wordBinary .add 1 1 5)) s₂ cursor 1 (.normal s₃ cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w center) (b := BitVec.ofNat w 1)
      (by simpa [s₂, s₁, Store.writeRealCell] using centerReg)
      (by simpa [s₂, s₁, Store.writeRealCell] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have putY : Exec tape (.prim (.store 1 4)) s₃ cursor 1 (.normal s₄ cursor) :=
    Exec.storeRealValue 1 4 (pointer := BitVec.ofNat w (center + 1)) (by simp [s₃])
      (by simpa [s₃, s₂, s₁, Store.writeWord, Store.writeRealCell] using ordinate)
  have secondInc : Exec tape (.prim (.wordBinary .add 1 1 5)) s₄ cursor 1 (.normal s₅ cursor) :=
    Exec.wordBinary .add 1 1 5 (a := BitVec.ofNat w (center + 1)) (b := BitVec.ofNat w 1)
      (by simp [s₄, s₃, Store.writeRealCell])
      (by simpa [s₄, s₃, s₂, s₁, Store.writeWord, Store.writeRealCell] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have endInc : Exec tape (.prim (.wordBinary .add 0 0 5)) s₅ cursor 1 (.normal out cursor) :=
    Exec.wordBinary .add 0 0 5 (a := BitVec.ofNat w endpoint) (b := BitVec.ofNat w 1)
      (by simpa [s₅, s₄, s₃, s₂, s₁, Store.writeWord, Store.writeRealCell] using endReg)
      (by simpa [s₅, s₄, s₃, s₂, s₁, Store.writeWord, Store.writeRealCell] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have run : Exec tape emitArcFieldSegment σ cursor 6 (.normal out cursor) :=
    Exec.seqNormal putStop (Exec.seqNormal putX (Exec.seqNormal firstInc
      (Exec.seqNormal putY (Exec.seqNormal secondInc endInc))))
  refine ⟨out, run, ?_, by simp [out], by simp [out, s₅, Store.writeWord], ?_, ?_, rfl, ?_⟩
  · simpa [Reaches] using run.compile_correct emitArcFieldSegment.toProgram 0 emitArcFieldSegment.contains_toProgram
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt endpointFits)
  · exact (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt centerFits)
  · intro r notEnd notCenter
    simp [out, s₅, s₄, s₃, s₂, s₁, Store.writeWord, Store.writeRealCell, notEnd, notCenter]

public theorem emitArcFieldSegment_append_steps {w endBase centerBase n capacity : ℕ}
    {cut : ℕ → ℝ} {oldX oldY : Fin n → ℝ} {stop a b : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (ends : RealCutMemory cut endBase n σ.memory)
    (centers : RedCenterMemory centerBase oldX oldY σ.memory)
    (room : n < capacity) (endpointFits : endBase + capacity < 2 ^ w)
    (centerFits : centerBase + 2 * capacity < 2 ^ w)
    (disjoint : Disjoint (Ico endBase (endBase + capacity))
      (Ico centerBase (centerBase + 2 * capacity)))
    (endReg : σ.reg 0 = some (.word (BitVec.ofNat w (endBase + n))))
    (centerReg : σ.reg 1 = some (.word (BitVec.ofNat w (centerBase + 2 * n))))
    (stopReg : σ.reg 2 = some (.real stop)) (abscissa : σ.reg 3 = some (.real a))
    (ordinate : σ.reg 4 = some (.real b)) (one : σ.reg 5 = some (.word 1)) :
    ∃ out : Store w,
      Exec tape emitArcFieldSegment σ cursor 6 (.normal out cursor) ∧
      Steps (machineStep emitArcFieldSegment.toProgram) tape (σ.at 0) cursor 6
        (out.at emitArcFieldSegment.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endBase + (n + 1)))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (centerBase + 2 * (n + 1)))) ∧
      RealCutMemory (fun i ↦ if i < n then cut i else stop) endBase (n + 1) out.memory ∧
      RedCenterMemory (n := n + 1) centerBase (Fin.lastCases a oldX) (Fin.lastCases b oldY) out.memory ∧
      (∀ address : BitVec w,
        address ≠ BitVec.ofNat w (endBase + n) →
        address ≠ BitVec.ofNat w (centerBase + 2 * n) →
        address ≠ BitVec.ofNat w (centerBase + 2 * n + 1) → out.memory address = σ.memory address) ∧
      ∀ r : Register, r ≠ 0 → r ≠ 1 → out.reg r = σ.reg r := by
  obtain ⟨out, run, steps, nextEnd, nextCenter, _, _, written, regs⟩ :=
    emitArcFieldSegment_steps (tape := tape) (cursor := cursor)
      endReg centerReg stopReg abscissa ordinate one (by omega) (by omega)
  have noAlias {u v : ℕ} (uf : u < 2 ^ w) (vf : v < 2 ^ w) (different : u ≠ v) :
      BitVec.ofNat w u ≠ BitVec.ofNat w v := by
    intro eq
    apply different
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt uf, Nat.mod_eq_of_lt vf] using congrArg BitVec.toNat eq
  have separated {u v : ℕ} (uEnd : u ∈ Ico endBase (endBase + capacity))
      (vCenter : v ∈ Ico centerBase (centerBase + 2 * capacity)) : u ≠ v := by
    rintro rfl
    exact Set.disjoint_left.mp disjoint uEnd vCenter
  have newEndFit : endBase + n < 2 ^ w := by omega
  have newXFit : centerBase + 2 * n < 2 ^ w := by omega
  have newYFit : centerBase + 2 * n + 1 < 2 ^ w := by omega
  have endX := noAlias newEndFit newXFit (separated ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have endY := noAlias newEndFit newYFit (separated ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  have xy := noAlias newXFit newYFit (by omega)
  have preserve (address : BitVec w) (neEnd : address ≠ BitVec.ofNat w (endBase + n))
      (neX : address ≠ BitVec.ofNat w (centerBase + 2 * n))
      (neY : address ≠ BitVec.ofNat w (centerBase + 2 * n + 1)) : out.memory address = σ.memory address := by
    simp [written, neEnd, neX, neY]
  have oldEndpoint (i : ℕ) (previous : i < n) :
      out.memory (BitVec.ofNat w (endBase + i)) = σ.memory (BitVec.ofNat w (endBase + i)) := by
    have fits : endBase + i < 2 ^ w := by omega
    have inside : endBase + i ∈ Ico endBase (endBase + capacity) := ⟨by omega, by omega⟩
    exact preserve _ (noAlias fits newEndFit (by omega))
      (noAlias fits newXFit (separated inside ⟨by omega, by omega⟩))
      (noAlias fits newYFit (separated inside ⟨by omega, by omega⟩))
  have oldCenter (j : ℕ) (previous : j < 2 * n) :
      out.memory (BitVec.ofNat w (centerBase + j)) = σ.memory (BitVec.ofNat w (centerBase + j)) := by
    have fits : centerBase + j < 2 ^ w := by omega
    have inside : centerBase + j ∈ Ico centerBase (centerBase + 2 * capacity) := ⟨by omega, by omega⟩
    exact preserve _ (noAlias fits newEndFit (separated ⟨by omega, by omega⟩ inside).symm)
      (noAlias fits newXFit (by omega)) (noAlias fits newYFit (by omega))
  refine ⟨out, run, steps, by simpa [Nat.add_assoc] using nextEnd,
    by simpa [Nat.mul_add, Nat.add_assoc] using nextCenter, ⟨by omega, ?_⟩,
    ⟨by omega, ?_, ?_⟩, preserve, regs⟩
  · intro i inPrefix
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ inPrefix) with previous | rfl
    · rw [oldEndpoint i previous, ite_eq_left previous]
      exact ends.cells i previous
    · simp [written, endY, endX]
  · intro i
    induction i using Fin.lastCases with
    | last => simp [written, xy]
    | cast j =>
      have older := j.isLt
      simpa using (oldCenter (2 * j.val) (by omega)).trans (centers.xCells j)
  · intro i
    induction i using Fin.lastCases with
    | last => simp [written]
    | cast j =>
      have older := j.isLt
      have preserved := oldCenter (2 * j.val + 1) (by omega)
      rw [← Nat.add_assoc] at preserved
      simpa using preserved.trans (centers.yCells j)

#print axioms Exec.storeRealValue
#print axioms emitArcFieldSegment_steps
#print axioms emitArcFieldSegment_append_steps

end BaselineAudit
