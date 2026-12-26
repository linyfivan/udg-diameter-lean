module

public import ArcFieldEmitRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure LowerArcSpanCentersMemory {w : ℕ} (base : ℕ) (a b c e : ℝ)
    (memory : BitVec w → Option (Value w)) : Prop where
  capacity : base + 3 < 2 ^ w
  leftX : memory (BitVec.ofNat w base) = some (.real a)
  leftY : memory (BitVec.ofNat w (base + 1)) = some (.real b)
  rightX : memory (BitVec.ofNat w (base + 2)) = some (.real c)
  rightY : memory (BitVec.ofNat w (base + 3)) = some (.real e)

@[expose] public def saveLowerArcSpanCenters (base : ℕ) : Stmt :=
  .seq (.seq (.prim (.wordConst 6 base)) (.prim (.store 6 1)))
    (.seq (.seq (.prim (.wordConst 6 (base + 1))) (.prim (.store 6 2)))
      (.seq (.seq (.prim (.wordConst 6 (base + 2))) (.prim (.store 6 3)))
        (.seq (.prim (.wordConst 6 (base + 3))) (.prim (.store 6 4)))))

private theorem saveLowerArcSpanReal_exec {w slot : ℕ} {value : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (src : Register) (live : src ≠ 6) (fits : slot < 2 ^ w)
    (source : σ.reg src = some (.real value)) :
    ∃ out, Exec tape (.seq (.prim (.wordConst 6 slot)) (.prim (.store 6 src)))
        σ cursor 2 (.normal out cursor) ∧
      out.memory = (fun address ↦ if address = BitVec.ofNat w slot
        then some (.real value) else σ.memory address) ∧
      ∀ r : Register, r ≠ 6 → out.reg r = σ.reg r := by
  let addressed := σ.writeWord 6 (BitVec.ofNat w slot)
  let out := addressed.writeRealCell (BitVec.ofNat w slot) value
  have address : Exec tape (.prim (.wordConst 6 slot)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordConst 6 fits
  have write : Exec tape (.prim (.store 6 src)) addressed cursor 1 (.normal out cursor) :=
    Exec.storeRealValue 6 src (pointer := BitVec.ofNat w slot) (by simp [addressed])
      (by simpa [addressed, Store.writeWord, live] using source)
  refine ⟨out, Exec.seqNormal address write, rfl, ?_⟩
  intro r other
  simp [out, addressed, Store.writeRealCell, Store.writeWord, other]

public theorem saveLowerArcSpanCenters_steps {w base : ℕ} {a b c e : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fits : base + 3 < 2 ^ w)
    (leftX : σ.reg 1 = some (.real a)) (leftY : σ.reg 2 = some (.real b))
    (rightX : σ.reg 3 = some (.real c)) (rightY : σ.reg 4 = some (.real e)) :
    ∃ out, Exec tape (saveLowerArcSpanCenters base) σ cursor 8 (.normal out cursor) ∧
      Steps (machineStep (saveLowerArcSpanCenters base).toProgram) tape (σ.at 0) cursor 8
        (out.at (saveLowerArcSpanCenters base).size) cursor ∧
      LowerArcSpanCentersMemory base a b c e out.memory ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (base + 3) then some (.real e)
        else if address = BitVec.ofNat w (base + 2) then some (.real c)
        else if address = BitVec.ofNat w (base + 1) then some (.real b)
        else if address = BitVec.ofNat w base then some (.real a)
        else σ.memory address) ∧
      (∀ address : ℕ, address < 2 ^ w → address ∉ Ico base (base + 4) →
        out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address)) ∧
      ∀ r : Register, r ≠ 6 → out.reg r = σ.reg r := by
  obtain ⟨s₁, saveA, memoryA, regsA⟩ :=
    saveLowerArcSpanReal_exec (tape := tape) (cursor := cursor) (slot := base) 1 (by decide)
      (by omega) leftX
  obtain ⟨s₂, saveB, memoryB, regsB⟩ :=
    saveLowerArcSpanReal_exec (tape := tape) (cursor := cursor) (slot := base + 1) 2 (by decide)
      (by omega) ((regsA 2 (by decide)).trans leftY)
  obtain ⟨s₃, saveC, memoryC, regsC⟩ :=
    saveLowerArcSpanReal_exec (tape := tape) (cursor := cursor) (slot := base + 2) 3 (by decide)
      (by omega) ((regsB 3 (by decide)).trans ((regsA 3 (by decide)).trans rightX))
  obtain ⟨out, saveE, memoryE, regsE⟩ :=
    saveLowerArcSpanReal_exec (tape := tape) (cursor := cursor) (slot := base + 3) 4 (by decide)
      fits ((regsC 4 (by decide)).trans ((regsB 4 (by decide)).trans ((regsA 4 (by decide)).trans rightY)))
  have run : Exec tape (saveLowerArcSpanCenters base) σ cursor 8 (.normal out cursor) :=
    Exec.seqNormal saveA (Exec.seqNormal saveB (Exec.seqNormal saveC saveE))
  have written : out.memory = (fun address ↦
      if address = BitVec.ofNat w (base + 3) then some (.real e)
      else if address = BitVec.ofNat w (base + 2) then some (.real c)
      else if address = BitVec.ofNat w (base + 1) then some (.real b)
      else if address = BitVec.ofNat w base then some (.real a)
      else σ.memory address) := by
    simp [memoryE, memoryC, memoryB, memoryA]
  have noAlias {u v : ℕ} (uf : u < 2 ^ w) (vf : v < 2 ^ w) (different : u ≠ v) :
      BitVec.ofNat w u ≠ BitVec.ofNat w v := by
    intro eq
    apply different
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt uf, Nat.mod_eq_of_lt vf] using congrArg BitVec.toNat eq
  have firstSecond := noAlias (u := base) (v := base + 1) (by omega) (by omega) (by omega)
  have firstThird := noAlias (u := base) (v := base + 2) (by omega) (by omega) (by omega)
  have firstFourth := noAlias (u := base) (v := base + 3) (by omega) fits (by omega)
  have secondThird := noAlias (u := base + 1) (v := base + 2) (by omega) (by omega) (by omega)
  have secondFourth := noAlias (u := base + 1) (v := base + 3) (by omega) fits (by omega)
  have thirdFourth := noAlias (u := base + 2) (v := base + 3) (by omega) fits (by omega)
  refine ⟨out, run, ?_, ⟨fits, ?_, ?_, ?_, ?_⟩, written, ?_, ?_⟩
  · simpa [Reaches] using run.compile_correct (saveLowerArcSpanCenters base).toProgram 0
      (saveLowerArcSpanCenters base).contains_toProgram
  · simp [written, firstSecond, firstThird, firstFourth]
  · simp [written, secondThird, secondFourth]
  · simp [written, thirdFourth]
  · simp [written]
  · intro address width clean
    have outside {offset : ℕ} (small : offset < 4) : address ≠ base + offset := by
      intro eq
      apply clean
      rw [eq]
      exact ⟨by omega, by omega⟩
    have neBase := noAlias (v := base) width (by omega) (by simpa using outside (offset := 0) (by decide))
    have neOne := noAlias (v := base + 1) width (by omega) (outside (by decide))
    have neTwo := noAlias (v := base + 2) width (by omega) (outside (by decide))
    have neThree := noAlias (v := base + 3) width fits (outside (by decide))
    simp [written, neBase, neOne, neTwo, neThree]
  · intro r other
    exact (regsE r other).trans ((regsC r other).trans ((regsB r other).trans (regsA r other)))

#print axioms saveLowerArcSpanCenters_steps

end BaselineAudit
