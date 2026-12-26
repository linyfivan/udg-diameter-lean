module

public import LowerArcSpanMidpointRamAudit
public import ArcFieldEmitRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def loadLowerArcMidpointReal (dst : Register) (slot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 4 slot)) (.prim (.load .real dst 4))

private theorem loadLowerArcMidpointReal_exec {w slot : ℕ} {value : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (dst : Register) (fits : slot < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w slot) = some (.real value)) :
    ∃ out, Exec tape (loadLowerArcMidpointReal dst slot) σ cursor 2 (.normal out cursor) ∧
      out.reg dst = some (.real value) ∧ out.memory = σ.memory ∧
      ∀ r : Register, r ≠ dst → r ≠ 4 → out.reg r = σ.reg r := by
  let addressed := σ.writeWord 4 (BitVec.ofNat w slot)
  let out := addressed.writeRegisterValue dst (.real value)
  have address : Exec tape (.prim (.wordConst 4 slot)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordConst 4 fits
  have load : Exec tape (.prim (.load .real dst 4)) addressed cursor 1 (.normal out cursor) :=
    Exec.loadRealValue dst 4 (addr := BitVec.ofNat w slot) (by simp [addressed]) cell
  refine ⟨out, Exec.seqNormal address load, by simp [out], rfl, ?_⟩
  intro r notDestination notScratch
  simp [out, addressed, Store.writeRegisterValue, Store.writeWord, notDestination, notScratch]

@[expose] public def chooseLowerArcAtSpanMidpoint (wantMin : Bool)
    (loSlot hiSlot rightXSlot rightYSlot heightSlot : ℕ) : Stmt :=
  .seq (evaluateLowerArcAtSpanMidpoint loSlot hiSlot)
    (.seq (.seq (.prim (.wordConst 4 heightSlot)) (.prim (.store 4 7)))
      (.seq (loadLowerArcMidpointReal 2 rightXSlot)
        (.seq (loadLowerArcMidpointReal 3 rightYSlot)
          (.seq evaluateLowerArc
            (.seq (loadLowerArcMidpointReal 5 heightSlot)
              (.prim (.realBinary .le 6 (if wantMin then 5 else 7) (if wantMin then 7 else 5))))))))

public theorem chooseLowerArcAtSpanMidpoint_steps {w loSlot hiSlot rightXSlot rightYSlot heightSlot : ℕ}
    {R lo hi a b c e : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ} (wantMin : Bool)
    (oneFits : 1 < 2 ^ w) (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (rightXFits : rightXSlot < 2 ^ w) (rightYFits : rightYSlot < 2 ^ w)
    (heightFits : heightSlot < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi))
    (rightXCell : σ.memory (BitVec.ofNat w rightXSlot) = some (.real c))
    (rightYCell : σ.memory (BitVec.ofNat w rightYSlot) = some (.real e))
    (xFresh : rightXSlot ≠ heightSlot) (yFresh : rightYSlot ≠ heightSlot)
    (radius : σ.reg 0 = some (.real R)) (leftX : σ.reg 2 = some (.real a))
    (leftY : σ.reg 3 = some (.real b)) (positive : lo < hi)
    (leftSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - a)^2)
    (rightSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c)^2) :
    let midpoint := (lo + hi) / 2
    let left := lowerCircularArc R a b midpoint
    let right := lowerCircularArc R c e midpoint
    let useLeft := if wantMin then decide (left ≤ right) else decide (right ≤ left)
    ∃ out, Exec tape (chooseLowerArcAtSpanMidpoint wantMin loSlot hiSlot rightXSlot rightYSlot heightSlot)
        σ cursor 32 (.normal out cursor) ∧
      Steps (machineStep
        (chooseLowerArcAtSpanMidpoint wantMin loSlot hiSlot rightXSlot rightYSlot heightSlot).toProgram)
        tape (σ.at 0) cursor 32
        (out.at (chooseLowerArcAtSpanMidpoint wantMin loSlot hiSlot rightXSlot rightYSlot heightSlot).size) cursor ∧
      out.reg 6 = some (comparisonWord w useLeft) ∧ out.reg 0 = some (.real R) ∧
      out.reg 1 = some (.real midpoint) ∧ out.reg 2 = some (.real c) ∧ out.reg 3 = some (.real e) ∧
      out.reg 5 = some (.real left) ∧ out.reg 7 = some (.real right) ∧
      out.memory = (fun address ↦ if address = BitVec.ofNat w heightSlot
        then some (.real left) else σ.memory address) := by
  let midpoint := (lo + hi) / 2
  let left := lowerCircularArc R a b midpoint
  let right := lowerCircularArc R c e midpoint
  let useLeft := if wantMin then decide (left ≤ right) else decide (right ≤ left)
  obtain ⟨evaluated, evalLeft, _, leftResult, radius', query', _, _, startMemory⟩ :=
    evaluateLowerArcAtSpanMidpoint_steps (tape := tape) (cursor := cursor)
      oneFits loFits hiFits loCell hiCell radius leftX leftY positive leftSupport
  let addressed := evaluated.writeWord 4 (BitVec.ofNat w heightSlot)
  let saved := addressed.writeRealCell (BitVec.ofNat w heightSlot) left
  have scratchAddress : Exec tape (.prim (.wordConst 4 heightSlot)) evaluated cursor 1
      (.normal addressed cursor) := Exec.wordConst 4 heightFits
  have scratchWrite : Exec tape (.prim (.store 4 7)) addressed cursor 1 (.normal saved cursor) :=
    Exec.storeRealValue 4 7 (pointer := BitVec.ofNat w heightSlot) (by simp [addressed])
      (by simpa [addressed, Store.writeWord] using leftResult)
  have savedMemory : saved.memory = (fun address ↦ if address = BitVec.ofNat w heightSlot
      then some (.real left) else σ.memory address) := by
    simp [saved, addressed, Store.writeRealCell, startMemory]
  have savedFrame (r : Register) (notAddress : r ≠ 4) : saved.reg r = evaluated.reg r := by
    simp [saved, addressed, Store.writeRealCell, Store.writeWord, notAddress]
  have noAlias {slot : ℕ} (fits : slot < 2 ^ w) (different : slot ≠ heightSlot) :
      BitVec.ofNat w slot ≠ BitVec.ofNat w heightSlot := by
    intro eq
    apply different
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt heightFits]
      using congrArg BitVec.toNat eq
  obtain ⟨withX, readX, xReg, memX, keepX⟩ :=
    loadLowerArcMidpointReal_exec (σ := saved) (tape := tape) (cursor := cursor) 2 rightXFits
      (by simpa [savedMemory, noAlias rightXFits xFresh] using rightXCell)
  obtain ⟨withY, readY, yReg, memY, keepY⟩ :=
    loadLowerArcMidpointReal_exec (σ := withX) (tape := tape) (cursor := cursor) 3 rightYFits
      (by simpa [memX, savedMemory, noAlias rightYFits yFresh] using rightYCell)
  have keepInput (r : Register) (hx : r ≠ 2) (hy : r ≠ 3) (ha : r ≠ 4) :
      withY.reg r = evaluated.reg r := (keepY r hy ha).trans ((keepX r hx ha).trans (savedFrame r ha))
  have inRadius := (keepInput 0 (by decide) (by decide) (by decide)).trans (radius'.trans radius)
  have inQuery := (keepInput 1 (by decide) (by decide) (by decide)).trans query'
  have inX := (keepY 2 (by decide) (by decide)).trans xReg
  obtain ⟨rightOut, evalRight, _, _, _, rightResult, _, rightMem, keepR, keepQ, keepC, keepE⟩ :=
    evaluateLowerArc_steps (tape := tape) (cursor := cursor) inRadius inQuery inX yReg oneFits
  have feasibleRight := rightSupport midpoint ⟨by dsimp [midpoint]; linarith, by dsimp [midpoint]; linarith⟩
  have rightHeight : rightOut.reg 7 = some (.real right) := rightResult feasibleRight
  have retained : rightOut.memory = saved.memory := rightMem.trans (memY.trans memX)
  obtain ⟨ready, loadLeft, leftHeight, loadedMem, keepLoaded⟩ :=
    loadLowerArcMidpointReal_exec (σ := rightOut) (tape := tape) (cursor := cursor) 5 heightFits
      (show rightOut.memory (BitVec.ofNat w heightSlot) = some (.real left) by
        simp [retained, savedMemory])
  have readyRight := (keepLoaded 7 (by decide) (by decide)).trans rightHeight
  let out := ready.writeRegisterValue 6 (comparisonWord w useLeft)
  have compare : Exec tape (.prim (.realBinary .le 6 (if wantMin then 5 else 7)
      (if wantMin then 7 else 5))) ready cursor 1 (.normal out cursor) := by
    cases wantMin
    · exact Exec.realBinaryValue .le 6 7 5 readyRight leftHeight rfl
    · exact Exec.realBinaryValue .le 6 5 7 leftHeight readyRight rfl
  let program := chooseLowerArcAtSpanMidpoint wantMin loSlot hiSlot rightXSlot rightYSlot heightSlot
  have run : Exec tape program σ cursor 32 (.normal out cursor) :=
    Exec.seqNormal evalLeft (Exec.seqNormal (Exec.seqNormal scratchAddress scratchWrite)
      (Exec.seqNormal readX (Exec.seqNormal readY (Exec.seqNormal evalRight
        (Exec.seqNormal loadLeft compare)))))
  have frame (r : Register) (notFlag : r ≠ 6) (notHeight : r ≠ 5) (notAddr : r ≠ 4) :
      out.reg r = rightOut.reg r := by
    simpa [out, Store.writeRegisterValue, notFlag] using keepLoaded r notHeight notAddr
  refine ⟨out, run, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · exact Store.writeRegisterValue_same ready 6 (comparisonWord w useLeft)
  · exact (frame 0 (by decide) (by decide) (by decide)).trans (keepR.trans inRadius)
  · exact (frame 1 (by decide) (by decide) (by decide)).trans (keepQ.trans inQuery)
  · exact (frame 2 (by decide) (by decide) (by decide)).trans (keepC.trans inX)
  · exact (frame 3 (by decide) (by decide) (by decide)).trans (keepE.trans yReg)
  · simpa [out, Store.writeRegisterValue] using leftHeight
  · simpa [out, Store.writeRegisterValue] using readyRight
  · exact loadedMem.trans (retained.trans savedMemory)

#print axioms chooseLowerArcAtSpanMidpoint_steps

end BaselineAudit
