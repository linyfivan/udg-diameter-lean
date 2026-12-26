module

public import ArcFieldEmitChoiceRamAudit
public import ArcFieldOutputCursorRamAudit
public import LowerArcMidpointChoiceRamAudit
public import LowerArcSpanPiecesAudit
import all LowerArcMidpointChoiceRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def emitLowerArcUnsplit (wantMin : Bool)
    (radiusSlot loSlot hiSlot leftXSlot leftYSlot rightXSlot rightYSlot heightSlot endPtr centerPtr : ℕ) : Stmt :=
  .seq (loadLowerArcMidpointReal 0 radiusSlot)
    (.seq (loadLowerArcMidpointReal 2 leftXSlot)
      (.seq (loadLowerArcMidpointReal 3 leftYSlot)
        (.seq (chooseLowerArcAtSpanMidpoint wantMin loSlot hiSlot rightXSlot rightYSlot heightSlot)
          (.seq (loadArcFieldOutputCursors endPtr centerPtr)
            (emitChosenArcFieldSegment hiSlot leftXSlot leftYSlot rightXSlot rightYSlot)))))

public theorem emitLowerArcUnsplit_steps
    {w radiusSlot loSlot hiSlot leftXSlot leftYSlot rightXSlot rightYSlot heightSlot endPtr centerPtr
      endpoint center : ℕ}
    {R lo hi a b c e : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ} (wantMin : Bool)
    (fits : ∀ s ∈ [radiusSlot, loSlot, heightSlot, endPtr, centerPtr, hiSlot,
      leftXSlot, leftYSlot, rightXSlot, rightYSlot], s < 2 ^ w)
    (fresh : ∀ s ∈ [endPtr, centerPtr, hiSlot, leftXSlot, leftYSlot, rightXSlot, rightYSlot],
      s ≠ heightSlot)
    (radiusCell : σ.memory (BitVec.ofNat w radiusSlot) = some (.real R))
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi))
    (leftXCell : σ.memory (BitVec.ofNat w leftXSlot) = some (.real a))
    (leftYCell : σ.memory (BitVec.ofNat w leftYSlot) = some (.real b))
    (rightXCell : σ.memory (BitVec.ofNat w rightXSlot) = some (.real c))
    (rightYCell : σ.memory (BitVec.ofNat w rightYSlot) = some (.real e))
    (endCell : σ.memory (BitVec.ofNat w endPtr) = some (.word (BitVec.ofNat w endpoint)))
    (centerCell : σ.memory (BitVec.ofNat w centerPtr) = some (.word (BitVec.ofNat w center)))
    (positive : lo < hi) (leftSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - a)^2)
    (rightSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c)^2)
    (endpointFits : endpoint + 1 < 2 ^ w) (centerFits : center + 2 < 2 ^ w) :
    let program := emitLowerArcUnsplit wantMin radiusSlot loSlot hiSlot leftXSlot leftYSlot
      rightXSlot rightYSlot heightSlot endPtr centerPtr
    let useLeft := lowerArcSpanUseLeft wantMin R lo hi (a, b) (c, e)
    let cost := if useLeft then 56 else 57
    ∃ out, Exec tape program σ cursor cost (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor cost (out.at program.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + 1))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 2))) ∧
      out.memory = (fun address ↦
        if address = BitVec.ofNat w (center + 1) then some (.real (if useLeft then b else e))
        else if address = BitVec.ofNat w center then some (.real (if useLeft then a else c))
        else if address = BitVec.ofNat w endpoint then some (.real hi)
        else if address = BitVec.ofNat w heightSlot then some (.real (lowerCircularArc R a b ((lo + hi) / 2)))
        else σ.memory address) := by
  have oneFits : 1 < 2 ^ w := by omega
  obtain ⟨loadedR, readR, inR, memR, _⟩ :=
    loadLowerArcMidpointReal_exec (tape := tape) (cursor := cursor) 0 (fits radiusSlot (by simp)) radiusCell
  obtain ⟨loadedX, readX, inX, memX, keepX⟩ :=
    loadLowerArcMidpointReal_exec (σ := loadedR) (tape := tape) (cursor := cursor) 2
      (fits leftXSlot (by simp)) (by rw [memR]; exact leftXCell)
  obtain ⟨loadedY, readY, inY, memY, keepY⟩ :=
    loadLowerArcMidpointReal_exec (σ := loadedX) (tape := tape) (cursor := cursor) 3
      (fits leftYSlot (by simp)) (by rw [memX, memR]; exact leftYCell)
  have readMemory := memY.trans (memX.trans memR)
  have radius := (keepY 0 (by decide) (by decide)).trans ((keepX 0 (by decide) (by decide)).trans inR)
  have abscissa := (keepY 2 (by decide) (by decide)).trans inX
  obtain ⟨chosen, choose, _, picked, _, _, _, _, _, _, scratchMemory⟩ :=
    chooseLowerArcAtSpanMidpoint_steps (σ := loadedY) (tape := tape) (cursor := cursor) wantMin
      oneFits (fits loSlot (by simp)) (fits hiSlot (by simp))
      (fits rightXSlot (by simp)) (fits rightYSlot (by simp)) (fits heightSlot (by simp))
      (by rw [readMemory]; exact loCell) (by rw [readMemory]; exact hiCell)
      (by rw [readMemory]; exact rightXCell) (by rw [readMemory]; exact rightYCell)
      (fresh rightXSlot (by simp)) (fresh rightYSlot (by simp)) radius abscissa inY positive
      leftSupport rightSupport
  have stillReadable (s : ℕ) (hs : s ∈ [endPtr, centerPtr, hiSlot, leftXSlot, leftYSlot, rightXSlot, rightYSlot]) :
      chosen.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    have slotFits := fits s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
    have heightFits := fits heightSlot (by simp)
    have distinct : BitVec.ofNat w s ≠ BitVec.ofNat w heightSlot := by
      intro equal
      apply fresh s hs
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt slotFits, Nat.mod_eq_of_lt heightFits]
        using congrArg BitVec.toNat equal
    simp [scratchMemory, readMemory, distinct]
  obtain ⟨ready, load, _, endReg, centerReg, keepTag, cursorMemory⟩ :=
    loadArcFieldOutputCursors_steps (σ := chosen) (tape := tape) (cursor := cursor)
      (fits endPtr (by simp)) (fits centerPtr (by simp))
      ((stillReadable endPtr (by simp)).trans endCell) ((stillReadable centerPtr (by simp)).trans centerCell)
  have beforeEmit (s : ℕ) (hs : s ∈ [hiSlot, leftXSlot, leftYSlot, rightXSlot, rightYSlot]) :
      ready.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    rw [cursorMemory, stillReadable s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))]
  have emitFits : ∀ s ∈ [hiSlot, leftXSlot, leftYSlot, rightXSlot, rightYSlot], s < 2 ^ w := by
    intro s hs
    exact fits s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))))
  let useLeft := lowerArcSpanUseLeft wantMin R lo hi (a, b) (c, e)
  have choice : ready.reg 6 = some (comparisonWord w useLeft) := keepTag.trans picked
  obtain ⟨out, emit, _, nextEnd, nextCenter, written⟩ :=
    emitChosenArcFieldSegment_steps (tape := tape) (cursor := cursor) useLeft endReg centerReg choice emitFits
      ((beforeEmit hiSlot (by simp)).trans hiCell)
      ((beforeEmit leftXSlot (by simp)).trans leftXCell) ((beforeEmit leftYSlot (by simp)).trans leftYCell)
      ((beforeEmit rightXSlot (by simp)).trans rightXCell) ((beforeEmit rightYSlot (by simp)).trans rightYCell)
      endpointFits centerFits
  let program := emitLowerArcUnsplit wantMin radiusSlot loSlot hiSlot leftXSlot leftYSlot
    rightXSlot rightYSlot heightSlot endPtr centerPtr
  have run : Exec tape program σ cursor (if useLeft then 56 else 57) (.normal out cursor) := by
    have charged : (if useLeft then 56 else 57) = 2 + (2 + (2 + (32 + (4 + (if useLeft then 14 else 15))))) := by
      by_cases selected : useLeft <;> simp [selected]
    rw [charged]
    exact Exec.seqNormal readR (Exec.seqNormal readX (Exec.seqNormal readY
      (Exec.seqNormal choose (Exec.seqNormal load emit))))
  refine ⟨out, run, ?_, nextEnd, nextCenter, ?_⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · rw [written, cursorMemory, scratchMemory, readMemory]

#print axioms emitLowerArcUnsplit_steps

end BaselineAudit
