module

public import ArcFieldEmitTwoRamAudit
public import ArcFieldOutputCursorRamAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def emitLowerArcSplit (cut hi firstX firstY secondX secondY endPtr centerPtr : ℕ) : Stmt :=
  .seq (.seq (.prim (.wordConst 6 cut)) (.prim (.store 6 5)))
    (.seq (loadArcFieldOutputCursors endPtr centerPtr)
      (emitTwoArcFieldSegments cut firstX firstY hi secondX secondY))

public theorem emitLowerArcSplit_steps
    {w cut hi firstX firstY secondX secondY endPtr centerPtr endpoint center : ℕ}
    {x upper a b c e : ℝ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (candidate : σ.reg 5 = some (.real x))
    (fits : ∀ s ∈ [cut, hi, firstX, firstY, secondX, secondY, endPtr, centerPtr], s < 2 ^ w)
    (fresh : ∀ s ∈ [hi, firstX, firstY, secondX, secondY, endPtr, centerPtr], s ≠ cut)
    (upperCell : σ.memory (BitVec.ofNat w hi) = some (.real upper))
    (firstXCell : σ.memory (BitVec.ofNat w firstX) = some (.real a))
    (firstYCell : σ.memory (BitVec.ofNat w firstY) = some (.real b))
    (secondXCell : σ.memory (BitVec.ofNat w secondX) = some (.real c))
    (secondYCell : σ.memory (BitVec.ofNat w secondY) = some (.real e))
    (endCell : σ.memory (BitVec.ofNat w endPtr) = some (.word (BitVec.ofNat w endpoint)))
    (centerCell : σ.memory (BitVec.ofNat w centerPtr) = some (.word (BitVec.ofNat w center)))
    (live : ∀ s ∈ [hi, secondX, secondY], s ∉ ({endpoint, center, center + 1} : Set ℕ))
    (endFits : endpoint + 2 < 2 ^ w) (centerFits : center + 4 < 2 ^ w) :
    let program := emitLowerArcSplit cut hi firstX firstY secondX secondY endPtr centerPtr
    ∃ out, Exec tape program σ cursor 32 (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor 32 (out.at program.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + 2))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 4))) ∧
      out.memory = (fun addr ↦
        if addr = BitVec.ofNat w (center + 3) then some (.real e)
        else if addr = BitVec.ofNat w (center + 2) then some (.real c)
        else if addr = BitVec.ofNat w (endpoint + 1) then some (.real upper)
        else if addr = BitVec.ofNat w (center + 1) then some (.real b)
        else if addr = BitVec.ofNat w center then some (.real a)
        else if addr = BitVec.ofNat w endpoint then some (.real x)
        else if addr = BitVec.ofNat w cut then some (.real x) else σ.memory addr) := by
  let address := BitVec.ofNat w cut
  let addressed := σ.writeWord 6 address
  let saved := addressed.writeRealCell address x
  have cutFits := fits cut (by simp)
  have select : Exec tape (.prim (.wordConst 6 cut)) σ cursor 1 (.normal addressed cursor) :=
    Exec.wordConst 6 cutFits
  have write : Exec tape (.prim (.store 6 5)) addressed cursor 1 (.normal saved cursor) :=
    Exec.storeRealValue 6 5 (pointer := address) (by simp [addressed])
      (by simpa [addressed, Store.writeWord] using candidate)
  have readLive (s : ℕ) (hs : s ∈ [hi, firstX, firstY, secondX, secondY, endPtr, centerPtr]) :
      saved.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    have sFits := fits s (List.mem_cons_of_mem _ hs)
    have ne : BitVec.ofNat w s ≠ address := by
      intro equal
      apply fresh s hs
      simpa [address, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sFits, Nat.mod_eq_of_lt cutFits]
        using congrArg BitVec.toNat equal
    simp [saved, addressed, Store.writeRealCell, ne]
  obtain ⟨ready, load, _, endReg, centerReg, _, memory⟩ :=
    loadArcFieldOutputCursors_steps (σ := saved) (tape := tape) (cursor := cursor)
      (fits endPtr (by simp)) (fits centerPtr (by simp))
      ((readLive endPtr (by simp)).trans endCell) ((readLive centerPtr (by simp)).trans centerCell)
  have get (s : ℕ) (hs : s ∈ [hi, firstX, firstY, secondX, secondY, endPtr, centerPtr]) :
      ready.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    rw [memory, readLive s hs]
  have cutCell : ready.memory (BitVec.ofNat w cut) = some (.real x) := by
    simp [memory, saved, address, Store.writeRealCell]
  obtain ⟨out, emit, _, endReg', centerReg', written⟩ :=
    emitTwoArcFieldSegments_steps (tape := tape) (cursor := cursor) endReg centerReg
      (fun s hs ↦ fits s (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        tauto))
      cutCell ((get firstX (by simp)).trans firstXCell) ((get firstY (by simp)).trans firstYCell)
      ((get hi (by simp)).trans upperCell) ((get secondX (by simp)).trans secondXCell)
      ((get secondY (by simp)).trans secondYCell) live endFits centerFits
  let program := emitLowerArcSplit cut hi firstX firstY secondX secondY endPtr centerPtr
  have run : Exec tape program σ cursor 32 (.normal out cursor) :=
    Exec.seqNormal (Exec.seqNormal select write) (Exec.seqNormal load emit)
  refine ⟨out, run, ?_, endReg', centerReg', ?_⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · rw [written, memory]
    rfl

#print axioms emitLowerArcSplit_steps

end BaselineAudit
