module

public import RankArcStackLayoutAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def pushRankArcLastChild : Stmt :=
  .seq (.prim (.wordBinary .sub 0 0 2))
    (.seq (.prim (.wordBinary .add 4 1 0))
      (.seq (.prim (.load .word 4 4)) pushRankArcWork))

@[expose] public def pushRankArcChildrenLoop : Stmt :=
  .loop 0 pushRankArcLastChild

public theorem pushRankArcChildrenLoop_steps {w base vectorBase count : ℕ} (child : ℕ → BitVec w)
    {items : List (BitVec w × BitVec w)} {inherited : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (stack : RankArcStackReady base items σ)
    (countReg : σ.reg 0 = some (.word (BitVec.ofNat w count)))
    (vectorReg : σ.reg 1 = some (.word (BitVec.ofNat w vectorBase)))
    (oneReg : σ.reg 2 = some (.word (BitVec.ofNat w 1)))
    (ancestorReg : σ.reg 6 = some (.word inherited))
    (oneFits : 1 < 2 ^ w) (countFits : count < 2 ^ w)
    (space : base + 2 * (items.length + count) < 2 ^ w)
    (vectorFits : vectorBase + count ≤ 2 ^ w)
    (vectors : ∀ i < count, σ.memory (BitVec.ofNat w (vectorBase + i)) = some (.word (child i)))
    (separate : ∀ i < count,
      vectorBase + i ∉ Ico (base + 2 * items.length) (base + 2 * (items.length + count))) :
    ∃ out, Exec tape pushRankArcChildrenLoop σ cursor (10 * count + 1) (.normal out cursor) ∧
      Steps (machineStep pushRankArcChildrenLoop.toProgram) tape (σ.at 0) cursor (10 * count + 1)
        (out.at pushRankArcChildrenLoop.size) cursor ∧
      RankArcStackReady base (((List.range count).map fun i ↦ (child i, inherited)) ++ items) out ∧
      out.reg 0 = some (.word 0) ∧ out.reg 1 = σ.reg 1 ∧ out.reg 2 = σ.reg 2 ∧ out.reg 6 = σ.reg 6 ∧
      ∀ address : ℕ, address < 2 ^ w →
        address ∉ Ico (base + 2 * items.length) (base + 2 * (items.length + count)) →
        out.memory (BitVec.ofNat w address) = σ.memory (BitVec.ofNat w address) := by
  induction count generalizing items σ with
  | zero =>
    have test : σ.reg 0 = some (.word 0) := countReg
    have run : Exec tape pushRankArcChildrenLoop σ cursor (10 * 0 + 1) (.normal σ cursor) :=
      Exec.loopExit test
    refine ⟨σ, run, ?_, by simpa using stack, test, rfl, rfl, rfl, fun _ _ _ ↦ rfl⟩
    simpa [Reaches] using run.compile_correct pushRankArcChildrenLoop.toProgram 0
      pushRankArcChildrenLoop.contains_toProgram
  | succ count ih =>
    let countWord := BitVec.ofNat w count
    let addressWord := BitVec.ofNat w (vectorBase + count)
    let decremented := σ.writeWord 0 countWord
    let addressed := decremented.writeWord 4 addressWord
    let loaded := addressed.writeWord 4 (child count)
    have minus : Exec tape (.prim (.wordBinary .sub 0 0 2)) σ cursor 1 (.normal decremented cursor) :=
      Exec.wordBinary .sub 0 0 2 countReg oneReg (by
        simp [evalWordBinary, countWord,
          BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega : 1 ≤ count + 1)])
    have address : Exec tape (.prim (.wordBinary .add 4 1 0)) decremented cursor 1 (.normal addressed cursor) :=
      Exec.wordBinary .add 4 1 0 (b := countWord) (by simpa [decremented, Store.writeWord] using vectorReg)
        (by simp [decremented])
        (by simp [evalWordBinary, countWord, addressWord, BitVec.ofNat_add_ofNat])
    have read : Exec tape (.prim (.load .word 4 4)) addressed cursor 1 (.normal loaded cursor) :=
      Exec.loadWord 4 4 (addr := addressWord) (by simp [addressed])
        (by simpa [addressed, decremented, addressWord] using vectors count (Nat.lt_succ_self count))
    have loadedStack : RankArcStackReady base items loaded := by
      simpa [RankArcStackReady, loaded, addressed, decremented, Store.writeWord] using stack
    obtain ⟨pushed, push, _, pushedStack, memory, regs⟩ :=
      pushRankArcStack_steps (tape := tape) (cursor := cursor) (node := child count)
        (inherited := inherited) (by omega) loadedStack (by simp [loaded])
        (by simpa [loaded, addressed, decremented, Store.writeWord] using ancestorReg)
    have body : Exec tape pushRankArcLastChild σ cursor 8 (.normal pushed cursor) :=
      Exec.seqNormal minus (Exec.seqNormal address (Exec.seqNormal read push))
    have kept (i : ℕ) (hi : i < count + 1) :
        pushed.memory (BitVec.ofNat w (vectorBase + i)) = some (.word (child i)) := by
      refine (memory _ (by omega) ?_).trans ?_
      · intro hit
        exact separate i hi ⟨hit.1, by have upper := hit.2; omega⟩
      · simpa [loaded, addressed, decremented] using vectors i hi
    have reducedSpace : base + 2 * (((child count, inherited) :: items).length + count) < 2 ^ w := by
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using space
    have smallerSeparate (i : ℕ) (hi : i < count) :
        vectorBase + i ∉ Ico (base + 2 * ((child count, inherited) :: items).length)
          (base + 2 * (((child count, inherited) :: items).length + count)) := by
      intro hit
      have lower := hit.1
      have upper := hit.2
      simp only [List.length_cons] at lower upper
      exact separate i (by omega) ⟨by omega, by omega⟩
    have pushedVector : pushed.reg 1 = σ.reg 1 := by
      rw [regs 1 (by decide) (by decide)]
      simp [loaded, addressed, decremented, Store.writeWord]
    have pushedOne : pushed.reg 2 = σ.reg 2 := by
      rw [regs 2 (by decide) (by decide)]
      simp [loaded, addressed, decremented, Store.writeWord]
    have pushedAncestor : pushed.reg 6 = σ.reg 6 := by
      rw [regs 6 (by decide) (by decide)]
      simp [loaded, addressed, decremented, Store.writeWord]
    obtain ⟨out, rest, _, outStack, ended, vec, one, ancestor, finalMemory⟩ :=
      ih pushedStack (by
          rw [regs 0 (by decide) (by decide)]
          simp [loaded, addressed, decremented, countWord, Store.writeWord])
        (pushedVector.trans vectorReg) (pushedOne.trans oneReg) (pushedAncestor.trans ancestorReg)
        (by omega) reducedSpace (by omega) (fun i hi ↦ kept i (by omega)) smallerSeparate
    have nonzero : BitVec.ofNat w (count + 1) ≠ 0 := by
      intro zero
      have := congrArg BitVec.toNat zero
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countFits] at this
    have run : Exec tape pushRankArcChildrenLoop σ cursor (10 * (count + 1) + 1) (.normal out cursor) := by
      rw [show 10 * (count + 1) + 1 = 8 + 2 + (10 * count + 1) by omega]
      exact Exec.loopNormal countReg nonzero body rest
    refine ⟨out, run, ?_, ?_, ended, vec.trans pushedVector, one.trans pushedOne,
      ancestor.trans pushedAncestor, ?_⟩
    · simpa [Reaches] using run.compile_correct pushRankArcChildrenLoop.toProgram 0
        pushRankArcChildrenLoop.contains_toProgram
    · simpa [List.range_succ, List.map_append, List.append_assoc] using outStack
    · intro address cap fresh
      have before := memory address cap (fun hit ↦ fresh ⟨hit.1, by have upper := hit.2; omega⟩)
      have after := finalMemory address cap (fun hit ↦ fresh
        ⟨by have lower := hit.1; simp only [List.length_cons] at lower; omega,
         by have upper := hit.2; simp only [List.length_cons] at upper; omega⟩)
      exact after.trans (by simpa [loaded, addressed, decremented] using before)

#print axioms pushRankArcChildrenLoop_steps

end BaselineAudit
