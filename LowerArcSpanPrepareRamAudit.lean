module

public import LowerArcSpanSplitRamAudit
public import LowerArcSpanSaveRamAudit
public import LowerArcSpanPiecesAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def prepareLowerArcSpanOutput (lo hi centers : ℕ) : Stmt :=
  .seq (findLowerArcSpanSplit lo hi) (saveLowerArcSpanCenters centers)

public theorem prepareLowerArcSpanOutput_steps
    {w loSlot hiSlot centers : ℕ} {R a b c e lo hi : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (oneFits : 1 < 2 ^ w) (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (centerFits : centers + 3 < 2 ^ w)
    (radius : σ.reg 0 = some (.real R))
    (ax : σ.reg 1 = some (.real a)) (ay : σ.reg 2 = some (.real b))
    (bx : σ.reg 3 = some (.real c)) (by₀ : σ.reg 4 = some (.real e))
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi)) :
    let left := if a ≤ c then (a, b) else (c, e)
    let right := if a ≤ c then (c, e) else (a, b)
    let cut := lowerArcSpanInteriorCut R lo hi left right
    let program := prepareLowerArcSpanOutput loSlot hiSlot centers
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      out.reg 0 = some (comparisonWord w cut.isSome) ∧
      (∀ x, cut = some x → out.reg 5 = some (.real x)) ∧
      LowerArcSpanCentersMemory centers left.1 left.2 right.1 right.2 out.memory ∧
      (∀ s : ℕ, s < 2 ^ w → s ∉ Ico centers (centers + 4) →
        out.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s)) ∧
      k ≤ 57 := by
  intro left right cut program
  obtain ⟨n, crossed, cross, _, bit, payload, leftX, leftY, rightX, rightY, crossMemory, cost⟩ :=
    findLowerArcSpanSplit_steps (tape := tape) (cursor := cursor)
      oneFits loFits hiFits radius ax ay bx by₀ loCell hiCell
  change crossed.reg 0 = some (comparisonWord w
    (((lowerCircularArcCrossing R left.1 left.2 right.1 right.2).map Prod.fst).any
      fun x ↦ decide (x ∈ Ioo lo hi))) at bit
  obtain ⟨out, write, _, saved, _, memory, regs⟩ :=
    saveLowerArcSpanCenters_steps (tape := tape) (cursor := cursor) centerFits leftX leftY rightX rightY
  have run : Exec tape program σ cursor (n + 8) (.normal out cursor) := Exec.seqNormal cross write
  refine ⟨_, out, run, ?_, ?_, ?_, saved, ?_, by omega⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · rw [regs 0 (by decide), bit]
    rw [show cut.isSome = _ from lowerArcSpanInteriorCut_isSome R lo hi left right]
  · intro x present
    rw [regs 5 (by decide)]
    apply payload x
    change (Option.filter _ _ = some x) at present
    exact (Option.filter_eq_some_iff.mp present).1
  · intro s fits clean
    rw [memory s fits clean, crossMemory]

#print axioms prepareLowerArcSpanOutput_steps

end BaselineAudit
