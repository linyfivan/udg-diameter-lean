module

public import LowerArcPairOrderRamAudit
public import LowerArcCrossingRamAudit
public import LowerArcCrossingClipRamAudit

namespace BaselineAudit

open UDG.Ram Set

private theorem presentLowerArcCrossing_abscissa {w : ℕ} {σ : Store w} {x y : ℝ}
    (present : lowerArcCrossingRamOutput σ = some (x, y)) : σ.reg 5 = some (.real x) := by
  unfold lowerArcCrossingRamOutput at present
  split at present
  · split at present <;> simp_all
  · cases present

@[expose] public def findLowerArcSpanSplit (loSlot hiSlot : ℕ) : Stmt :=
  .seq orderLowerArcPair (.seq lowerArcCrossingRam (clipLowerArcCrossing loSlot hiSlot))

public theorem findLowerArcSpanSplit_steps {w loSlot hiSlot : ℕ} {R a b c e lo hi : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (oneFits : 1 < 2 ^ w) (loFits : loSlot < 2 ^ w) (hiFits : hiSlot < 2 ^ w)
    (radius : σ.reg 0 = some (.real R))
    (ax : σ.reg 1 = some (.real a)) (by₀ : σ.reg 2 = some (.real b))
    (cx : σ.reg 3 = some (.real c)) (ey : σ.reg 4 = some (.real e))
    (loCell : σ.memory (BitVec.ofNat w loSlot) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w hiSlot) = some (.real hi)) :
    let left := if a ≤ c then (a, b) else (c, e)
    let right := if a ≤ c then (c, e) else (a, b)
    let candidate := (lowerCircularArcCrossing R left.1 left.2 right.1 right.2).map Prod.fst
    ∃ (k : ℕ) (out : Store w),
      Exec tape (findLowerArcSpanSplit loSlot hiSlot) σ cursor k (.normal out cursor) ∧
      Steps (machineStep (findLowerArcSpanSplit loSlot hiSlot).toProgram)
        tape (σ.at 0) cursor k (out.at (findLowerArcSpanSplit loSlot hiSlot).size) cursor ∧
      out.reg 0 = some (comparisonWord w (candidate.any (fun x ↦ decide (x ∈ Ioo lo hi)))) ∧
      (∀ x, candidate = some x → out.reg 5 = some (.real x)) ∧
      out.reg 1 = some (.real left.1) ∧ out.reg 2 = some (.real left.2) ∧
      out.reg 3 = some (.real right.1) ∧ out.reg 4 = some (.real right.2) ∧ out.memory = σ.memory ∧
      k ≤ 49 := by
  intro left right candidate
  obtain ⟨ordered, order, _, _, leftX, leftY, rightX, rightY, sameRadius, orderMem⟩ :=
    orderLowerArcPair_steps (tape := tape) (cursor := cursor) oneFits ax by₀ cx ey
  have orderCost : (if a ≤ c then 4 else 10) ≤ 10 := by split <;> decide
  obtain ⟨crossed, cross, _, tag, output, crossMem, keepAX, keepBY, keepCX, keepEY⟩ :=
    lowerArcCrossingRam_steps (tape := tape) (cursor := cursor) (sameRadius.trans radius)
      leftX leftY rightX rightY oneFits
  let intersection := lowerCircularArcCrossing R left.1 left.2 right.1 right.2
  have decoded : lowerArcCrossingRamOutput crossed = intersection := output
  have width : crossed.reg 0 = some (comparisonWord w candidate.isSome) := by
    simpa [candidate] using tag
  have crossingX (x : ℝ) (present : candidate = some x) : crossed.reg 5 = some (.real x) := by
    change intersection.map Prod.fst = some x at present
    cases found : intersection with
    | none => simp [found] at present
    | some pair =>
      have coordinate : pair.1 = x := by simpa [found] using present
      have actual : lowerArcCrossingRamOutput crossed = some (x, pair.2) := by
        rw [decoded, found, ← coordinate]
      exact presentLowerArcCrossing_abscissa actual
  have mem := crossMem.trans orderMem
  obtain ⟨out, clip, _, accept, clipMem, same⟩ :=
    clipLowerArcCrossing_steps (tape := tape) (cursor := cursor) candidate oneFits loFits hiFits
      (by rwa [mem]) (by rwa [mem]) width crossingX
  let cost := (if a ≤ c then 4 else 10) +
    (lowerArcCrossingRamCost R left.1 left.2 right.1 right.2 + (if candidate.isSome then 8 else 3))
  have run : Exec tape (findLowerArcSpanSplit loSlot hiSlot) σ cursor cost (.normal out cursor) :=
    Exec.seqNormal order (Exec.seqNormal cross clip)
  have crossCost := lowerArcCrossingRamCost_le R left.1 left.2 right.1 right.2
  have clipCost : (if candidate.isSome then 8 else 3) ≤ 8 := by split <;> decide
  refine ⟨cost, out, run, ?_, accept, ?_, ?_, ?_, ?_, ?_, clipMem.trans mem, by dsimp only [cost]; omega⟩
  · simpa [Reaches] using run.compile_correct (findLowerArcSpanSplit loSlot hiSlot).toProgram 0
      (findLowerArcSpanSplit loSlot hiSlot).contains_toProgram
  · intro x present
    exact (same 5 (by decide) (by decide) (by decide)).trans (crossingX x present)
  · exact (same 1 (by decide) (by decide) (by decide)).trans (keepAX.trans leftX)
  · exact (same 2 (by decide) (by decide) (by decide)).trans (keepBY.trans leftY)
  · exact (same 3 (by decide) (by decide) (by decide)).trans (keepCX.trans rightX)
  · exact (same 4 (by decide) (by decide) (by decide)).trans (keepEY.trans rightY)

#print axioms findLowerArcSpanSplit_steps

end BaselineAudit
