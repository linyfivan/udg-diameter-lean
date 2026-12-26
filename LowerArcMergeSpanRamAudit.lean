module

public import LowerArcSpanPrepareRamAudit
public import LowerArcSplitEmitRamAudit
public import LowerArcUnsplitEmitRamAudit

namespace BaselineAudit

open UDG.Ram Set

public structure LowerArcMergeSpanSlots where
  lo : ℕ
  hi : ℕ
  radius : ℕ
  centers : ℕ
  cut : ℕ
  height : ℕ
  endpointCursor : ℕ
  centerCursor : ℕ

@[expose] public def LowerArcMergeSpanSlots.inputs (slots : LowerArcMergeSpanSlots) : List ℕ :=
  [slots.lo, slots.hi, slots.radius, slots.endpointCursor, slots.centerCursor]

@[expose] public def LowerArcMergeSpanSlots.frame (slots : LowerArcMergeSpanSlots) : Set ℕ :=
  Ico slots.centers (slots.centers + 4)

@[expose] public def LowerArcMergeSpanSlots.scratch (slots : LowerArcMergeSpanSlots) : Set ℕ :=
  slots.frame ∪ {slots.cut, slots.height}

@[expose] public def mergeLowerArcSpanRam (wantMin : Bool) (slots : LowerArcMergeSpanSlots) : Stmt :=
  .seq (prepareLowerArcSpanOutput slots.lo slots.hi slots.centers)
    (.ite 0
      (emitLowerArcUnsplit wantMin slots.radius slots.lo slots.hi slots.centers (slots.centers + 1)
        (slots.centers + 2) (slots.centers + 3) slots.height slots.endpointCursor slots.centerCursor)
      (emitLowerArcSplit slots.cut slots.hi
        (if wantMin then slots.centers else slots.centers + 2)
        (if wantMin then slots.centers + 1 else slots.centers + 3)
        (if wantMin then slots.centers + 2 else slots.centers)
        (if wantMin then slots.centers + 3 else slots.centers + 1)
        slots.endpointCursor slots.centerCursor))

@[expose] public def writeArcSpanRecords {w : ℕ} (endpoint center : ℕ)
    (memory : BitVec w → Option (Value w)) : List (ℝ × (ℝ × ℝ)) → (BitVec w → Option (Value w))
  | [] => memory
  | (stop, a, b) :: tail =>
    writeArcSpanRecords (endpoint + 1) (center + 2)
      (fun addr ↦ if addr = BitVec.ofNat w (center + 1) then some (.real b)
        else if addr = BitVec.ofNat w center then some (.real a)
        else if addr = BitVec.ofNat w endpoint then some (.real stop)
        else memory addr) tail

public theorem mergeLowerArcSpanRam_steps
    {w endpoint center : ℕ} {R lo hi a b c e : ℝ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (wantMin : Bool) (slots : LowerArcMergeSpanSlots)
    (fits : ∀ s ∈ slots.inputs, s < 2 ^ w)
    (frameFits : slots.centers + 3 < 2 ^ w)
    (cutFits : slots.cut < 2 ^ w) (heightFits : slots.height < 2 ^ w)
    (clean : ∀ s ∈ slots.inputs, s ∉ slots.scratch)
    (cutApart : slots.cut ∉ slots.frame) (heightApart : slots.height ∉ slots.frame)
    (loCell : σ.memory (BitVec.ofNat w slots.lo) = some (.real lo))
    (hiCell : σ.memory (BitVec.ofNat w slots.hi) = some (.real hi))
    (radiusCell : σ.memory (BitVec.ofNat w slots.radius) = some (.real R))
    (endCell : σ.memory (BitVec.ofNat w slots.endpointCursor) = some (.word (BitVec.ofNat w endpoint)))
    (centerCell : σ.memory (BitVec.ofNat w slots.centerCursor) = some (.word (BitVec.ofNat w center)))
    (radius : σ.reg 0 = some (.real R))
    (ax : σ.reg 1 = some (.real a)) (ay : σ.reg 2 = some (.real b))
    (bx : σ.reg 3 = some (.real c)) (by₀ : σ.reg 4 = some (.real e))
    (positive : lo < hi)
    (supportA : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - a)^2)
    (supportB : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c)^2)
    (readLive : Disjoint ({slots.hi} ∪ slots.frame) ({endpoint, center, center + 1} : Set ℕ))
    (endFits : endpoint + 2 < 2 ^ w) (centerFits : center + 4 < 2 ^ w) :
    let pieces := mergeLowerArcSpan wantMin R lo hi (a, b) (c, e)
    let program := mergeLowerArcSpanRam wantMin slots
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      out.reg 0 = some (.word (BitVec.ofNat w (endpoint + pieces.length))) ∧
      out.reg 1 = some (.word (BitVec.ofNat w (center + 2 * pieces.length))) ∧
      (∃ scratchMemory : BitVec w → Option (Value w),
        (∀ s : ℕ, s < 2 ^ w → s ∉ slots.scratch →
          scratchMemory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s)) ∧
        out.memory = writeArcSpanRecords endpoint center scratchMemory pieces) ∧
      k ≤ 116 := by
  intro pieces program
  let left : ℝ × ℝ := if a ≤ c then (a, b) else (c, e)
  let right : ℝ × ℝ := if a ≤ c then (c, e) else (a, b)
  let cut := lowerArcSpanInteriorCut R lo hi left right
  have ordered : pieces = mergeOrderedLowerArcSpan wantMin R lo hi left right := by
    by_cases h : a ≤ c <;> simp [pieces, mergeLowerArcSpan, left, right, h]
  have piecesEq : pieces =
      match cut with
      | none => [(hi, if lowerArcSpanUseLeft wantMin R lo hi left right then left else right)]
      | some x => [(x, if wantMin then left else right), (hi, if wantMin then right else left)] :=
    ordered.trans (mergeOrderedLowerArcSpan_eq_cases wantMin R lo hi left right)
  have oneFits : 1 < 2 ^ w := by omega
  have fitInput (s : ℕ) (hs : s ∈ slots.inputs) : s < 2 ^ w := fits s hs
  obtain ⟨n, prepared, prepare, _, splitBit, candidate, saved, prepMem, prepCost⟩ :=
    prepareLowerArcSpanOutput_steps (tape := tape) (cursor := cursor) oneFits
      (fitInput slots.lo (by simp [LowerArcMergeSpanSlots.inputs]))
      (fitInput slots.hi (by simp [LowerArcMergeSpanSlots.inputs])) frameFits radius ax ay bx by₀ loCell hiCell
  change prepared.reg 0 = some (comparisonWord w cut.isSome) at splitBit
  change ∀ x, cut = some x → prepared.reg 5 = some (.real x) at candidate
  change LowerArcSpanCentersMemory slots.centers left.1 left.2 right.1 right.2 prepared.memory at saved
  have keep (s : ℕ) (hs : s ∈ slots.inputs) :
      prepared.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) :=
    prepMem s (fits s hs) (fun h ↦ clean s hs (Or.inl h))
  have keepFrame (s : ℕ) (bound : s < 2 ^ w) (hs : s ∉ slots.scratch) :
      prepared.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) :=
    prepMem s bound (fun h ↦ hs (Or.inl h))
  have cutClean (s : ℕ) (hs : s ∈ slots.inputs) : s ≠ slots.cut := by
    intro eq
    exact clean s hs (Or.inr (by simp [eq]))
  have heightClean (s : ℕ) (hs : s ∈ slots.inputs) : s ≠ slots.height := by
    intro eq
    exact clean s hs (Or.inr (by simp [eq]))
  have one : (1 : BitVec w) ≠ 0 := by
    intro equal
    have := congrArg BitVec.toNat equal
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt oneFits] at this
  cases found : cut with
  | some x =>
    let firstX := if wantMin then slots.centers else slots.centers + 2
    let firstY := if wantMin then slots.centers + 1 else slots.centers + 3
    let secondX := if wantMin then slots.centers + 2 else slots.centers
    let secondY := if wantMin then slots.centers + 3 else slots.centers + 1
    let first := if wantMin then left else right
    let second := if wantMin then right else left
    have source1 : prepared.memory (BitVec.ofNat w firstX) = some (.real first.1) := by
      cases wantMin
      · exact saved.rightX
      · exact saved.leftX
    have source2 : prepared.memory (BitVec.ofNat w firstY) = some (.real first.2) := by
      cases wantMin
      · exact saved.rightY
      · exact saved.leftY
    have source3 : prepared.memory (BitVec.ofNat w secondX) = some (.real second.1) := by
      cases wantMin
      · exact saved.leftX
      · exact saved.rightX
    have source4 : prepared.memory (BitVec.ofNat w secondY) = some (.real second.2) := by
      cases wantMin
      · exact saved.leftY
      · exact saved.rightY
    have f₁ : firstX ∈ slots.frame := by cases wantMin <;> simp [firstX, LowerArcMergeSpanSlots.frame]
    have f₂ : firstY ∈ slots.frame := by cases wantMin <;> simp [firstY, LowerArcMergeSpanSlots.frame]
    have f₃ : secondX ∈ slots.frame := by cases wantMin <;> simp [secondX, LowerArcMergeSpanSlots.frame]
    have f₄ : secondY ∈ slots.frame := by cases wantMin <;> simp [secondY, LowerArcMergeSpanSlots.frame]
    have splitFits : ∀ s ∈ [slots.cut, slots.hi, firstX, firstY, secondX, secondY,
        slots.endpointCursor, slots.centerCursor], s < 2 ^ w := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cutFits
      · exact fits _ (by simp [LowerArcMergeSpanSlots.inputs])
      · have upper := f₁.2
        omega
      · have upper := f₂.2
        omega
      · have upper := f₃.2
        omega
      · have upper := f₄.2
        omega
      · exact fits _ (by simp [LowerArcMergeSpanSlots.inputs])
      · exact fits _ (by simp [LowerArcMergeSpanSlots.inputs])
    have splitFresh : ∀ s ∈ [slots.hi, firstX, firstY, secondX, secondY,
        slots.endpointCursor, slots.centerCursor], s ≠ slots.cut := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact cutClean _ (by simp [LowerArcMergeSpanSlots.inputs])
      · exact fun eq ↦ cutApart (eq ▸ f₁)
      · exact fun eq ↦ cutApart (eq ▸ f₂)
      · exact fun eq ↦ cutApart (eq ▸ f₃)
      · exact fun eq ↦ cutApart (eq ▸ f₄)
      · exact cutClean _ (by simp [LowerArcMergeSpanSlots.inputs])
      · exact cutClean _ (by simp [LowerArcMergeSpanSlots.inputs])
    have live : ∀ s ∈ [slots.hi, secondX, secondY], s ∉ ({endpoint, center, center + 1} : Set ℕ) := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · exact disjoint_left.mp readLive (Or.inl rfl)
      · exact disjoint_left.mp readLive (Or.inr f₃)
      · exact disjoint_left.mp readLive (Or.inr f₄)
    obtain ⟨out, emit, _, e', c', written⟩ :=
      emitLowerArcSplit_steps (tape := tape) (cursor := cursor) (candidate x found) splitFits splitFresh
        ((keep slots.hi (by simp [LowerArcMergeSpanSlots.inputs])).trans hiCell)
        source1 source2 source3 source4
        ((keep slots.endpointCursor (by simp [LowerArcMergeSpanSlots.inputs])).trans endCell)
        ((keep slots.centerCursor (by simp [LowerArcMergeSpanSlots.inputs])).trans centerCell)
        live endFits centerFits
    have condition : prepared.reg 0 = some (.word 1) := by
      rw [splitBit, found]
      rfl
    have run : Exec tape program σ cursor (n + 33) (.normal out cursor) :=
      Exec.seqNormal prepare (Exec.iteNonzero condition one emit)
    let staged : BitVec w → Option (Value w) := fun addr ↦
      if addr = BitVec.ofNat w slots.cut then some (.real x) else prepared.memory addr
    have stagedKeep (s : ℕ) (width : s < 2 ^ w) (hs : s ∉ slots.scratch) :
        staged (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
      have neq : BitVec.ofNat w s ≠ BitVec.ofNat w slots.cut := by
        intro equal
        have eq : s = slots.cut := by
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt cutFits]
            using congrArg BitVec.toNat equal
        exact hs (Or.inr (by simp [eq]))
      simp [staged, neq, keepFrame s width hs]
    have result : pieces = [(x, first), (hi, second)] := by rw [piecesEq, found]
    refine ⟨_, out, run, ?_, ?_, ?_, ⟨staged, stagedKeep, ?_⟩, by omega⟩
    · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
    · rw [result]
      exact e'
    · rw [result]
      exact c'
    · rw [result, written]
      rfl
  | none =>
    have radiusFits := fitInput slots.radius (by simp [LowerArcMergeSpanSlots.inputs])
    have loFits := fitInput slots.lo (by simp [LowerArcMergeSpanSlots.inputs])
    have hiFits := fitInput slots.hi (by simp [LowerArcMergeSpanSlots.inputs])
    have endPtrFits := fitInput slots.endpointCursor (by simp [LowerArcMergeSpanSlots.inputs])
    have centerPtrFits := fitInput slots.centerCursor (by simp [LowerArcMergeSpanSlots.inputs])
    have unsplitFits : ∀ s ∈ [slots.radius, slots.lo, slots.height, slots.endpointCursor,
        slots.centerCursor, slots.hi, slots.centers, slots.centers + 1, slots.centers + 2, slots.centers + 3],
        s < 2 ^ w := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | assumption | omega
    have hiFresh := heightClean slots.hi (by simp [LowerArcMergeSpanSlots.inputs])
    have endPtrFresh := heightClean slots.endpointCursor (by simp [LowerArcMergeSpanSlots.inputs])
    have centerPtrFresh := heightClean slots.centerCursor (by simp [LowerArcMergeSpanSlots.inputs])
    have unsplitFresh : ∀ s ∈ [slots.endpointCursor, slots.centerCursor, slots.hi,
        slots.centers, slots.centers + 1, slots.centers + 2, slots.centers + 3], s ≠ slots.height := by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
      | assumption
      | intro eq
        apply heightApart
        rw [← eq]
        exact ⟨by omega, by omega⟩
    have leftSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - left.1)^2 := by
      by_cases h : a ≤ c
      · simpa [left, h] using supportA
      · simpa [left, h] using supportB
    have rightSupport : ∀ x ∈ Icc lo hi, 0 ≤ R - (x - right.1)^2 := by
      by_cases h : a ≤ c
      · simpa [right, h] using supportB
      · simpa [right, h] using supportA
    obtain ⟨out, emit, _, e', c', written⟩ :=
      emitLowerArcUnsplit_steps (tape := tape) (cursor := cursor) wantMin unsplitFits unsplitFresh
        ((keep slots.radius (by simp [LowerArcMergeSpanSlots.inputs])).trans radiusCell)
        ((keep slots.lo (by simp [LowerArcMergeSpanSlots.inputs])).trans loCell)
        ((keep slots.hi (by simp [LowerArcMergeSpanSlots.inputs])).trans hiCell)
        saved.leftX saved.leftY saved.rightX saved.rightY
        ((keep slots.endpointCursor (by simp [LowerArcMergeSpanSlots.inputs])).trans endCell)
        ((keep slots.centerCursor (by simp [LowerArcMergeSpanSlots.inputs])).trans centerCell)
        positive leftSupport rightSupport (by omega) (by omega)
    have condition : prepared.reg 0 = some (.word 0) := by
      rw [splitBit, found]
      rfl
    let useLeft := lowerArcSpanUseLeft wantMin R lo hi left right
    have emitCost : (if useLeft then 56 else 57) ≤ 57 := by cases useLeft <;> decide
    have run : Exec tape program σ cursor (n + ((if useLeft then 56 else 57) + 2)) (.normal out cursor) :=
      Exec.seqNormal prepare (Exec.iteZeroNormal condition emit)
    let staged : BitVec w → Option (Value w) := fun addr ↦
      if addr = BitVec.ofNat w slots.height then some (.real (lowerCircularArc R left.1 left.2 ((lo + hi) / 2)))
      else prepared.memory addr
    have stagedKeep (s : ℕ) (width : s < 2 ^ w) (hs : s ∉ slots.scratch) :
        staged (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
      have neq : BitVec.ofNat w s ≠ BitVec.ofNat w slots.height := by
        intro equal
        have eq : s = slots.height := by
          simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, Nat.mod_eq_of_lt heightFits]
            using congrArg BitVec.toNat equal
        exact hs (Or.inr (by simp [eq]))
      simp [staged, neq, keepFrame s width hs]
    have result : pieces = [(hi, if useLeft then left else right)] := by rw [piecesEq, found]
    refine ⟨_, out, run, ?_, ?_, ?_, ⟨staged, stagedKeep, ?_⟩, by omega⟩
    · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
    · rw [result]
      exact e'
    · rw [result]
      exact c'
    · rw [result, written]
      change (fun addr ↦
        if addr = BitVec.ofNat w (center + 1) then some (.real (if useLeft then left.2 else right.2))
        else if addr = BitVec.ofNat w center then some (.real (if useLeft then left.1 else right.1))
        else if addr = BitVec.ofNat w endpoint then some (.real hi)
        else staged addr) = _
      by_cases selected : useLeft = true <;> simp [selected, writeArcSpanRecords]

#print axioms mergeLowerArcSpanRam_steps

end BaselineAudit
