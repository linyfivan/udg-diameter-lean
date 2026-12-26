module

public import EnvelopePairRamAudit
public import LowerEnvelopeScanProgramAudit
public import ArcEndCoalesceRamAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem PairCells.congr {w : ℕ} {before after : BitVec w → Option (Value w)} {Q : ℕ}
    {P : PairState} {lo R : ℝ}
    (same : ∀ i, i < 12 → after (BitVec.ofNat w (Q + i)) = before (BitVec.ofNat w (Q + i)))
    (cells : PairCells before Q P lo R) : PairCells after Q P lo R :=
  ⟨by simpa using (same 0 (by decide)).trans cells.pL, (same 1 (by decide)).trans cells.qL,
    (same 2 (by decide)).trans cells.lenPtr, (same 3 (by decide)).trans cells.outE,
    (same 4 (by decide)).trans cells.outC, (same 5 (by decide)).trans cells.outLen,
    (same 6 (by decide)).trans cells.stride, (same 7 (by decide)).trans cells.pairs,
    (same 8 (by decide)).trans cells.scrE, (same 9 (by decide)).trans cells.scrC,
    (same 10 (by decide)).trans cells.lo, (same 11 (by decide)).trans cells.radius⟩

public theorem copyWordCell_frame {w src dst : ℕ} {v : BitVec w} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (srcFits : src < 2 ^ w) (dstFits : dst < 2 ^ w)
    (cell : σ.memory (BitVec.ofNat w src) = some (.word v)) :
    ∃ out : Store w, Exec tape (copyWordCell src dst) σ cursor 4 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word v) ∧
      ∀ r : Register, r ≠ 0 → r ≠ 7 → out.reg r = σ.reg r := by
  obtain ⟨s1, e1, r0, m1, f1⟩ := loadRankArcControl_exec (σ := σ) (slot := src) (tape := tape)
    (cursor := cursor) 0 7 srcFits cell
  obtain ⟨s2, e2, m2, f2⟩ := storeRankArcControl_exec (σ := s1) (slot := dst) (tape := tape)
    (cursor := cursor) 0 7 (by decide) dstFits r0
  exact ⟨s2, Exec.seqNormal e1 e2, by rw [m2, m1]; rfl,
    fun r h0 h7 ↦ (f2 r h7).trans (f1 r h0 h7)⟩

@[expose] public def pairCount (W Q : ℕ) : Stmt :=
  .seq (loadRankArcControl 6 7 (W + 3))
    (.seq (loadRankArcControl 5 7 (Q + 8))
      (.seq (.prim (.wordBinary .sub 6 6 5))
        (.seq (.prim (.wordConst 5 1)) (.prim (.wordBinary .sub 6 6 5)))))

public theorem pairCount_exec {w W Q a n : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (wFits : W + 3 < 2 ^ w) (qFits : Q + 8 < 2 ^ w) (sumFits : a + n < 2 ^ w) (pos : 1 ≤ n)
    (cursorCell : σ.memory (BitVec.ofNat w (W + 3)) = some (.word (BitVec.ofNat w (a + n))))
    (baseCell : σ.memory (BitVec.ofNat w (Q + 8)) = some (.word (BitVec.ofNat w a))) :
    ∃ out : Store w, Exec tape (pairCount W Q) σ cursor 7 (.normal out cursor) ∧
      out.reg 6 = some (.word (BitVec.ofNat w (n - 1))) ∧ out.memory = σ.memory := by
  obtain ⟨s1, e1, r6, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := W + 3) (tape := tape)
    (cursor := cursor) 6 7 wFits cursorCell
  obtain ⟨s2, e2, r5, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := Q + 8) (tape := tape)
    (cursor := cursor) 5 7 qFits (by rw [m1]; exact baseCell)
  let s3 := s2.writeWord 6 (BitVec.ofNat w n)
  have e3 : Exec tape (.prim (.wordBinary .sub 6 6 5)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .sub 6 6 5 (a := BitVec.ofNat w (a + n)) (b := BitVec.ofNat w a)
      (by rw [f2 6 (by decide) (by decide)]; exact r6) r5
      (by
        simp only [evalWordBinary]
        rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega), Nat.add_sub_cancel_left])
  let s4 := s3.writeWord 5 (BitVec.ofNat w 1)
  have e4 : Exec tape (.prim (.wordConst 5 1)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordConst 5 (by omega)
  let s5 := s4.writeWord 6 (BitVec.ofNat w (n - 1))
  have e5 : Exec tape (.prim (.wordBinary .sub 6 6 5)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.wordBinary .sub 6 6 5 (a := BitVec.ofNat w n) (b := BitVec.ofNat w 1)
      (by simp [s4, s3, Store.writeWord]) (by simp [s4])
      (by simp only [evalWordBinary]; rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) pos])
  refine ⟨s5, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 e5))),
    by simp [s5], ?_⟩
  simp [s5, s4, s3, m2, m1]

@[expose] public def PairState.advance (P : PairState) : PairState :=
  ⟨P.pL + 2 * P.s, P.qL + 4 * P.s, P.lenPtr + 2, P.outE + 2 * P.s, P.outC + 4 * P.s, P.outLen + 1, P.s,
    P.pairs - 1, P.scrE, P.scrC⟩

@[expose] public def pairAdvance (Q : ℕ) : Stmt :=
  .seq (bumpCell Q Q (Q + 6) 2)
  (.seq (bumpCell (Q + 1) (Q + 1) (Q + 6) 4)
  (.seq (addConstCell (Q + 2) (Q + 2) 2)
  (.seq (bumpCell (Q + 3) (Q + 3) (Q + 6) 2)
  (.seq (bumpCell (Q + 4) (Q + 4) (Q + 6) 4)
  (.seq (addConstCell (Q + 5) (Q + 5) 1)
        (subConstCell (Q + 7) (Q + 7) 1))))))

public theorem pairAdvance_exec {w Q : ℕ} {P : PairState} {lo R : ℝ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (fits : Q + 12 < 2 ^ w) (pos : 1 ≤ P.pairs)
    (cells : PairCells σ.memory Q P lo R) :
    ∃ out : Store w, Exec tape (pairAdvance Q) σ cursor 58 (.normal out cursor) ∧
      PairCells out.memory Q P.advance lo R ∧
      ∀ a, a < 2 ^ w → (a < Q ∨ Q + 8 ≤ a) →
        out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
  have twoFits : 2 < 2 ^ w := by omega
  obtain ⟨s1, e1, m1⟩ := bumpCell_exec (σ := σ) (tape := tape) (cursor := cursor) (dst := Q) (aSlot := Q)
    (bSlot := Q + 6) (mult := 2) twoFits (by omega) (by omega) (by omega) cells.pL cells.stride
  obtain ⟨s2, e2, m2⟩ := bumpCell_exec (σ := s1) (tape := tape) (cursor := cursor) (dst := Q + 1)
    (aSlot := Q + 1) (bSlot := Q + 6) (mult := 4) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.qL)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.stride)
  obtain ⟨s3, e3, m3⟩ := addConstCell_exec (σ := s2) (tape := tape) (cursor := cursor) (dst := Q + 2)
    (aSlot := Q + 2) (k := 2) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.lenPtr)
  obtain ⟨s4, e4, m4⟩ := bumpCell_exec (σ := s3) (tape := tape) (cursor := cursor) (dst := Q + 3)
    (aSlot := Q + 3) (bSlot := Q + 6) (mult := 2) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.outE)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.stride)
  obtain ⟨s5, e5, m5⟩ := bumpCell_exec (σ := s4) (tape := tape) (cursor := cursor) (dst := Q + 4)
    (aSlot := Q + 4) (bSlot := Q + 6) (mult := 4) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.outC)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.stride)
  obtain ⟨s6, e6, m6⟩ := addConstCell_exec (σ := s5) (tape := tape) (cursor := cursor) (dst := Q + 5)
    (aSlot := Q + 5) (k := 1) (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.outLen)
  obtain ⟨s7, e7, m7⟩ := subConstCell_exec (σ := s6) (tape := tape) (cursor := cursor) (dst := Q + 7)
    (aSlot := Q + 7) (k := 1) (by omega) (by omega) (by omega) pos
    (by simp (disch := omega) only [m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.pairs)
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 e7)))))
  refine ⟨s7, run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, cellUpdate_other, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, m5, m4, m3, cellUpdate_other, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, m5, m4, cellUpdate_other, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, m5, cellUpdate_other, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, cellUpdate_other, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.stride
  · simp (disch := omega) only [m7, cellUpdate_same]; rfl
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.scrE
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.scrC
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.lo
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.radius
  · intro a aFits outside
    simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]

@[expose] public def pairFinish (W Q : ℕ) : Stmt :=
  .seq (copyWordCell (Q + 8) W)
  (.seq (copyWordCell (Q + 9) (W + 1))
  (.seq (copyWordCell (Q + 3) (W + 2))
  (.seq (pairCount W Q)
  (.seq (copyWordCell (Q + 4) (W + 3))
  (.seq (coalesceArcEndsProgram W)
  (.seq (storeDiffIndirect (W + 2) (Q + 3) (Q + 5)) (pairAdvance Q)))))))

@[expose] public def pairStep (wantMin : Bool) (W Q : ℕ) : Stmt :=
  .seq (pairPrepare W Q)
    (.seq (scanEnvelopeProgram wantMin ⟨W, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) (pairFinish W Q))

@[expose] public def pairWrites (W Q scrCap cap : ℕ) (P : PairState) : Set ℕ :=
  Ico W (W + 17) ∪ Ico Q (Q + 8) ∪ Ico P.scrE (P.scrE + scrCap) ∪ Ico P.scrC (P.scrC + 2 * scrCap) ∪
    Ico P.outE (P.outE + cap) ∪ Ico P.outC (P.outC + 2 * cap) ∪ {P.outLen}

set_option maxHeartbeats 4000000 in

public theorem pairStep_exec {w W Q scrCap cap : ℕ} {P : PairState} {wantMin : Bool}
    {lo R top : ℝ} {f g : ℝ → ℝ} {left right : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    {tape : BitTape} {cursor : ℕ}
    (workBelow : W + 17 ≤ Q) (lenAbove : Q + 12 ≤ P.lenPtr) (lenBelow : P.lenPtr + 2 ≤ P.scrE)
    (leftAbove : Q + 12 ≤ P.pL) (centersAbove : Q + 12 ≤ P.qL)
    (endsBelow : P.pL + 2 * P.s ≤ P.scrE) (centersBelow : P.qL + 4 * P.s ≤ P.scrE)
    (scratchOrdered : P.scrE + scrCap ≤ P.scrC) (scratchBelow : P.scrC + 2 * scrCap ≤ P.outE)
    (outOrdered : P.outE + cap ≤ P.outC) (outFits : P.outC + 2 * cap < 2 ^ w)
    (outLenAbove : Q + 12 ≤ P.outLen) (outLenBelow : P.outLen < P.scrE) (pairsPos : 1 ≤ P.pairs)
    (positive : lo < top) (leftFit : left.length ≤ P.s) (rightFit : right.length ≤ P.s)
    (scrRoom : 2 * (left.length + right.length) ≤ scrCap)
    (capRoom : (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo left right)).length ≤ cap)
    (leftValid : arcEndListValid (representsLowerHeight R f) lo top left)
    (rightValid : arcEndListValid (representsLowerHeight R g) lo top right)
    (cells : PairCells σ.memory Q P lo R)
    (leftLen : σ.memory (BitVec.ofNat w P.lenPtr) = some (.word (BitVec.ofNat w left.length)))
    (rightLen : σ.memory (BitVec.ofNat w (P.lenPtr + 1)) = some (.word (BitVec.ofNat w right.length)))
    (leftWords : ArcRecordWords σ.memory P.pL P.qL left)
    (rightWords : ArcRecordWords σ.memory (P.pL + P.s) (P.qL + 2 * P.s) right) :
    let result := coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo left right)
    ∃ (k : ℕ) (out : Store w), Exec tape (pairStep wantMin W Q) σ cursor k (.normal out cursor) ∧
      ArcRecordWords out.memory P.outE P.outC result ∧
      out.memory (BitVec.ofNat w P.outLen) = some (.word (BitVec.ofNat w result.length)) ∧
      PairCells out.memory Q P.advance lo R ∧
      arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo top
        result ∧
      result.length ≤ 2 * (left.length + right.length) ∧
      RankArcMemoryPreserved (pairWrites W Q scrCap cap P) σ.memory out.memory ∧
      k ≤ 302 * (left.length + right.length) + 140 := by
  intro result

  obtain ⟨s1, e1, c0, c2, c3, c4, c5, c6, c7, c8, c9, c10, keep1⟩ := pairPrepare_exec (σ := σ)
    (tape := tape) (cursor := cursor) (W := W) (Q := Q) (nL := left.length) (nR := right.length)
    (by omega) (by omega) (by omega) (by omega) cells leftLen rightLen
  have lw1 : ArcRecordWords s1.memory P.pL P.qL left :=
    ArcRecordWords.congr (fun a ha ↦ keep1 a (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) leftWords
  have rw1 : ArcRecordWords s1.memory (P.pL + P.s) (P.qL + 2 * P.s) right :=
    ArcRecordWords.congr (fun a ha ↦ keep1 a (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) rightWords

  have space : EnvelopeScanSpace w
      ⟨W, P.pL, P.qL, P.pL + P.s, P.qL + 2 * P.s, P.scrE, P.scrC, P.s, P.s, scrCap⟩ := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
  obtain ⟨k2, s2, run2, _, words2, cursor2, valid2, size2, kept2, cost2⟩ :=
    scanEnvelopeProgram_steps (wantMin := wantMin) (R := R) (lo := lo) (top := top) (f := f) (g := g)
      (tape := tape) (cursor := cursor) space leftFit rightFit scrRoom leftValid rightValid c0 c2 c3 c4
      c5 c6 c7 c8 c9 c10 lw1 rw1
  have scanRun : Exec tape (scanEnvelopeProgram wantMin ⟨W, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) s1 cursor k2
      (.normal s2 cursor) := run2
  have notScan : ∀ a, (a < W ∨ W + 17 ≤ a) → (a < P.scrE ∨ P.scrE + scrCap ≤ a) →
      (a < P.scrC ∨ P.scrC + 2 * scrCap ≤ a) →
      a ∉ EnvelopeScanLayout.writes ⟨W, P.pL, P.qL, P.pL + P.s, P.qL + 2 * P.s, P.scrE, P.scrC, P.s,
        P.s, scrCap⟩ := by
    intro a h1 h2 h3
    simp only [EnvelopeScanLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt]
    omega
  have ne : mergeLowerEnvelopeLists wantMin R lo left right ≠ [] := by
    intro h
    rw [h] at valid2
    exact positive.ne valid2
  obtain ⟨first, rest, hfr⟩ := List.exists_cons_of_ne_nil ne
  have lenM : (mergeLowerEnvelopeLists wantMin R lo left right).length = rest.length + 1 := by
    rw [hfr]; simp
  have cells2 : PairCells s2.memory Q P lo R := PairCells.congr (fun i hi ↦ by
      rw [kept2 (Q + i) (by omega) (notScan _ (by omega) (by omega) (by omega)),
        keep1 (Q + i) (by omega) (by omega)]) cells

  obtain ⟨s3, e3, m3⟩ := copyWordCell_exec (σ := s2) (tape := tape) (cursor := cursor)
    (src := Q + 8) (dst := W) (by omega) (by omega) cells2.scrE
  obtain ⟨s4, e4, m4⟩ := copyWordCell_exec (σ := s3) (tape := tape) (cursor := cursor)
    (src := Q + 9) (dst := W + 1) (by omega) (by omega)
    (by simp (disch := omega) only [m3, cellUpdate_other]; exact cells2.scrC)
  obtain ⟨s5, e5, m5⟩ := copyWordCell_exec (σ := s4) (tape := tape) (cursor := cursor)
    (src := Q + 3) (dst := W + 2) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, cellUpdate_other]; exact cells2.outE)
  obtain ⟨s6, e6, s6r6, m6⟩ := pairCount_exec (σ := s5) (tape := tape) (cursor := cursor) (W := W) (Q := Q)
    (a := P.scrE) (n := (mergeLowerEnvelopeLists wantMin R lo left right).length) (by omega) (by omega)
    (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, cellUpdate_other]; exact cursor2)
    (by simp (disch := omega) only [m5, m4, m3, cellUpdate_other]; exact cells2.scrE)
  obtain ⟨s7, e7, m7, f7⟩ := copyWordCell_frame (σ := s6) (tape := tape) (cursor := cursor)
    (src := Q + 4) (dst := W + 3) (by omega) (by omega)
    (by simp (disch := omega) only [m6, m5, m4, m3, cellUpdate_other]; exact cells2.outC)
  have back7 : ∀ a, a < 2 ^ w → (a < W ∨ W + 4 ≤ a) →
      s7.memory (BitVec.ofNat w a) = s2.memory (BitVec.ofNat w a) := by
    intro a aFits h
    simp (disch := omega) only [m7, m6, m5, m4, m3, cellUpdate_other]
  rw [hfr] at words2 lenM size2
  have restLen : rest.length + 1 ≤ scrCap := by simp only [List.length_cons] at size2; omega

  have space2 : CoalesceSpace w ⟨W, P.scrE, P.scrC, P.outE, P.outC, scrCap, cap⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
  have input7 : ArcRecordWords s7.memory P.scrE P.scrC (first :: rest) :=
    ArcRecordWords.congr (fun a ha ↦ by
      simp only [List.length_cons] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact back7 a (by omega) (by omega)) words2
  obtain ⟨k8, s8, run8, _, words8, ptr8, kept8, cost8⟩ :=
    coalesceArcEndsProgram_steps (L := ⟨W, P.scrE, P.scrC, P.outE, P.outC, scrCap, cap⟩)
      (first := first) (rest := rest) (σ := s7) (tape := tape) (cursor := cursor) space2
      (show rest.length + 1 ≤ scrCap from restLen)
      (show (coalesceArcEnds (first :: rest)).length ≤ cap by rw [← hfr]; exact capRoom) input7
      (by simp (disch := omega) only [m7, m6, m5, m4, m3, cellUpdate_other, cellUpdate_same])
      (by simp (disch := omega) only [m7, m6, m5, m4, cellUpdate_other, cellUpdate_same])
      (by simp (disch := omega) only [m7, m6, m5, cellUpdate_other, cellUpdate_same])
      (by simp (disch := omega) only [m7, cellUpdate_same])
      (by rw [f7 6 (by decide) (by decide), s6r6, hfr]; simp)
  have resultEq : coalesceArcEnds (first :: rest) = result := by
    show coalesceArcEnds (first :: rest) = coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo left right)
    rw [hfr]
  rw [resultEq] at words8 ptr8
  have resLen : result.length ≤ cap := capRoom
  have notCoalesce : ∀ a, (a < W ∨ W + 4 ≤ a) → (a < P.outE ∨ P.outE + cap ≤ a) →
      (a < P.outC ∨ P.outC + 2 * cap ≤ a) →
      a ∉ CoalesceLayout.writes ⟨W, P.scrE, P.scrC, P.outE, P.outC, scrCap, cap⟩ := by
    intro a h1 h2 h3
    simp only [CoalesceLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt]
    omega
  have back8 : ∀ i, i < 12 → s8.memory (BitVec.ofNat w (Q + i)) = s2.memory (BitVec.ofNat w (Q + i)) := by
    intro i hi
    rw [kept8 (Q + i) (by omega) (notCoalesce _ (by omega) (by omega) (by omega)),
      back7 (Q + i) (by omega) (by omega)]

  obtain ⟨s9, e9, m9⟩ := storeDiffIndirect_exec (σ := s8) (tape := tape) (cursor := cursor)
    (aSlot := W + 2) (bSlot := Q + 3) (ptrSlot := Q + 5) (a := P.outE + result.length) (b := P.outE)
    (p := P.outLen) (by omega) (by omega) (by omega) (by omega) (by omega) ptr8
    (by rw [back8 3 (by decide)]; exact cells2.outE) (by rw [back8 5 (by decide)]; exact cells2.outLen)
  rw [Nat.add_sub_cancel_left] at m9
  have cells9 : PairCells s9.memory Q P lo R := PairCells.congr (fun i hi ↦ by
      rw [m9, cellUpdate_other _ _ (by omega) (by omega) (by omega), back8 i hi]) cells2

  obtain ⟨s10, e10, cells10, keep10⟩ := pairAdvance_exec (σ := s9) (tape := tape) (cursor := cursor)
    (by omega) pairsPos cells9
  have run : Exec tape (pairStep wantMin W Q) σ cursor
      (55 + (k2 + (4 + (4 + (4 + (7 + (4 + (k8 + (8 + 58))))))))) (.normal s10 cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal scanRun (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5
      (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal run8 (Exec.seqNormal e9 e10))))))))
  obtain ⟨validC, sublist, _⟩ := coalesceArcEnds_spec _ lo top _ valid2
  refine ⟨_, s10, run, ?_, ?_, cells10, validC, ?_, ?_, ?_⟩
  · refine ArcRecordWords.congr (fun a ha ↦ ?_) words8
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [keep10 a (by omega) (by omega), m9, cellUpdate_other _ _ (by omega) (by omega) (by omega)]
  · rw [keep10 _ (by omega) (by omega), m9, cellUpdate_same]
  · calc result.length ≤ (mergeLowerEnvelopeLists wantMin R lo left right).length := sublist.length_le
      _ = rest.length + 1 := by rw [hfr]; simp
      _ ≤ 2 * (left.length + right.length) := by simp only [List.length_cons] at size2; omega
  · intro a aFits clean
    simp only [pairWrites, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, not_or, not_and_or,
      not_le, not_lt] at clean
    rw [keep10 a aFits (by omega), m9, cellUpdate_other _ _ aFits (by omega) (by omega),
      kept8 a aFits (notCoalesce a (by omega) (by omega) (by omega)), back7 a aFits (by omega),
      kept2 a aFits (notScan a (by omega) (by omega) (by omega)), keep1 a aFits (by omega)]
  · simp only [List.length_cons] at size2
    omega

#print axioms PairCells.congr
#print axioms copyWordCell_frame
#print axioms pairCount_exec
#print axioms pairAdvance_exec
#print axioms pairStep_exec

end BaselineAudit
