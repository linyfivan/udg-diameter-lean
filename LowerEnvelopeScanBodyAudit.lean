module

public import LowerEnvelopeScanRamAudit
public import LowerArcSpanPiecesAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def envelopeSlots (work : ℕ) : EnvelopeScanSlots :=
  { span := { lo := work, hi := work + 1, radius := work + 2, centers := work + 11,
              cut := work + 15, height := work + 16, endpointCursor := work + 3,
              centerCursor := work + 4 },
    leftEnd := work + 5, leftCenter := work + 6, leftCount := work + 7,
    rightEnd := work + 8, rightCenter := work + 9, rightCount := work + 10 }

public structure EnvelopeScanLayout where
  work : ℕ
  leftEnds : ℕ
  leftCenters : ℕ
  rightEnds : ℕ
  rightCenters : ℕ
  outEnds : ℕ
  outCenters : ℕ
  leftCap : ℕ
  rightCap : ℕ
  outCap : ℕ

@[expose] public def EnvelopeScanLayout.writes (L : EnvelopeScanLayout) : Set ℕ :=
  Ico L.work (L.work + 17) ∪ Ico L.outEnds (L.outEnds + L.outCap) ∪
    Ico L.outCenters (L.outCenters + 2 * L.outCap)

public structure EnvelopeScanSpace (w : ℕ) (L : EnvelopeScanLayout) : Prop where
  inputsAboveWork : L.work + 17 ≤ L.leftEnds ∧ L.work + 17 ≤ L.leftCenters ∧
    L.work + 17 ≤ L.rightEnds ∧ L.work + 17 ≤ L.rightCenters
  inputsBelowOut : L.leftEnds + L.leftCap ≤ L.outEnds ∧ L.leftCenters + 2 * L.leftCap ≤ L.outEnds ∧
    L.rightEnds + L.rightCap ≤ L.outEnds ∧ L.rightCenters + 2 * L.rightCap ≤ L.outEnds
  outOrdered : L.outEnds + L.outCap ≤ L.outCenters
  outCentersFit : L.outCenters + 2 * L.outCap < 2 ^ w
  wordFits : 3 < 2 ^ w

public structure EnvelopeScanReady {w : ℕ} (L : EnvelopeScanLayout) (wantMin : Bool) (R top : ℝ)
    (f g : ℝ → ℝ) (total : List (ℝ × (ℝ × ℝ))) (ls rs : List (ℝ × (ℝ × ℝ))) (prev : ℝ)
    (emitted : List (ℝ × (ℝ × ℝ))) (pL qL pR qR : ℕ) (memory : BitVec w → Option (Value w)) : Prop where
  lo : memory (BitVec.ofNat w L.work) = some (.real prev)
  radius : memory (BitVec.ofNat w (L.work + 2)) = some (.real R)
  endCursor : memory (BitVec.ofNat w (L.work + 3)) =
    some (.word (BitVec.ofNat w (L.outEnds + emitted.length)))
  centerCursor : memory (BitVec.ofNat w (L.work + 4)) =
    some (.word (BitVec.ofNat w (L.outCenters + 2 * emitted.length)))
  leftEnd : memory (BitVec.ofNat w (L.work + 5)) = some (.word (BitVec.ofNat w pL))
  leftCenter : memory (BitVec.ofNat w (L.work + 6)) = some (.word (BitVec.ofNat w qL))
  leftCount : memory (BitVec.ofNat w (L.work + 7)) = some (.word (BitVec.ofNat w ls.length))
  rightEnd : memory (BitVec.ofNat w (L.work + 8)) = some (.word (BitVec.ofNat w pR))
  rightCenter : memory (BitVec.ofNat w (L.work + 9)) = some (.word (BitVec.ofNat w qR))
  rightCount : memory (BitVec.ofNat w (L.work + 10)) = some (.word (BitVec.ofNat w rs.length))
  leftWords : ArcRecordWords memory pL qL ls
  rightWords : ArcRecordWords memory pR qR rs
  outWords : ArcRecordWords memory L.outEnds L.outCenters emitted
  leftIn : L.leftEnds ≤ pL ∧ pL + ls.length ≤ L.leftEnds + L.leftCap ∧
    L.leftCenters ≤ qL ∧ qL + 2 * ls.length ≤ L.leftCenters + 2 * L.leftCap
  rightIn : L.rightEnds ≤ pR ∧ pR + rs.length ≤ L.rightEnds + L.rightCap ∧
    L.rightCenters ≤ qR ∧ qR + 2 * rs.length ≤ L.rightCenters + 2 * L.rightCap
  room : emitted.length + 2 * (ls.length + rs.length) ≤ L.outCap
  leftValid : arcEndListValid (representsLowerHeight R f) prev top ls
  rightValid : arcEndListValid (representsLowerHeight R g) prev top rs
  owed : emitted ++ scanLowerEnvelopes wantMin R prev ls rs = total

public theorem cellUpdate_apply {w s slot : ℕ} (memory : BitVec w → Option (Value w)) (v : Value w)
    (sFits : s < 2 ^ w) (slotFits : slot < 2 ^ w) :
    cellUpdate memory slot v (BitVec.ofNat w s) = if s = slot then some v else memory (BitVec.ofNat w s) := by
  by_cases h : s = slot
  · subst h; simp [cellUpdate]
  · rw [cellUpdate_other _ _ sFits slotFits h, ite_eq_right h]

public theorem advancedCells_apply {w s e c n p q k : ℕ} (memory : BitVec w → Option (Value w))
    (sFits : s < 2 ^ w) (eFits : e < 2 ^ w) (cFits : c < 2 ^ w) (nFits : n < 2 ^ w) :
    advancedCells memory e c n p q k (BitVec.ofNat w s) =
      if s = n then some (.word (BitVec.ofNat w (k - 1)))
      else if s = c then some (.word (BitVec.ofNat w (q + 2)))
      else if s = e then some (.word (BitVec.ofNat w (p + 1))) else memory (BitVec.ofNat w s) := by
  simp only [advancedCells, cellUpdate_apply _ _ sFits nFits, cellUpdate_apply _ _ sFits cFits,
    cellUpdate_apply _ _ sFits eFits]

public theorem advanceScanMemory_other {w work s : ℕ} (memory : BitVec w → Option (Value w))
    (a b : ℝ) (pL qL nL pR qR nR : ℕ) (fits : work + 17 < 2 ^ w) (sFits : s < 2 ^ w)
    (away : s < work + 5 ∨ work + 10 < s) :
    advanceScanMemory (envelopeSlots work) memory a b pL qL nL pR qR nR (BitVec.ofNat w s) =
      memory (BitVec.ofNat w s) := by
  unfold advanceScanMemory
  simp only [envelopeSlots]
  split_ifs <;>
    simp (disch := omega) only [advancedCells_apply, ite_false, show s ≠ work + 5 by omega,
      show s ≠ work + 6 by omega, show s ≠ work + 7 by omega, show s ≠ work + 8 by omega,
      show s ≠ work + 9 by omega, show s ≠ work + 10 by omega]

public theorem advanceScanMemory_controls {w work pL qL nL pR qR nR : ℕ}
    {memory : BitVec w → Option (Value w)} (a b : ℝ) (fits : work + 17 < 2 ^ w)
    (c5 : memory (BitVec.ofNat w (work + 5)) = some (.word (BitVec.ofNat w pL)))
    (c6 : memory (BitVec.ofNat w (work + 6)) = some (.word (BitVec.ofNat w qL)))
    (c7 : memory (BitVec.ofNat w (work + 7)) = some (.word (BitVec.ofNat w nL)))
    (c8 : memory (BitVec.ofNat w (work + 8)) = some (.word (BitVec.ofNat w pR)))
    (c9 : memory (BitVec.ofNat w (work + 9)) = some (.word (BitVec.ofNat w qR)))
    (c10 : memory (BitVec.ofNat w (work + 10)) = some (.word (BitVec.ofNat w nR))) :
    let M := advanceScanMemory (envelopeSlots work) memory a b pL qL nL pR qR nR
    M (BitVec.ofNat w (work + 5)) = some (.word (BitVec.ofNat w (if b < a then pL else pL + 1))) ∧
    M (BitVec.ofNat w (work + 6)) = some (.word (BitVec.ofNat w (if b < a then qL else qL + 2))) ∧
    M (BitVec.ofNat w (work + 7)) = some (.word (BitVec.ofNat w (if b < a then nL else nL - 1))) ∧
    M (BitVec.ofNat w (work + 8)) = some (.word (BitVec.ofNat w (if a < b then pR else pR + 1))) ∧
    M (BitVec.ofNat w (work + 9)) = some (.word (BitVec.ofNat w (if a < b then qR else qR + 2))) ∧
    M (BitVec.ofNat w (work + 10)) = some (.word (BitVec.ofNat w (if a < b then nR else nR - 1))) := by
  intro M
  have f5 : work + 5 < 2 ^ w := by omega
  have f6 : work + 6 < 2 ^ w := by omega
  have f7 : work + 7 < 2 ^ w := by omega
  have f8 : work + 8 < 2 ^ w := by omega
  have f9 : work + 9 < 2 ^ w := by omega
  have f10 : work + 10 < 2 ^ w := by omega
  by_cases h1 : b < a <;> by_cases h2 : a < b <;>
    simp [M, advanceScanMemory, envelopeSlots, h1, h2, advancedCells_apply, f5, f6, f7, f8, f9, f10,
      c5, c6, c7, c8, c9, c10]

public theorem arcEndListValid_trim {A : Type*} {P : A → ℝ → Prop} {lo start hi : ℝ}
    {head : ℝ × A} {rest : List (ℝ × A)} (valid : arcEndListValid P lo hi (head :: rest))
    (after : lo ≤ start) (before : start < head.1) : arcEndListValid P start hi (head :: rest) :=
  ⟨before, valid.2.1, fun x hx ↦ valid.2.2.1 x ⟨after.trans hx.1, hx.2⟩, valid.2.2.2⟩

public theorem mergeLowerArcSpan_length_le (wantMin : Bool) (R lo hi : ℝ) (a b : ℝ × ℝ) :
    (mergeLowerArcSpan wantMin R lo hi a b).length ≤ 2 := by
  unfold mergeLowerArcSpan
  split <;> rw [mergeOrderedLowerArcSpan_eq_cases] <;> split <;> simp

@[expose] public def scanBody (wantMin : Bool) (S : EnvelopeScanSlots) : Stmt :=
  .seq (storeScanStop S) (.seq (loadScanCenters S) (.seq (mergeLowerArcSpanRam wantMin S.span)
    (.seq (saveScanCursors S) (.seq (advanceScan S) (scanFlag S)))))

set_option maxHeartbeats 4000000 in

public theorem scanBody_step {w pL qL pR qR : ℕ} {L : EnvelopeScanLayout} {wantMin : Bool}
    {R top prev : ℝ} {f g : ℝ → ℝ} {total emitted ls rs : List (ℝ × (ℝ × ℝ))} {l r : ℝ × (ℝ × ℝ)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : EnvelopeScanSpace w L)
    (ready : EnvelopeScanReady L wantMin R top f g total (l :: ls) (r :: rs) prev emitted pL qL pR qR σ.memory) :
    let next := scanAdvance l r ls rs
    let pieces := mergeLowerArcSpan wantMin R prev (min l.1 r.1) l.2 r.2
    ∃ (k : ℕ) (out : Store w) (pL' qL' pR' qR' : ℕ),
      Exec tape (scanBody wantMin (envelopeSlots L.work)) σ cursor k (.normal out cursor) ∧ k ≤ 204 ∧
      EnvelopeScanReady L wantMin R top f g total next.1 next.2 (min l.1 r.1) (emitted ++ pieces)
        pL' qL' pR' qR' out.memory ∧
      (∃ v : BitVec w, out.reg 7 = some (.word v) ∧ (v = 0 ↔ next.1 = [] ∨ next.2 = [])) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory := by
  intro next pieces
  obtain ⟨loC, radC, endC, cenC, leC, lcC, lnC, reC, rcC, rnC, lW, rW, oW, lIn, rIn, room, lV, rV, owed⟩ := ready
  have lWords := lW
  have rWords := rW
  rcases l with ⟨a, x1, y1⟩
  rcases r with ⟨b, x2, y2⟩
  obtain ⟨aCell, x1Cell, y1Cell, lTail⟩ := lW
  obtain ⟨bCell, x2Cell, y2Cell, rTail⟩ := rW
  simp only [List.length_cons] at lnC rnC lIn rIn room
  obtain ⟨w1, w2, w3, w4⟩ := space.inputsAboveWork
  obtain ⟨o1, o2, o3, o4⟩ := space.inputsBelowOut
  have o5 := space.outOrdered
  have oCF := space.outCentersFit
  have three := space.wordFits
  have wf : L.work + 17 < 2 ^ w := by omega
  let m := min a b
  let E := L.outEnds + emitted.length
  let C := L.outCenters + 2 * emitted.length
  have pieceCount : pieces.length ≤ 2 := mergeLowerArcSpan_length_le _ _ _ _ _ _

  obtain ⟨k1, s1, e1, c1, m1⟩ := storeScanStop_exec (S := envelopeSlots L.work) (tape := tape)
    (cursor := cursor) (a := a) (b := b) (by omega) (show L.work + 5 < 2 ^ w by omega)
    (show L.work + 8 < 2 ^ w by omega) (show L.work + 1 < 2 ^ w by omega) leC reC aCell bCell
  change s1.memory = cellUpdate σ.memory (L.work + 1) (.real m) at m1
  have read1 (s : ℕ) (sF : s < 2 ^ w) (ne : s ≠ L.work + 1) : s1.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    rw [m1, cellUpdate_other _ _ sF (by omega) ne]

  obtain ⟨s2, e2, r20, r21, r22, r23, r24, m2⟩ := loadScanCenters_exec (S := envelopeSlots L.work)
    (tape := tape) (cursor := cursor) (by omega) (show L.work + 6 < 2 ^ w by omega)
    (show L.work + 9 < 2 ^ w by omega) (show L.work + 2 < 2 ^ w by omega)
    ((read1 (L.work + 6) (by omega) (by omega)).trans lcC) ((read1 (L.work + 9) (by omega) (by omega)).trans rcC)
    (by rw [read1 _ (by omega) (by omega)]; exact x1Cell) (by rw [read1 _ (by omega) (by omega)]; exact y1Cell)
    (by rw [read1 _ (by omega) (by omega)]; exact x2Cell) (by rw [read1 _ (by omega) (by omega)]; exact y2Cell)
    ((read1 (L.work + 2) (by omega) (by omega)).trans radC)

  have positive : prev < m := lt_min lV.1 rV.1
  obtain ⟨k3, s3, e3, _, r30, r31, ⟨sm, smAgree, m3⟩, c3⟩ :=
    mergeLowerArcSpanRam_steps (tape := tape) (cursor := cursor) (endpoint := E) (center := C)
      (lo := prev) (hi := m) wantMin (envelopeSlots L.work).span
      (by intro s hs; simp [envelopeSlots, LowerArcMergeSpanSlots.inputs] at hs; omega)
      (show L.work + 11 + 3 < 2 ^ w by omega) (show L.work + 15 < 2 ^ w by omega)
      (show L.work + 16 < 2 ^ w by omega)
      (by
        intro s hs
        simp [envelopeSlots, LowerArcMergeSpanSlots.inputs, LowerArcMergeSpanSlots.scratch,
          LowerArcMergeSpanSlots.frame] at hs ⊢
        omega)
      (by simp only [envelopeSlots, LowerArcMergeSpanSlots.frame, Set.mem_Ico]; omega)
      (by simp only [envelopeSlots, LowerArcMergeSpanSlots.frame, Set.mem_Ico]; omega)
      (by rw [m2]; exact (read1 L.work (by omega) (by omega)).trans loC)
      (by rw [m2, m1]; exact cellUpdate_same _ _ _)
      (by rw [m2]; exact (read1 (L.work + 2) (by omega) (by omega)).trans radC)
      (by rw [m2]; exact (read1 (L.work + 3) (by omega) (by omega)).trans endC)
      (by rw [m2]; exact (read1 (L.work + 4) (by omega) (by omega)).trans cenC)
      r20 r21 r22 r23 r24 positive
      (fun x hx ↦ (lV.2.2.1 x ⟨hx.1, hx.2.trans (min_le_left a b)⟩).1)
      (fun x hx ↦ (rV.2.2.1 x ⟨hx.1, hx.2.trans (min_le_right a b)⟩).1)
      (by
        rw [Set.disjoint_left]
        intro s hs ht
        simp only [envelopeSlots, LowerArcMergeSpanSlots.frame, Set.mem_union, Set.mem_singleton_iff,
          Set.mem_Ico, Set.mem_insert_iff] at hs ht
        omega)
      (by omega) (by omega)
  change s3.memory = writeArcSpanRecords E C sm pieces at m3
  have read3 (s : ℕ) (sF : s < 2 ^ w) (notScratch : s < L.work + 11 ∨ L.work + 17 ≤ s)
      (notE : s < E ∨ E + pieces.length ≤ s) (notC : s < C ∨ C + 2 * pieces.length ≤ s) :
      s3.memory (BitVec.ofNat w s) = s2.memory (BitVec.ofNat w s) := by
    rw [m3, writeArcSpanRecords_preserves pieces (by omega) (by omega) sF
      (by simp only [Set.mem_Ico]; omega) (by simp only [Set.mem_Ico]; omega)]
    apply smAgree s sF
    simp only [envelopeSlots, LowerArcMergeSpanSlots.scratch, LowerArcMergeSpanSlots.frame, Set.mem_union,
      Set.mem_Ico, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

  obtain ⟨s4, e4, m4⟩ := saveScanCursors_exec (S := envelopeSlots L.work) (tape := tape) (cursor := cursor)
    (show L.work + 3 < 2 ^ w by omega) (show L.work + 4 < 2 ^ w by omega)
    (show L.work + 1 < 2 ^ w by omega) (show L.work < 2 ^ w by omega)
    (show L.work + 1 ≠ L.work + 3 by omega) (show L.work + 1 ≠ L.work + 4 by omega) r30 r31
    (by
      show s3.memory (BitVec.ofNat w (L.work + 1)) = _
      rw [read3 _ (by omega) (by omega) (by omega) (by omega), m2, m1]
      exact cellUpdate_same _ _ _)
  change s4.memory = cellUpdate (cellUpdate (cellUpdate s3.memory (L.work + 3)
      (.word (BitVec.ofNat w (E + pieces.length)))) (L.work + 4) (.word (BitVec.ofNat w (C + 2 * pieces.length))))
      L.work (.real m) at m4
  have read4 (s : ℕ) (sF : s < 2 ^ w) (ne0 : s ≠ L.work) (ne3 : s ≠ L.work + 3) (ne4 : s ≠ L.work + 4) :
      s4.memory (BitVec.ofNat w s) = s3.memory (BitVec.ofNat w s) := by
    rw [m4, cellUpdate_other _ _ sF (by omega) ne0, cellUpdate_other _ _ sF (by omega) ne4,
      cellUpdate_other _ _ sF (by omega) ne3]

  have back4 (s : ℕ) (sF : s < 2 ^ w) (notWork : s < L.work ∨ L.work + 17 ≤ s ∨ (L.work + 5 ≤ s ∧ s ≤ L.work + 10)
        ∨ s = L.work + 2)
      (notE : s < E ∨ E + pieces.length ≤ s) (notC : s < C ∨ C + 2 * pieces.length ≤ s) :
      s4.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    rw [read4 s sF (by omega) (by omega) (by omega), read3 s sF (by omega) notE notC, m2,
      read1 s sF (by omega)]

  obtain ⟨k5, s5, e5, c5, m5⟩ := advanceScan_exec (S := envelopeSlots L.work) (tape := tape) (cursor := cursor)
    (a := a) (b := b) (pL := pL) (qL := qL) (nL := ls.length + 1) (pR := pR) (qR := qR) (nR := rs.length + 1)
    (by omega) (by intro s hs; simp [envelopeSlots] at hs; omega) (by simp [envelopeSlots])
    (by omega) (by omega) (by omega) (by omega)
    ((back4 (L.work + 5) (by omega) (by omega) (by omega) (by omega)).trans leC)
    ((back4 (L.work + 6) (by omega) (by omega) (by omega) (by omega)).trans lcC)
    ((back4 (L.work + 7) (by omega) (by omega) (by omega) (by omega)).trans lnC)
    ((back4 (L.work + 8) (by omega) (by omega) (by omega) (by omega)).trans reC)
    ((back4 (L.work + 9) (by omega) (by omega) (by omega) (by omega)).trans rcC)
    ((back4 (L.work + 10) (by omega) (by omega) (by omega) (by omega)).trans rnC)
    ((back4 pL (by omega) (by omega) (by omega) (by omega)).trans aCell)
    ((back4 pR (by omega) (by omega) (by omega) (by omega)).trans bCell)
  have controls := advanceScanMemory_controls (memory := s4.memory) (work := L.work)
    (pL := pL) (qL := qL) (nL := ls.length + 1) (pR := pR) (qR := qR) (nR := rs.length + 1) a b wf
    ((back4 (L.work + 5) (by omega) (by omega) (by omega) (by omega)).trans leC)
    ((back4 (L.work + 6) (by omega) (by omega) (by omega) (by omega)).trans lcC)
    ((back4 (L.work + 7) (by omega) (by omega) (by omega) (by omega)).trans lnC)
    ((back4 (L.work + 8) (by omega) (by omega) (by omega) (by omega)).trans reC)
    ((back4 (L.work + 9) (by omega) (by omega) (by omega) (by omega)).trans rcC)
    ((back4 (L.work + 10) (by omega) (by omega) (by omega) (by omega)).trans rnC)
  rw [← m5] at controls
  obtain ⟨c55, c56, c57, c58, c59, c510⟩ := controls
  have read5 (s : ℕ) (sF : s < 2 ^ w) (away : s < L.work + 5 ∨ L.work + 10 < s) :
      s5.memory (BitVec.ofNat w s) = s4.memory (BitVec.ofNat w s) := by
    rw [m5]
    exact advanceScanMemory_other _ _ _ _ _ _ _ _ _ wf sF away

  let nL' := if b < a then ls.length + 1 else ls.length + 1 - 1
  let nR' := if a < b then rs.length + 1 else rs.length + 1 - 1
  obtain ⟨s6, e6, m6, v, r7, flag⟩ := scanFlag_exec (S := envelopeSlots L.work) (tape := tape) (cursor := cursor)
    (nL := nL') (nR := nR') (by omega) (show L.work + 7 < 2 ^ w by omega) (show L.work + 10 < 2 ^ w by omega)
    (by dsimp only [nL']; split <;> omega) (by dsimp only [nR']; split <;> omega) c57 c510
  have run : Exec tape (scanBody wantMin (envelopeSlots L.work)) σ cursor (k1 + (13 + (k3 + (8 + (k5 + 8)))))
      (.normal s6 cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5 e6))))

  have whole (s : ℕ) (sF : s < 2 ^ w) (notWork : s < L.work ∨ L.work + 17 ≤ s)
      (notE : s < E ∨ E + pieces.length ≤ s) (notC : s < C ∨ C + 2 * pieces.length ≤ s) :
      s6.memory (BitVec.ofNat w s) = σ.memory (BitVec.ofNat w s) := by
    rw [m6, read5 s sF (by omega), back4 s sF (by omega) notE notC]
  have moveLeft {p q : ℕ} {xs : List (ℝ × (ℝ × ℝ))} (lo1 : L.leftEnds ≤ p)
      (hi1 : p + xs.length ≤ L.leftEnds + L.leftCap) (lo2 : L.leftCenters ≤ q)
      (hi2 : q + 2 * xs.length ≤ L.leftCenters + 2 * L.leftCap) (words : ArcRecordWords σ.memory p q xs) :
      ArcRecordWords s6.memory p q xs := by
    refine ArcRecordWords.congr (fun s hs ↦ ?_) words
    simp only [Set.mem_Ico] at hs
    exact whole s (by omega) (by omega) (by omega) (by omega)
  have moveRight {p q : ℕ} {xs : List (ℝ × (ℝ × ℝ))} (lo1 : L.rightEnds ≤ p)
      (hi1 : p + xs.length ≤ L.rightEnds + L.rightCap) (lo2 : L.rightCenters ≤ q)
      (hi2 : q + 2 * xs.length ≤ L.rightCenters + 2 * L.rightCap) (words : ArcRecordWords σ.memory p q xs) :
      ArcRecordWords s6.memory p q xs := by
    refine ArcRecordWords.congr (fun s hs ↦ ?_) words
    simp only [Set.mem_Ico] at hs
    exact whole s (by omega) (by omega) (by omega) (by omega)
  have outNew : ArcRecordWords s6.memory L.outEnds L.outCenters (emitted ++ pieces) := by
    apply arcRecordWords_append
    · refine ArcRecordWords.congr (fun s hs ↦ ?_) oW
      simp only [Set.mem_Ico] at hs
      exact whole s (by omega) (by omega) (by omega) (by omega)
    · have fresh := writeArcSpanRecords_words (memory := sm) (endpoint := E) (center := C) pieces
        (by omega) (by omega) (by rw [Set.disjoint_left]; intro s hs ht; simp only [Set.mem_Ico] at hs ht; omega)
      rw [← m3] at fresh
      refine ArcRecordWords.congr (fun s hs ↦ ?_) fresh
      simp only [Set.mem_Ico] at hs
      rw [m6, read5 s (by omega) (by omega), read4 s (by omega) (by omega) (by omega) (by omega)]
  have lo6 : s6.memory (BitVec.ofNat w L.work) = some (.real m) := by
    rw [m6, read5 _ (by omega) (by omega), m4, cellUpdate_same]
  have radius6 : s6.memory (BitVec.ofNat w (L.work + 2)) = some (.real R) := by
    rw [m6, read5 _ (by omega) (by omega), back4 _ (by omega) (by omega) (by omega) (by omega)]
    exact radC
  have end6 : s6.memory (BitVec.ofNat w (L.work + 3)) =
      some (.word (BitVec.ofNat w (L.outEnds + (emitted ++ pieces).length))) := by
    rw [m6, read5 _ (by omega) (by omega), m4, cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega), cellUpdate_same, List.length_append, ← Nat.add_assoc]
  have center6 : s6.memory (BitVec.ofNat w (L.work + 4)) =
      some (.word (BitVec.ofNat w (L.outCenters + 2 * (emitted ++ pieces).length))) := by
    rw [m6, read5 _ (by omega) (by omega), m4, cellUpdate_other _ _ (by omega) (by omega) (by omega),
      cellUpdate_same, List.length_append, Nat.mul_add, ← Nat.add_assoc]
  have owed' : (emitted ++ pieces) ++ scanLowerEnvelopes wantMin R m next.1 next.2 = total := by
    rw [scanLowerEnvelopes_cons] at owed
    simpa only [List.append_assoc] using owed
  have preserved : RankArcMemoryPreserved L.writes σ.memory s6.memory := by
    intro s sF clean
    simp only [EnvelopeScanLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt] at clean
    exact whole s sF (by omega) (by omega) (by omega)
  have cost : k1 + (13 + (k3 + (8 + (k5 + 8)))) ≤ 204 := by omega
  have advanceLen := scanAdvance_length (a, x1, y1) (b, x2, y2) ls rs
  rw [← m6] at c55 c56 c57 c58 c59 c510

  by_cases ab : a < b
  · have ba : ¬ b < a := fun h ↦ lt_asymm ab h
    have mEq : m = a := min_eq_left ab.le
    have nextEq : next = (ls, (b, x2, y2) :: rs) := by simp [next, scanAdvance, ab]
    rw [nextEq] at owed' ⊢
    dsimp only
    simp only [ba, ab, ite_false, ite_true] at c55 c56 c58 c59 flag
    refine ⟨_, s6, pL + 1, qL + 2, pR, qR, run, cost,
      ⟨lo6, radius6, end6, center6, c55, c56, by simpa [nL', ba] using c57, c58, c59,
        by simpa [nR', ab] using c510,
        moveLeft (by omega) (by omega) (by omega) (by omega) lTail,
        moveRight (by omega) (by simp; omega) (by omega) (by simp; omega) rWords, outNew,
        by omega, by simp; omega, by simp; omega,
        by rw [min_eq_left ab.le]; exact lV.2.2.2,
        by rw [min_eq_left ab.le]; exact arcEndListValid_trim rV lV.1.le ab, owed'⟩,
      ⟨v, r7, by simpa [nL', nR', ba, ab, List.length_eq_zero_iff] using flag⟩, preserved⟩
  · by_cases ba : b < a
    · have mEq : m = b := min_eq_right ba.le
      have nextEq : next = ((a, x1, y1) :: ls, rs) := by simp [next, scanAdvance, ab, ba]
      rw [nextEq] at owed' ⊢
      dsimp only
      simp only [ba, ab, ite_false, ite_true] at c55 c56 c58 c59 flag
      refine ⟨_, s6, pL, qL, pR + 1, qR + 2, run, cost,
        ⟨lo6, radius6, end6, center6, c55, c56, by simpa [nL', ba] using c57, c58, c59,
          by simpa [nR', ab] using c510,
          moveLeft (by omega) (by simp; omega) (by omega) (by simp; omega) lWords,
          moveRight (by omega) (by omega) (by omega) (by omega) rTail, outNew,
          by simp; omega, by omega, by simp; omega,
          by rw [min_eq_right ba.le]; exact arcEndListValid_trim lV rV.1.le ba,
          by rw [min_eq_right ba.le]; exact rV.2.2.2, owed'⟩,
        ⟨v, r7, by simpa [nL', nR', ba, ab, List.length_eq_zero_iff] using flag⟩, preserved⟩
    · have same : a = b := le_antisymm (not_lt.mp ba) (not_lt.mp ab)
      have mEq : m = a := min_eq_left (not_lt.mp ba)
      have nextEq : next = (ls, rs) := by simp [next, scanAdvance, ab, ba]
      rw [nextEq] at owed' ⊢
      dsimp only
      simp only [ba, ab, ite_false] at c55 c56 c58 c59 flag
      refine ⟨_, s6, pL + 1, qL + 2, pR + 1, qR + 2, run, cost,
        ⟨lo6, radius6, end6, center6, c55, c56, by simpa [nL', ba] using c57, c58, c59,
          by simpa [nR', ab] using c510,
          moveLeft (by omega) (by omega) (by omega) (by omega) lTail,
          moveRight (by omega) (by omega) (by omega) (by omega) rTail, outNew,
          by omega, by omega, by simp; omega,
          by rw [min_eq_left (not_lt.mp ba)]; exact lV.2.2.2,
          by rw [min_eq_left (not_lt.mp ba), same]; exact rV.2.2.2, owed'⟩,
        ⟨v, r7, by simpa [nL', nR', ba, ab, List.length_eq_zero_iff] using flag⟩, preserved⟩

#print axioms advanceScanMemory_other
#print axioms advanceScanMemory_controls
#print axioms scanBody_step

end BaselineAudit
