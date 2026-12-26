module

public import Cache74OpsAudit
public import LowerEnvelopeScanProgramAudit
public import ArcEndCoalesceRamAudit
public import RankArcListCacheAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def pairScanLayout (W : ℕ) : EnvelopeScanLayout := ⟨W, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[expose] public def pairScanSetup (H W : ℕ) : Stmt :=
  .seq (copyRealCell H W)
  (.seq (copyRealCell (H + 1) (W + 2))
  (.seq (copyWordCell (H + 8) (W + 3))
  (.seq (copyWordCell (H + 9) (W + 4))
  (.seq (copyWordCell (H + 3) (W + 5))
  (.seq (copyWordCell (H + 4) (W + 6))
  (.seq (copyWordCell (H + 2) (W + 7))
  (.seq (copyWordCell (H + 6) (W + 8))
  (.seq (copyWordCell (H + 7) (W + 9)) (copyWordCell (H + 5) (W + 10))))))))))

@[expose] public def pairScanPhase (wantMin : Bool) (H W : ℕ) : Stmt :=
  .seq (pairScanSetup H W) (scanEnvelopeProgram wantMin (pairScanLayout W))

@[expose] public def pairCoalescePhase (H W : ℕ) : Stmt :=
  .seq (subCells (H + 14) (W + 3) (H + 8))
  (.seq (subConstCell (H + 14) (H + 14) 1)
  (.seq (copyWordCell (H + 8) W)
  (.seq (copyWordCell (H + 9) (W + 1))
  (.seq (copyWordCell (H + 10) (W + 2))
  (.seq (copyWordCell (H + 11) (W + 3))
  (.seq (loadRankArcControl 6 7 (H + 14)) (coalesceArcEndsProgram W)))))))

@[expose] public def pairMovePhase (H W : ℕ) : Stmt :=
  .seq (subCells (H + 14) (W + 2) (H + 10))
  (.seq (copyWordCell (H + 14) (H + 15))
  (.seq (copyWordCell (H + 10) (H + 16))
  (.seq (copyWordCell (H + 12) (H + 17))
  (.seq (moveRealsDown (H + 15))
  (.seq (bumpCell (H + 15) (H + 14) (H + 14) 1)
  (.seq (copyWordCell (H + 11) (H + 16))
  (.seq (copyWordCell (H + 13) (H + 17)) (moveRealsDown (H + 15)))))))))

@[expose] public def cbPairMerge (wantMin : Bool) (H W : ℕ) : Stmt :=
  .seq (pairScanPhase wantMin H W) (.seq (pairCoalescePhase H W) (pairMovePhase H W))

public theorem scanEnvelopeProgram_spec {w : ℕ} {L : EnvelopeScanLayout} {wantMin : Bool}
    {R lo top : ℝ} {f g : ℝ → ℝ} {left right : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (space : EnvelopeScanSpace w L)
    (leftFit : left.length ≤ L.leftCap) (rightFit : right.length ≤ L.rightCap)
    (room : 2 * (left.length + right.length) ≤ L.outCap)
    (leftValid : arcEndListValid (representsLowerHeight R f) lo top left)
    (rightValid : arcEndListValid (representsLowerHeight R g) lo top right)
    (loCell : m (BitVec.ofNat w L.work) = some (.real lo))
    (radiusCell : m (BitVec.ofNat w (L.work + 2)) = some (.real R))
    (endCell : m (BitVec.ofNat w (L.work + 3)) = some (.word (BitVec.ofNat w L.outEnds)))
    (centerCell : m (BitVec.ofNat w (L.work + 4)) = some (.word (BitVec.ofNat w L.outCenters)))
    (leftEndCell : m (BitVec.ofNat w (L.work + 5)) = some (.word (BitVec.ofNat w L.leftEnds)))
    (leftCenterCell : m (BitVec.ofNat w (L.work + 6)) =
      some (.word (BitVec.ofNat w L.leftCenters)))
    (leftCountCell : m (BitVec.ofNat w (L.work + 7)) = some (.word (BitVec.ofNat w left.length)))
    (rightEndCell : m (BitVec.ofNat w (L.work + 8)) = some (.word (BitVec.ofNat w L.rightEnds)))
    (rightCenterCell : m (BitVec.ofNat w (L.work + 9)) =
      some (.word (BitVec.ofNat w L.rightCenters)))
    (rightCountCell : m (BitVec.ofNat w (L.work + 10)) =
      some (.word (BitVec.ofNat w right.length)))
    (leftWords : ArcRecordWords m L.leftEnds L.leftCenters left)
    (rightWords : ArcRecordWords m L.rightEnds L.rightCenters right) :
    MemSpec (scanEnvelopeProgram wantMin L) m fun k m' ↦
      ArcRecordWords m' L.outEnds L.outCenters (mergeLowerEnvelopeLists wantMin R lo left right) ∧
      m' (BitVec.ofNat w (L.work + 3)) = some (.word (BitVec.ofNat w
        (L.outEnds + (mergeLowerEnvelopeLists wantMin R lo left right).length))) ∧
      arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo top
        (mergeLowerEnvelopeLists wantMin R lo left right) ∧
      (mergeLowerEnvelopeLists wantMin R lo left right).length ≤ 2 * (left.length + right.length) ∧
      RankArcMemoryPreserved L.writes m m' ∧
      k ≤ 206 * (left.length + right.length) + 9 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨k, out, run, -, words, endc, valid, size, kept, cost⟩ :=
    scanEnvelopeProgram_steps (tape := tape) (cursor := cursor) space leftFit rightFit room
      leftValid rightValid loCell radiusCell endCell centerCell leftEndCell leftCenterCell
      leftCountCell rightEndCell rightCenterCell rightCountCell leftWords rightWords
  exact ⟨k, out, run, words, endc, valid, size, kept, cost⟩

public theorem coalesceRun_spec {w X : ℕ} {L : CoalesceLayout}
    {first : ℝ × (ℝ × ℝ)} {rest : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (space : CoalesceSpace w L) (inFit : rest.length + 1 ≤ L.len)
    (room : (coalesceArcEnds (first :: rest)).length ≤ L.cap) (xFits : X < 2 ^ w)
    (input : ArcRecordWords m L.inEnds L.inCenters (first :: rest))
    (endPtr : m (BitVec.ofNat w L.work) = some (.word (BitVec.ofNat w L.inEnds)))
    (centerPtr : m (BitVec.ofNat w (L.work + 1)) = some (.word (BitVec.ofNat w L.inCenters)))
    (outEndPtr : m (BitVec.ofNat w (L.work + 2)) = some (.word (BitVec.ofNat w L.outEnds)))
    (outCenterPtr : m (BitVec.ofNat w (L.work + 3)) = some (.word (BitVec.ofNat w L.outCenters)))
    (countCell : m (BitVec.ofNat w X) = some (.word (BitVec.ofNat w rest.length))) :
    MemSpec (.seq (loadRankArcControl 6 7 X) (coalesceArcEndsProgram L.work)) m fun k m' ↦
      ArcRecordWords m' L.outEnds L.outCenters (coalesceArcEnds (first :: rest)) ∧
      m' (BitVec.ofNat w (L.work + 2)) =
        some (.word (BitVec.ofNat w (L.outEnds + (coalesceArcEnds (first :: rest)).length))) ∧
      RankArcMemoryPreserved L.writes m m' ∧ k ≤ 48 * rest.length + 27 := by
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨s1, e1, r6, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape)
    (cursor := cursor) 6 7 xFits countCell
  obtain ⟨k, out, run, -, words, ptr, kept, cost⟩ :=
    coalesceArcEndsProgram_steps (σ := s1) (tape := tape) (cursor := cursor) space inFit room
      (by rw [m1]; exact input) (by rw [m1]; exact endPtr) (by rw [m1]; exact centerPtr)
      (by rw [m1]; exact outEndPtr) (by rw [m1]; exact outCenterPtr) r6
  refine ⟨2 + k, out, Exec.seqNormal e1 run, words, ptr, ?_, by omega⟩
  rw [m1] at kept
  exact kept

public theorem pairScanSetup_spec {w H W na ea ca nb eb cb se sc : ℕ} {lo R : ℝ} {m : Mem w}
    (order : H + 18 ≤ W) (fits : W + 17 < 2 ^ w)
    (loCell : m (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : m (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : m (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w na)))
    (aEnds : m (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w ea)))
    (aCenters : m (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w ca)))
    (bCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w nb)))
    (bEnds : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w eb)))
    (bCenters : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w cb)))
    (seCell : m (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : m (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc))) :
    MemSpec (pairScanSetup H W) m fun k m' ↦
      m' (BitVec.ofNat w W) = some (.real lo) ∧
      m' (BitVec.ofNat w (W + 2)) = some (.real R) ∧
      m' (BitVec.ofNat w (W + 3)) = some (.word (BitVec.ofNat w se)) ∧
      m' (BitVec.ofNat w (W + 4)) = some (.word (BitVec.ofNat w sc)) ∧
      m' (BitVec.ofNat w (W + 5)) = some (.word (BitVec.ofNat w ea)) ∧
      m' (BitVec.ofNat w (W + 6)) = some (.word (BitVec.ofNat w ca)) ∧
      m' (BitVec.ofNat w (W + 7)) = some (.word (BitVec.ofNat w na)) ∧
      m' (BitVec.ofNat w (W + 8)) = some (.word (BitVec.ofNat w eb)) ∧
      m' (BitVec.ofNat w (W + 9)) = some (.word (BitVec.ofNat w cb)) ∧
      m' (BitVec.ofNat w (W + 10)) = some (.word (BitVec.ofNat w nb)) ∧
      Keeps 0 W (W + 11) m m' ∧ k = 40 := by
  unfold pairScanSetup
  mstep copyRealCell_spec loCell
  mstep copyRealCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read, by cell_read, by cell_read, by cell_read, ?_, rfl⟩
  iterate 9 refine Keeps.update ?_ (by omega) (by omega)
  exact Keeps.cellUpdate _ _ (by omega) (by omega)

public theorem pairScanPhase_spec {w H W aE aC bE bC se sc scrCap : ℕ} {wantMin : Bool}
    {R lo hi : ℝ} {f g : ℝ → ℝ} {A B : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (order : H + 18 ≤ W)
    (aEAbove : W + 17 ≤ aE) (aCAbove : W + 17 ≤ aC) (bEAbove : W + 17 ≤ bE) (bCAbove : W + 17 ≤ bC)
    (aEBelow : aE + A.length ≤ se) (aCBelow : aC + 2 * A.length ≤ se)
    (bEBelow : bE + B.length ≤ se) (bCBelow : bC + 2 * B.length ≤ se)
    (scrOrdered : se + scrCap ≤ sc) (fits : sc + 2 * scrCap < 2 ^ w)
    (room : 2 * (A.length + B.length) ≤ scrCap)
    (aValid : arcEndListValid (representsLowerHeight R f) lo hi A)
    (bValid : arcEndListValid (representsLowerHeight R g) lo hi B)
    (loCell : m (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : m (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : m (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w A.length)))
    (aEnds : m (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w aE)))
    (aCenters : m (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w aC)))
    (bCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w B.length)))
    (bEnds : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w bE)))
    (bCenters : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w bC)))
    (seCell : m (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : m (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (aWords : ArcRecordWords m aE aC A) (bWords : ArcRecordWords m bE bC B) :
    MemSpec (pairScanPhase wantMin H W) m fun k m' ↦
      ArcRecordWords m' se sc (mergeLowerEnvelopeLists wantMin R lo A B) ∧
      m' (BitVec.ofNat w (W + 3)) =
        some (.word (BitVec.ofNat w (se + (mergeLowerEnvelopeLists wantMin R lo A B).length))) ∧
      arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi
        (mergeLowerEnvelopeLists wantMin R lo A B) ∧
      (mergeLowerEnvelopeLists wantMin R lo A B).length ≤ 2 * (A.length + B.length) ∧
      Keeps (W + 17) se (sc + 2 * scrCap) m m' ∧ Same 0 W m m' ∧
      k ≤ 206 * (A.length + B.length) + 49 := by
  unfold pairScanPhase
  refine MemSpec.bind (pairScanSetup_spec order (by omega) loCell radiusCell aCount aEnds aCenters
    bCount bEnds bCenters seCell scCell) ?_
  rintro k₁ m₁ ⟨c0, c2, c3, c4, c5, c6, c7, c8, c9, c10, keep1, rfl⟩
  have aWords1 : ArcRecordWords m₁ aE aC A := ArcRecordWords.congr (fun s hs ↦ by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep1.read (by omega) (by omega) (by omega)) aWords
  have bWords1 : ArcRecordWords m₁ bE bC B := ArcRecordWords.congr (fun s hs ↦ by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact keep1.read (by omega) (by omega) (by omega)) bWords
  let L : EnvelopeScanLayout := ⟨W, aE, aC, bE, bC, se, sc, A.length, B.length, scrCap⟩
  have space : EnvelopeScanSpace w L :=
    ⟨⟨aEAbove, aCAbove, bEAbove, bCAbove⟩, ⟨aEBelow, aCBelow, bEBelow, bCBelow⟩, scrOrdered, fits,
      by omega⟩
  refine MemSpec.mono (scanEnvelopeProgram_spec (L := L) (wantMin := wantMin) space le_rfl le_rfl
    room aValid bValid c0 c2 c3 c4 c5 c6 c7 c8 c9 c10 aWords1 bWords1) ?_
  rintro k m₂ ⟨words, cursor, valid, size, kept, cost⟩
  have clean : ∀ i, (i < W ∨ (W + 17 ≤ i ∧ (i < se ∨ sc + 2 * scrCap ≤ i))) → i ∉ L.writes := by
    intro i hi
    simp only [L, EnvelopeScanLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or,
      not_le, not_lt]
    omega
  refine ⟨words, cursor, valid, size, fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_, by omega⟩
  · rw [kept i fi (clean i (by omega)), keep1.read fi (by omega) (by omega)]
  · rw [kept i fi (clean i (by omega)), keep1.read fi (by omega) (by omega)]

public theorem pairCoalescePhase_spec {w H W se sc oe oc scrCap outCap : ℕ}
    {l : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (order : H + 18 ≤ W) (workBelow : W + 17 ≤ se) (scrOrdered : se + scrCap ≤ sc)
    (scrBelow : sc + 2 * scrCap ≤ oe) (outOrdered : oe + outCap ≤ oc)
    (fits : oc + 2 * outCap < 2 ^ w)
    (nonempty : l ≠ []) (inFit : l.length ≤ scrCap) (room : (coalesceArcEnds l).length ≤ outCap)
    (cursorCell : m (BitVec.ofNat w (W + 3)) = some (.word (BitVec.ofNat w (se + l.length))))
    (seCell : m (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : m (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (oeCell : m (BitVec.ofNat w (H + 10)) = some (.word (BitVec.ofNat w oe)))
    (ocCell : m (BitVec.ofNat w (H + 11)) = some (.word (BitVec.ofNat w oc)))
    (words : ArcRecordWords m se sc l) :
    MemSpec (pairCoalescePhase H W) m fun k m' ↦
      ArcRecordWords m' oe oc (coalesceArcEnds l) ∧
      m' (BitVec.ofNat w (W + 2)) =
        some (.word (BitVec.ofNat w (oe + (coalesceArcEnds l).length))) ∧
      Keeps (W + 17) oe (oc + 2 * outCap) m m' ∧ Same 0 (H + 14) m m' ∧ Same (H + 15) W m m' ∧
      k ≤ 48 * l.length + 8 := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  have hl : (first :: rest).length = rest.length + 1 := rfl
  unfold pairCoalescePhase
  mstep subCells_spec cursorCell seCell
  rw [Nat.add_sub_cancel_left]
  mstep subConstCell_spec (k := 1) (by cell_read)
  rw [show (first :: rest).length - 1 = rest.length by omega]
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (coalesceRun_spec (L := ⟨W, se, sc, oe, oc, scrCap, outCap⟩) (X := H + 14)
    ⟨show W + 4 ≤ se by omega, scrOrdered, scrBelow, outOrdered, fits⟩
    (show rest.length + 1 ≤ scrCap by omega) room (by omega)
    (ArcRecordWords.congr (fun s hs ↦ by
      have hs' : (se ≤ s ∧ s < se + (first :: rest).length) ∨
          (sc ≤ s ∧ s < sc + 2 * (first :: rest).length) := hs
      rcases hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cell_read) words)
    (by cell_read) (by cell_read) (by cell_read) (by cell_read) (by cell_read)) ?_
  rintro k m' ⟨out, ptr, kept, cost⟩
  have clean : ∀ i, (i < W ∨ (W + 4 ≤ i ∧ (i < oe ∨ oc + 2 * outCap ≤ i))) →
      i ∉ CoalesceLayout.writes ⟨W, se, sc, oe, oc, scrCap, outCap⟩ := by
    intro i hi
    simp only [CoalesceLayout.writes, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le,
      not_lt]
    omega
  refine ⟨out, ptr, fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_, fun i fi li ui ↦ ?_, by omega⟩
  · rw [kept i fi (clean i (by omega))]
    cell_read
  · rw [kept i fi (clean i (by omega))]
    cell_read
  · rw [kept i fi (clean i (by omega))]
    cell_read

public theorem pairMovePhase_spec {w H W oe oc ae ac outCap : ℕ}
    {res : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (order : H + 18 ≤ W) (workBelow : W + 17 ≤ ae) (accOrdered : ae + outCap ≤ ac)
    (accBelow : ac + 2 * outCap ≤ oe) (outOrdered : oe + outCap ≤ oc)
    (fits : oc + 2 * outCap < 2 ^ w) (room : res.length ≤ outCap)
    (cursorCell : m (BitVec.ofNat w (W + 2)) = some (.word (BitVec.ofNat w (oe + res.length))))
    (oeCell : m (BitVec.ofNat w (H + 10)) = some (.word (BitVec.ofNat w oe)))
    (ocCell : m (BitVec.ofNat w (H + 11)) = some (.word (BitVec.ofNat w oc)))
    (aeCell : m (BitVec.ofNat w (H + 12)) = some (.word (BitVec.ofNat w ae)))
    (acCell : m (BitVec.ofNat w (H + 13)) = some (.word (BitVec.ofNat w ac)))
    (words : ArcRecordWords m oe oc res) :
    MemSpec (pairMovePhase H W) m fun k m' ↦
      ArcRecordWords m' ae ac res ∧
      m' (BitVec.ofNat w (H + 14)) = some (.word (BitVec.ofNat w res.length)) ∧
      Keeps (H + 18) ae (ac + 2 * res.length) m m' ∧ Same 0 (H + 14) m m' ∧
      k ≤ 96 * res.length + 41 := by
  obtain ⟨ends, centers⟩ := arcRecordWords_flat words
  have n1 : H + 15 + 1 = H + 16 := rfl
  have n2 : H + 15 + 2 = H + 17 := rfl
  have two : res.length + res.length = 2 * res.length := by omega
  unfold pairMovePhase
  mstep subCells_spec cursorCell oeCell
  rw [Nat.add_sub_cancel_left]
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (moveRealsDown_spec (C := H + 15) (src := oe) (dst := ae) (len := res.length)
    (v := arcSavedEndpoint res) (by omega) (by omega) (by omega) (by cell_read) (by cell_read [n1])
    (by cell_read [n2]) (fun j hj ↦ by have := ends j hj; cell_read)) ?_
  rintro k₁ m₁ ⟨ends1, keep1, same1, cost1⟩
  mstep bumpCell_spec (mult := 1) (by cell_read [same1.read]) (by cell_read [same1.read])
  mstep copyWordCell_spec (src := H + 11) (by cell_read [same1.read])
  mstep copyWordCell_spec (src := H + 13) (by cell_read [same1.read])
  refine MemSpec.mono (moveRealsDown_spec (C := H + 15) (src := oc) (dst := ac)
    (len := 2 * res.length) (v := arcCenterCoord res) (by omega) (by omega) (by omega)
    (by cell_read [two]) (by cell_read [n1]) (by cell_read [n2])
    (fun j hj ↦ by have := centers j hj; cell_read [keep1.read])) ?_
  rintro k m' ⟨cent, keep2, same2, cost2⟩
  refine ⟨arcRecordWords_of_flat (fun j hj ↦ ?_) cent, ?_, fun i fi ci wi ↦ ?_,
    fun i fi li ui ↦ ?_, by omega⟩
  · have := ends1 j hj
    cell_read [keep2.read]
  · cell_read [same2.read, same1.read]
  · cell_read [keep2.read, keep1.read]
  · cell_read [same2.read, same1.read]

public theorem cbPairMerge_spec {w H W aE aC bE bC ae ac se sc oe oc scrCap outCap : ℕ}
    {wantMin : Bool} {R lo hi : ℝ} {f g : ℝ → ℝ} {A B : List (ℝ × (ℝ × ℝ))} {m : Mem w}
    (order : H + 18 ≤ W) (workBelow : W + 17 ≤ ae) (accOrdered : ae + outCap ≤ ac)
    (accBelow : ac + 2 * outCap ≤ se) (scrOrdered : se + scrCap ≤ sc)
    (scrBelow : sc + 2 * scrCap ≤ oe) (outOrdered : oe + outCap ≤ oc)
    (fits : oc + 2 * outCap < 2 ^ w)
    (aEAbove : W + 17 ≤ aE) (aCAbove : W + 17 ≤ aC) (bEAbove : W + 17 ≤ bE) (bCAbove : W + 17 ≤ bC)
    (aEBelow : aE + A.length ≤ se) (aCBelow : aC + 2 * A.length ≤ se)
    (bEBelow : bE + B.length ≤ se) (bCBelow : bC + 2 * B.length ≤ se)
    (room : 2 * (A.length + B.length) ≤ scrCap)
    (resultRoom : (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)).length ≤ outCap)
    (positive : lo < hi)
    (aValid : arcEndListValid (representsLowerHeight R f) lo hi A)
    (bValid : arcEndListValid (representsLowerHeight R g) lo hi B)
    (loCell : m (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : m (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : m (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w A.length)))
    (aEnds : m (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w aE)))
    (aCenters : m (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w aC)))
    (bCount : m (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w B.length)))
    (bEnds : m (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w bE)))
    (bCenters : m (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w bC)))
    (seCell : m (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : m (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (oeCell : m (BitVec.ofNat w (H + 10)) = some (.word (BitVec.ofNat w oe)))
    (ocCell : m (BitVec.ofNat w (H + 11)) = some (.word (BitVec.ofNat w oc)))
    (aeCell : m (BitVec.ofNat w (H + 12)) = some (.word (BitVec.ofNat w ae)))
    (acCell : m (BitVec.ofNat w (H + 13)) = some (.word (BitVec.ofNat w ac)))
    (aWords : ArcRecordWords m aE aC A) (bWords : ArcRecordWords m bE bC B) :
    MemSpec (cbPairMerge wantMin H W) m fun k m' ↦
      ArcRecordWords m' ae ac (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)) ∧
      m' (BitVec.ofNat w (H + 14)) = some (.word (BitVec.ofNat w
        (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)).length)) ∧
      arcEndListValid (representsLowerHeight R (fun x ↦ arcHeightCombine wantMin (f x) (g x))) lo hi
        (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)) ∧
      (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)).IsChain (fun a b ↦ a.2 ≠ b.2) ∧
      (coalesceArcEnds (mergeLowerEnvelopeLists wantMin R lo A B)).length ≤
        2 * (A.length + B.length) ∧
      Keeps (W + 17) ae (oc + 2 * outCap) m m' ∧ Same 0 (H + 14) m m' ∧ Same (H + 18) W m m' ∧
      k ≤ 494 * (A.length + B.length) + 98 := by
  unfold cbPairMerge
  refine MemSpec.bind (pairScanPhase_spec (wantMin := wantMin) order aEAbove aCAbove bEAbove
    bCAbove aEBelow aCBelow bEBelow bCBelow scrOrdered (by omega) room aValid bValid loCell
    radiusCell aCount aEnds aCenters bCount bEnds bCenters seCell scCell aWords bWords) ?_
  rintro k₁ m₁ ⟨words1, cursor1, valid1, size1, keep1, same1, cost1⟩
  have ne : mergeLowerEnvelopeLists wantMin R lo A B ≠ [] := by
    intro h
    rw [h] at valid1
    exact positive.ne valid1
  refine MemSpec.bind (pairCoalescePhase_spec order (by omega) scrOrdered scrBelow outOrdered fits
    ne (by omega) resultRoom cursor1 (by cell_read [same1.read]) (by cell_read [same1.read])
    (by cell_read [same1.read]) (by cell_read [same1.read]) words1) ?_
  rintro k₂ m₂ ⟨words2, cursor2, keep2, same2, gap2, cost2⟩
  refine MemSpec.mono (pairMovePhase_spec order workBelow accOrdered (by omega) outOrdered fits
    resultRoom cursor2 (by cell_read [same2.read, same1.read]) (by cell_read [same2.read, same1.read])
    (by cell_read [same2.read, same1.read]) (by cell_read [same2.read, same1.read]) words2) ?_
  rintro k₃ m₃ ⟨words3, len3, keep3, same3, cost3⟩
  obtain ⟨validR, chain, sizeR⟩ :=
    coalesceMergeLowerEnvelopeLists_spec wantMin R lo hi f g A B aValid bValid
  refine ⟨words3, len3, validR, chain, sizeR, fun i fi ci wi ↦ ?_, fun i fi li ui ↦ ?_,
    fun i fi li ui ↦ ?_, by omega⟩
  · rw [keep3.read fi (by omega) (by omega), keep2.read fi ci (by omega),
      keep1.read fi ci (by omega)]
  · rw [same3.read fi li ui, same2.read fi li ui, same1.read fi li (by omega)]
  · rw [keep3.read fi li (by omega), gap2.read fi (by omega) ui, same1.read fi (by omega) ui]

public theorem cbPairMerge_result_max (R lo : ℝ) (A B : List (ℝ × (ℝ × ℝ))) :
    mergeArcFieldMax R lo (some A) (some B) =
      some (coalesceArcEnds (mergeLowerEnvelopeLists false R lo A B)) := rfl

public theorem cbPairMerge_result_min (R lo : ℝ) (A B : List (ℝ × (ℝ × ℝ))) :
    mergeArcFieldMin R lo (some A) (some B) =
      some (coalesceArcEnds (mergeLowerEnvelopeLists true R lo A B)) := rfl

#print axioms scanEnvelopeProgram_spec
#print axioms coalesceRun_spec
#print axioms pairScanSetup_spec
#print axioms pairScanPhase_spec
#print axioms pairCoalescePhase_spec
#print axioms pairMovePhase_spec
#print axioms cbPairMerge_spec
#print axioms cbPairMerge_result_max
#print axioms cbPairMerge_result_min

end BaselineAudit
