module

public import BinaryRankReportBodyAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def initBinaryReport (L : BinaryReportLayout) : Stmt :=
  .seq (loadRankArcControl 5 7 L.baseSlot)
    (.seq (.prim (.wordConst 6 1))
      (.seq (pushFrameWords 1 2 3)
        (.seq (storeRankArcControl 5 7 L.topSlot)
          (.seq (storeRankArcControl 4 7 L.outSlot) (.prim (.wordConst 7 3))))))

@[expose] public def binaryReportProgram (L : BinaryReportLayout) : Stmt :=
  .seq (initBinaryReport L) (.loop 7 (reportBody L))

public theorem binaryReportProgram_steps {w depth pieceCap P rootAddress lo hi : ℕ}
    {L : BinaryReportLayout} {R left right x y : ℝ} {tree : RankThresholdTree RankArcCacheNode depth}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (space : BinaryReportSpace w L)
    (valid : RankArcTreeFieldsValid R left right tree) (cap : RankArcTreePieceCap pieceCap tree)
    (positive : left < right) (point : x ∈ Icc left right)
    (probes : ∀ lo hi, rankRangeProbes RankArcCacheNode.interval lo hi tree ≤ P)
    (budget : P ≤ L.maxFrames) (capacity : hi - lo ≤ L.outCap)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w) (heightFit : L.height < 2 ^ w)
    (loReg : σ.reg 1 = some (.word (BitVec.ofNat w lo)))
    (hiReg : σ.reg 2 = some (.word (BitVec.ofNat w hi)))
    (heightReg : σ.reg 3 = some (.word (BitVec.ofNat w L.height)))
    (outReg : σ.reg 4 = some (.word (BitVec.ofNat w L.outBase)))
    (baseCell : σ.memory (BitVec.ofNat w L.baseSlot) = some (.word (BitVec.ofNat w L.stackBase)))
    (rootCell : σ.memory (BitVec.ofNat w L.rootSlot) = some (.word (BitVec.ofNat w rootAddress)))
    (radiusCell : σ.memory (BitVec.ofNat w L.query.radius) = some (.real R))
    (xCell : σ.memory (BitVec.ofNat w L.query.queryX) = some (.real x))
    (yCell : σ.memory (BitVec.ofNat w L.query.queryY) = some (.real y))
    (packed : RankArcPackedTreeMemory L.writes σ.memory rootAddress tree) :
    let report := binaryRankReport (cachedRankArcClassifier R x y tree) L.height lo hi
    let program := binaryReportProgram L
    ∃ (k : ℕ) (out : Store w), Exec tape program σ cursor k (.normal out cursor) ∧
      Steps (machineStep program.toProgram) tape (σ.at 0) cursor k (out.at program.size) cursor ∧
      RunPairWords out.memory L.outBase report.1 ∧
      out.memory (BitVec.ofNat w L.outSlot) =
        some (.word (BitVec.ofNat w (L.outBase + 3 * report.1.length))) ∧
      RankArcMemoryPreserved L.writes σ.memory out.memory ∧
      k ≤ (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 82) * (2 * report.2 + 1) + 15 := by
  intro report program
  have stackFits := space.stackFits
  have wordFits := space.wordFits
  have oneFits : 1 < 2 ^ w := by omega
  have writesTop : L.topSlot ∈ L.writes := by simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesOut : L.outSlot ∈ L.writes := by simp [BinaryReportLayout.writes, BinaryReportLayout.headers]
  have writesStack (k : ℕ) (hk : k < 3) : L.stackBase + k ∈ L.writes := by
    simp [BinaryReportLayout.writes, BinaryReportLayout.stackArea]
    omega
  have nodup := space.headersNodup
  simp [BinaryReportLayout.headers] at nodup
  have apart := space.headersApart
  simp [BinaryReportLayout.headers, BinaryReportLayout.stackArea, BinaryReportLayout.outArea] at apart
  have tO : L.topSlot ≠ L.outSlot := nodup.1.1
  have tS := apart.1.2.1
  have topFits := space.topFits
  have outFits := space.outFits
  have oS := apart.2.1.2.1

  obtain ⟨u1, e1, r15, m1, g1⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 5 7
    space.baseFits baseCell
  let u2 := u1.writeWord 6 1
  have e2 : Exec tape (.prim (.wordConst 6 1)) u1 cursor 1 (.normal u2 cursor) := by
    simpa [u2] using (Exec.wordConst (σ := u1) (tape := tape) (cursor := cursor) 6 oneFits)
  have keep1 (r : Register) (h5 : r ≠ 5) (h7 : r ≠ 7) (h6 : r ≠ 6) : u2.reg r = σ.reg r := by
    simp [u2, Store.writeWord, h6, g1 r h5 h7]
  obtain ⟨u3, e3, r35, g3, m3⟩ := pushFrameWords_exec (σ := u2) (tape := tape) (cursor := cursor)
    (p := L.stackBase) (A := BitVec.ofNat w lo) (B := BitVec.ofNat w hi) (C := BitVec.ofNat w L.height)
    1 2 3 (by decide) (by decide) (by decide) (by simpa [u2, Store.writeWord] using r15) (by simp [u2])
    (by rw [keep1 1 (by decide) (by decide) (by decide)]; exact loReg)
    (by rw [keep1 2 (by decide) (by decide) (by decide)]; exact hiReg)
    (by rw [keep1 3 (by decide) (by decide) (by decide)]; exact heightReg)
  obtain ⟨u4, e4, m4, g4⟩ := storeRankArcControl_exec (σ := u3) (tape := tape) (cursor := cursor)
    (value := BitVec.ofNat w (L.stackBase + 3)) 5 7 (by decide) space.topFits r35
  obtain ⟨u5, e5, m5, _⟩ := storeRankArcControl_exec (σ := u4) (tape := tape) (cursor := cursor)
    (value := BitVec.ofNat w L.outBase) 4 7 (by decide) space.outFits
    (by rw [g4 4 (by decide), g3 4 (by decide), keep1 4 (by decide) (by decide) (by decide)]; exact outReg)
  let u6 := u5.writeWord 7 (BitVec.ofNat w 3)
  have e6 : Exec tape (.prim (.wordConst 7 3)) u5 cursor 1 (.normal u6 cursor) :=
    Exec.wordConst 7 wordFits
  have init : Exec tape (initBinaryReport L) σ cursor 14 (.normal u6 cursor) :=
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5 e6))))
  have mem6 : u6.memory = fun i ↦ if i = BitVec.ofNat w L.outSlot then some (.word (BitVec.ofNat w L.outBase))
      else if i = BitVec.ofNat w L.topSlot then some (.word (BitVec.ofNat w (L.stackBase + 3)))
      else if i = BitVec.ofNat w (L.stackBase + 2) then some (.word (BitVec.ofNat w L.height))
      else if i = BitVec.ofNat w (L.stackBase + 1) then some (.word (BitVec.ofNat w hi))
      else if i = BitVec.ofNat w L.stackBase then some (.word (BitVec.ofNat w lo)) else σ.memory i := by
    simp only [u6, Store.writeWord, m5, m4, m3, u2, m1]
  have pres6 : RankArcMemoryPreserved L.writes σ.memory u6.memory := by
    rw [mem6]
    exact (((((RankArcMemoryPreserved.refl _ _).write_after (by simpa using writesStack 0 (by omega))
      (by omega)).write_after (writesStack 1 (by omega)) (by omega)).write_after (writesStack 2 (by omega))
      (by omega)).write_after writesTop space.topFits).write_after writesOut space.outFits
  have readNot {a : ℕ} (ha : a ∈ [L.rootSlot, L.baseSlot, L.query.radius, L.query.queryX, L.query.queryY]) :
      a ∉ L.writes := space.readClean a ha
  have readyInit : BinaryReportReady L rootAddress (lo + hi) R x y tree report.1
      [⟨lo, hi, L.height⟩] [] u6 := by
    refine ⟨⟨loFit, hiFit, heightFit, ?_, ?_, ?_, trivial⟩, by simp [FramesFit],
      by simp [FramesWithin], ?_, (pres6 _ space.baseFits (readNot (by simp))).trans baseCell, ?_, trivial,
      by simp [reportFrames, frameReport, report],
      (pres6 _ space.rootFits (readNot (by simp))).trans rootCell,
      (pres6 _ space.radiusFit (readNot (by simp))).trans radiusCell,
      (pres6 _ space.xFit (readNot (by simp))).trans xCell,
      (pres6 _ space.yFit (readNot (by simp))).trans yCell, packed.congr pres6, by simp [u6]⟩
    all_goals
      rw [mem6]
      simp (disch := omega) only [reportWord_eq_false, ite_false, ite_true,
        List.length_nil, List.length_cons, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.zero_add]
  have rawLength := binaryRankReport_rawLength_bounds (cachedRankArcClassifier R x y tree) L.height lo hi
  obtain ⟨kl, out, loopRun, presLoop, readyEnd, loopCost⟩ := reportLoop_exec (tape := tape) (cursor := cursor)
    space valid cap positive point probes budget (by simp only [report]; omega) readyInit
  have visits := binaryRankVisits_le (cachedRankArcClassifier R x y tree) L.height lo hi
  have run : Exec tape program σ cursor (14 + kl) (.normal out cursor) := Exec.seqNormal init loopRun
  have emittedEq : [] ++ reportFrames (cachedRankArcClassifier R x y tree) [⟨lo, hi, L.height⟩] = report.1 := by
    simp [reportFrames, frameReport, report]
  rw [emittedEq] at readyEnd
  refine ⟨14 + kl, out, run, ?_, readyEnd.runs, readyEnd.out, pres6.trans presLoop, ?_⟩
  · simpa [Reaches] using run.compile_correct program.toProgram 0 program.contains_toProgram
  · have bound : frameVisits (cachedRankArcClassifier R x y tree) [⟨lo, hi, L.height⟩] ≤ 2 * report.2 + 1 := by
      simpa [frameVisits, report] using visits
    have := Nat.mul_le_mul_left (2 * ((13 * Nat.clog 2 (pieceCap + 1) + 115) * P + 2) + 82) bound
    omega

#print axioms binaryReportProgram_steps

end BaselineAudit
