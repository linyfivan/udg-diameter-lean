module

public import BinaryRankReportLoopAudit
public import RankArcClassifierRamAudit
public import IntervalAssemblyAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem reportWord_ne {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    BitVec.ofNat w a ≠ BitVec.ofNat w b := by
  intro eq
  exact h (by simpa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat eq)

@[expose] public def ReportStackCells {w : ℕ} (base : ℕ) (memory : BitVec w → Option (Value w)) :
    List ReportFrame → Prop
  | [] => True
  | f :: tail =>
    f.lo < 2 ^ w ∧ f.hi < 2 ^ w ∧ f.height < 2 ^ w ∧
    memory (BitVec.ofNat w (base + 3 * tail.length)) = some (.word (BitVec.ofNat w f.lo)) ∧
    memory (BitVec.ofNat w (base + 3 * tail.length + 1)) = some (.word (BitVec.ofNat w f.hi)) ∧
    memory (BitVec.ofNat w (base + 3 * tail.length + 2)) = some (.word (BitVec.ofNat w f.height)) ∧
    ReportStackCells base memory tail

public theorem ReportStackCells.congr {w base : ℕ} {old new : BitVec w → Option (Value w)}
    {frames : List ReportFrame} (cells : ReportStackCells base old frames)
    (frame : ∀ a, base ≤ a → a < base + 3 * frames.length →
      new (BitVec.ofNat w a) = old (BitVec.ofNat w a)) :
    ReportStackCells base new frames := by
  induction frames with
  | nil => trivial
  | cons f tail ih =>
    obtain ⟨loFit, hiFit, hFit, lo, hi, h, rest⟩ := cells
    simp only [List.length_cons] at frame
    exact ⟨loFit, hiFit, hFit, (frame _ (by omega) (by omega)).trans lo,
      (frame _ (by omega) (by omega)).trans hi, (frame _ (by omega) (by omega)).trans h,
      ih rest (fun a lower upper ↦ frame a lower (by omega))⟩

@[expose] public def popReportFrame (topSlot : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 topSlot))
    (.seq (.prim (.load .word 5 7))
      (.seq (.prim (.wordConst 6 3))
        (.seq (.prim (.wordBinary .sub 5 5 6))
          (.seq (.prim (.store 7 5))
            (.seq (.prim (.load .word 1 5))
              (.seq (.prim (.wordConst 6 1))
                (.seq (.prim (.wordBinary .add 5 5 6))
                  (.seq (.prim (.load .word 2 5))
                    (.seq (.prim (.wordBinary .add 5 5 6)) (.prim (.load .word 3 5)))))))))))

public theorem popReportFrame_exec {w topSlot base : ℕ} {f : ReportFrame}
    {tail : List ReportFrame} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (topFits : topSlot < 2 ^ w) (stackFits : base + 3 * (tail.length + 1) < 2 ^ w)
    (topApart : topSlot ∉ Ico base (base + 3 * (tail.length + 1)))
    (topCell : σ.memory (BitVec.ofNat w topSlot) =
      some (.word (BitVec.ofNat w (base + 3 * (tail.length + 1)))))
    (cells : ReportStackCells base σ.memory (f :: tail)) :
    ∃ out, Exec tape (popReportFrame topSlot) σ cursor 11 (.normal out cursor) ∧
      out.reg 1 = some (.word (BitVec.ofNat w f.lo)) ∧
      out.reg 2 = some (.word (BitVec.ofNat w f.hi)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w f.height)) ∧
      out.memory = fun a ↦ if a = BitVec.ofNat w topSlot
        then some (.word (BitVec.ofNat w (base + 3 * tail.length))) else σ.memory a := by
  obtain ⟨_, _, _, loCell, hiCell, hCell, _⟩ := cells
  let n := base + 3 * tail.length
  have threeFits : 3 < 2 ^ w := by omega
  have oneFits : 1 < 2 ^ w := by omega
  let T := BitVec.ofNat w topSlot
  have away0 : BitVec.ofNat w n ≠ T :=
    reportWord_ne (by omega) topFits (fun eq ↦ topApart ⟨by omega, by omega⟩)
  have away1 : BitVec.ofNat w (n + 1) ≠ T :=
    reportWord_ne (by omega) topFits (fun eq ↦ topApart ⟨by omega, by omega⟩)
  have away2 : BitVec.ofNat w (n + 2) ≠ T :=
    reportWord_ne (by omega) topFits (fun eq ↦ topApart ⟨by omega, by omega⟩)
  have loCell' : σ.memory (BitVec.ofNat w n) = some (.word (BitVec.ofNat w f.lo)) := loCell
  have hiCell' : σ.memory (BitVec.ofNat w (n + 1)) = some (.word (BitVec.ofNat w f.hi)) := hiCell
  have hCell' : σ.memory (BitVec.ofNat w (n + 2)) = some (.word (BitVec.ofNat w f.height)) := hCell
  let s1 := σ.writeWord 7 T
  let s2 := s1.writeWord 5 (BitVec.ofNat w (n + 3))
  let s3 := s2.writeWord 6 3
  let s4 := s3.writeWord 5 (BitVec.ofNat w n)
  let s5 := s4.writeCellWord T (BitVec.ofNat w n)
  let s6 := s5.writeWord 1 (BitVec.ofNat w f.lo)
  let s7 := s6.writeWord 6 1
  let s8 := s7.writeWord 5 (BitVec.ofNat w (n + 1))
  let s9 := s8.writeWord 2 (BitVec.ofNat w f.hi)
  let s10 := s9.writeWord 5 (BitVec.ofNat w (n + 2))
  let s11 := s10.writeWord 3 (BitVec.ofNat w f.height)
  have e1 : Exec tape (.prim (.wordConst 7 topSlot)) σ cursor 1 (.normal s1 cursor) :=
    Exec.wordConst 7 topFits
  have e2 : Exec tape (.prim (.load .word 5 7)) s1 cursor 1 (.normal s2 cursor) :=
    Exec.loadWord 5 7 (addr := T) (by simp [s1, T]) (by simpa [s1, n, Nat.mul_add, Nat.add_assoc] using topCell)
  have e3 : Exec tape (.prim (.wordConst 6 3)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 6 threeFits
  have e4 : Exec tape (.prim (.wordBinary .sub 5 5 6)) s3 cursor 1 (.normal s4 cursor) :=
    Exec.wordBinary .sub 5 5 6 (a := BitVec.ofNat w (n + 3)) (b := 3) (by simp [s3, s2, Store.writeWord]) (by simp [s3])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ threeFits (by omega : 3 ≤ n + 3)])
  have e5 : Exec tape (.prim (.store 7 5)) s4 cursor 1 (.normal s5 cursor) :=
    Exec.storeWord 7 5 (addr := T) (v := BitVec.ofNat w n) (by simp [s4, s3, s2, s1, Store.writeWord]) (by simp [s4])
  have e6 : Exec tape (.prim (.load .word 1 5)) s5 cursor 1 (.normal s6 cursor) :=
    Exec.loadWord 1 5 (addr := BitVec.ofNat w n) (by simp [s5, s4, Store.writeCellWord])
      (by simpa [s5, s4, s3, s2, s1, Store.writeCellWord, Store.writeWord, away0]
        using loCell')
  have e7 : Exec tape (.prim (.wordConst 6 1)) s6 cursor 1 (.normal s7 cursor) :=
    Exec.wordConst 6 oneFits
  have e8 : Exec tape (.prim (.wordBinary .add 5 5 6)) s7 cursor 1 (.normal s8 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w n) (b := 1) (by simp [s7, s6, s5, s4, Store.writeWord, Store.writeCellWord])
      (by simp [s7]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e9 : Exec tape (.prim (.load .word 2 5)) s8 cursor 1 (.normal s9 cursor) :=
    Exec.loadWord 2 5 (addr := BitVec.ofNat w (n + 1)) (by simp [s8])
      (by simpa [s8, s7, s6, s5, s4, s3, s2, s1, Store.writeCellWord, Store.writeWord,
        away1] using hiCell')
  have e10 : Exec tape (.prim (.wordBinary .add 5 5 6)) s9 cursor 1 (.normal s10 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w (n + 1)) (b := 1) (by simp [s9, s8, Store.writeWord])
      (by simp [s9, s8, s7, Store.writeWord]) (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e11 : Exec tape (.prim (.load .word 3 5)) s10 cursor 1 (.normal s11 cursor) :=
    Exec.loadWord 3 5 (addr := BitVec.ofNat w (n + 2)) (by simp [s10])
      (by simpa [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Store.writeCellWord, Store.writeWord,
        away2] using hCell')
  refine ⟨s11, ?_, ?_, ?_, ?_, ?_⟩
  · exact Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
      (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
        (Exec.seqNormal e9 (Exec.seqNormal e10 e11)))))))))
  · simp [s11, s10, s9, s8, s7, s6, Store.writeWord]
  · simp [s11, s10, s9, Store.writeWord]
  · simp [s11]
  · rfl

public theorem reportMidWord {w lo hi : ℕ} (le : lo ≤ hi) (hiFits : hi < 2 ^ w) (twoFits : 2 < 2 ^ w) :
    BitVec.ofNat w lo + (BitVec.ofNat w hi - BitVec.ofNat w lo).udiv (BitVec.ofNat w 2) =
      BitVec.ofNat w (lo + (hi - lo) / 2) := by
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) le]
  have quotient : (BitVec.ofNat w (hi - lo)).udiv (BitVec.ofNat w 2) = BitVec.ofNat w ((hi - lo) / 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega : hi - lo < 2 ^ w),
      Nat.mod_eq_of_lt twoFits, Nat.mod_eq_of_lt (by omega : (hi - lo) / 2 < 2 ^ w)]
  rw [quotient, BitVec.ofNat_add_ofNat]

@[expose] public def pushFrameWords (a b c : Register) : Stmt :=
  .seq (.prim (.store 5 a))
    (.seq (.prim (.wordBinary .add 5 5 6))
      (.seq (.prim (.store 5 b))
        (.seq (.prim (.wordBinary .add 5 5 6))
          (.seq (.prim (.store 5 c)) (.prim (.wordBinary .add 5 5 6))))))

public theorem pushFrameWords_exec {w p : ℕ} {A B C : BitVec w} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (a b c : Register) (_a5 : a ≠ 5) (b5 : b ≠ 5) (c5 : c ≠ 5)
    (ptr : σ.reg 5 = some (.word (BitVec.ofNat w p))) (one : σ.reg 6 = some (.word 1))
    (ra : σ.reg a = some (.word A)) (rb : σ.reg b = some (.word B)) (rc : σ.reg c = some (.word C)) :
    ∃ out, Exec tape (pushFrameWords a b c) σ cursor 6 (.normal out cursor) ∧
      out.reg 5 = some (.word (BitVec.ofNat w (p + 3))) ∧
      (∀ r, r ≠ 5 → out.reg r = σ.reg r) ∧
      out.memory = fun i ↦ if i = BitVec.ofNat w (p + 2) then some (.word C)
        else if i = BitVec.ofNat w (p + 1) then some (.word B)
        else if i = BitVec.ofNat w p then some (.word A) else σ.memory i := by
  let t1 := σ.writeCellWord (BitVec.ofNat w p) A
  let t2 := t1.writeWord 5 (BitVec.ofNat w (p + 1))
  let t3 := t2.writeCellWord (BitVec.ofNat w (p + 1)) B
  let t4 := t3.writeWord 5 (BitVec.ofNat w (p + 2))
  let t5 := t4.writeCellWord (BitVec.ofNat w (p + 2)) C
  let t6 := t5.writeWord 5 (BitVec.ofNat w (p + 3))
  have e1 : Exec tape (.prim (.store 5 a)) σ cursor 1 (.normal t1 cursor) :=
    Exec.storeWord 5 a ptr ra
  have e2 : Exec tape (.prim (.wordBinary .add 5 5 6)) t1 cursor 1 (.normal t2 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w p) (b := 1) ptr one
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e3 : Exec tape (.prim (.store 5 b)) t2 cursor 1 (.normal t3 cursor) :=
    Exec.storeWord 5 b (by simp [t2]) (by simpa [t2, t1, Store.writeWord, Store.writeCellWord, b5] using rb)
  have e4 : Exec tape (.prim (.wordBinary .add 5 5 6)) t3 cursor 1 (.normal t4 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w (p + 1)) (b := 1) (by simp [t3, t2, Store.writeCellWord])
      (by simpa [t3, t2, t1, Store.writeWord, Store.writeCellWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  have e5 : Exec tape (.prim (.store 5 c)) t4 cursor 1 (.normal t5 cursor) :=
    Exec.storeWord 5 c (by simp [t4])
      (by simpa [t4, t3, t2, t1, Store.writeWord, Store.writeCellWord, c5] using rc)
  have e6 : Exec tape (.prim (.wordBinary .add 5 5 6)) t5 cursor 1 (.normal t6 cursor) :=
    Exec.wordBinary .add 5 5 6 (a := BitVec.ofNat w (p + 2)) (b := 1) (by simp [t5, t4, Store.writeCellWord])
      (by simpa [t5, t4, t3, t2, t1, Store.writeWord, Store.writeCellWord] using one)
      (by simp [evalWordBinary, BitVec.ofNat_add_ofNat])
  refine ⟨t6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), by simp [t6], ?_, rfl⟩
  intro r hr
  simp [t6, t5, t4, t3, t2, t1, Store.writeWord, Store.writeCellWord, hr]

@[expose] public def stageReportQuery (queryBounds heightSlot : ℕ) : Stmt :=
  .seq (storeRankArcControl 1 7 queryBounds)
    (.seq (storeRankArcControl 2 7 (queryBounds + 1)) (storeRankArcControl 3 7 heightSlot))

public theorem stageReportQuery_exec {w queryBounds heightSlot : ℕ} {lo hi h : BitVec w}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (boundsFit : queryBounds + 1 < 2 ^ w) (heightFits : heightSlot < 2 ^ w)
    (r1 : σ.reg 1 = some (.word lo)) (r2 : σ.reg 2 = some (.word hi)) (r3 : σ.reg 3 = some (.word h)) :
    ∃ out, Exec tape (stageReportQuery queryBounds heightSlot) σ cursor 6 (.normal out cursor) ∧
      (∀ r, r ≠ 7 → out.reg r = σ.reg r) ∧
      out.memory = fun i ↦ if i = BitVec.ofNat w heightSlot then some (.word h)
        else if i = BitVec.ofNat w (queryBounds + 1) then some (.word hi)
        else if i = BitVec.ofNat w queryBounds then some (.word lo) else σ.memory i := by
  obtain ⟨u1, e1, m1, g1⟩ := storeRankArcControl_exec (tape := tape) (cursor := cursor) 1 7
    (by decide) (by omega : queryBounds < 2 ^ w) r1
  obtain ⟨u2, e2, m2, g2⟩ := storeRankArcControl_exec (σ := u1) (tape := tape) (cursor := cursor) 2 7
    (by decide) boundsFit ((g1 2 (by decide)).trans r2)
  obtain ⟨u3, e3, m3, g3⟩ := storeRankArcControl_exec (σ := u2) (tape := tape) (cursor := cursor) 3 7
    (by decide) heightFits ((g2 3 (by decide)).trans ((g1 3 (by decide)).trans r3))
  refine ⟨u3, Exec.seqNormal e1 (Exec.seqNormal e2 e3), ?_, ?_⟩
  · intro r hr
    rw [g3 r hr, g2 r hr, g1 r hr]
  · rw [m3, m2, m1]

@[expose] public def emitCoveredReport (queryBounds outSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 3 7 queryBounds)
    (.seq (loadRankArcControl 4 7 (queryBounds + 1))
      (.seq (loadRankArcControl 2 7 outSlot)
        (.seq (.prim (.wordConst 5 1))
          (.seq (emitRunPair 3 4) (storeRankArcControl 2 7 outSlot)))))

public theorem emitCoveredReport_exec {w queryBounds outSlot lo hi p : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (boundsFit : queryBounds + 1 < 2 ^ w) (outFits : outSlot < 2 ^ w) (oneFits : 1 < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w queryBounds) = some (.word (BitVec.ofNat w lo)))
    (hiCell : σ.memory (BitVec.ofNat w (queryBounds + 1)) = some (.word (BitVec.ofNat w hi)))
    (outCell : σ.memory (BitVec.ofNat w outSlot) = some (.word (BitVec.ofNat w p))) :
    ∃ out, Exec tape (emitCoveredReport queryBounds outSlot) σ cursor 14 (.normal out cursor) ∧
      out.memory = fun i ↦ if i = BitVec.ofNat w outSlot then some (.word (BitVec.ofNat w (p + 3)))
        else if i = BitVec.ofNat w (p + 1) then some (.word (BitVec.ofNat w hi))
        else if i = BitVec.ofNat w p then some (.word (BitVec.ofNat w lo)) else σ.memory i := by
  obtain ⟨u1, e1, r13, m1, g1⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 3 7
    (by omega : queryBounds < 2 ^ w) loCell
  obtain ⟨u2, e2, r24, m2, g2⟩ := loadRankArcControl_exec (σ := u1) (tape := tape) (cursor := cursor) 4 7
    boundsFit (by rwa [m1])
  obtain ⟨u3, e3, r32, m3, g3⟩ := loadRankArcControl_exec (σ := u2) (tape := tape) (cursor := cursor) 2 7
    outFits (by rwa [m2, m1])
  let u4 := u3.writeWord 5 1
  have e4 : Exec tape (.prim (.wordConst 5 1)) u3 cursor 1 (.normal u4 cursor) := by
    simpa [u4] using (Exec.wordConst (σ := u3) (tape := tape) (cursor := cursor) 5 oneFits)
  have e5 := emitRunPair_exec (σ := u4) (tape := tape) (cursor := cursor) (p := p) (lo := lo) (hi := hi)
    3 4 (by decide) (by simpa [u4, Store.writeWord] using r32) (by simp [u4])
    (by simpa [u4, Store.writeWord, g3 3 (by decide) (by decide), g2 3 (by decide) (by decide)] using r13)
    (by simpa [u4, Store.writeWord, g3 4 (by decide) (by decide)] using r24)
  set u5 := ((u4.writeCellWord (BitVec.ofNat w p) (BitVec.ofNat w lo)).writeCellWord
      (BitVec.ofNat w (p + 1)) (BitVec.ofNat w hi)).writeWord 2 (BitVec.ofNat w (p + 3)) with hu5
  obtain ⟨u6, e6, m6, _⟩ := storeRankArcControl_exec (σ := u5) (tape := tape) (cursor := cursor)
    (value := BitVec.ofNat w (p + 3)) 2 7
    (by decide) outFits (by simp [u5])
  refine ⟨u6, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 e6)))), ?_⟩
  rw [m6]
  funext i
  simp only [u5, u4, Store.writeWord, Store.writeCellWord, m3, m2, m1]

@[expose] public def pushReportChildren (queryBounds topSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 1 7 queryBounds)
    (.seq (loadRankArcControl 2 7 (queryBounds + 1))
      (.seq (.prim (.wordConst 6 1))
        (.seq (.prim (.wordBinary .sub 3 3 6))
          (.seq (.prim (.wordBinary .sub 4 2 1))
            (.seq (.prim (.wordConst 0 2))
              (.seq (.prim (.wordBinary .div 4 4 0))
                (.seq (.prim (.wordBinary .add 4 4 1))
                  (.seq (loadRankArcControl 5 7 topSlot)
                    (.seq (pushFrameWords 4 2 3)
                      (.seq (pushFrameWords 1 4 3) (storeRankArcControl 5 7 topSlot)))))))))))

public theorem pushReportChildren_exec {w queryBounds topSlot lo hi g top : ℕ}
    {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (boundsFit : queryBounds + 1 < 2 ^ w) (topFits : topSlot < 2 ^ w) (twoFits : 2 < 2 ^ w)
    (ordered : lo < hi) (hiFits : hi < 2 ^ w)
    (loCell : σ.memory (BitVec.ofNat w queryBounds) = some (.word (BitVec.ofNat w lo)))
    (hiCell : σ.memory (BitVec.ofNat w (queryBounds + 1)) = some (.word (BitVec.ofNat w hi)))
    (topCell : σ.memory (BitVec.ofNat w topSlot) = some (.word (BitVec.ofNat w top)))
    (height : σ.reg 3 = some (.word (BitVec.ofNat w (g + 1)))) :
    let mid := lo + (hi - lo) / 2
    ∃ out, Exec tape (pushReportChildren queryBounds topSlot) σ cursor 26 (.normal out cursor) ∧
      out.memory = fun i ↦ if i = BitVec.ofNat w topSlot then some (.word (BitVec.ofNat w (top + 6)))
        else if i = BitVec.ofNat w (top + 3 + 2) then some (.word (BitVec.ofNat w g))
        else if i = BitVec.ofNat w (top + 3 + 1) then some (.word (BitVec.ofNat w mid))
        else if i = BitVec.ofNat w (top + 3) then some (.word (BitVec.ofNat w lo))
        else if i = BitVec.ofNat w (top + 2) then some (.word (BitVec.ofNat w g))
        else if i = BitVec.ofNat w (top + 1) then some (.word (BitVec.ofNat w hi))
        else if i = BitVec.ofNat w top then some (.word (BitVec.ofNat w mid)) else σ.memory i := by
  intro mid
  have oneFits : 1 < 2 ^ w := by omega
  obtain ⟨u1, e1, r11, m1, g1⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 1 7
    (by omega : queryBounds < 2 ^ w) loCell
  obtain ⟨u2, e2, r22, m2, g2⟩ := loadRankArcControl_exec (σ := u1) (tape := tape) (cursor := cursor) 2 7
    boundsFit (by rwa [m1])
  have r21 : u2.reg 1 = some (.word (BitVec.ofNat w lo)) := (g2 1 (by decide) (by decide)).trans r11
  have r23 : u2.reg 3 = some (.word (BitVec.ofNat w (g + 1))) :=
    (g2 3 (by decide) (by decide)).trans ((g1 3 (by decide) (by decide)).trans height)
  let u3 := u2.writeWord 6 1
  let u4 := u3.writeWord 3 (BitVec.ofNat w g)
  let u5 := u4.writeWord 4 (BitVec.ofNat w (hi - lo))
  let u6 := u5.writeWord 0 (BitVec.ofNat w 2)
  let u7 := u6.writeWord 4 (BitVec.ofNat w ((hi - lo) / 2))
  let u8 := u7.writeWord 4 (BitVec.ofNat w mid)
  have e3 : Exec tape (.prim (.wordConst 6 1)) u2 cursor 1 (.normal u3 cursor) := by
    simpa [u3] using (Exec.wordConst (σ := u2) (tape := tape) (cursor := cursor) 6 oneFits)
  have e4 : Exec tape (.prim (.wordBinary .sub 3 3 6)) u3 cursor 1 (.normal u4 cursor) :=
    Exec.wordBinary .sub 3 3 6 (a := BitVec.ofNat w (g + 1)) (b := 1)
      (by simpa [u3, Store.writeWord] using r23) (by simp [u3])
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ oneFits (by omega : 1 ≤ g + 1)])
  have e5 : Exec tape (.prim (.wordBinary .sub 4 2 1)) u4 cursor 1 (.normal u5 cursor) :=
    Exec.wordBinary .sub 4 2 1 (a := BitVec.ofNat w hi) (b := BitVec.ofNat w lo)
      (by simpa [u4, u3, Store.writeWord] using r22) (by simpa [u4, u3, Store.writeWord] using r21)
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega : lo < 2 ^ w) ordered.le])
  have e6 : Exec tape (.prim (.wordConst 0 2)) u5 cursor 1 (.normal u6 cursor) :=
    Exec.wordConst 0 twoFits
  have twoNe : BitVec.ofNat w 2 ≠ 0 := by
    intro zero
    have := congrArg BitVec.toNat zero
    simp [Nat.mod_eq_of_lt twoFits] at this
  have e7 : Exec tape (.prim (.wordBinary .div 4 4 0)) u6 cursor 1 (.normal u7 cursor) := by
    refine Exec.wordBinary .div 4 4 0 (a := BitVec.ofNat w (hi - lo)) (b := BitVec.ofNat w 2)
      (by simp [u6, u5, Store.writeWord]) (by simp [u6]) ?_
    simp only [evalWordBinary, twoNe, ite_false, Option.some.injEq, Value.word.injEq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_udiv, Nat.mod_eq_of_lt (by omega : hi - lo < 2 ^ w),
      Nat.mod_eq_of_lt twoFits, Nat.mod_eq_of_lt (by omega : (hi - lo) / 2 < 2 ^ w)]
  have e8 : Exec tape (.prim (.wordBinary .add 4 4 1)) u7 cursor 1 (.normal u8 cursor) := by
    refine Exec.wordBinary .add 4 4 1 (a := BitVec.ofNat w ((hi - lo) / 2)) (b := BitVec.ofNat w lo)
      (by simp [u7]) (by simpa [u7, u6, u5, u4, u3, Store.writeWord] using r21) ?_
    simp only [evalWordBinary, Option.some.injEq, Value.word.injEq, BitVec.ofNat_add_ofNat, mid]
    congr 1
    omega
  obtain ⟨u9, e9, r95, m9, g9⟩ := loadRankArcControl_exec (σ := u8) (tape := tape) (cursor := cursor) 5 7
    topFits (by simpa [u8, u7, u6, u5, u4, u3, m2, m1] using topCell)
  have keep9 (r : Register) (h5 : r ≠ 5) (h7 : r ≠ 7) : u9.reg r = u8.reg r := g9 r h5 h7
  obtain ⟨u10, e10, r105, g10, m10⟩ := pushFrameWords_exec (σ := u9) (tape := tape) (cursor := cursor)
    (p := top) (A := BitVec.ofNat w mid) (B := BitVec.ofNat w hi) (C := BitVec.ofNat w g) 4 2 3 (by decide) (by decide) (by decide) r95
    (by rw [keep9 6 (by decide) (by decide)]; simp [u8, u7, u6, u5, u4, u3, Store.writeWord])
    (by rw [keep9 4 (by decide) (by decide)]; simp [u8])
    (by rw [keep9 2 (by decide) (by decide)]; simpa [u8, u7, u6, u5, u4, u3, Store.writeWord] using r22)
    (by rw [keep9 3 (by decide) (by decide)]; simp [u8, u7, u6, u5, u4, Store.writeWord])
  obtain ⟨u11, e11, r115, g11, m11⟩ := pushFrameWords_exec (σ := u10) (tape := tape) (cursor := cursor)
    (p := top + 3) (A := BitVec.ofNat w lo) (B := BitVec.ofNat w mid) (C := BitVec.ofNat w g) 1 4 3 (by decide) (by decide) (by decide) r105
    (by rw [g10 6 (by decide), keep9 6 (by decide) (by decide)]; simp [u8, u7, u6, u5, u4, u3, Store.writeWord])
    (by rw [g10 1 (by decide), keep9 1 (by decide) (by decide)]; simpa [u8, u7, u6, u5, u4, u3, Store.writeWord] using r21)
    (by rw [g10 4 (by decide), keep9 4 (by decide) (by decide)]; simp [u8])
    (by rw [g10 3 (by decide), keep9 3 (by decide) (by decide)]; simp [u8, u7, u6, u5, u4, Store.writeWord])
  obtain ⟨u12, e12, m12, _⟩ := storeRankArcControl_exec (σ := u11) (tape := tape) (cursor := cursor)
    (value := BitVec.ofNat w (top + 3 + 3)) 5 7
    (by decide) topFits r115
  refine ⟨u12, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8
      (Exec.seqNormal e9 (Exec.seqNormal e10 (Exec.seqNormal e11 e12)))))))))), ?_⟩
  rw [m12, m11, m10, m9]
  funext i
  simp only [u8, u7, u6, u5, u4, u3, Store.writeWord, m2, m1, Nat.add_assoc]

@[expose] public def reportLoopTest (topSlot baseSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 5 7 topSlot)
    (.seq (loadRankArcControl 6 7 baseSlot) (.prim (.wordBinary .sub 7 5 6)))

public theorem reportLoopTest_exec {w topSlot baseSlot base n : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (topFits : topSlot < 2 ^ w) (baseFits : baseSlot < 2 ^ w) (stackFits : base + n < 2 ^ w)
    (topCell : σ.memory (BitVec.ofNat w topSlot) = some (.word (BitVec.ofNat w (base + n))))
    (baseCell : σ.memory (BitVec.ofNat w baseSlot) = some (.word (BitVec.ofNat w base))) :
    ∃ out, Exec tape (reportLoopTest topSlot baseSlot) σ cursor 5 (.normal out cursor) ∧
      out.reg 7 = some (.word (BitVec.ofNat w n)) ∧ out.memory = σ.memory := by
  obtain ⟨u1, e1, r15, m1, _⟩ := loadRankArcControl_exec (tape := tape) (cursor := cursor) 5 7 topFits topCell
  obtain ⟨u2, e2, r26, m2, g2⟩ := loadRankArcControl_exec (σ := u1) (tape := tape) (cursor := cursor) 6 7
    baseFits (by rwa [m1])
  have e3 : Exec tape (.prim (.wordBinary .sub 7 5 6)) u2 cursor 1
      (.normal (u2.writeWord 7 (BitVec.ofNat w n)) cursor) :=
    Exec.wordBinary .sub 7 5 6 (a := BitVec.ofNat w (base + n)) (b := BitVec.ofNat w base)
      ((g2 5 (by decide) (by decide)).trans r15) r26
      (by simp [evalWordBinary, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega : base < 2 ^ w)
        (by omega : base ≤ base + n)])
  exact ⟨_, Exec.seqNormal e1 (Exec.seqNormal e2 e3), by simp, by simp [m2, m1]⟩

#print axioms ReportStackCells.congr
#print axioms popReportFrame_exec
#print axioms reportMidWord
#print axioms pushFrameWords_exec
#print axioms stageReportQuery_exec
#print axioms emitCoveredReport_exec
#print axioms pushReportChildren_exec
#print axioms reportLoopTest_exec

end BaselineAudit
