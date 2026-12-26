module

public import RedBlueArcFoldAudit
public import RedBlueIndexedArcAudit
public import CellOpsRamAudit
public import LowerEnvelopeScanRamAudit

namespace BaselineAudit

open UDG.Ram Set

public theorem unitFeasible_iff (t : ℝ) : 0 ≤ 1 - t ^ 2 ↔ t ∈ Icc (-1 : ℝ) 1 := by
  rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_le, Set.mem_Icc]

@[expose] public def BestCells {w n : ℕ} (memory : BitVec w → Option (Value w)) (S : ℕ)
    (a b : Fin n → ℝ) (x : ℝ) : Option (Fin n) → Prop
  | none => memory (BitVec.ofNat w (S + 3)) = some (comparisonWord w false) ∧
      ∃ h : ℝ, memory (BitVec.ofNat w (S + 4)) = some (.real h)
  | some j => x - a j ∈ Icc (-1 : ℝ) 1 ∧
      memory (BitVec.ofNat w (S + 3)) = some (comparisonWord w true) ∧
      memory (BitVec.ofNat w (S + 4)) = some (.real (unitArcHeight (a j) (b j) x)) ∧
      memory (BitVec.ofNat w (S + 5)) = some (.word (BitVec.ofNat w j.val))

public theorem BestCells.congr {w n S : ℕ} {a b : Fin n → ℝ} {x : ℝ}
    {before after : BitVec w → Option (Value w)} {best : Option (Fin n)}
    (same : ∀ i, 3 ≤ i → i < 6 → after (BitVec.ofNat w (S + i)) = before (BitVec.ofNat w (S + i)))
    (cells : BestCells before S a b x best) : BestCells after S a b x best := by
  cases best with
  | none =>
    obtain ⟨p, h, hh⟩ := cells
    exact ⟨(same 3 (by omega) (by omega)).trans p, h, (same 4 (by omega) (by omega)).trans hh⟩
  | some j =>
    obtain ⟨f, p, h, r⟩ := cells
    exact ⟨f, (same 3 (by omega) (by omega)).trans p, (same 4 (by omega) (by omega)).trans h,
      (same 5 (by omega) (by omega)).trans r⟩

public theorem RedCenterMemory.congr {w n base : ℕ} {a b : Fin n → ℝ}
    {before after : BitVec w → Option (Value w)}
    (same : ∀ i, i < 2 * n → after (BitVec.ofNat w (base + i)) = before (BitVec.ofNat w (base + i)))
    (array : RedCenterMemory base a b before) : RedCenterMemory base a b after :=
  ⟨array.capacity, fun i ↦ (same _ (by omega)).trans (array.xCells i),
    fun i ↦ by rw [show base + 2 * i.val + 1 = base + (2 * i.val + 1) by ring]
               exact (same _ (by omega)).trans (by simpa [Nat.add_assoc] using array.yCells i)⟩

public theorem bestHeight_isSome {n : ℕ} {a b : Fin n → ℝ} {x : ℝ} {best : Option (Fin n)}
    (feasible : ∀ j, best = some j → x - a j ∈ Icc (-1 : ℝ) 1) :
    (best.bind (arcOptionHeight a b x)).isSome = best.isSome := by
  cases best with
  | none => rfl
  | some j => simp [arcOptionHeight, feasible j rfl]

@[expose] public def storeBestArc (S : ℕ) : Stmt :=
  .seq (.prim (.wordConst 1 1))
  (.seq (storeRankArcControl 1 2 (S + 3))
  (.seq (.prim (.wordConst 2 (S + 4)))
  (.seq (.prim (.store 2 7))
  (.seq (loadRankArcControl 3 2 (S + 1)) (storeRankArcControl 3 2 (S + 5))))))

@[expose] public def scanArcBody (S : ℕ) : Stmt :=
  .seq (.prim (.wordConst 7 (S + 6)))
  (.seq (.prim (.load .real 0 7))
  (.seq (loadRankArcControl 1 7 S)
  (.seq (loadRankArcControl 2 7 (S + 1))
  (.seq evaluateIndexedRedArc
  (.seq (loadRankArcControl 5 1 (S + 3))
  (.seq (.prim (.wordConst 1 (S + 4)))
  (.seq (.prim (.load .real 4 1))
  (.seq decideArcReplacement
  (.seq (.ite 6 (.prim (.wordConst 3 0)) (storeBestArc S))
  (.seq (addConstCell (S + 1) (S + 1) 1)
  (.seq (subConstCell (S + 2) (S + 2) 1) (loadRankArcControl 3 7 (S + 2)))))))))))))

set_option maxHeartbeats 4000000 in
public theorem scanArcBody_exec {w n base S c : ℕ} {a b : Fin n → ℝ} {x : ℝ} {best : Option (Fin n)}
    {i : Fin n} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (fits : S + 7 < 2 ^ w) (above : S + 7 ≤ base)
    (array : RedCenterMemory base a b σ.memory)
    (baseCell : σ.memory (BitVec.ofNat w S) = some (.word (BitVec.ofNat w base)))
    (rankCell : σ.memory (BitVec.ofNat w (S + 1)) = some (.word (BitVec.ofNat w i.val)))
    (countCell : σ.memory (BitVec.ofNat w (S + 2)) = some (.word (BitVec.ofNat w (c + 1))))
    (queryCell : σ.memory (BitVec.ofNat w (S + 6)) = some (.real x))
    (bestCells : BestCells σ.memory S a b x best) :
    ∃ (k : ℕ) (out : Store w), Exec tape (scanArcBody S) σ cursor k (.normal out cursor) ∧ k ≤ 54 ∧
      BestCells out.memory S a b x (arcScanStep a b x best i) ∧
      out.memory (BitVec.ofNat w (S + 1)) = some (.word (BitVec.ofNat w (i.val + 1))) ∧
      out.memory (BitVec.ofNat w (S + 2)) = some (.word (BitVec.ofNat w c)) ∧
      out.reg 3 = some (.word (BitVec.ofNat w c)) ∧
      ∀ addr, addr < 2 ^ w → (addr < S + 1 ∨ S + 6 ≤ addr) →
        out.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) := by
  have oneFits : 1 < 2 ^ w := by omega
  have iLt := i.isLt

  let s0a := σ.writeWord 7 (BitVec.ofNat w (S + 6))
  have e0a : Exec tape (.prim (.wordConst 7 (S + 6))) σ cursor 1 (.normal s0a cursor) :=
    Exec.wordConst 7 (by omega)
  let s0 := s0a.writeRegisterValue 0 (.real x)
  have e0 : Exec tape (.prim (.load .real 0 7)) s0a cursor 1 (.normal s0 cursor) :=
    Exec.loadRealValue 0 7 (addr := BitVec.ofNat w (S + 6)) (by simp [s0a]) (by simpa [s0a] using queryCell)
  have m0 : s0.memory = σ.memory := by simp [s0, s0a]
  obtain ⟨s1, e1, s1r1, m1, f1⟩ := loadRankArcControl_exec (σ := s0) (slot := S) (tape := tape)
    (cursor := cursor) 1 7 (by omega) (by rw [m0]; exact baseCell)
  obtain ⟨s2, e2, s2r2, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := S + 1) (tape := tape)
    (cursor := cursor) 2 7 (by omega) (by rw [m1, m0]; exact rankCell)
  have m2σ : s2.memory = σ.memory := by rw [m2, m1, m0]
  have s2r0 : s2.reg 0 = some (.real x) := by
    rw [f2 0 (by decide) (by decide), f1 0 (by decide) (by decide)]; simp [s0]
  have s2r1 : s2.reg 1 = some (.word (BitVec.ofNat w base)) := by
    rw [f2 1 (by decide) (by decide), s1r1]

  obtain ⟨s3, e3, _, s3r6, s3valid, _, m3, s3r0⟩ := evaluateIndexedRedArc_steps (σ := s2) (tape := tape)
    (cursor := cursor) i (by rw [m2σ]; exact array) s2r0 s2r1 s2r2
  have m3σ : s3.memory = σ.memory := m3.trans m2σ

  obtain ⟨s4, e4, s4r5, m4, f4⟩ := loadRankArcControl_exec (σ := s3) (slot := S + 3) (tape := tape)
    (cursor := cursor) (value := if best.isSome then 1 else 0) 5 1 (by omega) (by
      rw [m3σ]
      cases best with
      | none => simpa [comparisonWord] using bestCells.1
      | some j => simpa [comparisonWord] using bestCells.2.1)
  have m4σ : s4.memory = σ.memory := m4.trans m3σ
  obtain ⟨h0, h0cell, h0eq⟩ : ∃ h0 : ℝ, σ.memory (BitVec.ofNat w (S + 4)) = some (.real h0) ∧
      ∀ j, best = some j → h0 = unitArcHeight (a j) (b j) x := by
    cases best with
    | none => obtain ⟨h, hh⟩ := bestCells.2; exact ⟨h, hh, fun j hj ↦ by cases hj⟩
    | some j => exact ⟨_, bestCells.2.2.1, fun k hk ↦ by cases hk; rfl⟩
  let s5a := s4.writeWord 1 (BitVec.ofNat w (S + 4))
  have e5a : Exec tape (.prim (.wordConst 1 (S + 4))) s4 cursor 1 (.normal s5a cursor) :=
    Exec.wordConst 1 (by omega)
  let s5 := s5a.writeRegisterValue 4 (.real h0)
  have e5 : Exec tape (.prim (.load .real 4 1)) s5a cursor 1 (.normal s5 cursor) :=
    Exec.loadRealValue 4 1 (addr := BitVec.ofNat w (S + 4)) (by simp [s5a])
      (by simpa [s5a, m4σ] using h0cell)
  have m5σ : s5.memory = σ.memory := by simp [s5, s5a, m4σ]

  have feasibleBest : ∀ j, best = some j → x - a j ∈ Icc (-1 : ℝ) 1 := by
    intro j hj; subst hj; exact bestCells.1
  have newSome : (arcOptionHeight a b x i).isSome = decide (0 ≤ 1 - (x - a i) ^ 2) := by
    by_cases f : x - a i ∈ Icc (-1 : ℝ) 1
    · simp [arcOptionHeight, f, (unitFeasible_iff _).mpr f]
    · simp [arcOptionHeight, f, mt (unitFeasible_iff _).mp f]
  have s5r7 : s5.reg 7 = s3.reg 7 := by
    simp only [s5, s5a, Store.writeRegisterValue, Store.writeWord]
    rw [ite_eq_right (by decide), ite_eq_right (by decide), f4 7 (by decide) (by decide)]
  obtain ⟨s6, k6, e6, _, s6r6, s6r0, s6r7, m6, c6⟩ := decideArcReplacement_steps (σ := s5) (tape := tape)
    (cursor := cursor) (best.bind (arcOptionHeight a b x)) (arcOptionHeight a b x i)
    (by
      simp only [s5, s5a, Store.writeRegisterValue, Store.writeWord]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), s4r5, bestHeight_isSome feasibleBest]
      cases best <;> rfl)
    (by
      simp only [s5, s5a, Store.writeRegisterValue, Store.writeWord]
      rw [ite_eq_right (by decide), ite_eq_right (by decide), f4 6 (by decide) (by decide), s3r6, newSome])
    (by
      intro h hh
      simp [s5]
      cases best with
      | none => cases hh
      | some j =>
        simp only [Option.bind_some, arcOptionHeight, feasibleBest j rfl, ↓reduceIte,
          Option.some.injEq] at hh
        rw [h0eq j rfl, hh])
    (by
      intro h hh
      rw [s5r7]
      have f : x - a i ∈ Icc (-1 : ℝ) 1 := by
        by_contra nf; simp [arcOptionHeight, nf] at hh
      simp only [arcOptionHeight, f, ↓reduceIte, Option.some.injEq] at hh
      rw [s3valid ((unitFeasible_iff _).mpr f), hh])
    oneFits
  have m6σ : s6.memory = σ.memory := m6.trans m5σ

  have branch : ∃ (k7 : ℕ) (s7 : Store w),
      Exec tape (.ite 6 (.prim (.wordConst 3 0)) (storeBestArc S)) s6 cursor k7 (.normal s7 cursor) ∧
      k7 ≤ 10 ∧ BestCells s7.memory S a b x (arcScanStep a b x best i) ∧
      ∀ addr, addr < 2 ^ w → (addr < S + 3 ∨ S + 6 ≤ addr) →
        s7.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) := by
    by_cases rep : replaceArcHeight (best.bind (arcOptionHeight a b x)) (arcOptionHeight a b x i) = true
    · have test : s6.reg 6 = some (.word 1) := by rw [s6r6, rep]; rfl
      have f : x - a i ∈ Icc (-1 : ℝ) 1 := by
        by_contra nf
        simp [arcOptionHeight, nf, replaceArcHeight] at rep
      have s6r7' : s6.reg 7 = some (.real (unitArcHeight (a i) (b i) x)) := by
        rw [s6r7, s5r7]; exact s3valid ((unitFeasible_iff _).mpr f)
      let t1 := s6.writeWord 1 (BitVec.ofNat w 1)
      have u1 : Exec tape (.prim (.wordConst 1 1)) s6 cursor 1 (.normal t1 cursor) := Exec.wordConst 1 oneFits
      obtain ⟨t2, u2, mt2, ft2⟩ := storeRankArcControl_exec (σ := t1) (slot := S + 3) (value := BitVec.ofNat w 1) (tape := tape)
        (cursor := cursor) 1 2 (by decide) (by omega) (by simp [t1])
      let t3 := t2.writeWord 2 (BitVec.ofNat w (S + 4))
      have u3 : Exec tape (.prim (.wordConst 2 (S + 4))) t2 cursor 1 (.normal t3 cursor) :=
        Exec.wordConst 2 (by omega)
      have u4 := Exec.storeRealValue (σ := t3) (tape := tape) (cursor := cursor) 2 7
        (pointer := BitVec.ofNat w (S + 4)) (value := unitArcHeight (a i) (b i) x) (by simp [t3])
        (by simp only [t3, Store.writeWord]; rw [ite_eq_right (by decide), ft2 7 (by decide)]
            simp only [t1, Store.writeWord]; rw [ite_eq_right (by decide)]; exact s6r7')
      let t4 := t3.writeRealCell (BitVec.ofNat w (S + 4)) (unitArcHeight (a i) (b i) x)
      have mt4 : t4.memory = cellUpdate (cellUpdate σ.memory (S + 3) (.word (BitVec.ofNat w 1))) (S + 4)
          (.real (unitArcHeight (a i) (b i) x)) := by
        funext addr
        simp [t4, t3, Store.writeRealCell, Store.writeWord, mt2, t1, m6σ, cellUpdate]
      obtain ⟨t5, u5, t5r3, mt5, _⟩ := loadRankArcControl_exec (σ := t4) (slot := S + 1)
        (value := BitVec.ofNat w i.val) (tape := tape) (cursor := cursor) 3 2 (by omega)
        (by rw [mt4]; simp (disch := omega) only [cellUpdate_other]; exact rankCell)
      obtain ⟨t6, u6, mt6, _⟩ := storeRankArcControl_exec (σ := t5) (slot := S + 5) (tape := tape)
        (cursor := cursor) 3 2 (by decide) (by omega) t5r3
      have run : Exec tape (storeBestArc S) s6 cursor 9 (.normal t6 cursor) :=
        Exec.seqNormal u1 (Exec.seqNormal u2 (Exec.seqNormal u3 (Exec.seqNormal u4 (Exec.seqNormal u5 u6))))
      have mt6' : t6.memory = cellUpdate (cellUpdate (cellUpdate σ.memory (S + 3) (.word (BitVec.ofNat w 1)))
          (S + 4) (.real (unitArcHeight (a i) (b i) x))) (S + 5) (.word (BitVec.ofNat w i.val)) := by
        rw [mt6, mt5, mt4]; rfl
      refine ⟨9 + 1, t6, Exec.iteNonzero (x := .prim (.wordConst 3 0)) test (one_ne_zero_word oneFits) run,
        by omega, ?_, ?_⟩
      · have step : arcScanStep a b x best i = some i := by simp [arcScanStep, rep]
        rw [step]
        refine ⟨f, ?_, ?_, ?_⟩
        · rw [mt6']; simp (disch := omega) only [cellUpdate_other, cellUpdate_same]; rfl
        · rw [mt6']; simp (disch := omega) only [cellUpdate_other, cellUpdate_same]
        · rw [mt6']; simp (disch := omega) only [cellUpdate_same]
      · intro addr aFits h
        rw [mt6']; simp (disch := omega) only [cellUpdate_other]
    · have test : s6.reg 6 = some (.word 0) := by
        rw [s6r6, Bool.eq_false_iff.mpr rep]; rfl
      let t1 := s6.writeWord 3 (BitVec.ofNat w 0)
      have u1 : Exec tape (.prim (.wordConst 3 0)) s6 cursor 1 (.normal t1 cursor) :=
        Exec.wordConst 3 (by omega)
      refine ⟨1 + 2, t1, Exec.iteZeroNormal (y := storeBestArc S) test u1, by omega, ?_, ?_⟩
      · have step : arcScanStep a b x best i = best := by simp [arcScanStep, rep]
        rw [step]
        exact BestCells.congr (fun j _ _ ↦ by simp [t1, m6σ]) bestCells
      · intro addr _ _
        simp [t1, m6σ]
  obtain ⟨k7, s7, e7, c7, best7, keep7⟩ := branch

  obtain ⟨s8, e8, m8⟩ := addConstCell_exec (σ := s7) (tape := tape) (cursor := cursor) (dst := S + 1)
    (aSlot := S + 1) (k := 1) (a := i.val) (by omega) (by omega) (by omega)
    (by rw [keep7 _ (by omega) (by omega)]; exact rankCell)
  obtain ⟨s9, e9, m9⟩ := subConstCell_exec (σ := s8) (tape := tape) (cursor := cursor) (dst := S + 2)
    (aSlot := S + 2) (k := 1) (a := c + 1) (by omega) (by omega) (by omega) (by omega)
    (by rw [m8]; simp (disch := omega) only [cellUpdate_other]; rw [keep7 _ (by omega) (by omega)]
        exact countCell)
  obtain ⟨s10, e10, s10r3, m10, _⟩ := loadRankArcControl_exec (σ := s9) (slot := S + 2)
    (value := BitVec.ofNat w c) (tape := tape) (cursor := cursor) 3 7 (by omega)
    (by rw [m9]; simp (disch := omega) only [cellUpdate_same, Nat.add_sub_cancel])
  have run := Exec.seqNormal e0a (Exec.seqNormal e0 (Exec.seqNormal e1 (Exec.seqNormal e2
    (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5a (Exec.seqNormal e5 (Exec.seqNormal e6
      (Exec.seqNormal e7 (Exec.seqNormal e8 (Exec.seqNormal e9 e10)))))))))))
  refine ⟨_, s10, run, by omega, ?_, ?_, ?_, s10r3, ?_⟩
  · refine BestCells.congr (fun j h3 h6 ↦ ?_) best7
    rw [m10, m9, m8]
    simp (disch := omega) only [cellUpdate_other]
  · rw [m10, m9]; simp (disch := omega) only [cellUpdate_other, m8, cellUpdate_same]
  · rw [m10, m9]; simp (disch := omega) only [cellUpdate_same, Nat.add_sub_cancel]
  · intro addr aFits h
    rw [m10, m9, m8]
    simp (disch := omega) only [cellUpdate_other]
    exact keep7 addr aFits (by omega)

set_option maxHeartbeats 2000000 in

public theorem scanArcLoop_exec {w n base S : ℕ} {a b : Fin n → ℝ} {x : ℝ} {tape : BitTape}
    {cursor : ℕ} (fits : S + 7 < 2 ^ w) (above : S + 7 ≤ base) :
    ∀ (ls : List (Fin n)) (σ : Store w) (lo : ℕ) (best : Option (Fin n)),
      (∀ t (h : t < ls.length), (ls[t]).val = lo + t) → lo + ls.length ≤ n →
      RedCenterMemory base a b σ.memory →
      σ.memory (BitVec.ofNat w S) = some (.word (BitVec.ofNat w base)) →
      σ.memory (BitVec.ofNat w (S + 1)) = some (.word (BitVec.ofNat w lo)) →
      σ.memory (BitVec.ofNat w (S + 2)) = some (.word (BitVec.ofNat w ls.length)) →
      σ.memory (BitVec.ofNat w (S + 6)) = some (.real x) →
      BestCells σ.memory S a b x best → σ.reg 3 = some (.word (BitVec.ofNat w ls.length)) →
      ∃ (k : ℕ) (out : Store w), Exec tape (.loop 3 (scanArcBody S)) σ cursor k (.normal out cursor) ∧
        BestCells out.memory S a b x (ls.foldl (arcScanStep a b x) best) ∧ k ≤ 56 * ls.length + 1 ∧
        ∀ addr, addr < 2 ^ w → (addr < S + 1 ∨ S + 6 ≤ addr) →
          out.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr)
  | [], σ, _, best, _, _, _, _, _, _, _, bestCells, r3 =>
    ⟨1, σ, Exec.loopExit (by simpa using r3), bestCells, by simp, fun _ _ _ ↦ rfl⟩
  | i :: rest, σ, lo, best, consec, bound, array, baseCell, rankCell, countCell, queryCell, bestCells, r3 => by
    simp only [List.length_cons] at bound countCell r3
    have hi : i.val = lo := by
      have h := consec 0 (by simp)
      rw [List.getElem_cons_zero] at h
      simpa using h
    obtain ⟨k1, s1, body, cost1, best1, rank1, count1, s1r3, keep1⟩ :=
      scanArcBody_exec (σ := σ) (tape := tape) (cursor := cursor) (i := i) (best := best) (c := rest.length)
        fits above array baseCell (by rw [hi]; exact rankCell) countCell queryCell bestCells
    have keepArray : RedCenterMemory base a b s1.memory :=
      RedCenterMemory.congr (fun j hj ↦ keep1 _ (by have := array.capacity; omega) (Or.inr (by omega))) array
    obtain ⟨k2, out, loop, best2, cost2, keep2⟩ :=
      scanArcLoop_exec fits above rest s1 (lo + 1) (arcScanStep a b x best i)
        (fun t h ↦ by have := consec (t + 1) (by simp; omega); simp at this; omega) (by omega) keepArray
        (by rw [keep1 S (by omega) (Or.inl (by omega))]; exact baseCell) (by rw [rank1, hi])
        count1 (by rw [keep1 (S + 6) (by omega) (Or.inr le_rfl)]; exact queryCell) best1 s1r3
    have nonzero : BitVec.ofNat w (rest.length + 1) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show rest.length + 1 < 2 ^ w by have := array.capacity; omega)] at this
    refine ⟨k1 + 2 + k2, out, Exec.loopNormal (v := BitVec.ofNat w (rest.length + 1)) r3 nonzero body loop,
      best2, by simp only [List.length_cons]; omega, fun addr aFits h ↦ ?_⟩
    rw [keep2 addr aFits h, keep1 addr aFits h]

@[expose] public def scanArcRange (S : ℕ) : Stmt :=
  .seq (.seq (.prim (.wordConst 0 0)) (storeRankArcControl 0 7 (S + 3)))
  (.seq (.prim (.realConst 4 0))
  (.seq (.prim (.wordConst 7 (S + 4)))
  (.seq (.prim (.store 7 4))
  (.seq (loadRankArcControl 3 7 (S + 2)) (.loop 3 (scanArcBody S))))))

set_option maxHeartbeats 2000000 in

public theorem scanArcRange_exec {w n base S lo : ℕ} {a b : Fin n → ℝ} {x : ℝ} {ls : List (Fin n)}
    {σ : Store w} {tape : BitTape} {cursor : ℕ} (fits : S + 7 < 2 ^ w) (above : S + 7 ≤ base)
    (consec : ∀ t (h : t < ls.length), (ls[t]).val = lo + t) (bound : lo + ls.length ≤ n)
    (array : RedCenterMemory base a b σ.memory)
    (baseCell : σ.memory (BitVec.ofNat w S) = some (.word (BitVec.ofNat w base)))
    (rankCell : σ.memory (BitVec.ofNat w (S + 1)) = some (.word (BitVec.ofNat w lo)))
    (countCell : σ.memory (BitVec.ofNat w (S + 2)) = some (.word (BitVec.ofNat w ls.length)))
    (queryCell : σ.memory (BitVec.ofNat w (S + 6)) = some (.real x)) :
    ∃ (k : ℕ) (out : Store w), Exec tape (scanArcRange S) σ cursor k (.normal out cursor) ∧
      BestCells out.memory S a b x (scanFeasibleArcs a b x ls) ∧ k ≤ 56 * ls.length + 9 ∧
      ∀ addr, addr < 2 ^ w → (addr < S + 1 ∨ S + 6 ≤ addr) →
        out.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) := by
  let s1a := σ.writeWord 0 (BitVec.ofNat w 0)
  have e1a : Exec tape (.prim (.wordConst 0 0)) σ cursor 1 (.normal s1a cursor) := Exec.wordConst 0 (by omega)
  obtain ⟨s1, e1b, m1, _⟩ := storeRankArcControl_exec (σ := s1a) (slot := S + 3) (value := BitVec.ofNat w 0)
    (tape := tape) (cursor := cursor) 0 7 (by decide) (by omega) (by simp [s1a])
  have e1 := Exec.seqNormal e1a e1b
  let s2 := s1.writeRegisterValue 4 (.real ((0 : ℚ) : ℝ))
  have e2 : Exec tape (.prim (.realConst 4 0)) s1 cursor 1 (.normal s2 cursor) := Exec.realConstant 4 0
  let s3 := s2.writeWord 7 (BitVec.ofNat w (S + 4))
  have e3 : Exec tape (.prim (.wordConst 7 (S + 4))) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordConst 7 (by omega)
  have e4 := Exec.storeRealValue (σ := s3) (tape := tape) (cursor := cursor) 7 4
    (pointer := BitVec.ofNat w (S + 4)) (value := ((0 : ℚ) : ℝ)) (by simp [s3])
    (by simp [s3, s2, Store.writeWord])
  let s4 := s3.writeRealCell (BitVec.ofNat w (S + 4)) ((0 : ℚ) : ℝ)
  have m4 : s4.memory = cellUpdate (cellUpdate σ.memory (S + 3) (.word (BitVec.ofNat w 0))) (S + 4)
      (.real ((0 : ℚ) : ℝ)) := by
    funext addr
    simp [s4, s3, s2, Store.writeRealCell, Store.writeWord, m1, s1a, cellUpdate]
  obtain ⟨s5, e5, s5r3, m5, _⟩ := loadRankArcControl_exec (σ := s4) (slot := S + 2) (tape := tape)
    (cursor := cursor) 3 7 (by omega) (by rw [m4]; simp (disch := omega) only [cellUpdate_other]; exact countCell)
  have m5σ : s5.memory = s4.memory := m5
  have keep5 : ∀ addr, addr < 2 ^ w → (addr < S + 3 ∨ S + 5 ≤ addr) →
      s5.memory (BitVec.ofNat w addr) = σ.memory (BitVec.ofNat w addr) := by
    intro addr aFits h
    rw [m5σ, m4]; simp (disch := omega) only [cellUpdate_other]
  have sorted : ls.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq
    rw [Fin.lt_def, consec p hp, consec q hq]
    omega
  obtain ⟨k, out, loop, bestOut, cost, keep⟩ :=
    scanArcLoop_exec (tape := tape) (cursor := cursor) fits above ls s5 lo none consec bound
      (RedCenterMemory.congr (fun j hj ↦ keep5 _ (by have := array.capacity; omega) (Or.inr (by omega))) array)
      (by rw [keep5 S (by omega) (Or.inl (by omega))]; exact baseCell)
      (by rw [keep5 (S + 1) (by omega) (Or.inl (by omega))]; exact rankCell)
      (by rw [keep5 (S + 2) (by omega) (Or.inl (by omega))]; exact countCell)
      (by rw [keep5 (S + 6) (by omega) (Or.inr (by omega))]; exact queryCell)
      ⟨by rw [m5σ, m4]; simp (disch := omega) only [cellUpdate_other, cellUpdate_same]; simp [comparisonWord],
        ((0 : ℚ) : ℝ), by rw [m5σ, m4]; simp (disch := omega) only [cellUpdate_same]⟩ s5r3
  rw [← scanFeasibleArcs_eq_foldl a b x ls sorted] at bestOut
  refine ⟨3 + (1 + (1 + (1 + (2 + k)))), out,
    Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4 (Exec.seqNormal e5 loop)))),
    bestOut, by omega, fun addr aFits h ↦ ?_⟩
  rw [keep addr aFits h]
  by_cases mid : S + 3 ≤ addr ∧ addr < S + 5
  · omega
  · exact keep5 addr aFits (by omega)

#print axioms unitFeasible_iff
#print axioms BestCells.congr
#print axioms bestHeight_isSome
#print axioms scanArcBody_exec
#print axioms scanArcLoop_exec
#print axioms scanArcRange_exec

end BaselineAudit
