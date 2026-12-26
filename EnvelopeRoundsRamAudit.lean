module

public import EnvelopeRoundRamAudit
public import PaddedRoundBoundsAudit

namespace BaselineAudit

open UDG.Ram Set

@[expose] public def halveCell (dst aSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (.prim (.wordConst 1 2)) (.seq (.prim (.wordBinary .div 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem halveCell_exec {w dst aSlot a : ℕ} {σ : Store w} {tape : BitTape} {cursor : ℕ}
    (aFits : aSlot < 2 ^ w) (twoFits : 2 < 2 ^ w) (dstFits : dst < 2 ^ w) (aLt : a < 2 ^ w)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a))) :
    ∃ out : Store w, Exec tape (halveCell dst aSlot) σ cursor 6 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (BitVec.ofNat w (a / 2))) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  let s2 := s1.writeWord 1 (BitVec.ofNat w 2)
  have e2 : Exec tape (.prim (.wordConst 1 2)) s1 cursor 1 (.normal s2 cursor) := Exec.wordConst 1 twoFits
  have twoNe : BitVec.ofNat w 2 ≠ 0 := by
    intro h
    have := congrArg BitVec.toNat h
    simp [Nat.mod_eq_of_lt twoFits] at this
  have quotient : (BitVec.ofNat w a).udiv (BitVec.ofNat w 2) = BitVec.ofNat w (a / 2) := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat w a / BitVec.ofNat w 2).toNat = _
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt aLt, Nat.mod_eq_of_lt twoFits, Nat.mod_eq_of_lt (by omega)]
  let s3 := s2.writeWord 0 (BitVec.ofNat w (a / 2))
  have e3 : Exec tape (.prim (.wordBinary .div 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .div 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w 2)
      (by simp [s2, Store.writeWord, r0]) (by simp [s2])
      (by simp only [evalWordBinary]; rw [ite_eq_right twoNe, quotient])
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := BitVec.ofNat w (a / 2)) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, s3, s2, m1]

public theorem PairState.advance_iterate_s (P : PairState) : ∀ k, (PairState.advance^[k] P).s = P.s
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply]; exact PairState.advance_iterate_s P.advance k

public structure EnvRoundCells {w : ℕ} (memory : BitVec w → Option (Value w)) (Q E C L B N m s rounds : ℕ)
    (lo R : ℝ) : Prop where
  stride : memory (BitVec.ofNat w (Q + 6)) = some (.word (BitVec.ofNat w s))
  lo : memory (BitVec.ofNat w (Q + 10)) = some (.real lo)
  radius : memory (BitVec.ofNat w (Q + 11)) = some (.real R)
  er : memory (BitVec.ofNat w (Q + 12)) = some (.word (BitVec.ofNat w E))
  cr : memory (BitVec.ofNat w (Q + 13)) = some (.word (BitVec.ofNat w C))
  lr : memory (BitVec.ofNat w (Q + 14)) = some (.word (BitVec.ofNat w L))
  b : memory (BitVec.ofNat w (Q + 15)) = some (.word (BitVec.ofNat w B))
  n : memory (BitVec.ofNat w (Q + 16)) = some (.word (BitVec.ofNat w N))
  m : memory (BitVec.ofNat w (Q + 17)) = some (.word (BitVec.ofNat w m))
  rounds : memory (BitVec.ofNat w (Q + 18)) = some (.word (BitVec.ofNat w rounds))

public theorem EnvRoundCells.congr {w : ℕ} {before after : BitVec w → Option (Value w)}
    {Q E C L B N m s rounds : ℕ} {lo R : ℝ}
    (same : ∀ i, (i = 6 ∨ (10 ≤ i ∧ i < 19)) →
      after (BitVec.ofNat w (Q + i)) = before (BitVec.ofNat w (Q + i)))
    (cells : EnvRoundCells before Q E C L B N m s rounds lo R) :
    EnvRoundCells after Q E C L B N m s rounds lo R :=
  ⟨(same 6 (by omega)).trans cells.stride, (same 10 (by omega)).trans cells.lo,
    (same 11 (by omega)).trans cells.radius, (same 12 (by omega)).trans cells.er,
    (same 13 (by omega)).trans cells.cr, (same 14 (by omega)).trans cells.lr,
    (same 15 (by omega)).trans cells.b, (same 16 (by omega)).trans cells.n,
    (same 17 (by omega)).trans cells.m, (same 18 (by omega)).trans cells.rounds⟩

@[expose] public def roundSetup (Q : ℕ) : Stmt :=
  .seq (copyWordCell (Q + 12) Q)
  (.seq (copyWordCell (Q + 13) (Q + 1))
  (.seq (copyWordCell (Q + 14) (Q + 2))
  (.seq (bumpCell (Q + 3) (Q + 12) (Q + 15) 1)
  (.seq (bumpCell (Q + 4) (Q + 13) (Q + 15) 1)
  (.seq (bumpCell (Q + 5) (Q + 14) (Q + 16) 1)
  (.seq (copyWordCell (Q + 17) (Q + 7))
  (.seq (bumpCell (Q + 8) (Q + 13) (Q + 16) 2)
        (bumpCell (Q + 9) (Q + 13) (Q + 16) 4))))))))

public theorem roundSetup_exec {w Q E C L B N m s rounds : ℕ} {lo R : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fits : Q + 19 < 2 ^ w)
    (cells : EnvRoundCells σ.memory Q E C L B N m s rounds lo R) :
    ∃ out : Store w, Exec tape (roundSetup Q) σ cursor 60 (.normal out cursor) ∧
      PairCells out.memory Q ⟨E, C, L, E + B, C + B, L + N, s, m, C + 2 * N, C + 4 * N⟩ lo R ∧
      EnvRoundCells out.memory Q E C L B N m s rounds lo R ∧
      ∀ a, a < 2 ^ w → (a < Q ∨ Q + 10 ≤ a) →
        out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
  have twoFits : 2 < 2 ^ w := by omega
  obtain ⟨s1, e1, m1⟩ := copyWordCell_exec (σ := σ) (tape := tape) (cursor := cursor) (src := Q + 12)
    (dst := Q) (by omega) (by omega) cells.er
  obtain ⟨s2, e2, m2⟩ := copyWordCell_exec (σ := s1) (tape := tape) (cursor := cursor) (src := Q + 13)
    (dst := Q + 1) (by omega) (by omega) (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.cr)
  obtain ⟨s3, e3, m3⟩ := copyWordCell_exec (σ := s2) (tape := tape) (cursor := cursor) (src := Q + 14)
    (dst := Q + 2) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.lr)
  obtain ⟨s4, e4, m4⟩ := bumpCell_exec (σ := s3) (tape := tape) (cursor := cursor) (dst := Q + 3)
    (aSlot := Q + 12) (bSlot := Q + 15) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.er)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.b)
  obtain ⟨s5, e5, m5⟩ := bumpCell_exec (σ := s4) (tape := tape) (cursor := cursor) (dst := Q + 4)
    (aSlot := Q + 13) (bSlot := Q + 15) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.cr)
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.b)
  obtain ⟨s6, e6, m6⟩ := bumpCell_exec (σ := s5) (tape := tape) (cursor := cursor) (dst := Q + 5)
    (aSlot := Q + 14) (bSlot := Q + 16) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.lr)
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.n)
  obtain ⟨s7, e7, m7⟩ := copyWordCell_exec (σ := s6) (tape := tape) (cursor := cursor) (src := Q + 17)
    (dst := Q + 7) (by omega) (by omega)
    (by simp (disch := omega) only [m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.m)
  obtain ⟨s8, e8, m8⟩ := bumpCell_exec (σ := s7) (tape := tape) (cursor := cursor) (dst := Q + 8)
    (aSlot := Q + 13) (bSlot := Q + 16) (mult := 2) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.cr)
    (by simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.n)
  obtain ⟨s9, e9, m9⟩ := bumpCell_exec (σ := s8) (tape := tape) (cursor := cursor) (dst := Q + 9)
    (aSlot := Q + 13) (bSlot := Q + 16) (mult := 4) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.cr)
    (by simp (disch := omega) only [m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.n)
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 (Exec.seqNormal e7 (Exec.seqNormal e8 e9)))))))
  have keep : ∀ a, a < 2 ^ w → (a < Q ∨ Q + 10 ≤ a) →
      s9.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
    intro a aFits h
    simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]
  refine ⟨s9, run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, keep⟩
  · simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m9, m8, m7, m6, m5, m4, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m9, m8, m7, m6, m5, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m9, m8, m7, m6, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.stride
  · simp (disch := omega) only [m9, m8, m7, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m9, m8, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m9, cellUpdate_same]
  · rw [keep _ (by omega) (Or.inr (by omega))]; exact cells.lo
  · rw [keep _ (by omega) (Or.inr (by omega))]; exact cells.radius
  · exact EnvRoundCells.congr (fun i hi ↦ by
      rcases hi with rfl | hi
      · simp (disch := omega) only [m9, m8, m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]
      · exact keep _ (by omega) (Or.inr (by omega))) cells

@[expose] public def roundNext (Q : ℕ) : Stmt :=
  .seq (bumpCell (Q + 12) (Q + 12) (Q + 15) 1)
  (.seq (bumpCell (Q + 13) (Q + 13) (Q + 15) 1)
  (.seq (bumpCell (Q + 14) (Q + 14) (Q + 16) 1)
  (.seq (bumpCell (Q + 6) (Q + 6) (Q + 6) 1)
  (.seq (halveCell (Q + 17) (Q + 17))
  (.seq (subConstCell (Q + 18) (Q + 18) 1)
        (loadRankArcControl 6 7 (Q + 18)))))))

public theorem roundNext_exec {w Q E C L B N m s rounds : ℕ} {lo R : ℝ} {σ : Store w}
    {tape : BitTape} {cursor : ℕ} (fits : Q + 19 < 2 ^ w) (mLt : m < 2 ^ w) (pos : 1 ≤ rounds)
    (cells : EnvRoundCells σ.memory Q E C L B N m s rounds lo R) :
    ∃ out : Store w, Exec tape (roundNext Q) σ cursor 46 (.normal out cursor) ∧
      EnvRoundCells out.memory Q (E + B) (C + B) (L + N) B N (m / 2) (s + s) (rounds - 1) lo R ∧
      out.reg 6 = some (.word (BitVec.ofNat w (rounds - 1))) ∧
      ∀ a, a < 2 ^ w → (a < Q + 6 ∨ (Q + 6 < a ∧ a < Q + 12) ∨ Q + 19 ≤ a) →
        out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a) := by
  have twoFits : 2 < 2 ^ w := by omega
  obtain ⟨s1, e1, m1⟩ := bumpCell_exec (σ := σ) (tape := tape) (cursor := cursor) (dst := Q + 12)
    (aSlot := Q + 12) (bSlot := Q + 15) (mult := 1) twoFits (by omega) (by omega) (by omega) cells.er cells.b
  obtain ⟨s2, e2, m2⟩ := bumpCell_exec (σ := s1) (tape := tape) (cursor := cursor) (dst := Q + 13)
    (aSlot := Q + 13) (bSlot := Q + 15) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.cr)
    (by simp (disch := omega) only [m1, cellUpdate_other]; exact cells.b)
  obtain ⟨s3, e3, m3⟩ := bumpCell_exec (σ := s2) (tape := tape) (cursor := cursor) (dst := Q + 14)
    (aSlot := Q + 14) (bSlot := Q + 16) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.lr)
    (by simp (disch := omega) only [m2, m1, cellUpdate_other]; exact cells.n)
  obtain ⟨s4, e4, m4⟩ := bumpCell_exec (σ := s3) (tape := tape) (cursor := cursor) (dst := Q + 6)
    (aSlot := Q + 6) (bSlot := Q + 6) (mult := 1) twoFits (by omega) (by omega) (by omega)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.stride)
    (by simp (disch := omega) only [m3, m2, m1, cellUpdate_other]; exact cells.stride)
  obtain ⟨s5, e5, m5⟩ := halveCell_exec (σ := s4) (tape := tape) (cursor := cursor) (dst := Q + 17)
    (aSlot := Q + 17) (by omega) twoFits (by omega) mLt
    (by simp (disch := omega) only [m4, m3, m2, m1, cellUpdate_other]; exact cells.m)
  obtain ⟨s6, e6, m6⟩ := subConstCell_exec (σ := s5) (tape := tape) (cursor := cursor) (dst := Q + 18)
    (aSlot := Q + 18) (k := 1) (by omega) (by omega) (by omega) pos
    (by simp (disch := omega) only [m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.rounds)
  obtain ⟨s7, e7, r6, m7, _⟩ := loadRankArcControl_exec (σ := s6) (slot := Q + 18)
    (value := BitVec.ofNat w (rounds - 1)) (tape := tape)
    (cursor := cursor) 6 7 (by omega) (by simp (disch := omega) only [m6, cellUpdate_same])
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 (Exec.seqNormal e4
    (Exec.seqNormal e5 (Exec.seqNormal e6 e7)))))
  refine ⟨s7, run, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, r6, ?_⟩
  · simp (disch := omega) only [m7, m6, m5, m4, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.lo
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.radius
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m7, m6, m5, m4, m3, cellUpdate_other, cellUpdate_same, one_mul]
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.b
  · simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]; exact cells.n
  · simp (disch := omega) only [m7, m6, m5, cellUpdate_other, cellUpdate_same]
  · simp (disch := omega) only [m7, m6, cellUpdate_same]
  · intro a aFits h
    simp (disch := omega) only [m7, m6, m5, m4, m3, m2, m1, cellUpdate_other]

@[expose] public def envRoundsBody (wantMin : Bool) (W Q : ℕ) : Stmt :=
  .seq (roundSetup Q) (.seq (roundLoop wantMin W Q) (roundNext Q))

@[expose] public def envRoundsProgram (wantMin : Bool) (W Q : ℕ) : Stmt :=
  .seq (loadRankArcControl 6 7 (Q + 18)) (.loop 6 (envRoundsBody wantMin W Q))

set_option maxHeartbeats 8000000 in

public theorem envRounds_core {w W Q D N B base Lbase : ℕ} {wantMin : Bool} {lo R top : ℝ}
    {F : ℕ → List (List (ℝ × (ℝ × ℝ)))} {tape : BitTape} {cursor : ℕ}
    (hN : N = 2 ^ D) (hB : B = 9 * N) (positive : lo < top) (work : W + 17 ≤ Q)
    (lensAbove : Q + 19 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (fitsTop : base + D * B + 3 * N < 2 ^ w)
    (rounds : ∀ r, r < D → F (r + 1) = pairMergeEnvelopes wantMin R lo (F r))
    (good : ∀ r ≤ D, (F r).length = 2 ^ (D - r) ∧
      ∀ x ∈ F r, x.length ≤ 2 ^ r ∧ ∃ f : ℝ → ℝ, arcEndListValid (representsLowerHeight R f) lo top x) :
    ∀ (k r : ℕ) (σ : Store w), r + k = D →
      EnvRoundCells σ.memory Q (base + r * B) (base + N + r * B) (Lbase + r * N) B N (2 ^ (D - r) / 2)
        (2 ^ r) k lo R →
      BlockArray σ.memory (base + r * B) (base + N + r * B) (Lbase + r * N) (2 ^ r) (F r) →
      σ.reg 6 = some (.word (BitVec.ofNat w k)) →
      ∃ (kk : ℕ) (out : Store w),
        Exec tape (.loop 6 (envRoundsBody wantMin W Q)) σ cursor kk (.normal out cursor) ∧
        BlockArray out.memory (base + D * B) (base + N + D * B) (Lbase + D * N) (2 ^ D) (F D) ∧
        (∀ a, a < 2 ^ w → (a < W ∨ (W + 17 ≤ a ∧ a < Q) ∨ (Q + 19 ≤ a ∧ a < Lbase) ∨ base + D * B + 3 * N ≤ a) →
          out.memory (BitVec.ofNat w a) = σ.memory (BitVec.ofNat w a)) ∧
        kk ≤ k * (374 * N + 111) + 1
  | 0, r, σ, hr, _, blocks, r6 => by
    have : r = D := by omega
    subst this
    exact ⟨1, σ, Exec.loopExit (by simpa using r6), blocks, fun _ _ _ ↦ rfl, by omega⟩
  | k + 1, r, σ, hr, env, blocks, r6 => by
    have rD : r < D := by omega
    obtain ⟨lenR, goodR⟩ := good r rD.le
    obtain ⟨lenR1, goodR1⟩ := good (r + 1) (by omega)
    have hDr : D - r = (D - (r + 1)) + 1 := by omega
    have hm : 2 ^ (D - r) / 2 = 2 ^ (D - (r + 1)) := by rw [hDr, pow_succ]; simp
    have h2m : 2 ^ (D - r) = 2 * (2 ^ (D - r) / 2) := by rw [hm, hDr, pow_succ, mul_comm]
    have mPos : 1 ≤ 2 ^ (D - r) / 2 := by rw [hm]; exact Nat.one_le_two_pow
    have hms : 2 * (2 ^ (D - r) / 2 * 2 ^ r) = N := by
      rw [hm, hN, ← mul_assoc, ← pow_succ', ← pow_add]
      congr 1
      omega
    have hs2 : 2 * 2 ^ r ≤ N := by
      rw [hN, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2mN : 2 * (2 ^ (D - r) / 2) ≤ N := by
      rw [← h2m, hN]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have sPos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hrB : (r + 1) * B = r * B + B := Nat.succ_mul _ _
    have hDB : (r + 1) * B ≤ D * B := Nat.mul_le_mul_right _ (by omega)
    have hrN : (r + 1) * N = r * N + N := Nat.succ_mul _ _
    have hrN2 : (r + 2) * N = r * N + 2 * N := by ring
    have hDN : (r + 2) * N ≤ (D + 1) * N := Nat.mul_le_mul_right _ (by omega)
    have hLen : (F r).length * 2 ^ r = N := by rw [lenR, h2m, mul_assoc, hms]
    have hLen1 : (F (r + 1)).length * 2 ^ (r + 1) = N := by
      rw [lenR1, ← pow_add, hN]
      congr 1
      omega
    have hlenN : (F r).length ≤ N := by rw [← hLen]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hlen1N : (F (r + 1)).length ≤ N := by rw [← hLen1]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hDlt : D < N := by rw [hN]; exact Nat.lt_two_pow_self
    have hsum : ((F r).map List.length).sum ≤ N := by
      have := List.sum_le_length_nsmul ((F r).map List.length) (2 ^ r)
        (fun x hx ↦ by obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx; exact (goodR e he).1)
      rw [List.length_map, lenR, smul_eq_mul] at this
      calc _ ≤ 2 ^ (D - r) * 2 ^ r := this
        _ = N := by rw [h2m]; linarith [hms]

    obtain ⟨s1, e1, cells1, env1, keep1⟩ := roundSetup_exec (σ := σ) (tape := tape) (cursor := cursor)
      (by omega) env
    have blocks1 : BlockArray s1.memory (base + r * B) (base + N + r * B) (Lbase + r * N) (2 ^ r) (F r) :=
      BlockArray.congr _ _ _ _ _ (fun e he ↦ (goodR e he).1) (fun a ha ↦ keep1 a (by
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) blocks

    have layout : RoundLayout w W Q (2 * N)
        ⟨base + r * B, base + N + r * B, Lbase + r * N, base + r * B + B, base + N + r * B + B,
          Lbase + r * N + N, 2 ^ r, 2 ^ (D - r) / 2, base + N + r * B + 2 * N, base + N + r * B + 4 * N⟩
        (2 ^ (D - r) / 2) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega
    obtain ⟨kr, s2, e2, blocks2, valid2, cells2, kept2, cost2⟩ :=
      roundLoop_exec (tape := tape) (cursor := cursor) (wantMin := wantMin) (envs := F r)
        (m := 2 ^ (D - r) / 2) positive
        (lenR.trans h2m) rfl layout cells1 blocks1 (fun e he ↦ goodR e he)
        (fun x hx ↦ by
          rw [← rounds r rD] at hx
          have := (goodR1 x hx).1
          rw [pow_succ] at this
          dsimp only
          omega)
    rw [← rounds r rD] at blocks2
    have env2 : EnvRoundCells s2.memory Q (base + r * B) (base + N + r * B) (Lbase + r * N) B N
        (2 ^ (D - r) / 2) (2 ^ r) (k + 1) lo R := by
      refine EnvRoundCells.congr (fun i hi ↦ ?_) env1
      rcases hi with rfl | hi
      · rw [cells2.stride, PairState.advance_iterate_s, env1.stride]
      · rw [kept2 _ (by omega) (by
          simp only [roundWrites, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt]
          omega)]

    obtain ⟨s3, e3, env3, r6', keep3⟩ := roundNext_exec (σ := s2) (tape := tape) (cursor := cursor)
      (by omega) (by omega) (by omega) env2
    have eE : base + r * B + B = base + (r + 1) * B := by omega
    have eC : base + N + r * B + B = base + N + (r + 1) * B := by omega
    have eL : Lbase + r * N + N = Lbase + (r + 1) * N := by omega
    have eM : 2 ^ (D - r) / 2 / 2 = 2 ^ (D - (r + 1)) / 2 := by rw [hm]
    have eS : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ]; ring
    rw [eE, eC, eL, eM, eS, show k + 1 - 1 = k by omega] at env3
    rw [show k + 1 - 1 = k by omega] at r6'
    have blocks3 : BlockArray s3.memory (base + (r + 1) * B) (base + N + (r + 1) * B) (Lbase + (r + 1) * N)
        (2 ^ (r + 1)) (F (r + 1)) := by
      have e2s : (2 * 2 ^ r) = 2 ^ (r + 1) := by rw [pow_succ]; ring
      dsimp only at blocks2
      rw [eE, eC, eL, e2s] at blocks2
      refine BlockArray.congr _ _ _ _ _ (fun e he ↦ (goodR1 e he).1) (fun a ha ↦ keep3 a
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)) blocks2
    obtain ⟨kk, out, run, blocksF, keepF, costF⟩ :=
      envRounds_core hN hB positive work lensAbove lensBelow fitsTop rounds good k (r + 1) s3 (by omega)
        env3 blocks3 r6'
    have nonzero : BitVec.ofNat w (k + 1) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      simp [Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)] at this
    have body : Exec tape (envRoundsBody wantMin W Q) σ cursor (60 + (kr + 46)) (.normal s3 cursor) :=
      Exec.seqNormal e1 (Exec.seqNormal e2 e3)
    refine ⟨60 + (kr + 46) + 2 + kk, out, Exec.loopNormal (v := BitVec.ofNat w (k + 1)) r6 nonzero body run,
      blocksF, ?_, ?_⟩
    · intro a aFits h
      rw [keepF a aFits h, keep3 a aFits (by omega),
        kept2 a aFits (by
          simp only [roundWrites, Set.mem_union, Set.mem_Ico, not_or, not_and_or, not_le, not_lt]
          omega),
        keep1 a aFits (by omega)]
    · rw [Nat.succ_mul]
      omega

#print axioms halveCell_exec
#print axioms PairState.advance_iterate_s
#print axioms EnvRoundCells.congr
#print axioms roundSetup_exec
#print axioms roundNext_exec
#print axioms envRounds_core

end BaselineAudit
