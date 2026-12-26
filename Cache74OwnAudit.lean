module

public import Cache74OpsAudit
public import EnvelopeConstructRamAudit
public import EnvelopeSizesRamAudit
public import RankArcListCacheAudit

namespace BaselineAudit
open UDG.Ram Set

public theorem ofNat_mul_ofNat_eq {w a b : ℕ} :
    BitVec.ofNat w a * BitVec.ofNat w b = BitVec.ofNat w (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

@[expose] public def mulCells (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary .mul 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem mulCells_spec {w dst aSlot bSlot a b : ℕ} {m : Mem w}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (mulCells dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (a * b))))) :=
  .of_exec fun tape cursor σ hσ ↦ by
    subst hσ
    obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
      (cursor := cursor) 0 7 aFits aCell
    obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
      (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
    let s3 := s2.writeWord 0 (BitVec.ofNat w (a * b))
    have e3 : Exec tape (.prim (.wordBinary .mul 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
      Exec.wordBinary .mul 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w b)
        (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
        (by simp only [evalWordBinary]; rw [ofNat_mul_ofNat_eq])
    obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
      (cursor := cursor) (value := BitVec.ofNat w (a * b)) 0 7 (by decide) dstFits (by simp [s3])
    refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
    rw [m4]
    funext i
    simp [cellUpdate, s3, m2, m1]

public theorem storeConstCell_spec {w k dst : ℕ} {m : Mem w}
    (kFits : k < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (storeConstCell k dst) m (Writes 3 (cellUpdate m dst (.word (BitVec.ofNat w k)))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeConstCell_exec kFits dstFits

public theorem RankArcPackedFieldMemory.of_same {w s e c : ℕ}
    {field : Option (List (ℝ × (ℝ × ℝ)))} {m m' : Mem w}
    (h : RankArcPackedFieldMemory s e c field m) (sameD : Same s (s + 3) m m')
    (sameE : Same e (e + arcFieldPieceCount field) m m')
    (sameC : Same c (c + 2 * arcFieldPieceCount field) m m') :
    RankArcPackedFieldMemory s e c field m' := by
  obtain ⟨cap, c0, c1, c2⟩ := h.descriptorCells
  refine h.redescribe ⟨cap, ?_, ?_, ?_⟩ sameE sameC
  · rw [sameD.read (by omega) le_rfl (by omega)]; exact c0
  · rw [sameD.read (by omega) (by omega) (by omega)]; exact c1
  · rw [sameD.read (by omega) (by omega) (by omega)]; exact c2

public theorem two_pow_clog_le_succ (c : ℕ) : 2 ^ Nat.clog 2 c ≤ 2 * c + 1 := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp
  · have := two_pow_clog_le h; omega

public theorem ownCost_le {c D N : ℕ} (hN : N ≤ 2 * c + 1) :
    65 * N + D * (374 * N + 111) + 4 * D + 96 * c + 260 ≤ 750 * ((c + 1) * (D + 1)) := by
  have h1 : D * (374 * N + 111) ≤ D * (748 * c + 485) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (c + 1) * (D + 1) = D * c + D + c + 1 := by ring
  have h3 : D * (748 * c + 485) = 748 * (D * c) + 485 * D := by ring
  rw [h2]; omega

public structure OwnCells {w : ℕ} (m : Mem w) (O count S Lbase base p dE : ℕ) (lo R hi : ℝ) :
    Prop where
  countCell : m (BitVec.ofNat w O) = some (.word (BitVec.ofNat w count))
  srcCell : m (BitVec.ofNat w (O + 1)) = some (.word (BitVec.ofNat w S))
  lensCell : m (BitVec.ofNat w (O + 2)) = some (.word (BitVec.ofNat w Lbase))
  baseCell : m (BitVec.ofNat w (O + 3)) = some (.word (BitVec.ofNat w base))
  loCell : m (BitVec.ofNat w (O + 4)) = some (.real lo)
  radiusCell : m (BitVec.ofNat w (O + 5)) = some (.real R)
  hiCell : m (BitVec.ofNat w (O + 6)) = some (.real hi)
  descCell : m (BitVec.ofNat w (O + 7)) = some (.word (BitVec.ofNat w p))
  dataCell : m (BitVec.ofNat w (O + 8)) = some (.word (BitVec.ofNat w dE))

@[expose] public def ownSizes (O : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 O)
  (.seq envelopeSizes
  (.seq (storeRankArcControl 1 7 (O + 10)) (storeRankArcControl 2 7 (O + 11))))

public theorem ownSizes_spec {w O c D N : ℕ} {m : Mem w}
    (hD : Nat.clog 2 c = D) (hN : 2 ^ D = N)
    (width : 1 < w) (positive : 0 < c) (cFit : c < 2 ^ w) (nFit : N < 2 ^ w)
    (fits : O + 11 < 2 ^ w)
    (cell : m (BitVec.ofNat w O) = some (.word (BitVec.ofNat w c))) :
    MemSpec (ownSizes O) m (Writes (4 * D + 11)
      (cellUpdate (cellUpdate m (O + 10) (.word (BitVec.ofNat w D)))
        (O + 11) (.word (BitVec.ofNat w N)))) := by
  subst hD hN
  refine .of_exec fun tape cursor σ hσ ↦ ?_
  subst hσ
  obtain ⟨s1, e1, r0, m1, -⟩ := loadRankArcControl_exec (σ := σ) (tape := tape) (cursor := cursor)
    0 7 (by omega) cell
  obtain ⟨s2, e2, r1, r2, -, -, m2⟩ := envelopeSizes_exec (σ := s1) (tape := tape)
    (cursor := cursor) width positive cFit nFit r0
  obtain ⟨s3, e3, m3, f3⟩ := storeRankArcControl_exec (σ := s2) (tape := tape) (cursor := cursor)
    (slot := O + 10) 1 7 (by decide) (by omega) r1
  obtain ⟨s4, e4, m4, -⟩ := storeRankArcControl_exec (σ := s3) (tape := tape) (cursor := cursor)
    (slot := O + 11) 2 7 (by decide) (by omega) (by rw [f3 2 (by decide)]; exact r2)
  have run := Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4))
  refine ⟨s4, ?_, ?_⟩
  · rwa [show 2 + (4 * Nat.clog 2 c + 5 + (2 + 2)) = 4 * Nat.clog 2 c + 11 by omega] at run
  · rw [m4, m3, m2, m1]; rfl

@[expose] public def ownAddrs (O : ℕ) : Stmt :=
  .seq (mulCells (O + 12) (O + 10) (O + 11))
  (.seq (bumpCell (O + 16) (O + 3) (O + 12) 9)
  (.seq (bumpCell (O + 17) (O + 16) (O + 11) 1) (bumpCell (O + 12) (O + 2) (O + 12) 1)))

public theorem ownAddrs_spec {w O D N Lbase base : ℕ} {m : Mem w}
    (fits : O + 17 < 2 ^ w)
    (dCell : m (BitVec.ofNat w (O + 10)) = some (.word (BitVec.ofNat w D)))
    (nCell : m (BitVec.ofNat w (O + 11)) = some (.word (BitVec.ofNat w N)))
    (lensCell : m (BitVec.ofNat w (O + 2)) = some (.word (BitVec.ofNat w Lbase)))
    (baseCell : m (BitVec.ofNat w (O + 3)) = some (.word (BitVec.ofNat w base))) :
    MemSpec (ownAddrs O) m fun k m' ↦
      m' (BitVec.ofNat w (O + 12)) = some (.word (BitVec.ofNat w (Lbase + D * N))) ∧
      m' (BitVec.ofNat w (O + 16)) = some (.word (BitVec.ofNat w (base + D * (9 * N)))) ∧
      m' (BitVec.ofNat w (O + 17)) = some (.word (BitVec.ofNat w (base + N + D * (9 * N)))) ∧
      Keeps 0 (O + 12) (O + 18) m m' ∧ k = 39 := by
  have twoFits : 2 < 2 ^ w := by omega
  unfold ownAddrs
  mstep mulCells_spec dCell nCell
  mstep bumpCell_spec (mult := 9) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mlast bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · cell_read
  · rw [show base + D * (9 * N) = base + 9 * (D * N) by ring]; cell_read
  · rw [show base + N + D * (9 * N) = base + 9 * (D * N) + N by ring]; cell_read
  · intro i fi ci wi
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def ownRoundSetup (Q O : ℕ) : Stmt :=
  .seq (storeConstCell 1 (Q + 6))
  (.seq (copyRealCell (O + 4) (Q + 10))
  (.seq (copyRealCell (O + 5) (Q + 11))
  (.seq (copyWordCell (O + 3) (Q + 12))
  (.seq (bumpCell (Q + 13) (O + 3) (O + 11) 1)
  (.seq (copyWordCell (O + 2) (Q + 14))
  (.seq (bumpCell (Q + 15) (O + 11) (O + 11) 8)
  (.seq (copyWordCell (O + 11) (Q + 16))
  (.seq (halveCell (Q + 17) (O + 11)) (copyWordCell (O + 10) (Q + 18))))))))))

public theorem ownRoundSetup_spec {w Q O D N Lbase base : ℕ} {lo R : ℝ} {m : Mem w}
    (order : Q + 19 ≤ O) (fits : O + 12 < 2 ^ w) (nFit : N < 2 ^ w)
    (loCell : m (BitVec.ofNat w (O + 4)) = some (.real lo))
    (radiusCell : m (BitVec.ofNat w (O + 5)) = some (.real R))
    (baseCell : m (BitVec.ofNat w (O + 3)) = some (.word (BitVec.ofNat w base)))
    (lensCell : m (BitVec.ofNat w (O + 2)) = some (.word (BitVec.ofNat w Lbase)))
    (dCell : m (BitVec.ofNat w (O + 10)) = some (.word (BitVec.ofNat w D)))
    (nCell : m (BitVec.ofNat w (O + 11)) = some (.word (BitVec.ofNat w N))) :
    MemSpec (ownRoundSetup Q O) m fun k m' ↦
      EnvRoundCells m' Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R ∧
      Keeps 0 Q (Q + 19) m m' ∧ k = 56 := by
  have twoFits : 2 < 2 ^ w := by omega
  have nine : N + 8 * N = 9 * N := by omega
  unfold ownRoundSetup
  mstep storeConstCell_spec
  mstep copyRealCell_spec (by cell_read)
  mstep copyRealCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 8) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep halveCell_spec (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read [nine], by cell_read, by cell_read, by cell_read⟩, ?_, rfl⟩
  intro i fi ci wi
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def ownLeafSetup (T O : ℕ) : Stmt :=
  .seq (copyWordCell (O + 1) T)
  (.seq (storeConstCell 2 (T + 1))
  (.seq (copyWordCell (O + 3) (T + 2))
  (.seq (bumpCell (T + 3) (O + 3) (O + 11) 1)
  (.seq (copyWordCell (O + 2) (T + 4))
  (.seq (copyWordCell O (T + 5))
  (.seq (copyRealCell (O + 6) (T + 6))
  (.seq (copyWordCell (O + 1) (T + 7)) (subCells (T + 8) (O + 11) O))))))))

public theorem ownLeafSetup_spec {w T O c N S Lbase base : ℕ} {hi : ℝ} {m : Mem w}
    (order : T + 9 ≤ O) (fits : O + 12 < 2 ^ w) (cN : c ≤ N) (nFit : N < 2 ^ w)
    (countCell : m (BitVec.ofNat w O) = some (.word (BitVec.ofNat w c)))
    (srcCell : m (BitVec.ofNat w (O + 1)) = some (.word (BitVec.ofNat w S)))
    (lensCell : m (BitVec.ofNat w (O + 2)) = some (.word (BitVec.ofNat w Lbase)))
    (baseCell : m (BitVec.ofNat w (O + 3)) = some (.word (BitVec.ofNat w base)))
    (hiCell : m (BitVec.ofNat w (O + 6)) = some (.real hi))
    (nCell : m (BitVec.ofNat w (O + 11)) = some (.word (BitVec.ofNat w N))) :
    MemSpec (ownLeafSetup T O) m fun k m' ↦
      LeafCells m' T S 2 base (base + N) Lbase c hi ∧
      m' (BitVec.ofNat w (T + 7)) = some (.word (BitVec.ofNat w S)) ∧
      m' (BitVec.ofNat w (T + 8)) = some (.word (BitVec.ofNat w (N - c))) ∧
      Keeps 0 T (T + 9) m m' ∧ k = 42 := by
  have twoFits : 2 < 2 ^ w := by omega
  unfold ownLeafSetup
  mstep copyWordCell_spec (by cell_read)
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyRealCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast subCells_spec (by cell_read) (by cell_read)
  refine ⟨⟨by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, by cell_read,
    by cell_read⟩, by cell_read, by cell_read, ?_, rfl⟩
  intro i fi ci wi
  simp (disch := omega) only [cellUpdate_other]

@[expose] public def ownPrep (T Q O : ℕ) : Stmt :=
  .seq (ownSizes O) (.seq (ownAddrs O) (.seq (ownRoundSetup Q O) (ownLeafSetup T O)))

public theorem ownPrep_spec {w T Q O c D N S Lbase base p dE : ℕ} {lo R hi : ℝ} {m : Mem w}
    (hD : Nat.clog 2 c = D) (hN : 2 ^ D = N)
    (leafBelow : T + 9 ≤ Q) (ctrlLow : Q + 19 ≤ O) (width : 1 < w) (positive : 0 < c)
    (fits : O + 22 < 2 ^ w) (nFit : N < 2 ^ w)
    (cells : OwnCells m O c S Lbase base p dE lo R hi) :
    MemSpec (ownPrep T Q O) m fun k m' ↦
      LeafCells m' T S 2 base (base + N) Lbase c hi ∧
      m' (BitVec.ofNat w (T + 7)) = some (.word (BitVec.ofNat w S)) ∧
      m' (BitVec.ofNat w (T + 8)) = some (.word (BitVec.ofNat w (N - c))) ∧
      EnvRoundCells m' Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R ∧
      m' (BitVec.ofNat w (O + 12)) = some (.word (BitVec.ofNat w (Lbase + D * N))) ∧
      m' (BitVec.ofNat w (O + 16)) = some (.word (BitVec.ofNat w (base + D * (9 * N)))) ∧
      m' (BitVec.ofNat w (O + 17)) = some (.word (BitVec.ofNat w (base + N + D * (9 * N)))) ∧
      Keeps (Q + 19) (O + 10) (O + 18) m m' ∧ k = 4 * D + 148 := by
  obtain ⟨cC, sC, lC, bC, loC, rC, hiC, -, -⟩ := cells
  have cN : c ≤ N := by rw [← hN, ← hD]; exact Nat.le_pow_clog (by decide) c
  unfold ownPrep
  refine MemSpec.bind (ownSizes_spec hD hN width positive (by omega) nFit (by omega) cC) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.bind (ownAddrs_spec (D := D) (N := N) (Lbase := Lbase) (base := base)
    (by omega) (by cell_read) (by cell_read) (by cell_read) (by cell_read)) ?_
  rintro k2 m2 ⟨cnt2, sE2, sC2, keep2, rfl⟩
  refine MemSpec.bind (ownRoundSetup_spec (Q := Q) (O := O) (D := D) (N := N) (Lbase := Lbase)
    (base := base) (lo := lo) (R := R) ctrlLow (by omega) nFit (by cell_read [keep2.read])
    (by cell_read [keep2.read]) (by cell_read [keep2.read]) (by cell_read [keep2.read])
    (by cell_read [keep2.read]) (by cell_read [keep2.read])) ?_
  rintro k3 m3 ⟨round3, keep3, rfl⟩
  refine MemSpec.mono (ownLeafSetup_spec (T := T) (O := O) (c := c) (N := N) (S := S)
    (Lbase := Lbase) (base := base) (hi := hi) (by omega) (by omega) cN nFit
    (by cell_read [keep3.read, keep2.read]) (by cell_read [keep3.read, keep2.read])
    (by cell_read [keep3.read, keep2.read]) (by cell_read [keep3.read, keep2.read])
    (by cell_read [keep3.read, keep2.read]) (by cell_read [keep3.read, keep2.read])) ?_
  rintro k4 m4 ⟨leaf4, s7, s8, keep4, rfl⟩
  refine ⟨leaf4, s7, s8,
    EnvRoundCells.congr (fun j hj ↦ keep4.read (by omega) (by omega) (by omega)) round3,
    by cell_read [keep4.read, keep3.read], by cell_read [keep4.read, keep3.read],
    by cell_read [keep4.read, keep3.read], ?_, by omega⟩
  intro i fi ci wi
  rw [keep4.read fi (by omega) (by omega), keep3.read fi (by omega) (by omega),
    keep2.read fi (by omega) (by omega)]
  simp (disch := omega) only [cellUpdate_other]

public theorem envelopeConstruct_spec {w W T Q S base Lbase D N : ℕ} {wantMin : Bool}
    {lo R hi : ℝ} {centers : List (ℝ × ℝ)} {m : Mem w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ p ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - p.1) ^ 2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q) (lensAbove : Q + 19 ≤ Lbase)
    (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S)
    (srcFits : S + 2 * centers.length + 1 < 2 ^ w)
    (leafCells : LeafCells m T S 2 base (base + N) Lbase centers.length hi)
    (srcBase : m (BitVec.ofNat w (T + 7)) = some (.word (BitVec.ofNat w S)))
    (padCell : m (BitVec.ofNat w (T + 8)) =
      some (.word (BitVec.ofNat w (N - centers.length))))
    (source : SrcCenters m S 2 centers)
    (roundCells : EnvRoundCells m Q base (base + N) Lbase (9 * N) N (N / 2) 1 D lo R) :
    MemSpec (envelopeConstruct wantMin W T Q) m fun k m' ↦
      ∃ t, paddedLowerEnvelopeTree centers = some t ∧
        (t.envelope wantMin R lo hi).length ≤ centers.toFinset.card ∧
        ArcRecordWords m' (base + D * (9 * N)) (base + N + D * (9 * N))
          (t.envelope wantMin R lo hi) ∧
        m' (BitVec.ofNat w (Lbase + D * N)) =
          some (.word (BitVec.ofNat w (t.envelope wantMin R lo hi).length)) ∧
        Keeps (Q + 19) Lbase (base + D * (9 * N) + 3 * N) m m' ∧
        k ≤ 65 * N + 17 + (D * (374 * N + 111) + 3) := by
  subst hD hN
  intro tape cursor σ hσ
  subst hσ
  obtain ⟨t, built, -, length, k, out, run, words, lenCell, keep, cost⟩ :=
    envelopeConstruct_exec (W := W) (wantMin := wantMin) (tape := tape) (cursor := cursor)
      positive nonempty full workBelow leafBelow lensAbove lensBelow (by omega) srcAbove srcFits
      leafCells srcBase padCell source roundCells
  exact ⟨k, out, run, t, built, length, words, lenCell,
    fun i fi ci wi ↦ keep i fi (by omega), cost⟩

@[expose] public def ownStore (O : ℕ) : Stmt :=
  .seq (derefWordCell (O + 12) 0 (O + 13))
  (.seq (copyWordCell (O + 8) (O + 14))
  (.seq (bumpCell (O + 15) (O + 8) (O + 13) 1)
  (.seq (copyWordCell (O + 7) (O + 18))
  (.seq (storeArcField (O + 13)) (bumpCell (O + 9) (O + 15) (O + 13) 2)))))

public theorem ownStore_spec {w O cnt sE sC p dE : ℕ} {pieces : List (ℝ × (ℝ × ℝ))}
    {m : Mem w}
    (ctrlE : O + 22 ≤ sE) (ctrlC : O + 22 ≤ sC) (srcE : sE + pieces.length ≤ p)
    (srcC : sC + 2 * pieces.length ≤ p) (descBelow : p + 3 ≤ dE)
    (top : dE + 3 * pieces.length < 2 ^ w)
    (cntPtr : m (BitVec.ofNat w (O + 12)) = some (.word (BitVec.ofNat w cnt)))
    (cntCell : m (BitVec.ofNat w cnt) = some (.word (BitVec.ofNat w pieces.length)))
    (pCell : m (BitVec.ofNat w (O + 7)) = some (.word (BitVec.ofNat w p)))
    (dCell : m (BitVec.ofNat w (O + 8)) = some (.word (BitVec.ofNat w dE)))
    (sECell : m (BitVec.ofNat w (O + 16)) = some (.word (BitVec.ofNat w sE)))
    (sCCell : m (BitVec.ofNat w (O + 17)) = some (.word (BitVec.ofNat w sC)))
    (words : ArcRecordWords m sE sC pieces) :
    MemSpec (ownStore O) m fun k m' ↦
      RankArcPackedFieldMemory p dE (dE + pieces.length) (some pieces) m' ∧
      m' (BitVec.ofNat w (O + 9)) = some (.word (BitVec.ofNat w (dE + 3 * pieces.length))) ∧
      Keeps (O + 22) p (dE + 3 * pieces.length) m m' ∧ Same 0 (O + 9) m m' ∧
      Same (p + 3) dE m m' ∧ k ≤ 96 * pieces.length + 87 := by
  have twoFits : 2 < 2 ^ w := by omega
  have e1 : O + 13 + 1 = O + 14 := rfl
  have e2 : O + 13 + 2 = O + 15 := rfl
  have e3 : O + 13 + 3 = O + 16 := rfl
  have e4 : O + 13 + 4 = O + 17 := rfl
  have e5 : O + 13 + 5 = O + 18 := rfl
  have records := arcRecordWords_iff.mp words
  unfold ownStore
  mstep derefWordCell_spec (off := 0) cntPtr (by rw [Nat.add_zero]; exact cntCell)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (storeArcField_spec_up (F := O + 13) (p := p) (dE := dE)
    (dC := dE + pieces.length) (sE := sE) (sC := sC) (pieces := pieces) (by omega) (by omega)
    srcE srcC (by omega) (by omega) (by omega) (by cell_read) (by rw [e1]; cell_read)
    (by rw [e2]; cell_read) (by rw [e3]; cell_read) (by rw [e4]; cell_read)
    (by rw [e5]; cell_read)
    (arcRecordWords_iff.mpr fun j hj ↦ by
      obtain ⟨a, b, c⟩ := records j hj
      exact ⟨by cell_read, by cell_read, by cell_read⟩)) ?_
  rintro k5 m5 ⟨packed, keep5, sameA, -, same0, cost5⟩
  mlast bumpCell_spec (mult := 2) (by cell_read [same0.read]) (by cell_read [same0.read])
  refine ⟨packed.of_same (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
      (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega)))
      (Same.update (Same.refl _ _ _) (by omega) (Or.inl (by omega))), ?_, ?_, ?_, ?_, by omega⟩
  · rw [show dE + 3 * pieces.length = dE + pieces.length + 2 * pieces.length by omega]
    cell_read
  · intro i fi ci wi
    rw [cellUpdate_other _ _ fi (by omega) (by omega), keep5.read fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi li ui
    rw [cellUpdate_other _ _ fi (by omega) (by omega), same0.read fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi li ui
    rw [cellUpdate_other _ _ fi (by omega) (by omega), sameA.read fi li ui]
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def ownEmpty (O : ℕ) : Stmt :=
  .seq (copyWordCell O (O + 13))
  (.seq (copyWordCell (O + 8) (O + 14))
  (.seq (copyWordCell (O + 8) (O + 15))
  (.seq (copyWordCell (O + 7) (O + 18))
  (.seq (copyWordCell (O + 8) (O + 9)) (storeArcFieldDescriptor (O + 13) (O + 18))))))

public theorem ownEmpty_spec {w O p dE : ℕ} {m : Mem w}
    (ctrl : O + 22 ≤ p) (descBelow : p + 3 ≤ dE) (fits : dE < 2 ^ w)
    (countCell : m (BitVec.ofNat w O) = some (.word (BitVec.ofNat w 0)))
    (pCell : m (BitVec.ofNat w (O + 7)) = some (.word (BitVec.ofNat w p)))
    (dCell : m (BitVec.ofNat w (O + 8)) = some (.word (BitVec.ofNat w dE))) :
    MemSpec (ownEmpty O) m fun k m' ↦
      RankArcPackedFieldMemory p dE dE none m' ∧
      m' (BitVec.ofNat w (O + 9)) = some (.word (BitVec.ofNat w dE)) ∧
      Keeps (O + 22) p (p + 3) m m' ∧ Same 0 (O + 9) m m' ∧ k = 41 := by
  have e1 : O + 13 + 1 = O + 14 := rfl
  have e2 : O + 13 + 2 = O + 15 := rfl
  unfold ownEmpty
  mstep copyWordCell_spec countCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (storeArcFieldDescriptor_spec (D := O + 13) (P := O + 18) (p := p)
    (count := 0) (e := dE) (c := dE) (by omega) (by omega) (by omega) (by cell_read)
    (by rw [e1]; cell_read) (by rw [e2]; cell_read) (by cell_read)) ?_
  rintro k m' ⟨desc, keep, rfl⟩
  refine ⟨rankArcPackedField_none desc, by cell_read [keep.read], ?_, ?_, rfl⟩
  · intro i fi ci wi
    rw [keep.read fi (by omega) wi]
    simp (disch := omega) only [cellUpdate_other]
  · intro i fi li ui
    rw [keep.read fi (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]

@[expose] public def ownBuild (W T Q O : ℕ) : Stmt :=
  .seq (ownPrep T Q O) (.seq (envelopeConstruct true W T Q) (ownStore O))

public theorem ownBuild_spec {w W T Q O D N S Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {m : Mem w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi) (nonempty : centers ≠ [])
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q) (ctrlLow : Q + 19 ≤ O)
    (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S) (srcBelow : S + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells m O centers.length S Lbase base p dE lo R hi)
    (source : SrcCenters m S 2 centers) :
    MemSpec (ownBuild W T Q O) m fun k m' ↦
      RankArcPackedFieldMemory p dE (dE + arcFieldPieceCount (ownArcFieldList centers R lo hi))
        (ownArcFieldList centers R lo hi) m' ∧
      m' (BitVec.ofNat w (O + 9)) = some (.word (BitVec.ofNat w
        (dE + 3 * arcFieldPieceCount (ownArcFieldList centers R lo hi)))) ∧
      arcFieldPieceCount (ownArcFieldList centers R lo hi) ≤ centers.length ∧
      Keeps (O + 22) Lbase (dE + 3 * arcFieldPieceCount (ownArcFieldList centers R lo hi)) m m' ∧
      Same (Q + 19) (O + 9) m m' ∧
      Same (base + D * (9 * N) + 3 * N) p m m' ∧ Same (p + 3) dE m m' ∧
      k ≤ 65 * N + D * (374 * N + 111) + 4 * D + 96 * centers.length + 257 := by
  have cN : centers.length ≤ N := by rw [← hN, ← hD]; exact Nat.le_pow_clog (by decide) _
  have positiveLen : 0 < centers.length := by
    cases centers with
    | nil => exact absurd rfl nonempty
    | cons _ _ => simp
  have width : 1 < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have cells' := cells
  obtain ⟨-, -, -, -, -, -, -, pC, dC⟩ := cells'
  unfold ownBuild
  refine MemSpec.bind (ownPrep_spec hD hN leafBelow ctrlLow width positiveLen (by omega)
    (by omega) cells) ?_
  rintro k1 m1 ⟨leaf, s7, s8, round, cntPtr, sE, sCell, keep1, rfl⟩
  have source1 : SrcCenters m1 S 2 centers :=
    SrcCenters.congr_above (lo := S) (fun x hx hS ↦ keep1.read hx (by omega) (by omega))
      centers S 2 le_rfl (by omega) source
  refine MemSpec.bind (envelopeConstruct_spec (W := W) (wantMin := true) hD hN positive nonempty
    full workBelow leafBelow (by omega) lensBelow srcAbove (by omega) leaf s7 s8 source1
    round) ?_
  rintro k2 m2 ⟨t, built, len, words, lenCell, keep2, cost2⟩
  have lenLe : (t.envelope true R lo hi).length ≤ centers.length :=
    len.trans (List.toFinset_card_le _)
  have hfield : ownArcFieldList centers R lo hi = some (t.envelope true R lo hi) := by
    unfold ownArcFieldList
    rw [paddedLowerEnvelopePlan_of_ne_nil nonempty, built]
    rfl
  have hK : arcFieldPieceCount (some (t.envelope true R lo hi)) =
      (t.envelope true R lo hi).length := rfl
  rw [hfield, hK]
  refine MemSpec.mono (ownStore_spec (O := O) (cnt := Lbase + D * N)
    (sE := base + D * (9 * N)) (sC := base + N + D * (9 * N)) (p := p) (dE := dE)
    (by omega) (by omega) (by omega) (by omega) descBelow (by omega)
    (by cell_read [keep2.read]) lenCell (by cell_read [keep2.read, keep1.read])
    (by cell_read [keep2.read, keep1.read]) (by cell_read [keep2.read])
    (by cell_read [keep2.read]) words) ?_
  rintro k3 m3 ⟨packed, topCell, keep3, same3, sameD, cost3⟩
  refine ⟨packed, topCell, lenLe, ?_, ?_, ?_, ?_, by omega⟩
  · intro i fi ci wi
    rw [keep3.read fi (by omega) (by omega), keep2.read fi (by omega) (by omega),
      keep1.read fi (by omega) (by omega)]
  · intro i fi li ui
    rw [same3.read fi (by omega) ui, keep2.read fi li (by omega),
      keep1.read fi li (by omega)]
  · intro i fi li ui
    rw [keep3.read fi (by omega) (by omega), keep2.read fi (by omega) (by omega),
      keep1.read fi (by omega) (by omega)]
  · intro i fi li ui
    rw [sameD.read fi li ui, keep2.read fi (by omega) (by omega),
      keep1.read fi (by omega) (by omega)]

@[expose] public def ownField (W T Q O : ℕ) : Stmt :=
  iteCell O (ownEmpty O) (ownBuild W T Q O)

@[expose] public def cacheOwn74 (O : ℕ) : Stmt := ownField 40 60 72 O

public theorem ownField_spec {w W T Q O D N S Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {m : Mem w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi)
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (workBelow : W + 17 ≤ T) (leafBelow : T + 9 ≤ Q) (ctrlLow : Q + 19 ≤ O)
    (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S) (srcBelow : S + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells m O centers.length S Lbase base p dE lo R hi)
    (source : SrcCenters m S 2 centers) :
    MemSpec (ownField W T Q O) m fun k m' ↦
      RankArcPackedFieldMemory p dE (dE + arcFieldPieceCount (ownArcFieldList centers R lo hi))
        (ownArcFieldList centers R lo hi) m' ∧
      m' (BitVec.ofNat w (O + 9)) = some (.word (BitVec.ofNat w
        (dE + 3 * arcFieldPieceCount (ownArcFieldList centers R lo hi)))) ∧
      arcFieldPieceCount (ownArcFieldList centers R lo hi) ≤ centers.length ∧
      Keeps (O + 22) Lbase (dE + 3 * arcFieldPieceCount (ownArcFieldList centers R lo hi)) m m' ∧
      Same (Q + 19) (O + 9) m m' ∧
      Same (base + D * (9 * N) + 3 * N) p m m' ∧ Same (p + 3) dE m m' ∧
      k ≤ 65 * N + D * (374 * N + 111) + 4 * D + 96 * centers.length + 260 := by
  unfold ownField
  by_cases hc : centers = []
  · subst hc
    have hf : ownArcFieldList ([] : List (ℝ × ℝ)) R lo hi = none := rfl
    have hK : arcFieldPieceCount (none : Option (List (ℝ × (ℝ × ℝ)))) = 0 := rfl
    rw [hf, hK]
    obtain ⟨cC, -, -, -, -, -, -, pC, dC⟩ := cells
    refine MemSpec.iteCell_zero (by exact cC) ?_ (by omega)
    refine MemSpec.mono (ownEmpty_spec (O := O) (p := p) (dE := dE) (by omega) descBelow
      (by simp at fits; omega) (by exact cC) pC dC) ?_
    rintro k m' ⟨packed, topCell, keep, same, rfl⟩
    refine ⟨by simpa using packed, by simpa using topCell, Nat.zero_le _,
      keep.mono le_rfl (by omega) (by omega), same.mono (by omega) le_rfl,
      keep.same (by omega) (Or.inl le_rfl), keep.same (by omega) (Or.inr le_rfl), by omega⟩
  · have positiveLen : 0 < centers.length := by
      cases centers with
      | nil => exact absurd rfl hc
      | cons _ _ => simp
    refine MemSpec.iteCell_nonzero cells.countCell (ofNat_word_ne_zero positiveLen (by omega)) ?_
      (by omega)
    refine MemSpec.mono (ownBuild_spec hD hN positive hc full workBelow leafBelow ctrlLow ctrlBelow
      lensBelow srcAbove srcBelow descBelow fits cells source) ?_
    rintro k m' ⟨a, b, c, d, e, f, g, h⟩
    exact ⟨a, b, c, d, e, f, g, by omega⟩

public theorem cacheOwn74_spec {w O D N S Lbase base p dE : ℕ} {lo R hi : ℝ}
    {centers : List (ℝ × ℝ)} {m : Mem w}
    (hD : Nat.clog 2 centers.length = D) (hN : 2 ^ D = N)
    (positive : lo < hi)
    (full : ∀ c ∈ centers, ∀ x ∈ Icc lo hi, 0 ≤ R - (x - c.1) ^ 2)
    (ctrlLow : 91 ≤ O) (ctrlBelow : O + 22 ≤ Lbase) (lensBelow : Lbase + (D + 1) * N ≤ base)
    (srcAbove : base + D * (9 * N) + 3 * N ≤ S) (srcBelow : S + 2 * centers.length ≤ p)
    (descBelow : p + 3 ≤ dE) (fits : dE + 3 * centers.length < 2 ^ w)
    (cells : OwnCells m O centers.length S Lbase base p dE lo R hi)
    (source : SrcCenters m S 2 centers) :
    MemSpec (cacheOwn74 O) m fun k m' ↦
      RankArcPackedFieldMemory p dE (dE + arcFieldPieceCount (ownArcFieldList centers R lo hi))
        (ownArcFieldList centers R lo hi) m' ∧
      m' (BitVec.ofNat w (O + 9)) = some (.word (BitVec.ofNat w
        (dE + 3 * arcFieldPieceCount (ownArcFieldList centers R lo hi)))) ∧
      arcFieldPieceCount (ownArcFieldList centers R lo hi) ≤ centers.length ∧
      Keeps (O + 22) Lbase (dE + 3 * arcFieldPieceCount (ownArcFieldList centers R lo hi)) m m' ∧
      Same 91 (O + 9) m m' ∧
      Same (base + D * (9 * N) + 3 * N) p m m' ∧ Same (p + 3) dE m m' ∧
      k ≤ 750 * ((centers.length + 1) * (D + 1)) := by
  have hNle : N ≤ 2 * centers.length + 1 := by
    rw [← hN, ← hD]; exact two_pow_clog_le_succ _
  refine MemSpec.mono (ownField_spec (W := 40) (T := 60) (Q := 72) hD hN positive full
    (by norm_num) (by norm_num) ctrlLow ctrlBelow lensBelow srcAbove srcBelow descBelow fits
    cells source) ?_
  rintro k m' ⟨a, b, c, d, e, f, g, h⟩
  exact ⟨a, b, c, d, e, f, g, h.trans (ownCost_le hNle)⟩

@[expose] public def ownLeafCopy (C : ℕ) : Stmt :=
  .seq (copyArcFieldDescriptor C (C + 1) (C + 3)) (copyArcFieldDescriptor (C + 1) (C + 2) (C + 3))

public theorem ownLeafCopy_spec {w C s p1 p2 e c : ℕ} {field : Option (List (ℝ × (ℝ × ℝ)))}
    {m : Mem w}
    (ctrl : C + 6 ≤ s) (ownBelow : s + 3 ≤ p1) (coverBelow : p1 + 3 ≤ p2)
    (endsAbove : p2 + 3 ≤ e) (centersAbove : p2 + 3 ≤ c) (fits : p2 + 2 < 2 ^ w)
    (ownPtr : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w s)))
    (coverPtr : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w p1)))
    (hitPtr : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w p2)))
    (own : RankArcPackedFieldMemory s e c field m) :
    MemSpec (ownLeafCopy C) m fun k m' ↦
      RankArcPackedFieldMemory s e c field m' ∧
      RankArcPackedFieldMemory p1 e c field m' ∧
      RankArcPackedFieldMemory p2 e c field m' ∧
      Keeps (C + 6) p1 (p2 + 3) m m' ∧ Same 0 (C + 3) m m' ∧ k = 84 := by
  unfold ownLeafCopy
  refine MemSpec.bind (copyArcFieldDescriptor_packed (S := C) (P := C + 1) (D := C + 3)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ownPtr coverPtr own) ?_
  rintro k1 m1 ⟨cover1, keep1, same1, rfl⟩
  refine MemSpec.mono (copyArcFieldDescriptor_packed (S := C + 1) (P := C + 2) (D := C + 3) (s := p1) (p := p2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [same1.read (by omega) (by omega) (by omega)]; exact coverPtr)
    (by rw [same1.read (by omega) (by omega) (by omega)]; exact hitPtr) cover1) ?_
  rintro k2 m2 ⟨hit2, keep2, same2, rfl⟩
  have keep : Keeps (C + 6) p1 (p2 + 3) m m2 := fun i fi ci wi ↦ by
    rw [keep2.read fi (by omega) (by omega), keep1.read fi (by omega) (by omega)]
  refine ⟨own.of_same (keep.same (by omega) (Or.inl (by omega)))
      (keep.same (by omega) (Or.inr (by omega))) (keep.same (by omega) (Or.inr (by omega))),
    cover1.of_same (keep2.same (by omega) (Or.inl (by omega)))
      (keep2.same (by omega) (Or.inr (by omega))) (keep2.same (by omega) (Or.inr (by omega))),
    hit2, keep, same1.trans same2, rfl⟩

#print axioms ofNat_mul_ofNat_eq
#print axioms mulCells_spec
#print axioms storeConstCell_spec
#print axioms RankArcPackedFieldMemory.of_same
#print axioms two_pow_clog_le_succ
#print axioms ownCost_le
#print axioms ownSizes_spec
#print axioms ownAddrs_spec
#print axioms ownRoundSetup_spec
#print axioms ownLeafSetup_spec
#print axioms ownPrep_spec
#print axioms envelopeConstruct_spec
#print axioms ownStore_spec
#print axioms ownEmpty_spec
#print axioms ownBuild_spec
#print axioms ownField_spec
#print axioms cacheOwn74_spec
#print axioms ownLeafCopy_spec

end BaselineAudit
