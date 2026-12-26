module

public import Cache74OwnAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def CacheRecordWords {w : ℕ} {A : Type*} (m : Mem w) (start stop : A → ℕ)
    (center : A → ℝ × ℝ) : ℕ → List A → Prop
  | _, [] => True
  | base, r :: rs =>
      m (BitVec.ofNat w base) = some (.word (BitVec.ofNat w (start r))) ∧
      m (BitVec.ofNat w (base + 1)) = some (.word (BitVec.ofNat w (stop r))) ∧
      m (BitVec.ofNat w (base + 2)) = some (.real (center r).1) ∧
      m (BitVec.ofNat w (base + 3)) = some (.real (center r).2) ∧
      CacheRecordWords m start stop center (base + 4) rs

public theorem CacheRecordWords.append_iff {w : ℕ} {A : Type*} {m : Mem w}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {ys : List A} :
    ∀ {xs : List A} {base : ℕ}, CacheRecordWords m start stop center base (xs ++ ys) ↔
      CacheRecordWords m start stop center base xs ∧
        CacheRecordWords m start stop center (base + 4 * xs.length) ys
  | [], base => by simp [CacheRecordWords]
  | x :: xs, base => by
    simp only [List.cons_append, CacheRecordWords, List.length_cons]
    rw [append_iff, show base + 4 + 4 * xs.length = base + 4 * (xs.length + 1) by ring]
    tauto

public theorem CacheRecordWords.snoc {w : ℕ} {A : Type*} {m : Mem w}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {xs : List A} {base : ℕ} {r : A}
    (h : CacheRecordWords m start stop center base xs)
    (c0 : m (BitVec.ofNat w (base + 4 * xs.length)) = some (.word (BitVec.ofNat w (start r))))
    (c1 : m (BitVec.ofNat w (base + 4 * xs.length + 1)) =
      some (.word (BitVec.ofNat w (stop r))))
    (c2 : m (BitVec.ofNat w (base + 4 * xs.length + 2)) = some (.real (center r).1))
    (c3 : m (BitVec.ofNat w (base + 4 * xs.length + 3)) = some (.real (center r).2)) :
    CacheRecordWords m start stop center base (xs ++ [r]) :=
  CacheRecordWords.append_iff.mpr ⟨h, c0, c1, c2, c3, trivial⟩

public theorem CacheRecordWords.of_same {w : ℕ} {A : Type*} {m m' : Mem w}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} :
    ∀ {xs : List A} {base : ℕ}, Same base (base + 4 * xs.length) m m' →
      base + 4 * xs.length ≤ 2 ^ w →
      CacheRecordWords m start stop center base xs → CacheRecordWords m' start stop center base xs
  | [], _, _, _, _ => trivial
  | x :: xs, base, s, fits, ⟨c0, c1, c2, c3, rest⟩ => by
    simp only [List.length_cons] at s fits
    refine ⟨?_, ?_, ?_, ?_, of_same (s.mono (by omega) (by omega)) (by omega) rest⟩
    · rw [s.read (by omega) (by omega) (by omega)]; exact c0
    · rw [s.read (by omega) (by omega) (by omega)]; exact c1
    · rw [s.read (by omega) (by omega) (by omega)]; exact c2
    · rw [s.read (by omega) (by omega) (by omega)]; exact c3

public theorem SrcCenters.snoc_two {w : ℕ} {m : Mem w} {p : ℝ × ℝ} :
    ∀ {xs : List (ℝ × ℝ)} {S : ℕ}, SrcCenters m S 2 xs →
      m (BitVec.ofNat w (S + 2 * xs.length)) = some (.real p.1) →
      m (BitVec.ofNat w (S + 2 * xs.length + 1)) = some (.real p.2) →
      SrcCenters m S 2 (xs ++ [p])
  | [], S, _, a, b => ⟨by simpa using a, by simpa using b, trivial⟩
  | x :: xs, S, ⟨a, b, rest⟩, c, d => by
    simp only [List.length_cons] at c d
    refine ⟨a, b, snoc_two rest ?_ ?_⟩
    · rw [show S + 2 + 2 * xs.length = S + 2 * (xs.length + 1) by ring]; exact c
    · rw [show S + 2 + 2 * xs.length + 1 = S + 2 * (xs.length + 1) + 1 by ring]; exact d

public theorem SrcCenters.of_same_two {w : ℕ} {m m' : Mem w} :
    ∀ {xs : List (ℝ × ℝ)} {S : ℕ}, Same S (S + 2 * xs.length) m m' → S + 2 * xs.length ≤ 2 ^ w →
      SrcCenters m S 2 xs → SrcCenters m' S 2 xs
  | [], _, _, _, _ => trivial
  | x :: xs, S, s, fits, ⟨a, b, rest⟩ => by
    simp only [List.length_cons] at s fits
    refine ⟨?_, ?_, of_same_two (s.mono (by omega) (by omega)) (by omega) rest⟩
    · rw [s.read (by omega) (by omega) (by omega)]; exact a
    · rw [s.read (by omega) (by omega) (by omega)]; exact b

public theorem wholeBlockList_snoc {A : Type*} (xs : List A) (r : A) (start stop : A → ℕ)
    (block : ℕ × ℕ) :
    wholeBlockList (xs ++ [r]) start stop block = wholeBlockList xs start stop block ++
      (if start r ≤ block.1 ∧ block.2 ≤ stop r then [r] else []) := by
  unfold wholeBlockList
  rw [List.filter_append]
  by_cases h : start r ≤ block.1 ∧ block.2 ≤ stop r <;> simp [h]

public theorem childBlockList_snoc {A : Type*} (xs : List A) (r : A) (start stop : A → ℕ)
    (parent child : ℕ × ℕ) :
    childBlockList (xs ++ [r]) start stop parent child = childBlockList xs start stop parent child ++
      (if ¬(start r ≤ parent.1 ∧ parent.2 ≤ stop r) ∧ start r < child.2 ∧ child.1 < stop r
        then [r] else []) := by
  unfold childBlockList
  rw [List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil, decide_eq_true_eq]

@[expose] public def routeLtCells (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary .lt 0 0 1)) (storeRankArcControl 0 7 dst)))

private theorem evalLt_ofNat {w a b : ℕ} (aLt : a < 2 ^ w) (bLt : b < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a < b then 1 else 0))) := by
  by_cases h : a < b <;>
    simp [evalWordBinary, comparisonWord, BitVec.ult_eq_decide, Nat.mod_eq_of_lt aLt,
      Nat.mod_eq_of_lt bLt, h]

public theorem routeLtCells_spec {w dst aSlot bSlot a b : ℕ} {m : Mem w}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aLt : a < 2 ^ w) (bLt : b < 2 ^ w)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (routeLtCells dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w (if a < b then 1 else 0))))) :=
  .of_exec fun tape cursor σ hσ ↦ by
    subst hσ
    obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
      (cursor := cursor) 0 7 aFits aCell
    obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
      (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
    let s3 := s2.writeWord 0 (BitVec.ofNat w (if a < b then 1 else 0))
    have e3 : Exec tape (.prim (.wordBinary .lt 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
      Exec.wordBinary .lt 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w b)
        (by rw [f2 0 (by decide) (by decide)]; exact r0) r1 (evalLt_ofNat aLt bLt)
    obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
      (cursor := cursor) (value := BitVec.ofNat w (if a < b then 1 else 0)) 0 7 (by decide)
      dstFits (by simp [s3])
    refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
    rw [m4]
    funext i
    simp [cellUpdate, s3, m2, m1]

private theorem storeRealIndirect_memSpec {w src ptrSlot p : ℕ} {x : ℝ} {m : Mem w}
    (cell : m (BitVec.ofNat w src) = some (.real x))
    (ptr : m (BitVec.ofNat w ptrSlot) = some (.word (BitVec.ofNat w p)))
    (srcFits : src < 2 ^ w := by omega) (ptrFits : ptrSlot < 2 ^ w := by omega) :
    MemSpec (storeRealIndirect src ptrSlot) m (Writes 5 (cellUpdate m p (.real x))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeRealIndirect_exec srcFits ptrFits cell ptr

@[expose] public def ownFlag (s t lo hi : ℕ) : ℕ :=
  (if lo < s then 1 else 0) + 1 * (if t < hi then 1 else 0)

public theorem ownFlag_eq_zero_iff (s t lo hi : ℕ) : ownFlag s t lo hi = 0 ↔ (s ≤ lo ∧ hi ≤ t) := by
  unfold ownFlag; split_ifs <;> simp <;> omega

public theorem ownFlag_le (s t lo hi : ℕ) : ownFlag s t lo hi ≤ 2 := by
  unfold ownFlag; split_ifs <;> omega

@[expose] public def routeFlag (s t plo phi clo chi : ℕ) : ℕ :=
  ((if plo < s then 1 else 0) + 1 * (if t < phi then 1 else 0)) *
    ((if s < chi then 1 else 0) * (if clo < t then 1 else 0))

public theorem routeFlag_eq_zero_iff (s t plo phi clo chi : ℕ) :
    routeFlag s t plo phi clo chi = 0 ↔ ¬(¬(s ≤ plo ∧ phi ≤ t) ∧ s < chi ∧ clo < t) := by
  unfold routeFlag; split_ifs <;> simp <;> omega

public theorem routeFlag_le (s t plo phi clo chi : ℕ) : routeFlag s t plo phi clo chi ≤ 2 := by
  unfold routeFlag; split_ifs <;> simp

@[expose] public def ownLoad (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 2))
  (.seq (derefWordCell (C + 1) 1 (C + 3))
  (.seq (derefRealCell (C + 1) 2 (C + 4))
  (.seq (derefRealCell (C + 1) 3 (C + 5))
  (.seq (routeLtCells (C + 6) (C + 10) (C + 2))
  (.seq (routeLtCells (C + 7) (C + 3) (C + 11))
  (.seq (bumpCell (C + 6) (C + 6) (C + 7) 1)
  (.seq (addConstCell (C + 1) (C + 1) 4) (subConstCell C C 1))))))))

@[expose] public def ownTake (C : ℕ) : Stmt :=
  .seq (storeRealIndirect (C + 4) (C + 8))
  (.seq (addConstCell (C + 8) (C + 8) 1)
  (.seq (storeRealIndirect (C + 5) (C + 8))
  (.seq (addConstCell (C + 8) (C + 8) 1) (addConstCell (C + 9) (C + 9) 1))))

@[expose] public def ownScanBody (C : ℕ) : Stmt :=
  .seq (ownLoad C) (iteCell (C + 6) (ownTake C) (storeConstCell 0 (C + 7)))

@[expose] public def cacheOwnScan (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 9)) (whileCell C (ownScanBody C))

private theorem ownLoad_spec {w C i p s t lo hi : ℕ} {x y : ℝ} {m : Mem w}
    (ctrl : C + 12 ≤ p) (pFits : p + 4 < 2 ^ w) (sFit : s < 2 ^ w) (tFit : t < 2 ^ w)
    (loFit : lo < 2 ^ w) (hiFit : hi < 2 ^ w)
    (cC : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (i + 1))))
    (cP : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w p)))
    (cLo : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w lo)))
    (cHi : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w hi)))
    (r0 : m (BitVec.ofNat w p) = some (.word (BitVec.ofNat w s)))
    (r1 : m (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w t)))
    (r2 : m (BitVec.ofNat w (p + 2)) = some (.real x))
    (r3 : m (BitVec.ofNat w (p + 3)) = some (.real y)) :
    MemSpec (ownLoad C) m fun k m' ↦ k = 62 ∧
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (p + 4))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.real x) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.real y) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (ownFlag s t lo hi))) ∧
      Keeps 0 C (C + 8) m m' := by
  have twoFits : 2 < 2 ^ w := by omega
  unfold ownLoad
  mstep derefWordCell_spec (off := 0) cP (by simpa using r0)
  mstep derefWordCell_spec (off := 1) (p := p) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (off := 2) (p := p) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (off := 3) (p := p) (by cell_read) (by cell_read)
  mstep routeLtCells_spec (a := lo) (b := s) (by cell_read) (by cell_read) loFit sFit
  mstep routeLtCells_spec (a := t) (b := hi) (by cell_read) (by cell_read) tFit hiFit
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := i + 1) (by cell_read)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cell_read [Nat.add_sub_cancel]
  · cell_read
  · cell_read
  · cell_read
  · cell_read [ownFlag]
  · repeat' (first
      | exact Keeps.refl _ _ _ _
      | refine Keeps.update ?_ (by omega) (by omega))

private theorem ownTake_spec {w C q j : ℕ} {x y : ℝ} {m : Mem w}
    (ctrl : C + 12 ≤ q) (qFits : q + 2 < 2 ^ w)
    (cQ : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w q)))
    (cJ : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w j)))
    (cx : m (BitVec.ofNat w (C + 4)) = some (.real x))
    (cy : m (BitVec.ofNat w (C + 5)) = some (.real y)) :
    MemSpec (ownTake C) m fun k m' ↦ k = 28 ∧
      m' (BitVec.ofNat w q) = some (.real x) ∧
      m' (BitVec.ofNat w (q + 1)) = some (.real y) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (q + 2))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (j + 1))) ∧
      Keeps (C + 10) q (q + 2) m m' ∧ Same 0 (C + 8) m m' := by
  unfold ownTake
  mstep storeRealIndirect_memSpec cx cQ
  mstep addConstCell_spec (by cell_read)
  mstep storeRealIndirect_memSpec (p := q + 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast addConstCell_spec (by cell_read)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · repeat' (first
      | exact Keeps.refl _ _ _ _
      | refine Keeps.update ?_ (by omega) (by omega))
  · repeat' (first
      | exact Same.refl _ _ _
      | refine Same.update ?_ (by omega) (by omega))

public theorem cacheOwnScan_spec {w C base S : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {block : ℕ × ℕ} {m : Mem w}
    (ctrl : C + 12 ≤ base) (apart : base + 4 * recs.length ≤ S)
    (fits : S + 2 * recs.length < 2 ^ w)
    (loFit : block.1 < 2 ^ w) (hiFit : block.2 < 2 ^ w)
    (recFits : ∀ r ∈ recs, start r < 2 ^ w ∧ stop r < 2 ^ w)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w recs.length)))
    (recCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w base)))
    (outCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w S)))
    (loCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w block.1)))
    (hiCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w block.2)))
    (records : CacheRecordWords m start stop center base recs) :
    MemSpec (cacheOwnScan C) m fun k m' ↦
      SrcCenters m' S 2 ((wholeBlockList recs start stop block).map center) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w
        (S + 2 * (wholeBlockList recs start stop block).length))) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w
        (wholeBlockList recs start stop block).length)) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w block.1)) ∧
      m' (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w block.2)) ∧
      Keeps (C + 12) S (S + 2 * (wholeBlockList recs start stop block).length) m m' ∧
      Same 0 C m m' ∧ k ≤ 98 * recs.length + 6 := by
  unfold cacheOwnScan
  mstep storeConstCell_spec (k := 0) (dst := C + 9)
  refine MemSpec.mono (MemSpec.countdown_const (c := 94)
    (fun i m₁ ↦ ∃ done rest : List A, done ++ rest = recs ∧ rest.length = i ∧
      m₁ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m₁ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (base + 4 * done.length))) ∧
      m₁ (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w
        (S + 2 * (wholeBlockList done start stop block).length))) ∧
      m₁ (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w
        (wholeBlockList done start stop block).length)) ∧
      m₁ (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w block.1)) ∧
      m₁ (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w block.2)) ∧
      SrcCenters m₁ S 2 ((wholeBlockList done start stop block).map center) ∧
      Keeps (C + 12) S (S + 2 * (wholeBlockList done start stop block).length) m m₁ ∧
      Same 0 C m m₁) (by omega) ?_ ?_ (N := recs.length) ?_) ?_
  · rintro i m₁ ⟨done, rest, hsplit, hlen, cC, -⟩
    refine ⟨?_, cC⟩
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    omega
  · rintro i m₁ ⟨done, rest, hsplit, hlen, cC, cP, cO, cK, cLo, cHi, src, keep, same⟩
    obtain ⟨r, rest', rfl⟩ : ∃ r rest', rest = r :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons r rest' => exact ⟨r, rest', rfl⟩
    have total : done.length + rest'.length + 1 = recs.length := by
      rw [← hsplit]; simp only [List.length_append, List.length_cons]; omega
    have rmem : r ∈ recs := by rw [← hsplit]; simp
    obtain ⟨sFit, tFit⟩ := recFits r rmem
    have recs' : CacheRecordWords m start stop center base (done ++ r :: rest') := by
      rw [hsplit]; exact records
    obtain ⟨r0, r1, r2, r3, -⟩ := (CacheRecordWords.append_iff.mp recs').2
    have wl : (wholeBlockList done start stop block).length ≤ done.length :=
      List.length_filter_le _ _
    have q0 : m₁ (BitVec.ofNat w (base + 4 * done.length)) =
        some (.word (BitVec.ofNat w (start r))) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r0
    have q1 : m₁ (BitVec.ofNat w (base + 4 * done.length + 1)) =
        some (.word (BitVec.ofNat w (stop r))) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r1
    have q2 : m₁ (BitVec.ofNat w (base + 4 * done.length + 2)) = some (.real (center r).1) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r2
    have q3 : m₁ (BitVec.ofNat w (base + 4 * done.length + 3)) = some (.real (center r).2) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r3
    unfold ownScanBody
    refine MemSpec.bind (ownLoad_spec (i := i) (by omega) (by omega) sFit tFit loFit hiFit cC cP
      cLo cHi q0 q1 q2 q3) ?_
    rintro k₁ m₂ ⟨rfl, c2C, c2P, c2x, c2y, c2F, keep2⟩
    have c2O := (keep2.read (i := C + 8) (by omega) (by omega) (Or.inr le_rfl)).trans cO
    have c2K := (keep2.read (i := C + 9) (by omega) (by omega) (Or.inr (by omega))).trans cK
    have c2Lo := (keep2.read (i := C + 10) (by omega) (by omega) (Or.inr (by omega))).trans cLo
    have c2Hi := (keep2.read (i := C + 11) (by omega) (by omega) (Or.inr (by omega))).trans cHi
    have same2 : Same 0 C m₁ m₂ := keep2.same le_rfl (Or.inl le_rfl)
    have srcSame2 : Same S (S + 2 * (wholeBlockList done start stop block).length) m₁ m₂ :=
      keep2.same (Nat.zero_le _) (Or.inr (by omega))
    have split' : (done ++ [r]) ++ rest' = recs := by rw [← hsplit]; simp
    have lenR : rest'.length = i := by simpa using hlen
    have ptr' : base + 4 * done.length + 4 = base + 4 * (done ++ [r]).length := by
      simp only [List.length_append, List.length_singleton]; ring
    by_cases whole : start r ≤ block.1 ∧ block.2 ≤ stop r
    · have hv := (ownFlag_eq_zero_iff (start r) (stop r) block.1 block.2).mpr whole
      have sel : wholeBlockList (done ++ [r]) start stop block =
          wholeBlockList done start stop block ++ [r] := by
        simp only [wholeBlockList_snoc, whole, and_self, ite_true]
      refine MemSpec.iteCell_zero (by rw [c2F, hv]; rfl) ?_ (by omega)
      refine MemSpec.mono (ownTake_spec (q := S + 2 * (wholeBlockList done start stop block).length)
        (by omega) (by omega) c2O c2K c2x c2y) ?_
      rintro k₂ m₃ ⟨rfl, n0, n1, c3O, c3K, keep3, same3⟩
      have srcSame3 : Same S (S + 2 * (wholeBlockList done start stop block).length) m₂ m₃ :=
        keep3.same (by omega) (Or.inl le_rfl)
      refine ⟨⟨done ++ [r], rest', split', lenR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · rw [same3.read (by omega) (by omega) (by omega)]; exact c2C
      · rw [same3.read (by omega) (by omega) (by omega), c2P, ptr']
      · rw [c3O, sel, List.length_append, List.length_singleton]
        congr 3
      · rw [c3K, sel, List.length_append, List.length_singleton]
      · rw [keep3.read (by omega) le_rfl (Or.inl (by omega))]; exact c2Lo
      · rw [keep3.read (by omega) (by omega) (Or.inl (by omega))]; exact c2Hi
      · rw [sel, List.map_append, List.map_singleton]
        refine SrcCenters.snoc_two ?_ ?_ ?_
        · exact SrcCenters.of_same_two (by rw [List.length_map]; exact srcSame2.trans srcSame3)
            (by simp; omega) src
        · simpa using n0
        · simpa using n1
      · rw [sel, List.length_append, List.length_singleton]
        have k2 : Keeps (C + 12) S (S + 2 * ((wholeBlockList done start stop block).length + 1))
            m₁ m₂ := fun a fa _ _ ↦ keep2.read fa (Nat.zero_le _) (Or.inr (by omega))
        exact ((keep.mono le_rfl le_rfl (by omega)).trans k2).trans
          (keep3.mono (by omega) (by omega) (by omega))
      · exact (same.trans same2).trans (same3.mono le_rfl (by omega))
    · have hv : ownFlag (start r) (stop r) block.1 block.2 ≠ 0 :=
        fun h ↦ whole ((ownFlag_eq_zero_iff _ _ _ _).mp h)
      have sel : wholeBlockList (done ++ [r]) start stop block =
          wholeBlockList done start stop block := by
        simp only [wholeBlockList_snoc, whole, ite_false, List.append_nil]
      refine MemSpec.iteCell_nonzero c2F
        (ofNat_word_ne_zero (Nat.pos_of_ne_zero hv)
          (lt_of_le_of_lt (ownFlag_le _ _ _ _) (by omega))) ?_ (by omega)
      mlast storeConstCell_spec (k := 0) (dst := C + 7)
      refine ⟨⟨done ++ [r], rest', split', lenR, ?_⟩, by omega⟩
      rw [sel]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cell_read
      · rw [← ptr']; cell_read
      · cell_read
      · cell_read
      · cell_read
      · cell_read
      · refine SrcCenters.of_same_two ?_ (by simp; omega) src
        rw [List.length_map]
        exact Same.update srcSame2 (by omega) (Or.inl (by omega))
      · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
        exact keep.trans fun a fa _ _ ↦ keep2.read fa (Nat.zero_le _) (Or.inr (by omega))
      · exact Same.update (same.trans same2) (by omega) (Or.inr (by omega))
  · refine ⟨[], recs, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_⟩
    · cell_read
    · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; cell_read
    · simp only [wholeBlockList, List.filter_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
      cell_read
    · simp only [wholeBlockList, List.filter_nil, List.length_nil]; cell_read
    · cell_read
    · cell_read
    · exact Keeps.cellUpdate m _ (by omega) (Or.inl (by omega))
    · exact Same.update (Same.refl _ _ m) (by omega) (Or.inr (by omega))
  · rintro k m' ⟨⟨done, rest, hsplit, hlen, -, -, cO, cK, cLo, cHi, src, keep, same⟩, hk⟩
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hlen
    rw [List.append_nil] at hsplit
    subst hsplit
    exact ⟨src, cO, cK, cLo, cHi, keep, same, by omega⟩

@[expose] public def routeLoad (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 2))
  (.seq (derefWordCell (C + 1) 1 (C + 3))
  (.seq (derefRealCell (C + 1) 2 (C + 4))
  (.seq (derefRealCell (C + 1) 3 (C + 5))
  (.seq (routeLtCells (C + 6) (C + 11) (C + 2))
  (.seq (routeLtCells (C + 7) (C + 3) (C + 12))
  (.seq (bumpCell (C + 6) (C + 6) (C + 7) 1)
  (.seq (routeLtCells (C + 7) (C + 2) (C + 14))
  (.seq (routeLtCells (C + 8) (C + 13) (C + 3))
  (.seq (mulCells (C + 7) (C + 7) (C + 8))
  (.seq (mulCells (C + 6) (C + 6) (C + 7))
  (.seq (addConstCell (C + 1) (C + 1) 4) (subConstCell C C 1))))))))))))

@[expose] public def routeTake (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 2) (C + 9) 0)
  (.seq (storeWordDeref (C + 3) (C + 9) 1)
  (.seq (addConstCell (C + 9) (C + 9) 2)
  (.seq (storeRealIndirect (C + 4) (C + 9))
  (.seq (addConstCell (C + 9) (C + 9) 1)
  (.seq (storeRealIndirect (C + 5) (C + 9))
  (.seq (addConstCell (C + 9) (C + 9) 1) (addConstCell (C + 10) (C + 10) 1)))))))

@[expose] public def routeScanBody (C : ℕ) : Stmt :=
  .seq (routeLoad C) (iteCell (C + 6) (storeConstCell 0 (C + 8)) (routeTake C))

@[expose] public def cacheRouteScan (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 10)) (whileCell C (routeScanBody C))

private theorem routeLoad_spec {w C i p s t plo phi clo chi : ℕ} {x y : ℝ} {m : Mem w}
    (ctrl : C + 15 ≤ p) (pFits : p + 4 < 2 ^ w) (sFit : s < 2 ^ w) (tFit : t < 2 ^ w)
    (ploFit : plo < 2 ^ w) (phiFit : phi < 2 ^ w) (cloFit : clo < 2 ^ w) (chiFit : chi < 2 ^ w)
    (cC : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (i + 1))))
    (cP : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w p)))
    (cPlo : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w plo)))
    (cPhi : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w phi)))
    (cClo : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w clo)))
    (cChi : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w chi)))
    (r0 : m (BitVec.ofNat w p) = some (.word (BitVec.ofNat w s)))
    (r1 : m (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w t)))
    (r2 : m (BitVec.ofNat w (p + 2)) = some (.real x))
    (r3 : m (BitVec.ofNat w (p + 3)) = some (.real y)) :
    MemSpec (routeLoad C) m fun k m' ↦ k = 90 ∧
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (p + 4))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w s)) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w t)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.real x) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.real y) ∧
      m' (BitVec.ofNat w (C + 6)) =
        some (.word (BitVec.ofNat w (routeFlag s t plo phi clo chi))) ∧
      Keeps 0 C (C + 9) m m' := by
  have twoFits : 2 < 2 ^ w := by omega
  unfold routeLoad
  mstep derefWordCell_spec (off := 0) cP (by simpa using r0)
  mstep derefWordCell_spec (off := 1) (p := p) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (off := 2) (p := p) (by cell_read) (by cell_read)
  mstep derefRealCell_spec (off := 3) (p := p) (by cell_read) (by cell_read)
  mstep routeLtCells_spec (a := plo) (b := s) (by cell_read) (by cell_read) ploFit sFit
  mstep routeLtCells_spec (a := t) (b := phi) (by cell_read) (by cell_read) tFit phiFit
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep routeLtCells_spec (a := s) (b := chi) (by cell_read) (by cell_read) sFit chiFit
  mstep routeLtCells_spec (a := clo) (b := t) (by cell_read) (by cell_read) cloFit tFit
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep mulCells_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := i + 1) (by cell_read)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cell_read [Nat.add_sub_cancel]
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read [routeFlag]
  · repeat' (first
      | exact Keeps.refl _ _ _ _
      | refine Keeps.update ?_ (by omega) (by omega))

private theorem routeTake_spec {w C q j s t : ℕ} {x y : ℝ} {m : Mem w}
    (ctrl : C + 15 ≤ q) (qFits : q + 4 < 2 ^ w)
    (cQ : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w q)))
    (cJ : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w j)))
    (cs : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w s)))
    (ct : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w t)))
    (cx : m (BitVec.ofNat w (C + 4)) = some (.real x))
    (cy : m (BitVec.ofNat w (C + 5)) = some (.real y)) :
    MemSpec (routeTake C) m fun k m' ↦ k = 48 ∧
      m' (BitVec.ofNat w q) = some (.word (BitVec.ofNat w s)) ∧
      m' (BitVec.ofNat w (q + 1)) = some (.word (BitVec.ofNat w t)) ∧
      m' (BitVec.ofNat w (q + 2)) = some (.real x) ∧
      m' (BitVec.ofNat w (q + 3)) = some (.real y) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (q + 4))) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w (j + 1))) ∧
      Keeps (C + 11) q (q + 4) m m' ∧ Same 0 (C + 9) m m' := by
  unfold routeTake
  mstep storeWordDeref_spec (off := 0) cs cQ
  mstep storeWordDeref_spec (off := 1) (p := q) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep storeRealIndirect_memSpec (p := q + 2) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep storeRealIndirect_memSpec (p := q + 2 + 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast addConstCell_spec (by cell_read)
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · cell_read
  · repeat' (first
      | exact Keeps.refl _ _ _ _
      | refine Keeps.update ?_ (by omega) (by omega))
  · repeat' (first
      | exact Same.refl _ _ _
      | refine Same.update ?_ (by omega) (by omega))

public theorem cacheRouteScan_spec {w C base out : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {recs : List A} {parent child : ℕ × ℕ} {m : Mem w}
    (ctrl : C + 15 ≤ base) (apart : base + 4 * recs.length ≤ out)
    (fits : out + 4 * recs.length < 2 ^ w)
    (ploFit : parent.1 < 2 ^ w) (phiFit : parent.2 < 2 ^ w)
    (cloFit : child.1 < 2 ^ w) (chiFit : child.2 < 2 ^ w)
    (recFits : ∀ r ∈ recs, start r < 2 ^ w ∧ stop r < 2 ^ w)
    (countCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w recs.length)))
    (recCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w base)))
    (outCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w out)))
    (ploCell : m (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w parent.1)))
    (phiCell : m (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w parent.2)))
    (cloCell : m (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w child.1)))
    (chiCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w child.2)))
    (records : CacheRecordWords m start stop center base recs) :
    MemSpec (cacheRouteScan C) m fun k m' ↦
      CacheRecordWords m' start stop center out (childBlockList recs start stop parent child) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w
        (out + 4 * (childBlockList recs start stop parent child).length))) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w
        (childBlockList recs start stop parent child).length)) ∧
      m' (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w parent.1)) ∧
      m' (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w parent.2)) ∧
      m' (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w child.1)) ∧
      m' (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w child.2)) ∧
      Keeps (C + 15) out (out + 4 * (childBlockList recs start stop parent child).length) m m' ∧
      Same 0 C m m' ∧ k ≤ 145 * recs.length + 6 := by
  unfold cacheRouteScan
  mstep storeConstCell_spec (k := 0) (dst := C + 10)
  refine MemSpec.mono (MemSpec.countdown_const (c := 141)
    (fun i m₁ ↦ ∃ done rest : List A, done ++ rest = recs ∧ rest.length = i ∧
      m₁ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m₁ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (base + 4 * done.length))) ∧
      m₁ (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w
        (out + 4 * (childBlockList done start stop parent child).length))) ∧
      m₁ (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w
        (childBlockList done start stop parent child).length)) ∧
      m₁ (BitVec.ofNat w (C + 11)) = some (.word (BitVec.ofNat w parent.1)) ∧
      m₁ (BitVec.ofNat w (C + 12)) = some (.word (BitVec.ofNat w parent.2)) ∧
      m₁ (BitVec.ofNat w (C + 13)) = some (.word (BitVec.ofNat w child.1)) ∧
      m₁ (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w child.2)) ∧
      CacheRecordWords m₁ start stop center out (childBlockList done start stop parent child) ∧
      Keeps (C + 15) out (out + 4 * (childBlockList done start stop parent child).length) m m₁ ∧
      Same 0 C m m₁) (by omega) ?_ ?_ (N := recs.length) ?_) ?_
  · rintro i m₁ ⟨done, rest, hsplit, hlen, cC, -⟩
    refine ⟨?_, cC⟩
    have := congrArg List.length hsplit
    simp only [List.length_append] at this
    omega
  · rintro i m₁ ⟨done, rest, hsplit, hlen, cC, cP, cO, cK, cPlo, cPhi, cClo, cChi, outRecs, keep,
      same⟩
    obtain ⟨r, rest', rfl⟩ : ∃ r rest', rest = r :: rest' := by
      cases rest with
      | nil => simp at hlen
      | cons r rest' => exact ⟨r, rest', rfl⟩
    have total : done.length + rest'.length + 1 = recs.length := by
      rw [← hsplit]; simp only [List.length_append, List.length_cons]; omega
    have rmem : r ∈ recs := by rw [← hsplit]; simp
    obtain ⟨sFit, tFit⟩ := recFits r rmem
    have recs' : CacheRecordWords m start stop center base (done ++ r :: rest') := by
      rw [hsplit]; exact records
    obtain ⟨r0, r1, r2, r3, -⟩ := (CacheRecordWords.append_iff.mp recs').2
    have wl : (childBlockList done start stop parent child).length ≤ done.length :=
      List.length_filter_le _ _
    have q0 : m₁ (BitVec.ofNat w (base + 4 * done.length)) =
        some (.word (BitVec.ofNat w (start r))) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r0
    have q1 : m₁ (BitVec.ofNat w (base + 4 * done.length + 1)) =
        some (.word (BitVec.ofNat w (stop r))) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r1
    have q2 : m₁ (BitVec.ofNat w (base + 4 * done.length + 2)) = some (.real (center r).1) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r2
    have q3 : m₁ (BitVec.ofNat w (base + 4 * done.length + 3)) = some (.real (center r).2) := by
      rw [keep.read (by omega) (by omega) (Or.inl (by omega))]; exact r3
    unfold routeScanBody
    refine MemSpec.bind (routeLoad_spec (i := i) (by omega) (by omega) sFit tFit ploFit phiFit
      cloFit chiFit cC cP cPlo cPhi cClo cChi q0 q1 q2 q3) ?_
    rintro k₁ m₂ ⟨rfl, c2C, c2P, c2s, c2t, c2x, c2y, c2F, keep2⟩
    have c2O := (keep2.read (i := C + 9) (by omega) (by omega) (Or.inr le_rfl)).trans cO
    have c2K := (keep2.read (i := C + 10) (by omega) (by omega) (Or.inr (by omega))).trans cK
    have c2Plo := (keep2.read (i := C + 11) (by omega) (by omega) (Or.inr (by omega))).trans cPlo
    have c2Phi := (keep2.read (i := C + 12) (by omega) (by omega) (Or.inr (by omega))).trans cPhi
    have c2Clo := (keep2.read (i := C + 13) (by omega) (by omega) (Or.inr (by omega))).trans cClo
    have c2Chi := (keep2.read (i := C + 14) (by omega) (by omega) (Or.inr (by omega))).trans cChi
    have same2 : Same 0 C m₁ m₂ := keep2.same le_rfl (Or.inl le_rfl)
    have outSame2 : Same out (out + 4 * (childBlockList done start stop parent child).length)
        m₁ m₂ := keep2.same (Nat.zero_le _) (Or.inr (by omega))
    have split' : (done ++ [r]) ++ rest' = recs := by rw [← hsplit]; simp
    have lenR : rest'.length = i := by simpa using hlen
    have ptr' : base + 4 * done.length + 4 = base + 4 * (done ++ [r]).length := by
      simp only [List.length_append, List.length_singleton]; ring
    by_cases keepR : ¬(start r ≤ parent.1 ∧ parent.2 ≤ stop r) ∧ start r < child.2 ∧
        child.1 < stop r
    · have hv : routeFlag (start r) (stop r) parent.1 parent.2 child.1 child.2 ≠ 0 :=
        fun h ↦ (routeFlag_eq_zero_iff _ _ _ _ _ _).mp h keepR
      have sel : childBlockList (done ++ [r]) start stop parent child =
          childBlockList done start stop parent child ++ [r] := by
        rw [childBlockList_snoc]
        split_ifs
        rfl
      refine MemSpec.iteCell_nonzero c2F
        (ofNat_word_ne_zero (Nat.pos_of_ne_zero hv)
          (lt_of_le_of_lt (routeFlag_le _ _ _ _ _ _) (by omega))) ?_ (by omega)
      refine MemSpec.mono (routeTake_spec
        (q := out + 4 * (childBlockList done start stop parent child).length)
        (by omega) (by omega) c2O c2K c2s c2t c2x c2y) ?_
      rintro k₂ m₃ ⟨rfl, n0, n1, n2, n3, c3O, c3K, keep3, same3⟩
      have outSame3 : Same out (out + 4 * (childBlockList done start stop parent child).length)
          m₂ m₃ := keep3.same (by omega) (Or.inl le_rfl)
      refine ⟨⟨done ++ [r], rest', split', lenR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
        by omega⟩
      · rw [same3.read (by omega) (by omega) (by omega)]; exact c2C
      · rw [same3.read (by omega) (by omega) (by omega), c2P, ptr']
      · rw [c3O, sel, List.length_append, List.length_singleton]
        congr 3
      · rw [c3K, sel, List.length_append, List.length_singleton]
      · rw [keep3.read (by omega) le_rfl (Or.inl (by omega))]; exact c2Plo
      · rw [keep3.read (by omega) (by omega) (Or.inl (by omega))]; exact c2Phi
      · rw [keep3.read (by omega) (by omega) (Or.inl (by omega))]; exact c2Clo
      · rw [keep3.read (by omega) (by omega) (Or.inl (by omega))]; exact c2Chi
      · rw [sel]
        exact CacheRecordWords.snoc
          (CacheRecordWords.of_same (outSame2.trans outSame3) (by omega) outRecs) n0 n1 n2 n3
      · rw [sel, List.length_append, List.length_singleton]
        have k2 : Keeps (C + 15) out
            (out + 4 * ((childBlockList done start stop parent child).length + 1)) m₁ m₂ :=
          fun a fa _ _ ↦ keep2.read fa (Nat.zero_le _) (Or.inr (by omega))
        exact ((keep.mono le_rfl le_rfl (by omega)).trans k2).trans
          (keep3.mono (by omega) (by omega) (by omega))
      · exact (same.trans same2).trans (same3.mono le_rfl (by omega))
    · have hv : routeFlag (start r) (stop r) parent.1 parent.2 child.1 child.2 = 0 :=
        (routeFlag_eq_zero_iff _ _ _ _ _ _).mpr keepR
      have sel : childBlockList (done ++ [r]) start stop parent child =
          childBlockList done start stop parent child := by
        simp only [childBlockList_snoc, keepR, ite_false, List.append_nil]
      refine MemSpec.iteCell_zero (by rw [c2F, hv]; rfl) ?_ (by omega)
      mlast storeConstCell_spec (k := 0) (dst := C + 8)
      refine ⟨⟨done ++ [r], rest', split', lenR, ?_⟩, by omega⟩
      rw [sel]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cell_read
      · rw [← ptr']; cell_read
      · cell_read
      · cell_read
      · cell_read
      · cell_read
      · cell_read
      · cell_read
      · refine CacheRecordWords.of_same ?_ (by omega) outRecs
        exact Same.update outSame2 (by omega) (Or.inl (by omega))
      · refine Keeps.update ?_ (by omega) (Or.inl (by omega))
        exact keep.trans fun a fa _ _ ↦ keep2.read fa (Nat.zero_le _) (Or.inr (by omega))
      · exact Same.update (same.trans same2) (by omega) (Or.inr (by omega))
  · refine ⟨[], recs, by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial, ?_, ?_⟩
    · cell_read
    · simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; cell_read
    · simp only [childBlockList, List.filter_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
      cell_read
    · simp only [childBlockList, List.filter_nil, List.length_nil]; cell_read
    · cell_read
    · cell_read
    · cell_read
    · cell_read
    · exact Keeps.cellUpdate m _ (by omega) (Or.inl (by omega))
    · exact Same.update (Same.refl _ _ m) (by omega) (Or.inr (by omega))
  · rintro k m' ⟨⟨done, rest, hsplit, hlen, -, -, cO, cK, cPlo, cPhi, cClo, cChi, outRecs, keep,
      same⟩, hk⟩
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero hlen
    rw [List.append_nil] at hsplit
    subst hsplit
    exact ⟨outRecs, cO, cK, cPlo, cPhi, cClo, cChi, keep, same, by omega⟩

#print axioms CacheRecordWords.append_iff
#print axioms CacheRecordWords.snoc
#print axioms CacheRecordWords.of_same
#print axioms SrcCenters.snoc_two
#print axioms SrcCenters.of_same_two
#print axioms wholeBlockList_snoc
#print axioms childBlockList_snoc
#print axioms routeLtCells_spec
#print axioms ownFlag_eq_zero_iff
#print axioms ownFlag_le
#print axioms routeFlag_eq_zero_iff
#print axioms routeFlag_le
#print axioms cacheOwnScan_spec
#print axioms cacheRouteScan_spec

end BaselineAudit
