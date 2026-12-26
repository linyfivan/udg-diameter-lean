module

public import Layout74Audit
public import IntervalAssemblyAudit
public import Section74GrowRestrictAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public def startLe (a b : ℕ × ℕ) : Bool := decide (a.1 ≤ b.1)

@[expose] public def mergeRuns (as bs : List (ℕ × ℕ)) : List (ℕ × ℕ) := List.merge as bs startLe

@[expose] public def sweepFrom (cur : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [cur]
  | r :: rest =>
    if r.1 ≤ cur.2 then sweepFrom (cur.1, max cur.2 r.2) rest else cur :: sweepFrom r rest

@[expose] public def sweepRuns : Option (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | none, [] => []
  | none, r :: rest => sweepFrom r rest
  | some cur, rest => sweepFrom cur rest

@[expose] public def unionRuns (as bs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  sweepRuns none (mergeRuns as bs)

@[expose] public def runSet (runs : List (ℕ × ℕ)) : Set ℕ :=
  {x | ∃ r ∈ runs, r.1 ≤ x ∧ x < r.2}

@[expose] public def CanonicalRuns (runs : List (ℕ × ℕ)) : Prop :=
  (∀ r ∈ runs, r.1 < r.2) ∧ runs.Pairwise (fun a b ↦ a.2 < b.1)

@[expose] public def absorbRun (done : List (ℕ × ℕ)) :
    Option (ℕ × ℕ) → ℕ × ℕ → List (ℕ × ℕ) × Option (ℕ × ℕ)
  | none, r => (done, some r)
  | some cur, r =>
    if r.1 ≤ cur.2 then (done, some (cur.1, max cur.2 r.2)) else (done ++ [cur], some r)

public theorem absorbRun_sweep (done : List (ℕ × ℕ)) (pend : Option (ℕ × ℕ)) (r : ℕ × ℕ)
    (rest : List (ℕ × ℕ)) :
    done ++ sweepRuns pend (r :: rest) =
      (absorbRun done pend r).1 ++ sweepRuns (absorbRun done pend r).2 rest := by
  cases pend with
  | none => simp [absorbRun, sweepRuns]
  | some cur =>
    by_cases h : r.1 ≤ cur.2
    · simp [absorbRun, sweepRuns, sweepFrom, h]
    · simp [absorbRun, sweepRuns, sweepFrom, h]

public theorem absorbRun_length (done : List (ℕ × ℕ)) (pend : Option (ℕ × ℕ)) (r : ℕ × ℕ) :
    ((absorbRun done pend r).1 ++ (absorbRun done pend r).2.toList).length ≤
      (done ++ pend.toList).length + 1 := by
  cases pend with
  | none => simp [absorbRun]
  | some cur =>
    by_cases h : r.1 ≤ cur.2
    · simp [absorbRun, h]
    · simp [absorbRun, h]

public theorem sweepRuns_nil (pend : Option (ℕ × ℕ)) : sweepRuns pend [] = pend.toList := by
  cases pend <;> simp [sweepRuns, sweepFrom]

private theorem sweepFrom_correct {cur : ℕ × ℕ} {rest : List (ℕ × ℕ)}
    (positive : ∀ r ∈ cur :: rest, r.1 < r.2)
    (sorted : (cur :: rest).Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (∀ o ∈ sweepFrom cur rest, cur.1 ≤ o.1 ∧ o.1 < o.2) ∧
      (sweepFrom cur rest).Pairwise (fun a b ↦ a.2 < b.1) ∧
      (∀ x, (∃ o ∈ sweepFrom cur rest, o.1 ≤ x ∧ x < o.2) ↔
        ∃ r ∈ cur :: rest, r.1 ≤ x ∧ x < r.2) ∧
      (sweepFrom cur rest).length ≤ rest.length + 1 := by
  induction rest generalizing cur with
  | nil =>
    have := positive cur (by simp)
    simp [sweepFrom, this]
  | cons next rest ih =>
    obtain ⟨curLe, tailSorted⟩ := List.pairwise_cons.mp sorted
    have curPos := positive cur (by simp)
    have nextPos := positive next (by simp)
    have nextGe := curLe next (by simp)
    by_cases touch : next.1 ≤ cur.2
    · have step : sweepFrom cur (next :: rest) = sweepFrom (cur.1, max cur.2 next.2) rest := by
        simp [sweepFrom, touch]
      obtain ⟨bounds, strict, same, len⟩ := ih (cur := (cur.1, max cur.2 next.2))
        (by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact lt_max_of_lt_left curPos
          · exact positive r (by simp [hr]))
        (List.pairwise_cons.mpr ⟨fun r hr ↦ curLe r (by simp [hr]),
          (List.pairwise_cons.mp tailSorted).2⟩)
      rw [step]
      refine ⟨bounds, strict, ?_, by simp only [List.length_cons]; omega⟩
      intro x
      rw [same]
      constructor
      · rintro ⟨r, hr, lo, hi⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · by_cases before : x < cur.2
          · exact ⟨cur, by simp, lo, before⟩
          · refine ⟨next, by simp, by omega, ?_⟩
            rcases max_choice cur.2 next.2 with h | h <;> rw [h] at hi <;> omega
        · exact ⟨r, by simp [hr], lo, hi⟩
      · rintro ⟨r, hr, lo, hi⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨_, List.mem_cons_self, lo, lt_max_of_lt_left hi⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨_, List.mem_cons_self, by dsimp only; omega, lt_max_of_lt_right hi⟩
        · exact ⟨r, by simp [hr], lo, hi⟩
    · have gap : cur.2 < next.1 := by omega
      have step : sweepFrom cur (next :: rest) = cur :: sweepFrom next rest := by
        simp [sweepFrom, touch]
      obtain ⟨bounds, strict, same, len⟩ :=
        ih (cur := next) (fun r hr ↦ positive r (List.mem_cons_of_mem _ hr)) tailSorted
      rw [step]
      refine ⟨?_, List.pairwise_cons.mpr ⟨fun o ho ↦ gap.trans_le (bounds o ho).1, strict⟩, ?_,
        by simp only [List.length_cons]; omega⟩
      · intro o ho
        rcases List.mem_cons.mp ho with rfl | ho
        · exact ⟨le_rfl, curPos⟩
        · exact ⟨nextGe.trans (bounds o ho).1, (bounds o ho).2⟩
      · intro x
        simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left] at same ⊢
        rw [same x]

private theorem startLe_trans (a b c : ℕ × ℕ) (h₁ : startLe a b = true) (h₂ : startLe b c = true) :
    startLe a c = true := by
  simp only [startLe, decide_eq_true_eq] at *
  omega

private theorem startLe_total (a b : ℕ × ℕ) : (startLe a b || startLe b a) = true := by
  simp only [startLe, Bool.or_eq_true, decide_eq_true_eq]
  omega

public theorem mergeRuns_sorted {as bs : List (ℕ × ℕ)}
    (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) (sortB : bs.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (mergeRuns as bs).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  have := List.pairwise_merge startLe_trans startLe_total as bs
    (sortA.imp fun h ↦ by simpa [startLe] using h) (sortB.imp fun h ↦ by simpa [startLe] using h)
  exact this.imp fun h ↦ by simpa [startLe] using h

public theorem runSet_mergeRuns (as bs : List (ℕ × ℕ)) :
    runSet (mergeRuns as bs) = runSet as ∪ runSet bs := by
  ext x
  simp only [runSet, mergeRuns, Set.mem_ofPred_eq, Set.mem_union, List.mem_merge, or_and_right,
    exists_or]

public theorem unionRuns_correct {as bs : List (ℕ × ℕ)}
    (posA : ∀ r ∈ as, r.1 < r.2) (posB : ∀ r ∈ bs, r.1 < r.2)
    (sortA : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) (sortB : bs.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    (∀ r ∈ unionRuns as bs, r.1 < r.2) ∧
      (unionRuns as bs).Pairwise (fun a b ↦ a.2 < b.1) ∧
      runSet (unionRuns as bs) = runSet as ∪ runSet bs ∧
      (unionRuns as bs).length ≤ as.length + bs.length := by
  have sorted := mergeRuns_sorted sortA sortB
  have pos : ∀ r ∈ mergeRuns as bs, r.1 < r.2 := by
    intro r hr
    rcases List.mem_merge.mp hr with h | h
    · exact posA r h
    · exact posB r h
  have len : (mergeRuns as bs).length = as.length + bs.length := List.length_merge _ _ _
  rw [← runSet_mergeRuns]
  unfold unionRuns
  generalize mergeRuns as bs = M at sorted pos len ⊢
  cases M with
  | nil => simp [sweepRuns, runSet]
  | cons r rest =>
    obtain ⟨bounds, strict, same, slen⟩ := sweepFrom_correct pos sorted
    refine ⟨fun o ho ↦ (bounds o ho).2, strict, ?_, ?_⟩
    · ext x
      exact same x
    · simp only [sweepRuns, List.length_cons] at slen len ⊢
      omega

public theorem unionRuns_canonical {as bs : List (ℕ × ℕ)} (ha : CanonicalRuns as)
    (hb : CanonicalRuns bs) :
    CanonicalRuns (unionRuns as bs) ∧ runSet (unionRuns as bs) = runSet as ∪ runSet bs ∧
      (unionRuns as bs).length ≤ as.length + bs.length := by
  have sorted {l : List (ℕ × ℕ)} (h : CanonicalRuns l) : l.Pairwise (fun a b ↦ a.1 ≤ b.1) :=
    h.2.imp_of_mem fun ha _ lt ↦ ((h.1 _ ha).trans lt).le
  obtain ⟨pos, strict, cover, len⟩ := unionRuns_correct ha.1 hb.1 (sorted ha) (sorted hb)
  exact ⟨⟨pos, strict⟩, cover, len⟩

public theorem unionRuns_cumulativeRow {V : Type*} (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    {t : ℕ} (positive : 0 < t) (s : V) (region : Set V) (rank : V → ℕ)
    {as bs : List (ℕ × ℕ)} (ca : CanonicalRuns as) (cb : CanonicalRuns bs)
    (ha : roundBallRow G kind r (.cumulative (t - 1)) s ∩ region = rank ⁻¹' runSet as)
    (hb : roundBallRow G kind r (.typed t) s ∩ region = rank ⁻¹' runSet bs) :
    roundBallRow G kind r (.cumulative t) s ∩ region = rank ⁻¹' runSet (unionRuns as bs) := by
  rw [cumulativeUnion_row G kind r positive s region, ha, hb,
    (unionRuns_canonical ca cb).2.1, Set.preimage_union]

public theorem unionRuns_pieceCumulative {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (prev : V → Set V) (t : ℕ) (s : V) (rank : V → ℕ) {as bs : List (ℕ × ℕ)}
    (ca : CanonicalRuns as) (cb : CanonicalRuns bs)
    (ha : pieceCumulative G kind prev t s = rank ⁻¹' runSet as)
    (hb : pieceTyped G kind prev (t + 1) s = rank ⁻¹' runSet bs) :
    pieceCumulative G kind prev (t + 1) s = rank ⁻¹' runSet (unionRuns as bs) := by
  rw [show pieceCumulative G kind prev (t + 1) s =
      pieceCumulative G kind prev t s ∪ pieceTyped G kind prev (t + 1) s from rfl, ha, hb,
    (unionRuns_canonical ca cb).2.1, Set.preimage_union]

public theorem runPairWords_append_iff {w p : ℕ} {l₁ l₂ : List (ℕ × ℕ)} {mem : Mem w} :
    RunPairWords mem p (l₁ ++ l₂) ↔
      RunPairWords mem p l₁ ∧ RunPairWords mem (p + 3 * l₁.length) l₂ := by
  induction l₁ generalizing p with
  | nil => simp [RunPairWords]
  | cons r rs ih =>
    obtain ⟨lo, hi⟩ := r
    simp only [List.cons_append, RunPairWords, ih, List.length_cons,
      show p + 3 + 3 * rs.length = p + 3 * (rs.length + 1) by ring]
    tauto

public theorem runPairWords_of_same {w p : ℕ} {l : List (ℕ × ℕ)} {m m' : Mem w}
    (h : RunPairWords m p l) (s : Same p (p + 3 * l.length) m m')
    (fit : p + 3 * l.length ≤ 2 ^ w) : RunPairWords m' p l := by
  induction l generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨lo, hi⟩ := r
    obtain ⟨loF, hiF, c0, c1, tail⟩ := h
    simp only [List.length_cons] at s fit
    refine ⟨loF, hiF, ?_, ?_, ih tail (s.mono (by omega) (by omega)) (by omega)⟩
    · rw [s.read (by omega) (by omega) (by omega)]; exact c0
    · rw [s.read (by omega) (by omega) (by omega)]; exact c1

public theorem word_of_eq {w X A B : ℕ} {m : Mem w}
    (h : m (BitVec.ofNat w X) = some (.word (BitVec.ofNat w A))) (e : A = B) :
    m (BitVec.ofNat w X) = some (.word (BitVec.ofNat w B)) := e ▸ h

macro "keeps_chain" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))
macro "same_chain" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

@[expose] public def ltCell (dst aSlot bSlot : ℕ) : Stmt :=
  .seq (loadRankArcControl 0 7 aSlot)
    (.seq (loadRankArcControl 1 7 bSlot)
      (.seq (.prim (.wordBinary .lt 0 0 1)) (storeRankArcControl 0 7 dst)))

public theorem ltCell_exec {w dst aSlot bSlot a b : ℕ} {σ : Store w} {tape : BitTape}
    {cursor : ℕ} (aFits : aSlot < 2 ^ w) (bFits : bSlot < 2 ^ w) (dstFits : dst < 2 ^ w)
    (aLt : a < 2 ^ w) (bLt : b < 2 ^ w)
    (aCell : σ.memory (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : σ.memory (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) :
    ∃ out : Store w, Exec tape (ltCell dst aSlot bSlot) σ cursor 7 (.normal out cursor) ∧
      out.memory = cellUpdate σ.memory dst (.word (if a < b then 1 else 0)) := by
  obtain ⟨s1, e1, r0, m1, _⟩ := loadRankArcControl_exec (σ := σ) (slot := aSlot) (tape := tape)
    (cursor := cursor) 0 7 aFits aCell
  obtain ⟨s2, e2, r1, m2, f2⟩ := loadRankArcControl_exec (σ := s1) (slot := bSlot) (tape := tape)
    (cursor := cursor) 1 7 bFits (by rw [m1]; exact bCell)
  let s3 := s2.writeWord 0 (if a < b then 1 else 0)
  have e3 : Exec tape (.prim (.wordBinary .lt 0 0 1)) s2 cursor 1 (.normal s3 cursor) :=
    Exec.wordBinary .lt 0 0 1 (a := BitVec.ofNat w a) (b := BitVec.ofNat w b)
      (by rw [f2 0 (by decide) (by decide)]; exact r0) r1
      (by simp [evalWordBinary, comparisonWord, BitVec.ult_eq_decide, Nat.mod_eq_of_lt aLt,
        Nat.mod_eq_of_lt bLt])
  obtain ⟨s4, e4, m4, _⟩ := storeRankArcControl_exec (σ := s3) (slot := dst) (tape := tape)
    (cursor := cursor) (value := if a < b then 1 else 0) 0 7 (by decide) dstFits (by simp [s3])
  refine ⟨s4, Exec.seqNormal e1 (Exec.seqNormal e2 (Exec.seqNormal e3 e4)), ?_⟩
  rw [m4]
  funext i
  simp [cellUpdate, s3, m2, m1]

section adapters
variable {w : ℕ} {m : Mem w}

public theorem ltCell_spec {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b)))
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (aLt : a < 2 ^ w := by omega)
    (bLt : b < 2 ^ w := by omega) :
    MemSpec (ltCell dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (if a < b then 1 else 0)))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact ltCell_exec aFits bFits dstFits aLt bLt aCell bCell

public theorem ltCell_spec_lt {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) (h : a < b)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (aLt : a < 2 ^ w := by omega)
    (bLt : b < 2 ^ w := by omega) :
    MemSpec (ltCell dst aSlot bSlot) m (Writes 7 (cellUpdate m dst (.word 1))) := by
  simpa only [h, ↓reduceIte] using ltCell_spec aCell bCell aFits bFits dstFits aLt bLt

public theorem ltCell_spec_ge {dst aSlot bSlot a b : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) (h : ¬ a < b)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (aLt : a < 2 ^ w := by omega)
    (bLt : b < 2 ^ w := by omega) :
    MemSpec (ltCell dst aSlot bSlot) m (Writes 7 (cellUpdate m dst (.word 0))) := by
  simpa only [h, ↓reduceIte] using ltCell_spec aCell bCell aFits bFits dstFits aLt bLt

public theorem iteCell_zero_writes {slot k : ℕ} {x y : Stmt} {m' : Mem w}
    (cell : m (BitVec.ofNat w slot) = some (.word 0)) (hx : MemSpec x m (Writes k m'))
    (fits : slot < 2 ^ w := by omega) : MemSpec (iteCell slot x y) m (Writes (k + 4) m') :=
  MemSpec.iteCell_zero cell (hx.mono fun _ _ h ↦ ⟨by rw [h.1], h.2⟩) fits

public theorem iteCell_nonzero_writes {slot k : ℕ} {x y : Stmt} {m' : Mem w} {v : BitVec w}
    (cell : m (BitVec.ofNat w slot) = some (.word v)) (nonzero : v ≠ 0)
    (hy : MemSpec y m (Writes k m')) (fits : slot < 2 ^ w := by omega) :
    MemSpec (iteCell slot x y) m (Writes (k + 3) m') :=
  MemSpec.iteCell_nonzero cell nonzero (hy.mono fun _ _ h ↦ ⟨by rw [h.1], h.2⟩) fits

end adapters

@[expose] public def takeRun (C ptr cnt : ℕ) : Stmt :=
  .seq (derefWordCell ptr 0 (C + 9))
  (.seq (derefWordCell ptr 1 (C + 10))
  (.seq (addConstCell ptr ptr 3) (subConstCell cnt cnt 1)))

@[expose] public def selectRun (C : ℕ) : Stmt :=
  iteCell (C + 1) (takeRun C (C + 4) (C + 3))
    (iteCell (C + 3) (takeRun C (C + 2) (C + 1))
      (.seq (derefWordCell (C + 2) 0 (C + 11))
      (.seq (derefWordCell (C + 4) 0 (C + 12))
      (.seq (ltCell (C + 13) (C + 12) (C + 11))
        (iteCell (C + 13) (takeRun C (C + 2) (C + 1)) (takeRun C (C + 4) (C + 3)))))))

@[expose] public def appendRun (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 9) (C + 5) 0)
  (.seq (storeWordDeref (C + 10) (C + 5) 1)
  (.seq (addConstCell (C + 7) (C + 5) 1)
  (.seq (addConstCell (C + 5) (C + 5) 3)
  (.seq (copyWordCell (C + 10) (C + 8)) (addConstCell (C + 6) (C + 6) 1)))))

@[expose] public def extendRun (C : ℕ) : Stmt :=
  .seq (ltCell (C + 13) (C + 8) (C + 10))
  (.seq (iteCell (C + 13) (copyWordCell (C + 8) (C + 8)) (copyWordCell (C + 10) (C + 8)))
    (storeWordDeref (C + 8) (C + 7) 0))

@[expose] public def absorbStmt (C : ℕ) : Stmt :=
  iteCell (C + 6) (appendRun C)
    (.seq (ltCell (C + 13) (C + 8) (C + 9)) (iteCell (C + 13) (extendRun C) (appendRun C)))

@[expose] public def unionStep (C : ℕ) : Stmt :=
  .seq (selectRun C) (.seq (absorbStmt C) (subConstCell C C 1))

@[expose] public def unionRunsProgram (C : ℕ) : Stmt :=
  .seq (bumpCell C (C + 1) (C + 3) 1)
  (.seq (subCells (C + 6) (C + 1) (C + 1)) (BaselineAudit.whileCell C (unionStep C)))

public theorem takeRun_spec {w C ptr cnt q c lo hi : ℕ} {m : Mem w}
    (ptrLow : ptr < C + 9) (cntLow : cnt < C + 9) (ptrNe : ptr ≠ cnt) (qHigh : C + 11 ≤ q)
    (qFit : q + 1 < 2 ^ w)
    (ptrCell : m (BitVec.ofNat w ptr) = some (.word (BitVec.ofNat w q)))
    (cntCell : m (BitVec.ofNat w cnt) = some (.word (BitVec.ofNat w (c + 1))))
    (loCell : m (BitVec.ofNat w q) = some (.word (BitVec.ofNat w lo)))
    (hiCell : m (BitVec.ofNat w (q + 1)) = some (.word (BitVec.ofNat w hi))) :
    MemSpec (takeRun C ptr cnt) m (Writes 26
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate m (C + 9) (.word (BitVec.ofNat w lo)))
        (C + 10) (.word (BitVec.ofNat w hi))) ptr (.word (BitVec.ofNat w (q + 3))))
        cnt (.word (BitVec.ofNat w c)))) := by
  unfold takeRun
  mstep derefWordCell_spec (p := q) (v := BitVec.ofNat w lo) ptrCell (by simpa using loCell)
  mstep derefWordCell_spec (p := q) (v := BitVec.ofNat w hi) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := q) (by cell_read)
  mlast subConstCell_spec (a := c + 1) (by cell_read)
  exact ⟨rfl, by simp only [Nat.add_sub_cancel]⟩

public theorem appendRun_spec {w C s len x y : ℕ} {m : Mem w}
    (sHigh : C + 14 ≤ s) (sFit : s + 3 < 2 ^ w)
    (xCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w x)))
    (yCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w y)))
    (sCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w s)))
    (lenCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w len))) :
    MemSpec (appendRun C) m (Writes 36
      (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate m
        s (.word (BitVec.ofNat w x))) (s + 1) (.word (BitVec.ofNat w y)))
        (C + 7) (.word (BitVec.ofNat w (s + 1)))) (C + 5) (.word (BitVec.ofNat w (s + 3))))
        (C + 8) (.word (BitVec.ofNat w y))) (C + 6) (.word (BitVec.ofNat w (len + 1))))) := by
  unfold appendRun
  mstep storeWordDeref_spec (p := s) xCell sCell
  mstep storeWordDeref_spec (p := s) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := s) (by cell_read)
  mstep addConstCell_spec (a := s) (by cell_read)
  mstep copyWordCell_spec (v := BitVec.ofNat w y) (by cell_read)
  mlast addConstCell_spec (a := len) (by cell_read)
  exact ⟨rfl, rfl⟩

public theorem extendRun_spec {w C h y q : ℕ} {m : Mem w}
    (qHigh : C + 14 ≤ q) (qFit : q < 2 ^ w) (hFit : h < 2 ^ w) (yFit : y < 2 ^ w)
    (hCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w h)))
    (yCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w y)))
    (qCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w q))) :
    MemSpec (extendRun C) m (fun k m' ↦ k ≤ 22 ∧ ∃ v : BitVec w, m' =
      cellUpdate (cellUpdate (cellUpdate m (C + 13) (.word v))
        (C + 8) (.word (BitVec.ofNat w (max h y)))) q (.word (BitVec.ofNat w (max h y)))) := by
  unfold extendRun
  by_cases hy : h < y
  · mstep ltCell_spec_lt hCell yCell hy
    mstep iteCell_nonzero_writes (v := 1) (by cell_read) (one_ne_zero_word (by omega))
      (copyWordCell_spec (v := BitVec.ofNat w y) (by cell_read))
    mlast storeWordDeref_spec (p := q) (v := BitVec.ofNat w y) (by cell_read) (by cell_read)
    refine ⟨by omega, 1, ?_⟩
    simp only [max_eq_right hy.le, Nat.add_zero]
  · mstep ltCell_spec_ge hCell yCell hy
    mstep iteCell_zero_writes (by cell_read)
      (copyWordCell_spec (v := BitVec.ofNat w h) (by cell_read))
    mlast storeWordDeref_spec (p := q) (v := BitVec.ofNat w h) (by cell_read) (by cell_read)
    refine ⟨by omega, 0, ?_⟩
    simp only [max_eq_left (not_lt.mp hy), Nat.add_zero]

public theorem selectRun_spec {w C p qa qb : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (layA : C + 14 ≤ qa) (layB : C + 14 ≤ qb) (fitA : qa + 3 * as.length < 2 ^ w)
    (fitB : qb + 3 * bs.length < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w qa)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w qb)))
    (wa : RunPairWords m qa as) (wb : RunPairWords m qb bs) (ne : as.length + bs.length ≠ 0) :
    MemSpec (selectRun C) m (fun k m' ↦ k ≤ 57 ∧ ∃ r as' bs',
      mergeRuns as bs = r :: mergeRuns as' bs' ∧ r.1 < 2 ^ w ∧ r.2 < 2 ^ w ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w r.1)) ∧
      m' (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w r.2)) ∧
      ((as = r :: as' ∧ bs' = bs ∧
          m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as'.length)) ∧
          m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (qa + 3))) ∧
          m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)) ∧
          m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w qb))) ∨
        (bs = r :: bs' ∧ as' = as ∧
          m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)) ∧
          m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w qa)) ∧
          m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs'.length)) ∧
          m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (qb + 3))))) ∧
      Keeps (C + 14) p p m m' ∧ Same 0 (C + 1) m m' ∧ Same (C + 5) (C + 9) m m') := by
  unfold selectRun
  cases as with
  | nil =>
    cases bs with
    | nil => simp at ne
    | cons rb bs' =>
      obtain ⟨lo, hi⟩ := rb
      obtain ⟨loF, hiF, c0, c1, -⟩ := wb
      simp only [List.length_cons] at fitB cB
      refine MemSpec.iteCell_zero cA ?_
      mlast takeRun_spec (q := qb) (c := bs'.length) (by omega) (by omega) (by omega) (by omega)
        (by omega) pB cB c0 c1
      refine ⟨by omega, (lo, hi), [], bs', by simp [mergeRuns], loF, hiF, by cell_read,
        by cell_read, Or.inr ⟨rfl, rfl, by cell_read, by cell_read, by cell_read, by cell_read⟩,
        by keeps_chain, by same_chain, by same_chain⟩
  | cons ra as' =>
    obtain ⟨la, ha⟩ := ra
    obtain ⟨laF, haF, a0, a1, -⟩ := wa
    simp only [List.length_cons] at fitA cA
    refine MemSpec.iteCell_nonzero cA (ofNat_word_ne_zero (by omega) (by omega)) ?_
    cases bs with
    | nil =>
      refine MemSpec.iteCell_zero cB ?_
      mlast takeRun_spec (q := qa) (c := as'.length) (by omega) (by omega) (by omega) (by omega)
        (by omega) pA cA a0 a1
      refine ⟨by omega, (la, ha), as', [], by simp [mergeRuns], laF, haF, by cell_read,
        by cell_read, Or.inl ⟨rfl, rfl, by cell_read, by cell_read, by cell_read, by cell_read⟩,
        by keeps_chain, by same_chain, by same_chain⟩
    | cons rb bs' =>
      obtain ⟨lb, hb⟩ := rb
      obtain ⟨lbF, hbF, b0, b1, -⟩ := wb
      simp only [List.length_cons] at fitB cB
      refine MemSpec.iteCell_nonzero cB (ofNat_word_ne_zero (by omega) (by omega)) ?_
      mstep derefWordCell_spec (p := qa) (v := BitVec.ofNat w la) pA (by cell_read)
      mstep derefWordCell_spec (p := qb) (v := BitVec.ofNat w lb) (by cell_read) (by cell_read)
      by_cases hlt : lb < la
      · mstep ltCell_spec_lt (a := lb) (b := la) (by cell_read) (by cell_read) hlt
        refine MemSpec.iteCell_nonzero (v := 1) (by cell_read) (one_ne_zero_word (by omega)) ?_
        mlast takeRun_spec (q := qb) (c := bs'.length) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
        refine ⟨by omega, (lb, hb), (la, ha) :: as', bs', ?_, lbF, hbF, by cell_read,
          by cell_read, Or.inr ⟨rfl, rfl, by cell_read, by cell_read, by cell_read, by cell_read⟩,
          by keeps_chain, by same_chain, by same_chain⟩
        simp [mergeRuns, startLe, not_le.mpr hlt]
      · mstep ltCell_spec_ge (a := lb) (b := la) (by cell_read) (by cell_read) hlt
        refine MemSpec.iteCell_zero (by cell_read) ?_
        mlast takeRun_spec (q := qa) (c := as'.length) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
        refine ⟨by omega, (la, ha), as', (lb, hb) :: bs', ?_, laF, haF, by cell_read,
          by cell_read, Or.inl ⟨rfl, rfl, by cell_read, by cell_read, by cell_read, by cell_read⟩,
          by keeps_chain, by same_chain, by same_chain⟩
        simp [mergeRuns, startLe, not_lt.mp hlt]

@[expose] public def OutState {w : ℕ} (C p : ℕ) (m : Mem w) (done : List (ℕ × ℕ))
    (pend : Option (ℕ × ℕ)) : Prop :=
  m (BitVec.ofNat w (C + 5)) =
      some (.word (BitVec.ofNat w (p + 3 * (done ++ pend.toList).length))) ∧
    m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (done ++ pend.toList).length)) ∧
    RunPairWords m p (done ++ pend.toList) ∧ (pend = none → done = []) ∧
    ∀ cur, pend = some cur →
      m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (p + 3 * done.length + 1))) ∧
      m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w cur.2))

public theorem OutState.frame {w C p : ℕ} {m m' : Mem w} {done : List (ℕ × ℕ)}
    {pend : Option (ℕ × ℕ)} (h : OutState C p m done pend) (ctrl : Same (C + 5) (C + 9) m m')
    (win : Same p (p + 3 * (done ++ pend.toList).length) m m')
    (fit : p + 3 * (done ++ pend.toList).length ≤ 2 ^ w) (cfit : C + 9 ≤ 2 ^ w) :
    OutState C p m' done pend := by
  obtain ⟨sC, lC, words, nd, pc⟩ := h
  refine ⟨?_, ?_, runPairWords_of_same words win fit, nd, fun cur hc ↦ ?_⟩
  · rw [ctrl.read (by omega) (by omega) (by omega)]; exact sC
  · rw [ctrl.read (by omega) (by omega) (by omega)]; exact lC
  · obtain ⟨q, hh⟩ := pc cur hc
    exact ⟨by rw [ctrl.read (by omega) (by omega) (by omega)]; exact q,
      by rw [ctrl.read (by omega) (by omega) (by omega)]; exact hh⟩

public theorem absorbStmt_spec {w C p N x y : ℕ} {done : List (ℕ × ℕ)}
    {pend : Option (ℕ × ℕ)} {m : Mem w} (ctrl : C + 14 ≤ p) (fits : p + 3 * N < 2 ^ w)
    (room : (done ++ pend.toList).length < N) (out : OutState C p m done pend)
    (xFit : x < 2 ^ w) (yFit : y < 2 ^ w)
    (xCell : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w x)))
    (yCell : m (BitVec.ofNat w (C + 10)) = some (.word (BitVec.ofNat w y))) :
    MemSpec (absorbStmt C) m (fun k m' ↦ k ≤ 49 ∧
      OutState C p m' (absorbRun done pend (x, y)).1 (absorbRun done pend (x, y)).2 ∧
      Keeps (C + 14) p (p + 3 * N) m m' ∧ Same 0 (C + 5) m m') := by
  obtain ⟨sCell, lenCell, words, noneDone, pendCells⟩ := out
  unfold absorbStmt
  cases pend with
  | none =>
    obtain rfl := noneDone rfl
    simp only [List.nil_append, Option.toList_none, List.length_nil, mul_zero, add_zero]
      at sCell lenCell room
    refine MemSpec.iteCell_zero lenCell ?_
    mlast appendRun_spec (s := p) (len := 0) (by omega) (by omega) xCell yCell sCell lenCell
    refine ⟨by omega, ⟨?_, ?_, ?_, by simp [absorbRun], ?_⟩, by keeps_chain, by same_chain⟩
    · simp only [absorbRun, List.nil_append, Option.toList_some, List.length_singleton]
      exact word_of_eq (by cell_read) (by omega)
    · simp only [absorbRun, List.nil_append, Option.toList_some, List.length_singleton]
      exact word_of_eq (by cell_read) (by omega)
    · simp only [absorbRun, List.nil_append, Option.toList_some]
      exact ⟨xFit, yFit, by cell_read, by cell_read, trivial⟩
    · simp only [absorbRun, Option.some.injEq]
      rintro cur rfl
      exact ⟨word_of_eq (by cell_read) (by simp), by cell_read⟩
  | some cur =>
    obtain ⟨c1, c2⟩ := cur
    obtain ⟨qCell, hCell⟩ := pendCells (c1, c2) rfl
    simp only [Option.toList_some, List.length_append, List.length_singleton]
      at sCell lenCell room words
    obtain ⟨wDone, cF1, cF2, cS, cT, -⟩ := runPairWords_append_iff.mp words
    refine MemSpec.iteCell_nonzero lenCell (ofNat_word_ne_zero (by omega) (by omega)) ?_
    by_cases gap : c2 < x
    · mstep ltCell_spec_lt (a := c2) (b := x) hCell xCell gap
      refine MemSpec.iteCell_nonzero (v := 1) (by cell_read) (one_ne_zero_word (by omega)) ?_
      mlast appendRun_spec (s := p + 3 * (done.length + 1)) (len := done.length + 1) (by omega)
        (by omega) (by cell_read) (by cell_read) (by cell_read) (by cell_read)
      have ab : absorbRun done (some (c1, c2)) (x, y) = (done ++ [(c1, c2)], some (x, y)) := by
        simp [absorbRun, not_le.mpr gap]
      rw [ab]
      refine ⟨by omega, ⟨?_, ?_, ?_, by simp, ?_⟩, by keeps_chain, by same_chain⟩
      · simp only [Option.toList_some, List.length_append, List.length_singleton]
        exact word_of_eq (by cell_read) (by omega)
      · simp only [Option.toList_some, List.length_append, List.length_singleton]
        exact word_of_eq (by cell_read) (by omega)
      · simp only [Option.toList_some]
        refine runPairWords_append_iff.mpr ⟨runPairWords_of_same words ?_ ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]
          same_chain
        · simp only [List.length_append, List.length_singleton]
          omega
        · simp only [List.length_append, List.length_singleton]
          exact ⟨xFit, yFit, by cell_read, by cell_read, trivial⟩
      · simp only [Option.some.injEq]
        rintro cur rfl
        refine ⟨word_of_eq (by cell_read) ?_, by cell_read⟩
        simp only [List.length_append, List.length_singleton]
    · mstep ltCell_spec_ge (a := c2) (b := x) hCell xCell gap
      refine MemSpec.iteCell_zero (by cell_read) ?_
      refine MemSpec.mono (extendRun_spec (h := c2) (y := y) (q := p + 3 * done.length + 1)
        (by omega) (by omega) cF2 yFit (by cell_read) (by cell_read) (by cell_read)) ?_
      rintro k M ⟨hk, v, rfl⟩
      have ab : absorbRun done (some (c1, c2)) (x, y) = (done, some (c1, max c2 y)) := by
        simp [absorbRun, not_lt.mp gap]
      rw [ab]
      refine ⟨by omega, ⟨?_, ?_, ?_, by simp, ?_⟩, by keeps_chain, by same_chain⟩
      · simp only [Option.toList_some, List.length_append, List.length_singleton]
        cell_read
      · simp only [Option.toList_some, List.length_append, List.length_singleton]
        cell_read
      · simp only [Option.toList_some]
        exact runPairWords_append_iff.mpr ⟨runPairWords_of_same wDone (by same_chain)
          (by omega), cF1, max_lt cF2 yFit, by cell_read, by cell_read, trivial⟩
      · simp only [Option.some.injEq]
        rintro cur rfl
        exact ⟨by cell_read, by cell_read⟩

public structure UnionGhost where
  restA : List (ℕ × ℕ)
  restB : List (ℕ × ℕ)
  done : List (ℕ × ℕ)
  pend : Option (ℕ × ℕ)

@[expose] public def UnionInv {w : ℕ} (C a b p : ℕ) (as bs : List (ℕ × ℕ)) (m0 : Mem w)
    (g : UnionGhost) (m : Mem w) : Prop :=
  ∃ preA preB : List (ℕ × ℕ), as = preA ++ g.restA ∧ bs = preB ++ g.restB ∧
    m (BitVec.ofNat w C) =
      some (.word (BitVec.ofNat w (g.restA.length + g.restB.length))) ∧
    m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w g.restA.length)) ∧
    m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (a + 3 * preA.length))) ∧
    m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w g.restB.length)) ∧
    m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (b + 3 * preB.length))) ∧
    OutState C p m g.done g.pend ∧
    (g.done ++ g.pend.toList).length + g.restA.length + g.restB.length ≤
      as.length + bs.length ∧
    unionRuns as bs = g.done ++ sweepRuns g.pend (mergeRuns g.restA g.restB) ∧
    Keeps (C + 14) p (p + 3 * (as.length + bs.length)) m0 m ∧ Same 0 C m0 m

private theorem unionStep_spec {w C a b p : ℕ} {as bs : List (ℕ × ℕ)} {m0 : Mem w}
    (ctrlA : C + 14 ≤ a) (ctrlB : C + 14 ≤ b) (ctrlP : C + 14 ≤ p)
    (sepA : a + 3 * as.length ≤ p ∨ p + 3 * (as.length + bs.length) ≤ a)
    (sepB : b + 3 * bs.length ≤ p ∨ p + 3 * (as.length + bs.length) ≤ b)
    (fitA : a + 3 * as.length < 2 ^ w) (fitB : b + 3 * bs.length < 2 ^ w)
    (fits : p + 3 * (as.length + bs.length) < 2 ^ w)
    (wa : RunPairWords m0 a as) (wb : RunPairWords m0 b bs)
    (g : UnionGhost) (m : Mem w) (v : BitVec w) (inv : UnionInv C a b p as bs m0 g m)
    (hv : m (BitVec.ofNat w C) = some (.word v)) (hz : v ≠ 0) :
    MemSpec (unionStep C) m (fun k m' ↦ ∃ g', UnionInv C a b p as bs m0 g' m' ∧
      g'.restA.length + g'.restB.length < g.restA.length + g.restB.length ∧
      k + 4 + 120 * (g'.restA.length + g'.restB.length) ≤
        120 * (g.restA.length + g.restB.length)) := by
  obtain ⟨restA, restB, done, pend⟩ := g
  obtain ⟨preA, preB, hA, hB, tot, c1, p1, c3, p3, out, room, sem, keep, same0⟩ := inv
  dsimp only at tot c1 p1 c3 p3 out room sem ⊢
  have lenA := congrArg List.length hA
  have lenB := congrArg List.length hB
  simp only [List.length_append] at lenA lenB
  have ne : restA.length + restB.length ≠ 0 := by
    intro h0
    rw [h0] at tot
    exact hz (Value.word.inj (Option.some.inj (hv.symm.trans tot)))
  have wa1 : RunPairWords m (a + 3 * preA.length) restA := by
    have h0 := (runPairWords_append_iff.mp (hA ▸ wa)).2
    exact runPairWords_of_same h0 (keep.same (by omega) (by omega)) (by omega)
  have wb1 : RunPairWords m (b + 3 * preB.length) restB := by
    have h0 := (runPairWords_append_iff.mp (hB ▸ wb)).2
    exact runPairWords_of_same h0 (keep.same (by omega) (by omega)) (by omega)
  unfold unionStep
  refine MemSpec.bind (selectRun_spec (p := p) (by omega) (by omega) (by omega) (by omega)
    c1 p1 c3 p3 wa1 wb1 ne) ?_
  rintro k1 m1 ⟨hk1, r, as', bs', hmerge, rF1, rF2, xC, yC, hcase, f1, s1, s2⟩
  have out1 : OutState C p m1 done pend :=
    out.frame s2 (f1.same (by omega) (Or.inr le_rfl)) (by omega) (by omega)
  refine MemSpec.bind (absorbStmt_spec (N := as.length + bs.length) ctrlP fits (by omega) out1
    rF1 rF2 xC yC) ?_
  rintro k2 m2 ⟨hk2, out2, f2, s3⟩
  simp only [Prod.mk.eta] at out2
  mlast subConstCell_spec (a := restA.length + restB.length) (k := 1)
    (by cell_read [s3.read, s1.read])
  have ab := absorbRun_sweep done pend r (mergeRuns as' bs')
  have lenAb := absorbRun_length done pend r
  have keep2 : Keeps (C + 14) p (p + 3 * (as.length + bs.length)) m0 m2 :=
    keep.trans ((f1.mono le_rfl le_rfl (by omega)).trans f2)
  have same2 : Same 0 C m0 m2 :=
    same0.trans ((s1.mono le_rfl (by omega)).trans (s3.mono le_rfl (by omega)))
  have ctrl2 : Same (C + 5) (C + 9) m2
      (cellUpdate m2 C (.word (BitVec.ofNat w (restA.length + restB.length - 1)))) :=
    (Same.refl _ _ _).update (by omega) (by omega)
  have win2 : Same p (p + 3 * ((absorbRun done pend r).1 ++ (absorbRun done pend r).2.toList).length)
      m2 (cellUpdate m2 C (.word (BitVec.ofNat w (restA.length + restB.length - 1)))) :=
    (Same.refl _ _ _).update (by omega) (by omega)
  rcases hcase with ⟨hA', hB', c1', p1', c3', p3'⟩ | ⟨hB', hA', c1', p1', c3', p3'⟩
  · subst restA
    subst bs'
    have lc : (r :: as').length = as'.length + 1 := rfl
    have lp : (preA ++ [r]).length = preA.length + 1 := by simp
    refine ⟨⟨as', restB, (absorbRun done pend r).1, (absorbRun done pend r).2⟩, ?_, ?_, ?_⟩
    · refine ⟨preA ++ [r], preB, by simp [hA], hB, ?_⟩
      dsimp only
      refine ⟨word_of_eq (by cell_read) (by omega), by cell_read [s3.read],
        word_of_eq (by cell_read [s3.read]) (by omega), by cell_read [s3.read],
        by cell_read [s3.read], out2.frame ctrl2 win2 (by omega) (by omega), by omega,
        by rw [sem, hmerge, ab], keep2.update (by omega) (by omega),
        same2.update (by omega) (by omega)⟩
    · dsimp only
      omega
    · dsimp only
      omega
  · subst restB
    subst as'
    have lc : (r :: bs').length = bs'.length + 1 := rfl
    have lp : (preB ++ [r]).length = preB.length + 1 := by simp
    refine ⟨⟨restA, bs', (absorbRun done pend r).1, (absorbRun done pend r).2⟩, ?_, ?_, ?_⟩
    · refine ⟨preA, preB ++ [r], hA, by simp [hB], ?_⟩
      dsimp only
      refine ⟨word_of_eq (by cell_read) (by omega), by cell_read [s3.read],
        by cell_read [s3.read], by cell_read [s3.read],
        word_of_eq (by cell_read [s3.read]) (by omega), out2.frame ctrl2 win2 (by omega) (by omega),
        by omega, by rw [sem, hmerge, ab], keep2.update (by omega) (by omega),
        same2.update (by omega) (by omega)⟩
    · dsimp only
      omega
    · dsimp only
      omega

private theorem unionRunsProgram_core {w C a b p : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (ctrlA : C + 14 ≤ a) (ctrlB : C + 14 ≤ b) (ctrlP : C + 14 ≤ p)
    (sepA : a + 3 * as.length ≤ p ∨ p + 3 * (as.length + bs.length) ≤ a)
    (sepB : b + 3 * bs.length ≤ p ∨ p + 3 * (as.length + bs.length) ≤ b)
    (fitA : a + 3 * as.length < 2 ^ w) (fitB : b + 3 * bs.length < 2 ^ w)
    (fits : p + 3 * (as.length + bs.length) < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w a)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (pO : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)))
    (wa : RunPairWords m a as) (wb : RunPairWords m b bs) :
    MemSpec (unionRunsProgram C) m fun k m' ↦
      RunPairWords m' p (unionRuns as bs) ∧
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (p + 3 * (unionRuns as bs).length))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (unionRuns as bs).length)) ∧
      RunPairWords m' a as ∧ RunPairWords m' b bs ∧
      Keeps (C + 14) p (p + 3 * (as.length + bs.length)) m m' ∧ Same 0 C m m' ∧
      k ≤ 120 * (as.length + bs.length) + 18 := by
  unfold unionRunsProgram
  mstep bumpCell_spec (mult := 1) cA cB
  mstep subCells_spec (a := as.length) (b := as.length) (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.whileCell (G := UnionGhost) (UnionInv C a b p as bs m)
    (fun g ↦ g.restA.length + g.restB.length) (fun g ↦ 120 * (g.restA.length + g.restB.length))
    (by omega) ?_ ?_ (g := ⟨as, bs, [], none⟩) ?_) ?_
  · rintro g m' ⟨-, -, -, -, tot, -⟩
    exact ⟨_, tot⟩
  · intro g m' v inv hv hz
    exact unionStep_spec ctrlA ctrlB ctrlP sepA sepB fitA fitB fits wa wb g m' v inv hv hz
  · refine ⟨[], [], by simp, by simp, ?_⟩
    dsimp only
    refine ⟨word_of_eq (by cell_read) (by omega), by cell_read,
      word_of_eq (by cell_read) (by simp), by cell_read, word_of_eq (by cell_read) (by simp),
      ⟨word_of_eq (by cell_read) (by simp), word_of_eq (by cell_read) (by simp),
        by simp [RunPairWords], fun _ ↦ rfl, fun _ h ↦ by cases h⟩,
      by simp, by simp [unionRuns], by keeps_chain, by same_chain⟩
  · rintro k m' ⟨⟨restA, restB, done, pend⟩, inv, zero, hk⟩
    obtain ⟨preA, preB, hA, hB, tot, -, -, -, -, out, -, sem, keep, same0⟩ := inv
    dsimp only at tot out sem hk
    have lenA := congrArg List.length hA
    have lenB := congrArg List.length hB
    simp only [List.length_append] at lenA lenB
    have empty : restA.length + restB.length = 0 := by
      by_contra pos
      rw [tot] at zero
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero pos) (by omega)
        (Value.word.inj (Option.some.inj zero))
    have ea : restA = [] := List.eq_nil_of_length_eq_zero (by omega)
    have eb : restB = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ea eb
    have res : unionRuns as bs = done ++ pend.toList := by
      rw [sem, show mergeRuns ([] : List (ℕ × ℕ)) [] = [] by simp [mergeRuns], sweepRuns_nil]
    obtain ⟨sC, lC, words, -, -⟩ := out
    rw [res]
    refine ⟨words, sC, lC, ?_, ?_, keep, same0, by omega⟩
    · exact runPairWords_of_same wa (keep.same (by omega) (by omega)) (by omega)
    · exact runPairWords_of_same wb (keep.same (by omega) (by omega)) (by omega)

public theorem unionRunsProgram_spec {w C a b p : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (ctrlA : C + 14 ≤ a) (ctrlB : C + 14 ≤ b)
    (aBelow : a + 3 * as.length ≤ p) (bBelow : b + 3 * bs.length ≤ p)
    (fits : p + 3 * (as.length + bs.length) < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w a)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (pO : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)))
    (wa : RunPairWords m a as) (wb : RunPairWords m b bs) :
    MemSpec (unionRunsProgram C) m fun k m' ↦
      RunPairWords m' p (unionRuns as bs) ∧
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (p + 3 * (unionRuns as bs).length))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (unionRuns as bs).length)) ∧
      RunPairWords m' a as ∧ RunPairWords m' b bs ∧
      Keeps (C + 14) p (p + 3 * (as.length + bs.length)) m m' ∧ Same 0 C m m' ∧
      k ≤ 120 * (as.length + bs.length) + 18 :=
  unionRunsProgram_core ctrlA ctrlB (by omega) (Or.inl aBelow) (Or.inl bBelow) (by omega)
    (by omega) fits cA pA cB pB pO wa wb

public theorem unionRunsProgram_spec_above {w C a b p : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (ctrlP : C + 14 ≤ p)
    (aAbove : p + 3 * (as.length + bs.length) ≤ a) (bAbove : p + 3 * (as.length + bs.length) ≤ b)
    (fitA : a + 3 * as.length < 2 ^ w) (fitB : b + 3 * bs.length < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w a)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (pO : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)))
    (wa : RunPairWords m a as) (wb : RunPairWords m b bs) :
    MemSpec (unionRunsProgram C) m fun k m' ↦
      RunPairWords m' p (unionRuns as bs) ∧
      m' (BitVec.ofNat w (C + 5)) =
        some (.word (BitVec.ofNat w (p + 3 * (unionRuns as bs).length))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (unionRuns as bs).length)) ∧
      RunPairWords m' a as ∧ RunPairWords m' b bs ∧
      Keeps (C + 14) p (p + 3 * (as.length + bs.length)) m m' ∧ Same 0 C m m' ∧
      k ≤ 120 * (as.length + bs.length) + 18 :=
  unionRunsProgram_core (by omega) (by omega) ctrlP (Or.inr aAbove) (Or.inr bAbove) fitA fitB
    (by omega) cA pA cB pB pO wa wb

public theorem unionRunsProgram_canonical {w C a b p : ℕ} {as bs : List (ℕ × ℕ)} {m : Mem w}
    (ctrlA : C + 14 ≤ a) (ctrlB : C + 14 ≤ b)
    (aBelow : a + 3 * as.length ≤ p) (bBelow : b + 3 * bs.length ≤ p)
    (fits : p + 3 * (as.length + bs.length) < 2 ^ w)
    (cA : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w as.length)))
    (pA : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w a)))
    (cB : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w bs.length)))
    (pB : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (pO : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w p)))
    (wa : RunPairWords m a as) (wb : RunPairWords m b bs)
    (ca : CanonicalRuns as) (cb : CanonicalRuns bs) :
    MemSpec (unionRunsProgram C) m fun k m' ↦ ∃ out : List (ℕ × ℕ), out = unionRuns as bs ∧
      RunPairWords m' p out ∧ CanonicalRuns out ∧ runSet out = runSet as ∪ runSet bs ∧
      out.length ≤ as.length + bs.length ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (p + 3 * out.length))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w out.length)) ∧
      RunPairWords m' a as ∧ RunPairWords m' b bs ∧
      Keeps (C + 14) p (p + 3 * (as.length + bs.length)) m m' ∧ Same 0 C m m' ∧
      k ≤ 120 * (as.length + bs.length) + 18 := by
  refine (unionRunsProgram_spec ctrlA ctrlB aBelow bBelow fits cA pA cB pB pO wa wb).mono ?_
  rintro k m' ⟨words, sC, lC, wa', wb', keep, same, hk⟩
  obtain ⟨can, cover, len⟩ := unionRuns_canonical ca cb
  exact ⟨_, rfl, words, can, cover, len, sC, lC, wa', wb', keep, same, hk⟩

public theorem unionRunsProgram_regions {n : ℕ} {A B O : Region74} {as bs : List (ℕ × ℕ)}
    {m : Mem (wordWidth 96 n)} (posA : 0 < A.index) (posB : 0 < B.index)
    (hA : A.index < O.index) (hB : B.index < O.index)
    (capO : 3 * (as.length + bs.length) < seg n)
    (cA : m (BitVec.ofNat _ (low74Control + 1)) = some (.word (BitVec.ofNat _ as.length)))
    (pA : m (BitVec.ofNat _ (low74Control + 2)) =
      some (.word (BitVec.ofNat _ (regionBase n A))))
    (cB : m (BitVec.ofNat _ (low74Control + 3)) = some (.word (BitVec.ofNat _ bs.length)))
    (pB : m (BitVec.ofNat _ (low74Control + 4)) =
      some (.word (BitVec.ofNat _ (regionBase n B))))
    (pO : m (BitVec.ofNat _ (low74Control + 5)) =
      some (.word (BitVec.ofNat _ (regionBase n O))))
    (wa : RunPairWords m (regionBase n A) as) (wb : RunPairWords m (regionBase n B) bs)
    (ca : CanonicalRuns as) (cb : CanonicalRuns bs) :
    MemSpec (unionRunsProgram low74Control) m fun k m' ↦ ∃ out : List (ℕ × ℕ),
      out = unionRuns as bs ∧
      RunPairWords m' (regionBase n O) out ∧ CanonicalRuns out ∧
      runSet out = runSet as ∪ runSet bs ∧ out.length ≤ as.length + bs.length ∧
      m' (BitVec.ofNat _ (low74Control + 5)) =
        some (.word (BitVec.ofNat _ (regionBase n O + 3 * out.length))) ∧
      m' (BitVec.ofNat _ (low74Control + 6)) = some (.word (BitVec.ofNat _ out.length)) ∧
      RunPairWords m' (regionBase n A) as ∧ RunPairWords m' (regionBase n B) bs ∧
      Keeps (low74Control + 14) (regionBase n O)
        (regionBase n O + 3 * (as.length + bs.length)) m m' ∧ Same 0 low74Control m m' ∧
      k ≤ 120 * (as.length + bs.length) + 18 := by
  have low := low_le_seg n
  have ctl : low74Control = 152 := rfl
  have sA : seg n ≤ regionBase n A := Nat.le_mul_of_pos_left (seg n) posA
  have sB : seg n ≤ regionBase n B := Nat.le_mul_of_pos_left (seg n) posB
  have oA := regionBase_le (n := n) hA
  have oB := regionBase_le (n := n) hB
  have fit := regionBase_add_lt (n := n) O capO
  exact unionRunsProgram_canonical (by omega) (by omega) (by omega) (by omega) fit cA pA cB pB pO
    wa wb ca cb

#print axioms sweepFrom_correct
#print axioms startLe_trans
#print axioms startLe_total
#print axioms unionStep_spec
#print axioms unionRunsProgram_core
#print axioms unionRunsProgram_spec
#print axioms unionRunsProgram_spec_above
#print axioms unionRunsProgram_canonical
#print axioms unionRunsProgram_regions

#print axioms selectRun_spec
#print axioms OutState.frame
#print axioms absorbStmt_spec

#print axioms runPairWords_append_iff
#print axioms runPairWords_of_same
#print axioms word_of_eq
#print axioms ltCell_exec
#print axioms ltCell_spec
#print axioms ltCell_spec_lt
#print axioms ltCell_spec_ge
#print axioms iteCell_zero_writes
#print axioms iteCell_nonzero_writes
#print axioms takeRun_spec
#print axioms appendRun_spec
#print axioms extendRun_spec

#print axioms absorbRun_sweep
#print axioms absorbRun_length
#print axioms sweepRuns_nil
#print axioms mergeRuns_sorted
#print axioms runSet_mergeRuns
#print axioms unionRuns_correct
#print axioms unionRuns_canonical
#print axioms unionRuns_cumulativeRow
#print axioms unionRuns_pieceCumulative

end BaselineAudit
