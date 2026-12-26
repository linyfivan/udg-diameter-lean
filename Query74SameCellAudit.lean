module

public import Query74RecordsDenseAudit
public import Query74RouteLogicAudit
public import Order74SortAudit

namespace BaselineAudit
open UDG.Ram

syntax "sc_read" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| sc_read) => `(tactic| ((try simp only [Holds]); cell_read))
  | `(tactic| sc_read [$ls,*]) => `(tactic| ((try simp only [Holds]); cell_read [$ls,*]))

section functional
variable {A : Type*} {start stop : A → ℕ} {xs : List A}

@[expose] public def recRuns74 (start stop : A → ℕ) (xs : List A) : List (ℕ × ℕ) :=
  xs.map fun r ↦ (start r, stop r)

@[expose] public def recRun74 (start stop : A → ℕ) (xs : List A) (j : ℕ) : ℕ × ℕ :=
  (recRuns74 start stop xs).getD j (0, 0)

@[expose] public def recKey74 (start stop : A → ℕ) (xs : List A) (j : ℕ) : ℕ :=
  (recRun74 start stop xs j).1

public theorem recRuns74_length : (recRuns74 start stop xs).length = xs.length := by
  simp [recRuns74]

public theorem recRun74_eq {j : ℕ} (h : j < xs.length) :
    recRun74 start stop xs j = (start xs[j], stop xs[j]) := by
  unfold recRun74
  rw [List.getD_eq_getElem _ _ (by simpa [recRuns74] using h)]
  simp [recRuns74]

public theorem recKey74_eq {j : ℕ} (h : j < xs.length) : recKey74 start stop xs j = start xs[j] := by
  unfold recKey74
  rw [recRun74_eq h]

public theorem recRuns74_range :
    (List.range xs.length).map (recRun74 start stop xs) = recRuns74 start stop xs := by
  apply List.ext_getElem (by simp [recRuns74])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h2

end functional

public theorem runSet_perm {as bs : List (ℕ × ℕ)} (p : as.Perm bs) : runSet as = runSet bs := by
  ext x
  simp only [runSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, p.mem_iff.mp hr, h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨r, p.mem_iff.mpr hr, h⟩

public theorem runSet_nil : runSet [] = ∅ := by
  ext x
  simp [runSet]

public theorem unionRuns_nil_right (as : List (ℕ × ℕ)) : unionRuns as [] = sweepRuns none as := by
  simp [unionRuns, mergeRuns]

public theorem sameCell74_sweep {as ys : List (ℕ × ℕ)} (perm : as.Perm ys)
    (pos : ∀ r ∈ as, r.1 < r.2) (sorted : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    CanonicalRuns (sweepRuns none as) ∧ runSet (sweepRuns none as) = runSet ys ∧
      (sweepRuns none as).length ≤ ys.length := by
  obtain ⟨p, s, c, l⟩ := unionRuns_correct (bs := []) pos (by simp) sorted List.Pairwise.nil
  rw [unionRuns_nil_right] at p s c l
  refine ⟨⟨p, s⟩, ?_, ?_⟩
  · rw [c, runSet_nil, Set.union_empty, runSet_perm perm]
  · rw [perm.length_eq] at l
    simpa using l

public theorem runsBefore_append_replicate (rows : List (List (ℕ × ℕ))) (out : List (ℕ × ℕ))
    (j : ℕ) :
    runsBefore (rows ++ List.replicate j out) (rows ++ List.replicate j out).length =
      runsBefore rows rows.length + j * out.length := by
  rw [runsBefore_length, runsBefore_length]
  simp [List.map_replicate, List.sum_replicate]

@[expose] public def sameCell74Setup (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 15) C)
  (.seq (order74OpCells .sub (C + 1) C C)
  (.seq (copyWordCell 231 (C + 2))
  (.seq (copyWordCell 231 (C + 3))
  (.seq (order74OpCells .add (C + 4) 194 194)
  (.seq (order74OpCells .add (C + 4) (C + 4) 194)
  (.seq (order74OpCells .add (C + 5) (C + 2) C)
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (order74OpCells .add (C + 6) (C + 5) C)
  (.seq (addConstCell (C + 6) (C + 6) 3)
  (.seq (order74OpCells .add (C + 7) (C + 6) C) (addConstCell (C + 7) (C + 7) 2)))))))))))

@[expose] public def sameCell74GatherBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 24) 0 (C + 26))
  (.seq (storeWordDeref (C + 26) (C + 25) 0)
  (.seq (addConstCell (C + 24) (C + 24) 4)
  (.seq (addConstCell (C + 25) (C + 25) 1) (subConstCell (C + 23) (C + 23) 1))))

@[expose] public def sameCell74Gather (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 15) (C + 23))
  (.seq (copyWordCell (C + 16) (C + 24))
  (.seq (copyWordCell (C + 2) (C + 25)) (whileCell (C + 23) (sameCell74GatherBody C))))

@[expose] public def sameCell74BuildBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 24) 0 (C + 27))
  (.seq (bumpCell (C + 28) (C + 16) (C + 27) 4)
  (.seq (derefWordCell (C + 28) 0 (C + 26))
  (.seq (storeWordDeref (C + 26) (C + 25) 0)
  (.seq (derefWordCell (C + 28) 1 (C + 26))
  (.seq (storeWordDeref (C + 26) (C + 25) 1)
  (.seq (addConstCell (C + 24) (C + 24) 1)
  (.seq (addConstCell (C + 25) (C + 25) 3) (subConstCell (C + 23) (C + 23) 1))))))))

@[expose] public def sameCell74Build (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 15) (C + 23))
  (.seq (copyWordCell (C + 7) (C + 24))
  (.seq (bumpCell (C + 25) (C + 7) (C + 15) 3) (whileCell (C + 23) (sameCell74BuildBody C))))

@[expose] public def sameCell74Sweep (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 25) (C + 22))
  (.seq (copyWordCell (C + 15) (C + 1))
  (.seq (bumpCell (C + 2) (C + 7) (C + 15) 3)
  (.seq (order74OpCells .sub (C + 3) C C)
  (.seq (copyWordCell (C + 2) (C + 4))
  (.seq (copyWordCell (C + 22) (C + 5))
  (.seq (unionRunsProgram C) (copyWordCell (C + 6) (C + 21))))))))

@[expose] public def query74SameCellUnion (C : ℕ) : Stmt :=
  .seq (sameCell74Setup C) (.seq (sameCell74Gather C)
    (.seq (order74SortProgram C) (.seq (sameCell74Build C) (sameCell74Sweep C))))

@[expose] public def sameCell74CopyBody (C : ℕ) : Stmt :=
  .seq (rowListAppend C) (subConstCell (C + 23) (C + 23) 1)

@[expose] public def query74SameCellCopy (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 17) (C + 4))
  (.seq (copyWordCell (C + 18) (C + 5))
  (.seq (copyWordCell (C + 19) (C + 6))
  (.seq (copyWordCell (C + 22) (C + 7))
  (.seq (copyWordCell (C + 21) (C + 8))
  (.seq (copyWordCell (C + 20) (C + 23))
  (.seq (whileCell (C + 23) (sameCell74CopyBody C)) (copyWordCell (C + 6) (C + 19))))))))

@[expose] public def query74SameCellProgram (C : ℕ) : Stmt :=
  .seq (query74SameCellUnion C) (query74SameCellCopy C)

private theorem sameCell74Setup_spec {w C N ℓ S : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ 192) (big : 256 < 2 ^ w)
    (c15 : Holds m (C + 15) N) (cl : Holds m 194 ℓ) (cs : Holds m 231 S) :
    MemSpec (sameCell74Setup C) m fun c m' ↦
      Holds m' C N ∧ Holds m' (C + 1) 0 ∧ Holds m' (C + 2) S ∧ Holds m' (C + 3) S ∧
      Holds m' (C + 4) (3 * ℓ) ∧ Holds m' (C + 5) (S + N + 1) ∧
      Holds m' (C + 6) (S + 2 * N + 4) ∧ Holds m' (C + 7) (S + 3 * N + 6) ∧
      Keeps (C + 8) 0 0 m m' ∧ Same 0 C m m' ∧ c ≤ 72 := by
  unfold sameCell74Setup
  mstep copyWordCell_spec c15
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mlast addConstCell_spec (by cell_read)
  refine ⟨by sc_read, by sc_read, by sc_read, by sc_read,
    by sc_read [show ℓ + ℓ + ℓ = 3 * ℓ by omega], by sc_read,
    by sc_read [show S + N + 1 + N + 3 = S + 2 * N + 4 by omega],
    by sc_read [show S + N + 1 + N + 3 + N + 2 = S + 3 * N + 6 by omega], ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

private theorem sameCell74GatherBody_spec {w C p q j x : ℕ} {m : Mem w}
    (lowQ : C + 32 ≤ q) (qp : q + 1 ≤ p) (fits : p + 4 < 2 ^ w)
    (c23 : Holds m (C + 23) (j + 1)) (c24 : Holds m (C + 24) p) (c25 : Holds m (C + 25) q)
    (rx : Holds m p x) :
    MemSpec (sameCell74GatherBody C) m fun c m' ↦
      Holds m' (C + 23) j ∧ Holds m' (C + 24) (p + 4) ∧ Holds m' (C + 25) (q + 1) ∧
      Holds m' q x ∧ Keeps (C + 32) q (q + 1) m m' ∧ Same 0 (C + 23) m m' ∧ c ≤ 32 := by
  unfold sameCell74GatherBody
  mstep derefWordCell_spec (off := 0) c24 (by simpa using rx)
  mstep storeWordDeref_spec (off := 0) (p := q) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := j + 1) (by cell_read)
  refine ⟨by sc_read [Nat.add_sub_cancel], by sc_read, by sc_read, by sc_read, ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

private theorem sameCell74Gather_spec {w C N S recBase : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {m : Mem w}
    (len : xs.length = N) (lowS : C + 32 ≤ S) (recAbove : S + N ≤ recBase)
    (fits : recBase + 4 * N < 2 ^ w)
    (c2 : Holds m (C + 2) S) (c15 : Holds m (C + 15) N) (c16 : Holds m (C + 16) recBase)
    (recs : CacheRecordWords m start stop center recBase xs) :
    MemSpec (sameCell74Gather C) m fun c m' ↦
      (∀ i (h : i < xs.length), Holds m' (S + i) (start xs[i])) ∧
      Keeps (C + 32) S (S + N) m m' ∧ Same 0 (C + 23) m m' ∧ c ≤ 36 * N + 15 := by
  have get := recs.get
  unfold sameCell74Gather
  mstep copyWordCell_spec c15
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 32)
    (fun j m' ↦ j ≤ N ∧ Holds m' (C + 23) j ∧ Holds m' (C + 24) (recBase + 4 * (N - j)) ∧
      Holds m' (C + 25) (S + (N - j)) ∧
      (∀ t (h : t < xs.length), t < N - j → Holds m' (S + t) (start xs[t])) ∧
      Keeps (C + 32) S (S + N) m m' ∧ Same 0 (C + 23) m m') (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro j m' ⟨hj, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hp, hq, done, keep, same⟩
    have hdN : N - (j + 1) < xs.length := by omega
    obtain ⟨g0, -, -, -⟩ := get _ hdN
    have rx : Holds m₁ (recBase + 4 * (N - (j + 1))) (start xs[N - (j + 1)]) := by
      rw [Holds, keep.read (by omega) (by omega) (Or.inr (by omega))]
      exact g0
    refine MemSpec.mono (sameCell74GatherBody_spec (by omega) (by omega) (by omega) hc hp hq rx) ?_
    rintro c m₂ ⟨d23, d24, d25, dx, keep2, same2, cost⟩
    refine ⟨⟨by omega, d23, ?_, ?_, ?_, keep.trans (keep2.mono le_rfl (by omega) (by omega)),
      same.trans same2⟩, cost⟩
    · rw [show recBase + 4 * (N - j) = recBase + 4 * (N - (j + 1)) + 4 by omega]
      exact d24
    · rw [show S + (N - j) = S + (N - (j + 1)) + 1 by omega]
      exact d25
    · intro t h ht
      by_cases e : t = N - (j + 1)
      · subst e
        exact dx
      · rw [Holds, keep2.read (by omega) (by omega) (by omega)]
        exact done t h (by omega)
  · refine ⟨le_rfl, by sc_read, by sc_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero],
      by sc_read [Nat.sub_self, Nat.add_zero], fun t _ ht ↦ by omega, ?_, ?_⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, -, done, keep, same⟩, cost⟩
    exact ⟨fun i h ↦ done i h (by omega), keep, same, by omega⟩

private theorem sameCell74BuildBody_spec {w C R p q d j x y : ℕ} {m : Mem w}
    (lowP : C + 32 ≤ p) (pq : p + 1 ≤ q) (qR : q + 3 ≤ R + 4 * j)
    (fits : R + 4 * j + 2 < 2 ^ w)
    (c16 : Holds m (C + 16) R) (c23 : Holds m (C + 23) (d + 1)) (c24 : Holds m (C + 24) p)
    (c25 : Holds m (C + 25) q) (rj : Holds m p j) (rx : Holds m (R + 4 * j) x)
    (ry : Holds m (R + 4 * j + 1) y) :
    MemSpec (sameCell74BuildBody C) m fun c m' ↦
      Holds m' (C + 23) d ∧ Holds m' (C + 24) (p + 1) ∧ Holds m' (C + 25) (q + 3) ∧
      Holds m' q x ∧ Holds m' (q + 1) y ∧ Keeps (C + 32) q (q + 2) m m' ∧
      Same 0 (C + 23) m m' ∧ c ≤ 64 := by
  unfold sameCell74BuildBody
  mstep derefWordCell_spec (off := 0) c24 (by simpa using rj)
  mstep bumpCell_spec (mult := 4) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := R + 4 * j) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := q) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (p := R + 4 * j) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := q) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := d + 1) (by cell_read)
  refine ⟨by sc_read [Nat.add_sub_cancel], by sc_read, by sc_read, by sc_read, by sc_read, ?_, ?_,
    by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

private theorem sameCell74Build_spec {w C N out R : ℕ} {f : ℕ → ℕ × ℕ} {ord : List ℕ}
    {m : Mem w}
    (ordLen : ord.length = N) (lowO : C + 32 ≤ out) (recAbove : out + 6 * N ≤ R)
    (fits : R + 4 * N < 2 ^ w)
    (c7 : Holds m (C + 7) out) (c15 : Holds m (C + 15) N) (c16 : Holds m (C + 16) R)
    (ordCells : ∀ r (h : r < ord.length), Holds m (out + r) ord[r])
    (ordLt : ∀ r (h : r < ord.length), ord[r] < N)
    (recCells : ∀ j, j < N → Holds m (R + 4 * j) (f j).1 ∧ Holds m (R + 4 * j + 1) (f j).2)
    (fLt : ∀ j, j < N → (f j).1 < 2 ^ w ∧ (f j).2 < 2 ^ w) :
    MemSpec (sameCell74Build C) m fun c m' ↦
      RunPairWords m' (out + 3 * N) (ord.map f) ∧ Holds m' (C + 25) (out + 6 * N) ∧
      Keeps (C + 32) (out + 3 * N) (out + 6 * N) m m' ∧ Same 0 (C + 23) m m' ∧
      c ≤ 68 * N + 21 := by
  unfold sameCell74Build
  mstep copyWordCell_spec c15
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 64)
    (fun i m' ↦ i ≤ N ∧ Holds m' (C + 23) i ∧ Holds m' (C + 24) (out + (N - i)) ∧
      Holds m' (C + 25) (out + 3 * N + 3 * (N - i)) ∧
      (∀ r (h : r < ord.length), r < N - i →
        Holds m' (out + 3 * N + 3 * r) (f ord[r]).1 ∧
        Holds m' (out + 3 * N + 3 * r + 1) (f ord[r]).2) ∧
      Keeps (C + 32) (out + 3 * N) (out + 6 * N) m m' ∧ Same 0 (C + 23) m m')
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, hq, done, keep, same⟩
    have hd : N - (i + 1) < ord.length := by omega
    have jN := ordLt _ hd
    obtain ⟨rx, ry⟩ := recCells _ jN
    have rd (a v : ℕ) (h : Holds m a v) (ha : C + 32 ≤ a)
        (hb : a < out + 3 * N ∨ out + 6 * N ≤ a) (fa : a < 2 ^ w) : Holds m₁ a v := by
      rw [Holds, keep.read fa ha hb]
      exact h
    have c16' : Holds m₁ (C + 16) R := by
      rw [Holds, same.read (by omega) (by omega) (by omega)]
      exact c16
    refine MemSpec.mono (sameCell74BuildBody_spec (d := i) (by omega) (by omega) (by omega)
      (by omega) c16' hc hp hq
      (rd _ _ (ordCells _ hd) (by omega) (Or.inl (by omega)) (by omega))
      (rd _ _ rx (by omega) (Or.inr (by omega)) (by omega))
      (rd _ _ ry (by omega) (Or.inr (by omega)) (by omega))) ?_
    rintro c m₂ ⟨d23, d24, d25, dx, dy, keep2, same2, cost⟩
    refine ⟨⟨by omega, d23, ?_, ?_, ?_, keep.trans (keep2.mono le_rfl (by omega) (by omega)),
      same.trans same2⟩, cost⟩
    · rw [show out + (N - i) = out + (N - (i + 1)) + 1 by omega]
      exact d24
    · rw [show out + 3 * N + 3 * (N - i) = out + 3 * N + 3 * (N - (i + 1)) + 3 by omega]
      exact d25
    · intro r h hr
      by_cases e : r = N - (i + 1)
      · subst e
        exact ⟨dx, dy⟩
      · obtain ⟨a, b⟩ := done r h (by omega)
        refine ⟨?_, ?_⟩
        · rw [Holds, keep2.read (by omega) (by omega) (by omega)]
          exact a
        · rw [Holds, keep2.read (by omega) (by omega) (by omega)]
          exact b
  · refine ⟨le_rfl, by sc_read, by sc_read [Nat.sub_self, Nat.add_zero],
      by sc_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero], fun r _ hr ↦ by omega, ?_, ?_⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, hq, done, keep, same⟩, cost⟩
    refine ⟨runPairWords_iff.mpr fun r hr ↦ ?_, ?_, keep, same, by omega⟩
    · have hr' : r < ord.length := by simpa using hr
      obtain ⟨a, b⟩ := done r hr' (by omega)
      have lt := fLt _ (ordLt r hr')
      simp only [List.getElem_map]
      exact ⟨lt.1, lt.2, a, b⟩
    · have e : out + 3 * N + 3 * (N - 0) = out + 6 * N := by omega
      rw [e] at hq
      exact hq

private theorem sameCell74Sweep_spec {w C N out : ℕ} {as : List (ℕ × ℕ)} {m : Mem w}
    (len : as.length = N) (lowO : C + 32 ≤ out) (fits : out + 9 * N < 2 ^ w)
    (c0 : Holds m C N) (c7 : Holds m (C + 7) out) (c15 : Holds m (C + 15) N)
    (c25 : Holds m (C + 25) (out + 6 * N)) (wa : RunPairWords m (out + 3 * N) as)
    (pos : ∀ r ∈ as, r.1 < r.2) (sorted : as.Pairwise (fun a b ↦ a.1 ≤ b.1)) :
    MemSpec (sameCell74Sweep C) m fun c m' ↦
      RunPairWords m' (out + 6 * N) (sweepRuns none as) ∧
      Holds m' (C + 21) (sweepRuns none as).length ∧ Holds m' (C + 22) (out + 6 * N) ∧
      Keeps (C + 32) (out + 6 * N) (out + 9 * N) m m' ∧ Same 0 C m m' ∧
      Same (C + 14) (C + 21) m m' ∧ c ≤ 120 * N + 55 := by
  have outLen : (sweepRuns none as).length ≤ N := by
    have := (sameCell74_sweep (List.Perm.refl as) pos sorted).2.2
    omega
  unfold sameCell74Sweep
  mstep copyWordCell_spec c25
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (unionRunsProgram_spec (as := as) (bs := []) (a := out + 3 * N)
    (b := out + 3 * N) (p := out + 6 * N) (by omega) (by omega) (by rw [len]; omega)
    (by rw [List.length_nil]; omega) (by rw [len, List.length_nil]; omega)
    (by rw [len]; cell_read) (by cell_read) (by rw [List.length_nil]; cell_read) (by cell_read)
    (by cell_read)
    (runPairWords_of_same wa (by intro i fi li ui; cell_read) (by rw [len]; omega))
    (by simp [RunPairWords])) ?_
  rintro c₁ m₁ ⟨words, -, cnt, -, -, keep, same0, cost⟩
  rw [unionRuns_nil_right] at words cnt
  simp only [len, List.length_nil, Nat.add_zero] at keep cost
  mlast copyWordCell_spec cnt
  refine ⟨runPairWords_of_same words (by intro i fi li ui; cell_read) (by omega), by sc_read,
    ?_, ?_, ?_, ?_, by omega⟩
  · sc_read [keep.read]
  · intro i fi ci wi
    cell_read [keep.read]
  · intro i fi li ui
    cell_read [same0.read]
  · intro i fi li ui
    cell_read [keep.read]

public theorem query74SameCellUnion_spec {w C N D S recBase ℓ : ℕ} {A : Type*}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {xs : List A} {m : Mem w}
    (len : xs.length = N) (ctrl : C + 32 ≤ low74Dir) (sortLow : cstackBase ≤ S)
    (recAbove : S + 12 * N + 6 ≤ recBase) (fits : recBase + 4 * N < 2 ^ w)
    (digits : 3 * ℓ ≤ w) (keyRoom : (D + 1) * (N + 1) ≤ 2 ^ (3 * ℓ))
    (proper : ∀ r ∈ xs, start r < stop r) (domain : ∀ r ∈ xs, stop r ≤ D)
    (recs : CacheRecordWords m start stop center recBase xs)
    (nCell : Holds m (C + 15) N) (rCell : Holds m (C + 16) recBase)
    (clogCell : Holds m dir74Clog ℓ) (sortCell : Holds m (dir74Base .sort) S) :
    MemSpec (query74SameCellUnion C) m fun c m' ↦ ∃ out : List (ℕ × ℕ),
      (∃ as : List (ℕ × ℕ), as.Perm (recRuns74 start stop xs) ∧
        as.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧ out = sweepRuns none as) ∧
      CanonicalRuns out ∧ runSet out = runSet (recRuns74 start stop xs) ∧ out.length ≤ N ∧
      RunPairWords m' (S + 9 * N + 6) out ∧ Holds m' (C + 21) out.length ∧
      Holds m' (C + 22) (S + 9 * N + 6) ∧
      Same 0 C m m' ∧ Same (C + 14) (C + 21) m m' ∧ Keeps (C + 32) S (S + 12 * N + 6) m m' ∧
      c ≤ 229 * (N + 1) * (3 * ℓ + 1) + 230 * N + 170 := by
  have dirC : dir74Clog = 194 := rfl
  have dirS : dir74Base .sort = 231 := rfl
  rw [dirC] at clogCell
  rw [dirS] at sortCell
  unfold low74Dir at ctrl
  unfold cstackBase at sortLow
  have pow : 2 ^ (3 * ℓ) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have Dle : D + 1 ≤ (D + 1) * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have big : 256 < 2 ^ w := by omega
  have runEq (j : ℕ) (h : j < N) : recRun74 start stop xs j = (start xs[j], stop xs[j]) :=
    recRun74_eq (by omega)
  have keysFit : ∀ i, i < N →
      (recKey74 start stop xs i * 0 + recKey74 start stop xs i) * N + i < 2 ^ (3 * ℓ) := by
    intro i hi
    have hx : i < xs.length := by omega
    have hk : recKey74 start stop xs i < D := by
      rw [recKey74_eq hx]
      have := proper _ (List.getElem_mem hx)
      have := domain _ (List.getElem_mem hx)
      omega
    rw [show recKey74 start stop xs i * 0 + recKey74 start stop xs i =
      recKey74 start stop xs i by ring]
    have e2 : (recKey74 start stop xs i + 1) * N = recKey74 start stop xs i * N + N := by ring
    have : (recKey74 start stop xs i + 1) * N ≤ (D + 1) * (N + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  unfold query74SameCellUnion

  refine MemSpec.bind (sameCell74Setup_spec ctrl big nCell clogCell sortCell) ?_
  rintro c₁ m₁ ⟨s0, s1, s2, s3, s4, s5, s6, s7, keep₁, same₁, cost₁⟩
  have up₁ (i : ℕ) (fi : i < 2 ^ w) (ci : C + 8 ≤ i) :
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    keep₁ i fi ci (Or.inr (Nat.zero_le _))
  have recs₁ : CacheRecordWords m₁ start stop center recBase xs :=
    CacheRecordWords.of_same (fun i fi li ui ↦ up₁ i fi (by omega)) (by omega) recs

  refine MemSpec.bind (sameCell74Gather_spec len (by omega) (by omega) fits s2
    ((up₁ (C + 15) (by omega) (by omega)).trans nCell)
    ((up₁ (C + 16) (by omega) (by omega)).trans rCell) recs₁) ?_
  rintro c₂ m₂ ⟨keys, keep₂, same₂, cost₂⟩
  have rd₂ (i : ℕ) (hi : i < C + 23) : m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) :=
    same₂.read (by omega) (by omega) hi
  have hiVals : ∀ i, i < N → m₂ (BitVec.ofNat w (S + i)) =
      some (.word (BitVec.ofNat w (recKey74 start stop xs i))) := by
    intro i hi
    rw [recKey74_eq (by omega : i < xs.length)]
    exact keys i (by omega)

  refine MemSpec.bind (order74Sort_spec (k := N) (s := 0) (A := S) (B := S) (R := 3 * ℓ)
    (a := S + N + 1) (b := S + 2 * N + 4) (out := S + 3 * N + 6)
    (hi := recKey74 start stop xs) (lo := recKey74 start stop xs)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits keysFit
    ((rd₂ C (by omega)).trans s0) ((rd₂ (C + 1) (by omega)).trans s1)
    ((rd₂ (C + 2) (by omega)).trans s2) ((rd₂ (C + 3) (by omega)).trans s3)
    ((rd₂ (C + 4) (by omega)).trans s4) ((rd₂ (C + 5) (by omega)).trans s5)
    ((rd₂ (C + 6) (by omega)).trans s6) ((rd₂ (C + 7) (by omega)).trans s7) hiVals hiVals) ?_
  rintro c₃ m₃ ⟨ord, hord, outs, same₃, frame₃, cost₃⟩
  have ordLen : ord.length = N := hord.length
  have ordLt : ∀ r (h : r < ord.length), ord[r] < N := fun r h ↦
    List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem h))
  have rd₃ (i : ℕ) (hi : i < C + 8) : m₃ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    same₃.read (by omega) (by omega) hi
  have mid₃ (i : ℕ) (ci : C + 14 ≤ i) (hi : i < C + 23) :
      m₃ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
    rw [frame₃ i (by omega) ci (Or.inl (by omega)) (Or.inl (by omega)), rd₂ i (by omega),
      up₁ i (by omega) (by omega)]
  have high₃ (i : ℕ) (fi : i < 2 ^ w) (hi : S + 6 * N + 6 ≤ i) :
      m₃ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) := by
    rw [frame₃ i fi (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
      keep₂.read fi (by omega) (Or.inr (by omega))]
  have recCells : ∀ j, j < N →
      Holds m₃ (recBase + 4 * j) (recRun74 start stop xs j).1 ∧
        Holds m₃ (recBase + 4 * j + 1) (recRun74 start stop xs j).2 := by
    intro j hj
    obtain ⟨g0, g1, -, -⟩ := recs₁.get j (by omega)
    rw [runEq j hj]
    exact ⟨by rw [Holds, high₃ _ (by omega) (by omega)]; exact g0,
      by rw [Holds, high₃ _ (by omega) (by omega)]; exact g1⟩
  have fLt : ∀ j, j < N →
      (recRun74 start stop xs j).1 < 2 ^ w ∧ (recRun74 start stop xs j).2 < 2 ^ w := by
    intro j hj
    have hx : j < xs.length := by omega
    rw [runEq j hj]
    have := proper _ (List.getElem_mem hx)
    have := domain _ (List.getElem_mem hx)
    exact ⟨by omega, by omega⟩

  refine MemSpec.bind (sameCell74Build_spec (N := N) (out := S + 3 * N + 6) (R := recBase)
    (f := recRun74 start stop xs) (ord := ord) ordLen (by omega) (by omega) fits
    ((rd₃ (C + 7) (by omega)).trans ((rd₂ (C + 7) (by omega)).trans s7))
    ((mid₃ (C + 15) (by omega) (by omega)).trans nCell)
    ((mid₃ (C + 16) (by omega) (by omega)).trans rCell)
    (fun r h ↦ (outs r h).1) ordLt recCells fLt) ?_
  rintro c₄ m₄ ⟨runs₄, c25₄, keep₄, same₄, cost₄⟩
  have rd₄ (i : ℕ) (hi : i < C + 23) : m₄ (BitVec.ofNat w i) = m₃ (BitVec.ofNat w i) :=
    same₄.read (by omega) (by omega) hi

  have permA : (ord.map (recRun74 start stop xs)).Perm (recRuns74 start stop xs) := by
    have := hord.1.map (recRun74 start stop xs)
    rwa [← len, recRuns74_range] at this
  have posA : ∀ r ∈ ord.map (recRun74 start stop xs), r.1 < r.2 := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have jN : j < N := List.mem_range.mp (hord.1.mem_iff.mp hj)
    rw [runEq j jN]
    exact proper _ (List.getElem_mem (by omega))
  have sortedA : (ord.map (recRun74 start stop xs)).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
    rw [List.pairwise_map]
    exact hord.2.imp fun h ↦ by
      unfold StableBefore at h
      simp only [recKey74, Nat.mul_zero, Nat.zero_add] at h
      omega

  refine MemSpec.mono (sameCell74Sweep_spec (as := ord.map (recRun74 start stop xs))
    (out := S + 3 * N + 6) (by simp [ordLen]) (by omega) (by omega)
    ((rd₄ C (by omega)).trans ((rd₃ C (by omega)).trans ((rd₂ C (by omega)).trans s0)))
    ((rd₄ (C + 7) (by omega)).trans ((rd₃ (C + 7) (by omega)).trans
      ((rd₂ (C + 7) (by omega)).trans s7)))
    ((rd₄ (C + 15) (by omega)).trans ((mid₃ (C + 15) (by omega) (by omega)).trans nCell))
    c25₄ runs₄ posA sortedA) ?_
  rintro c₅ m₅ ⟨words, c21, c22, keep₅, same₅, midSame₅, cost₅⟩
  obtain ⟨can, cover, lenle⟩ := sameCell74_sweep permA posA sortedA
  have e9 : S + 3 * N + 6 + 6 * N = S + 9 * N + 6 := by ring
  rw [e9] at words c22
  rw [recRuns74_length, len] at lenle
  have sortCost : (20 * N + 23) * (3 * ℓ) ≤ 229 * (N + 1) * (3 * ℓ) :=
    Nat.mul_le_mul_right _ (by omega)
  have e229 : 229 * (N + 1) * (3 * ℓ + 1) = 229 * (N + 1) * (3 * ℓ) + 229 * N + 229 := by ring
  refine ⟨_, ⟨_, permA, sortedA, rfl⟩, can, cover, lenle, words, c21, c22, ?_, ?_, ?_, by omega⟩
  · intro i fi li ui
    rw [same₅.read fi li ui, rd₄ i (by omega), rd₃ i (by omega), rd₂ i (by omega),
      same₁.read fi li ui]
  · intro i fi li ui
    rw [midSame₅.read fi li ui, rd₄ i (by omega), mid₃ i (by omega) (by omega)]
  · intro i fi ci wi
    rw [keep₅.read fi (by omega) (by omega), keep₄.read fi (by omega) (by omega),
      frame₃ i fi (by omega) (by omega) (by omega), keep₂.read fi (by omega) (by omega),
      up₁ i fi (by omega)]

public theorem query74SameCellCopy_spec {w C b k t U : ℕ} {rows : List (List (ℕ × ℕ))}
    {out : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 32 ≤ U) (below : U + 3 * out.length ≤ b) (room : rows.length + t ≤ k)
    (fit : b + k + 1 + 3 * (runsBefore rows rows.length + t * out.length) < 2 ^ w)
    (list : RowListBuild74 m b k rows) (src : RunPairWords m U out)
    (bCell : Holds m (C + 17) b) (kCell : Holds m (C + 18) k)
    (iCell : Holds m (C + 19) rows.length) (tCell : Holds m (C + 20) t)
    (oCell : Holds m (C + 21) out.length) (uCell : Holds m (C + 22) U) :
    MemSpec (query74SameCellCopy C) m fun c m' ↦
      RowListBuild74 m' b k (rows ++ List.replicate t out) ∧ RunPairWords m' U out ∧
      Holds m' (C + 19) (rows.length + t) ∧ Same 0 C m m' ∧ Same (C + 12) (C + 19) m m' ∧
      Same (C + 20) (C + 23) m m' ∧
      Keeps (C + 24) (b + rows.length + 1)
        (b + k + 1 + 3 * (runsBefore rows rows.length + t * out.length)) m m' ∧
      c ≤ (50 * out.length + 81) * t + 31 := by
  have big : C + 32 < 2 ^ w := by omega
  unfold query74SameCellCopy
  mstep copyWordCell_spec bCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (MemSpec.countdown_const (c := 50 * out.length + 77)
    (fun i m' ↦ i ≤ t ∧ Holds m' (C + 23) i ∧
      RowListBuild74 m' b k (rows ++ List.replicate (t - i) out) ∧ RunPairWords m' U out ∧
      Holds m' (C + 4) b ∧ Holds m' (C + 5) k ∧ Holds m' (C + 6) (rows.length + (t - i)) ∧
      Holds m' (C + 7) U ∧ Holds m' (C + 8) out.length ∧
      Same 0 C m m' ∧ Same (C + 12) (C + 23) m m' ∧
      Keeps (C + 24) (b + rows.length + 1)
        (b + k + 1 + 3 * (runsBefore rows rows.length + t * out.length)) m m')
    (by omega) ?_ ?_ (N := t) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, list₁, src₁, h4, h5, h6, h7, h8, same0, same12, keep⟩
    have hrb := runsBefore_append_replicate rows out (t - (i + 1))
    have hm : (t - (i + 1)) * out.length + out.length ≤ t * out.length := by
      have := Nat.mul_le_mul_right out.length (show t - (i + 1) + 1 ≤ t by omega)
      rwa [Nat.add_mul, Nat.one_mul] at this
    have lenR : (rows ++ List.replicate (t - (i + 1)) out).length =
        rows.length + (t - (i + 1)) := by
      simp
    unfold sameCell74CopyBody
    refine MemSpec.bind (rowListAppend_spec_below (C := C) (b := b) (k := k) (s := U)
      (rows := rows ++ List.replicate (t - (i + 1)) out) (row := out) (by omega) below
      (by rw [lenR]; omega) (by rw [hrb]; omega) list₁ src₁ h4 h5 (by rw [lenR]; exact h6) h7
      h8) ?_
    rintro c₁ m₂ ⟨list₂, src₂, a4, a5, a6, a7, a8, keep₂, same₂, cost₂⟩
    rw [hrb, lenR] at keep₂
    rw [lenR, show rows.length + (t - (i + 1)) + 1 = rows.length + (t - i) by omega] at a6
    have e : rows ++ List.replicate (t - (i + 1)) out ++ [out] =
        rows ++ List.replicate (t - i) out := by
      rw [show t - i = t - (i + 1) + 1 by omega, List.replicate_succ', List.append_assoc]
    rw [e] at list₂
    have hc₂ : Holds m₂ (C + 23) (i + 1) := by
      rw [Holds, keep₂.read (by omega) (by omega) (Or.inl (by omega))]
      exact hc
    mlast subConstCell_spec (a := i + 1) hc₂
    refine ⟨⟨by omega, by sc_read [Nat.add_sub_cancel], ?_, ?_, by sc_read, by sc_read,
      by sc_read, by sc_read, by sc_read, ?_, ?_, ?_⟩, by omega⟩
    · refine list₂.of_same ?_
      intro j fj lj uj
      cell_read
    · exact runPairWords_of_same src₂ (by intro j fj lj uj; cell_read) (by omega)
    · intro j fj lj uj
      rw [cellUpdate_other _ _ fj (by omega) (by omega), same₂.read fj lj uj]
      exact same0.read fj lj uj
    · intro j fj lj uj
      rw [cellUpdate_other _ _ fj (by omega) (by omega),
        keep₂.read fj (by omega) (Or.inl (by omega))]
      exact same12.read fj lj uj
    · intro j fj cj wj
      rw [cellUpdate_other _ _ fj (by omega) (by omega),
        keep₂.read fj (by omega) (by omega)]
      exact keep.read fj cj wj
  · refine ⟨le_rfl, by sc_read, ?_, ?_, by sc_read, by sc_read,
      by sc_read [Nat.sub_self, Nat.add_zero], by sc_read, by sc_read, ?_, ?_, ?_⟩
    · rw [Nat.sub_self, List.replicate_zero, List.append_nil]
      refine list.of_same ?_
      intro j fj lj uj
      cell_read
    · exact runPairWords_of_same src (by intro j fj lj uj; cell_read) (by omega)
    · intro j fj lj uj
      cell_read
    · intro j fj lj uj
      cell_read
    · intro j fj cj wj
      cell_read
  · rintro c₁ m₁ ⟨⟨-, -, list₁, src₁, -, -, h6, -, -, same0, same12, keep⟩, cost⟩
    rw [Nat.sub_zero] at list₁ h6
    mlast copyWordCell_spec h6
    have e : (50 * out.length + 77 + 4) * t = (50 * out.length + 81) * t := by ring
    refine ⟨list₁.of_same ?_, runPairWords_of_same src₁ (by intro j fj lj uj; cell_read)
      (by omega), by sc_read, ?_, ?_, ?_, ?_, by omega⟩
    · intro j fj lj uj
      cell_read
    · intro j fj lj uj
      rw [cellUpdate_other _ _ fj (by omega) (by omega)]
      exact same0.read fj lj uj
    · intro j fj lj uj
      rw [cellUpdate_other _ _ fj (by omega) (by omega)]
      exact same12.read fj (by omega) (by omega)
    · intro j fj lj uj
      rw [cellUpdate_other _ _ fj (by omega) (by omega)]
      exact same12.read fj (by omega) (by omega)
    · intro j fj cj wj
      rw [cellUpdate_other _ _ fj (by omega) (by omega)]
      exact keep.read fj cj wj

public theorem query74SameCell_spec {w C N D S recBase ℓ b k t : ℕ} {A : Type*}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {xs : List A} {rows : List (List (ℕ × ℕ))}
    {m : Mem w}
    (len : xs.length = N) (ctrl : C + 32 ≤ low74Dir) (sortLow : cstackBase ≤ S)
    (rowAbove : S + 12 * N + 6 ≤ b)
    (recAbove : b + k + 1 + 3 * (runsBefore rows rows.length + t * N) ≤ recBase)
    (fits : recBase + 4 * N < 2 ^ w)
    (digits : 3 * ℓ ≤ w) (keyRoom : (D + 1) * (N + 1) ≤ 2 ^ (3 * ℓ))
    (proper : ∀ r ∈ xs, start r < stop r) (domain : ∀ r ∈ xs, stop r ≤ D)
    (recs : CacheRecordWords m start stop center recBase xs)
    (list : RowListBuild74 m b k rows) (room : rows.length + t ≤ k)
    (nCell : Holds m (C + 15) N) (rCell : Holds m (C + 16) recBase)
    (bCell : Holds m (C + 17) b) (kCell : Holds m (C + 18) k)
    (iCell : Holds m (C + 19) rows.length) (tCell : Holds m (C + 20) t)
    (clogCell : Holds m dir74Clog ℓ) (sortCell : Holds m (dir74Base .sort) S) :
    MemSpec (query74SameCellProgram C) m fun c m' ↦ ∃ out : List (ℕ × ℕ),
      (∃ as : List (ℕ × ℕ), as.Perm (recRuns74 start stop xs) ∧
        as.Pairwise (fun a b ↦ a.1 ≤ b.1) ∧ out = sweepRuns none as) ∧
      CanonicalRuns out ∧ runSet out = runSet (recRuns74 start stop xs) ∧ out.length ≤ N ∧
      RowListBuild74 m' b k (rows ++ List.replicate t out) ∧
      Holds m' (C + 19) (rows.length + t) ∧ Holds m' (C + 21) out.length ∧
      CacheRecordWords m' start stop center recBase xs ∧
      Same 0 C m m' ∧ Same (C + 14) (C + 19) m m' ∧ Holds m' (C + 20) t ∧
      (∀ i, i < 2 ^ w → C + 32 ≤ i → (i < S ∨ S + 12 * N + 6 ≤ i) →
        (i < b + rows.length + 1 ∨
          b + k + 1 + 3 * (runsBefore rows rows.length + t * out.length) ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      c ≤ 229 * (N + 1) * (3 * ℓ + 1) + 230 * N + (50 * out.length + 81) * t + 201 := by
  have ctrl' : C + 32 ≤ 192 := ctrl
  have sLow : 256 ≤ S := sortLow
  unfold query74SameCellProgram
  refine MemSpec.bind (query74SameCellUnion_spec len ctrl sortLow (by omega) fits digits keyRoom
    proper domain recs nCell rCell clogCell sortCell) ?_
  rintro c₁ m₁ ⟨out, sw, can, cover, lenle, words, c21, c22, same0, mid, keep, cost₁⟩
  have tl : t * out.length ≤ t * N := Nat.mul_le_mul_left _ lenle
  have list₁ : RowListBuild74 m₁ b k rows :=
    list.of_same (keep.same (by omega) (Or.inr rowAbove))
  have rdMid (i v : ℕ) (h : Holds m i v) (li : C + 14 ≤ i) (ui : i < C + 21) : Holds m₁ i v := by
    rw [Holds, mid.read (by omega) li ui]
    exact h
  refine MemSpec.mono (query74SameCellCopy_spec (by omega) (by omega) room (by omega) list₁ words
    (rdMid _ _ bCell (by omega) (by omega)) (rdMid _ _ kCell (by omega) (by omega))
    (rdMid _ _ iCell (by omega) (by omega)) (rdMid _ _ tCell (by omega) (by omega)) c21 c22) ?_
  rintro c₂ m₂ ⟨list₂, -, i19, same0₂, same12₂, same20₂, keep₂, cost₂⟩
  have frame : ∀ i, i < 2 ^ w → C + 32 ≤ i → (i < S ∨ S + 12 * N + 6 ≤ i) →
      (i < b + rows.length + 1 ∨
        b + k + 1 + 3 * (runsBefore rows rows.length + t * out.length) ≤ i) →
      m₂ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
    intro i fi ci w1 w2
    rw [keep₂.read fi (by omega) w2, keep.read fi ci w1]
  refine ⟨out, sw, can, cover, lenle, list₂, i19, ?_, ?_, same0.trans same0₂,
    (mid.mono le_rfl (by omega)).trans (same12₂.mono (by omega) le_rfl), ?_, frame, by omega⟩
  · rw [Holds, same20₂.read (by omega) (by omega) (by omega)]
    exact c21
  · exact CacheRecordWords.of_same (fun i fi li ui ↦ frame i fi (by omega) (Or.inr (by omega))
      (Or.inr (by omega))) (by omega) recs
  · rw [Holds, same20₂.read (by omega) (by omega) (by omega)]
    exact rdMid _ _ tCell (by omega) (by omega)

public theorem recRuns74_records {n : ℕ} (xs : List ((ℕ × ℕ) × Fin n)) :
    recRuns74 recStart74 recStop74 xs = xs.map Prod.fst := by
  unfold recRuns74
  rfl

public theorem query74SameCell_typed {w C n D S recBase ℓ b k t : ℕ}
    {ctx : Section74Context n} {L : StaticData74 n} {m : Mem w} {g : Fin L.G}
    {row : Fin n → List (ℕ × ℕ)} {prev : Fin n → Set (Fin n)} {order : Fin n ≃ Fin n}
    {ground : Finset (Fin n)} {rows : List (List (ℕ × ℕ))}
    (st : Static74 m ctx L)
    (srcRows : ∀ v, L.grpOf v = g → LocalRuns order ground (prev v) (row v))
    (proper : ∀ x ∈ L.groupRecords74 g row, recStart74 x < recStop74 x)
    (domain : ∀ x ∈ L.groupRecords74 g row, recStop74 x ≤ D)
    (recs : CacheRecordWords m recStart74 recStop74 (recCenter74 ctx.point) recBase
      (L.groupRecords74 g row))
    (ctrl : C + 32 ≤ low74Dir) (sortLow : regionBase n .bfsWork ≤ S)
    (rowAbove : S + 12 * (L.groupRecords74 g row).length + 6 ≤ b)
    (recAbove : b + k + 1 + 3 * (runsBefore rows rows.length +
      t * (L.groupRecords74 g row).length) ≤ recBase)
    (fits : recBase + 4 * (L.groupRecords74 g row).length < 2 ^ w)
    (digits : 3 * ℓ ≤ w)
    (keyRoom : (D + 1) * ((L.groupRecords74 g row).length + 1) ≤ 2 ^ (3 * ℓ))
    (list : RowListBuild74 m b k rows) (room : rows.length + t ≤ k)
    (nCell : Holds m (C + 15) (L.groupRecords74 g row).length)
    (rCell : Holds m (C + 16) recBase)
    (bCell : Holds m (C + 17) b) (kCell : Holds m (C + 18) k)
    (iCell : Holds m (C + 19) rows.length) (tCell : Holds m (C + 20) t)
    (clogCell : Holds m dir74Clog ℓ) (sortCell : Holds m (dir74Base .sort) S) :
    MemSpec (query74SameCellProgram C) m fun c m' ↦ ∃ out : List (ℕ × ℕ),
      (∀ s, L.grpOf s = g → s ∉ L.bd →
        LocalRuns order ground (pieceTyped ctx.graph ctx.kind prev (ctx.kind s + 1) s) out) ∧
      CanonicalRuns out ∧ out.length ≤ (L.groupRecords74 g row).length ∧
      RowListBuild74 m' b k (rows ++ List.replicate t out) ∧
      Holds m' (C + 19) (rows.length + t) ∧ Holds m' (C + 21) out.length ∧
      CacheRecordWords m' recStart74 recStop74 (recCenter74 ctx.point) recBase
        (L.groupRecords74 g row) ∧
      Static74 m' ctx L ∧ Same 0 C m m' ∧ Same (C + 32) cstackBase m m' ∧
      Same (C + 14) (C + 19) m m' ∧
      c ≤ 229 * ((L.groupRecords74 g row).length + 1) * (3 * ℓ + 1) +
        230 * (L.groupRecords74 g row).length + (50 * out.length + 81) * t + 201 := by
  have h4 : regionBase n .bfsWork = 4 * seg n := rfl
  have low := low_le_seg n
  have sLow : cstackBase ≤ S := by unfold cstackBase; omega
  have ctrl' : C + 32 ≤ 192 := ctrl
  refine MemSpec.mono (query74SameCell_spec rfl ctrl sLow rowAbove recAbove fits digits keyRoom
    proper domain recs list room nCell rCell bCell kCell iCell tCell clogCell sortCell) ?_
  rintro c m' ⟨out, -, can, cover, lenle, list', i19, c21, recs', same0, mid, -, frame, cost⟩
  have keepHull : Keeps (C + 32) S
      (b + k + 1 + 3 * (runsBefore rows rows.length + t * out.length)) m m' := by
    intro i fi ci wi
    exact frame i fi ci (by omega) (by omega)
  refine ⟨out, ?_, can, lenle, list', i19, c21, recs',
    st.of_keeps_above (by omega) keepHull ctrl sortLow, same0, ?_, mid, cost⟩
  · intro s hs hbd
    unfold LocalRuns
    rw [st.pieceTyped_sameCell_records hbd (fun v hv ↦ srcRows v (hv.trans hs)), hs, cover,
      recRuns74_records]
  · intro i fi li ui
    exact frame i fi li (Or.inl (by unfold cstackBase at ui; omega))
      (Or.inl (by unfold cstackBase at ui; omega))

public theorem query74SameCell_room {n N D : ℕ} (hD : D ≤ n) (hN : 2 * N ≤ n ^ 2 + 3 * n) :
    (D + 1) * (N + 1) ≤ 2 ^ (3 * Nat.clog 2 (n + 2)) ∧
      3 * Nat.clog 2 (n + 2) ≤ wordWidth 96 n := by
  obtain ⟨h1, h2⟩ := query74Dense_room hD hN
  exact ⟨le_trans (Nat.mul_le_mul_left _ (by omega)) h1, h2⟩

#print axioms recRuns74_length
#print axioms recRun74_eq
#print axioms recKey74_eq
#print axioms recRuns74_range
#print axioms runSet_perm
#print axioms runSet_nil
#print axioms unionRuns_nil_right
#print axioms sameCell74_sweep
#print axioms runsBefore_append_replicate
#print axioms sameCell74Setup_spec
#print axioms sameCell74GatherBody_spec
#print axioms sameCell74Gather_spec
#print axioms sameCell74BuildBody_spec
#print axioms sameCell74Build_spec
#print axioms sameCell74Sweep_spec
#print axioms query74SameCellUnion_spec
#print axioms query74SameCellCopy_spec
#print axioms query74SameCell_spec
#print axioms recRuns74_records
#print axioms query74SameCell_typed
#print axioms query74SameCell_room

end BaselineAudit
