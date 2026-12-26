module

public import Static74Audit
public import Runs74UnionAudit
public import MemSpecLayoutAudit

namespace BaselineAudit
open UDG.Ram

macro "rl_keeps" : tactic => `(tactic| (repeat (first
  | exact Keeps.refl _ _ _ _
  | assumption
  | refine Keeps.update ?_ (by omega) (by omega))))

macro "rl_same" : tactic => `(tactic| (repeat (first
  | exact Same.refl _ _ _
  | assumption
  | refine Same.update ?_ (by omega) (by omega))))

public theorem Keeps.of_empty {w c a lo hi : ℕ} {m m' : Mem w} (h : Keeps c a a m m') :
    Keeps c lo hi m m' :=
  fun i fi ci _ ↦ h i fi ci (by omega)

public theorem runPairWords_iff {w p : ℕ} {runs : List (ℕ × ℕ)} {m : Mem w} :
    RunPairWords m p runs ↔ ∀ j (h : j < runs.length),
      runs[j].1 < 2 ^ w ∧ runs[j].2 < 2 ^ w ∧
      m (BitVec.ofNat w (p + 3 * j)) = some (.word (BitVec.ofNat w runs[j].1)) ∧
      m (BitVec.ofNat w (p + 3 * j + 1)) = some (.word (BitVec.ofNat w runs[j].2)) := by
  induction runs generalizing p with
  | nil => simp [RunPairWords]
  | cons r rs ih =>
    obtain ⟨lo, hi⟩ := r
    simp only [RunPairWords, ih]
    constructor
    · rintro ⟨a, b, c, d, rest⟩ j hj
      cases j with
      | zero => exact ⟨a, b, by simpa using c, by simpa using d⟩
      | succ i =>
        obtain ⟨x, y, z, u⟩ := rest i (by simpa using hj)
        refine ⟨by simpa using x, by simpa using y, ?_, ?_⟩
        · rw [show p + 3 * (i + 1) = p + 3 + 3 * i by ring]; simpa using z
        · rw [show p + 3 * (i + 1) + 1 = p + 3 + 3 * i + 1 by ring]; simpa using u
    · intro h
      obtain ⟨a, b, c, d⟩ := h 0 (by simp)
      refine ⟨by simpa using a, by simpa using b, by simpa using c, by simpa using d,
        fun i hi ↦ ?_⟩
      obtain ⟨x, y, z, u⟩ := h (i + 1) (by simpa using hi)
      refine ⟨by simpa using x, by simpa using y, ?_, ?_⟩
      · rw [show p + 3 + 3 * i = p + 3 * (i + 1) by ring]; simpa using z
      · rw [show p + 3 + 3 * i + 1 = p + 3 * (i + 1) + 1 by ring]; simpa using u

private theorem canonical_length_aux : ∀ (runs : List (ℕ × ℕ)) (a N : ℕ),
    (∀ r ∈ runs, a ≤ r.1 ∧ r.1 < r.2 ∧ r.2 ≤ N) → runs.Pairwise (fun x y ↦ x.2 < y.1) →
    2 * runs.length ≤ N + 1 - a
  | [], _, _, _, _ => by simp
  | r :: rs, a, N, h, hp => by
    obtain ⟨h1, h2, h3⟩ := h r (by simp)
    rw [List.pairwise_cons] at hp
    have ih := canonical_length_aux rs (r.2 + 1) N
      (fun x hx ↦ ⟨by have := hp.1 x hx; omega, (h x (by simp [hx])).2⟩) hp.2
    simp only [List.length_cons]
    omega

public theorem canonicalRuns_length_le {runs : List (ℕ × ℕ)} {N : ℕ} (hc : CanonicalRuns runs)
    (hN : ∀ r ∈ runs, r.2 ≤ N) : runs.length ≤ (N + 1) / 2 := by
  have := canonical_length_aux runs 0 N
    (fun r hr ↦ ⟨Nat.zero_le _, hc.1 r hr, hN r hr⟩) hc.2
  omega

@[expose] public def runsBefore (rows : List (List (ℕ × ℕ))) (i : ℕ) : ℕ :=
  ((rows.take i).map List.length).sum

public theorem runsBefore_zero (rows : List (List (ℕ × ℕ))) : runsBefore rows 0 = 0 := by
  simp [runsBefore]

public theorem runsBefore_succ {rows : List (List (ℕ × ℕ))} {i : ℕ} (hi : i < rows.length) :
    runsBefore rows (i + 1) = runsBefore rows i + rows[i].length := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero => simp [runsBefore]
    | succ i =>
      have := ih (i := i) (by simpa using hi)
      simp only [runsBefore, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.getElem_cons_succ] at this ⊢
      omega

public theorem runsBefore_mono {rows : List (List (ℕ × ℕ))} {i j : ℕ} (hij : i ≤ j) :
    runsBefore rows i ≤ runsBefore rows j := by
  induction rows generalizing i j with
  | nil => simp [runsBefore]
  | cons r rs ih =>
    cases i with
    | zero => simp [runsBefore]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have := ih (i := i) (j := j) (by omega)
        simp only [runsBefore, List.take_succ_cons, List.map_cons, List.sum_cons] at this ⊢
        omega

public theorem runsBefore_length (rows : List (List (ℕ × ℕ))) :
    runsBefore rows rows.length = (rows.map List.length).sum := by
  simp [runsBefore]

public theorem runsBefore_append_le {rows : List (List (ℕ × ℕ))} {row : List (ℕ × ℕ)} {i : ℕ}
    (hi : i ≤ rows.length) : runsBefore (rows ++ [row]) i = runsBefore rows i := by
  simp only [runsBefore, List.take_append_of_le_length hi]

public theorem runsBefore_append_last (rows : List (List (ℕ × ℕ))) (row : List (ℕ × ℕ)) :
    runsBefore (rows ++ [row]) (rows.length + 1) = runsBefore rows rows.length + row.length := by
  rw [runsBefore_length, show rows.length + 1 = (rows ++ [row]).length by simp,
    runsBefore_length]
  simp

@[expose] public def RowListBuild74 {w : ℕ} (m : Mem w) (b k : ℕ)
    (rows : List (List (ℕ × ℕ))) : Prop :=
  rows.length ≤ k ∧ b + k + 1 + 3 * runsBefore rows rows.length < 2 ^ w ∧
  (∀ i, i ≤ rows.length → Holds m (b + i) (runsBefore rows i)) ∧
  ∀ i (h : i < rows.length), RunPairWords m (b + k + 1 + 3 * runsBefore rows i) rows[i]

public abbrev RowList74 {w : ℕ} (m : Mem w) (b : ℕ) (rows : List (List (ℕ × ℕ))) : Prop :=
  RowListBuild74 m b rows.length rows

@[expose] public def rowListCells (rows : List (List (ℕ × ℕ))) : ℕ :=
  rows.length + 1 + 3 * runsBefore rows rows.length

public theorem RowListBuild74.row {w b k i : ℕ} {m : Mem w} {rows : List (List (ℕ × ℕ))}
    (h : RowListBuild74 m b k rows) (hi : i < rows.length) :
    RunPairWords m (b + k + 1 + 3 * runsBefore rows i) rows[i] :=
  h.2.2.2 i hi

public theorem RowListBuild74.header {w b k i : ℕ} {m : Mem w} {rows : List (List (ℕ × ℕ))}
    (h : RowListBuild74 m b k rows) (hi : i ≤ rows.length) :
    Holds m (b + i) (runsBefore rows i) :=
  h.2.2.1 i hi

public theorem RowListBuild74.of_same {w b k : ℕ} {m m' : Mem w} {rows : List (List (ℕ × ℕ))}
    (h : RowListBuild74 m b k rows) (s : Same b (b + k + 1 + 3 * runsBefore rows rows.length) m m') :
    RowListBuild74 m' b k rows := by
  obtain ⟨len, fit, hdr, words⟩ := h
  refine ⟨len, fit, fun i hi ↦ (hdr i hi).of_same s (by omega) (by omega) (by omega),
    fun i hi ↦ ?_⟩
  have e := runsBefore_succ hi
  have mo := runsBefore_mono (rows := rows) (show i + 1 ≤ rows.length by omega)
  exact runPairWords_of_same (words i hi) (s.mono (by omega) (by omega)) (by omega)

public theorem RowList74.of_same {w b : ℕ} {m m' : Mem w} {rows : List (List (ℕ × ℕ))}
    (h : RowList74 m b rows) (s : Same b (b + rowListCells rows) m m') : RowList74 m' b rows :=
  RowListBuild74.of_same h (by unfold rowListCells at s; exact s.mono le_rfl (by omega))

private theorem sum_length_le {rows : List (List (ℕ × ℕ))} {K : ℕ}
    (h : ∀ r ∈ rows, r.length ≤ K) : (rows.map List.length).sum ≤ rows.length * K := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h r (by simp)
    have h2 := ih fun x hx ↦ h x (by simp [hx])
    omega

public theorem rowListCells_le {rows : List (List (ℕ × ℕ))} {R K : ℕ} (hR : rows.length ≤ R)
    (hK : ∀ r ∈ rows, r.length ≤ K) : rowListCells rows ≤ R + 1 + 3 * (R * K) := by
  unfold rowListCells
  rw [runsBefore_length]
  have h1 := sum_length_le hK
  have h2 : rows.length * K ≤ R * K := Nat.mul_le_mul_right K hR
  omega

public theorem rowListCells_le_slot {rows : List (List (ℕ × ℕ))} {n : ℕ} (hR : rows.length ≤ n)
    (hK : ∀ r ∈ rows, CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ n) :
    rowListCells rows ≤ 2 * (n + 1) ^ 2 + 2 * n := by
  have h := rowListCells_le (K := (n + 1) / 2) hR
    fun r hr ↦ canonicalRuns_length_le (hK r hr).1 (hK r hr).2
  have hh : 2 * ((n + 1) / 2) ≤ n + 1 := Nat.mul_div_le (n + 1) 2
  have e1 : n * (2 * ((n + 1) / 2)) ≤ n * (n + 1) := Nat.mul_le_mul_left n hh
  have e2 : n * (2 * ((n + 1) / 2)) = 2 * (n * ((n + 1) / 2)) := by ring
  have e3 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have e4 : n * (n + 1) = n * n + n := by ring
  omega

public theorem rowListCells_le_wide {rows : List (List (ℕ × ℕ))} {n : ℕ} (hR : rows.length ≤ n)
    (hK : ∀ r ∈ rows, r.length ≤ n + 1) : rowListCells rows ≤ 3 * (n + 1) ^ 2 := by
  have h := rowListCells_le hR hK
  have e3 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have e4 : n * (n + 1) = n * n + n := by ring
  omega

public theorem rowListCells_sum_le {lists : List (List (List (ℕ × ℕ)))} {n : ℕ}
    (hRows : (lists.map List.length).sum ≤ n) (hCount : lists.length ≤ n)
    (hK : ∀ l ∈ lists, ∀ r ∈ l, CanonicalRuns r ∧ ∀ x ∈ r, x.2 ≤ n) :
    (lists.map rowListCells).sum ≤ 2 * (n + 1) ^ 2 + 2 * n := by
  set h := (n + 1) / 2 with hdef
  have each : ∀ l ∈ lists, rowListCells l ≤ l.length + 1 + 3 * (l.length * h) := fun l hl ↦
    rowListCells_le le_rfl fun r hr ↦ canonicalRuns_length_le (hK l hl r hr).1 (hK l hl r hr).2
  have total : ∀ ls : List (List (List (ℕ × ℕ))), (∀ l ∈ ls, rowListCells l ≤
      l.length + 1 + 3 * (l.length * h)) →
      (ls.map rowListCells).sum ≤ (ls.map List.length).sum + ls.length +
        3 * ((ls.map List.length).sum * h) := by
    intro ls hls
    induction ls with
    | nil => simp
    | cons l ls ih =>
      have a := hls l (by simp)
      have b := ih fun x hx ↦ hls x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
      omega
  have t := total lists each
  have s1 : (lists.map List.length).sum * h ≤ n * h := Nat.mul_le_mul_right h hRows
  have hh : 2 * h ≤ n + 1 := Nat.mul_div_le (n + 1) 2
  have e1 : n * (2 * h) ≤ n * (n + 1) := Nat.mul_le_mul_left n hh
  have e2 : n * (2 * h) = 2 * (n * h) := by ring
  have e3 : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have e4 : n * (n + 1) = n * n + n := by ring
  omega

namespace StaticData74
variable {n : ℕ} (L : StaticData74 n)

public theorem pieceStart_add_card_le (p : Fin L.count) :
    L.pieceStart p + (L.piece p).card ≤ n := by
  unfold pieceStart piece
  have disj : (Finset.univ.filter fun v ↦ L.pieceOf v < p) ∩
      (Finset.univ.filter fun v ↦ L.pieceOf v = p) = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    rw [h2] at h1
    exact lt_irrefl _ h1
  have u := Finset.card_union_add_card_inter (Finset.univ.filter fun v ↦ L.pieceOf v < p)
    (Finset.univ.filter fun v ↦ L.pieceOf v = p)
  rw [disj, Finset.card_empty, Nat.add_zero] at u
  rw [← u]
  exact (Finset.card_le_univ _).trans (by simp)

@[expose] public def pieceRows74 (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) :
    List (List (ℕ × ℕ)) :=
  (List.range (L.piece p).card).map fun i ↦
    if h : L.pieceStart p + i < n then row (L.member ⟨L.pieceStart p + i, h⟩) else []

public theorem pieceRows74_length (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) :
    (L.pieceRows74 p row).length = (L.piece p).card := by
  simp [pieceRows74]

public theorem pieceRows74_getElem (p : Fin L.count) (row : Fin n → List (ℕ × ℕ)) {i : ℕ}
    (hi : i < (L.pieceRows74 p row).length) :
    (L.pieceRows74 p row)[i] = row (L.member ⟨L.pieceStart p + i, by
      have := L.pieceStart_add_card_le p
      rw [pieceRows74_length] at hi
      omega⟩) := by
  have hc : i < (L.piece p).card := by rwa [pieceRows74_length] at hi
  have hn : L.pieceStart p + i < n := by have := L.pieceStart_add_card_le p; omega
  simp [pieceRows74, hn]

end StaticData74

@[expose] public def copyRunBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 1) 0 (C + 3))
  (.seq (storeWordDeref (C + 3) (C + 2) 0)
  (.seq (derefWordCell (C + 1) 1 (C + 3))
  (.seq (storeWordDeref (C + 3) (C + 2) 1)
  (.seq (addConstCell (C + 1) (C + 1) 3)
  (.seq (addConstCell (C + 2) (C + 2) 3) (subConstCell C C 1))))))

@[expose] public def copyRuns (C : ℕ) : Stmt := whileCell C (copyRunBody C)

private theorem copyRuns_gen {w C src dst : ℕ} {runs : List (ℕ × ℕ)} {m : Mem w}
    (ctrlS : C + 4 ≤ src) (ctrlD : C + 4 ≤ dst)
    (sep : dst ≤ src ∨ src + 3 * runs.length ≤ dst)
    (srcFit : src + 3 * runs.length < 2 ^ w) (dstFit : dst + 3 * runs.length < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w runs.length)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (words : RunPairWords m src runs) :
    MemSpec (copyRuns C) m fun k m' ↦
      RunPairWords m' dst runs ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + 3 * runs.length))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + 3 * runs.length))) ∧
      Keeps (C + 4) dst (dst + 3 * runs.length) m m' ∧ Same 0 C m m' ∧
      k ≤ 50 * runs.length + 3 := by
  have vals := runPairWords_iff.mp words
  refine MemSpec.mono (MemSpec.countdown_const (c := 46)
    (fun i m' ↦ i ≤ runs.length ∧ m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 1)) =
        some (.word (BitVec.ofNat w (src + 3 * (runs.length - i)))) ∧
      m' (BitVec.ofNat w (C + 2)) =
        some (.word (BitVec.ofNat w (dst + 3 * (runs.length - i)))) ∧
      (∀ j (hj : j < runs.length), j < runs.length - i →
        m' (BitVec.ofNat w (dst + 3 * j)) = some (.word (BitVec.ofNat w runs[j].1)) ∧
        m' (BitVec.ofNat w (dst + 3 * j + 1)) = some (.word (BitVec.ofNat w runs[j].2))) ∧
      Keeps (C + 4) dst (dst + 3 * (runs.length - i)) m m' ∧ Same 0 C m m')
    (by omega) ?_ ?_ (N := runs.length) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hs, hd, done, f, same⟩
    have hj : runs.length - (i + 1) < runs.length := by omega
    obtain ⟨-, -, v0, v1⟩ := vals _ hj
    have rd0 : m₁ (BitVec.ofNat w (src + 3 * (runs.length - (i + 1)) + 0)) =
        some (.word (BitVec.ofNat w runs[runs.length - (i + 1)].1)) := by
      rw [Nat.add_zero, f.read (by omega) (by omega) (by omega)]
      exact v0
    have rd1 : m₁ (BitVec.ofNat w (src + 3 * (runs.length - (i + 1)) + 1)) =
        some (.word (BitVec.ofNat w runs[runs.length - (i + 1)].2)) := by
      rw [f.read (by omega) (by omega) (by omega)]
      exact v1
    unfold copyRunBody
    mstep derefWordCell_spec hs rd0
    mstep storeWordDeref_spec (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := src + 3 * (runs.length - (i + 1))) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (p := dst + 3 * (runs.length - (i + 1))) (by cell_read)
      (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show src + 3 * (runs.length - (i + 1)) + 3 = src + 3 * (runs.length - i) by
        omega]
    · cell_read [show dst + 3 * (runs.length - (i + 1)) + 3 = dst + 3 * (runs.length - i) by
        omega]
    · intro j hj' hlt
      by_cases hjd : j = runs.length - (i + 1)
      · subst hjd
        exact ⟨by cell_read, by cell_read⟩
      · obtain ⟨d0, d1⟩ := done j hj' (by omega)
        exact ⟨by cell_read, by cell_read⟩
    · have f' := f.mono (c' := C + 4) (lo' := dst) (hi' := dst + 3 * (runs.length - i)) le_rfl
        le_rfl (by omega)
      rl_keeps
    · rl_same
  · refine ⟨le_rfl, lenCell, by simpa using srcCell, by simpa using dstCell,
      fun j _ hj ↦ by omega, ?_, Same.refl _ _ _⟩
    simpa using Keeps.refl (C + 4) dst dst m
  · rintro k m' ⟨⟨-, -, h1, h2, done, f, same⟩, hk⟩
    refine ⟨runPairWords_iff.mpr fun j hj ↦ ⟨(vals j hj).1, (vals j hj).2.1,
      (done j hj (by omega)).1, (done j hj (by omega)).2⟩, by simpa using h1, by simpa using h2,
      by simpa using f, same, by omega⟩

public theorem copyRuns_spec_down {w C src dst : ℕ} {runs : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 4 ≤ dst) (down : dst ≤ src) (fit : src + 3 * runs.length < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w runs.length)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (words : RunPairWords m src runs) :
    MemSpec (copyRuns C) m fun k m' ↦
      RunPairWords m' dst runs ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + 3 * runs.length))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + 3 * runs.length))) ∧
      Keeps (C + 4) dst (dst + 3 * runs.length) m m' ∧ Same 0 C m m' ∧
      k ≤ 50 * runs.length + 3 :=
  copyRuns_gen (by omega) ctrl (Or.inl down) fit (by omega) lenCell srcCell dstCell words

public theorem copyRuns_spec_apart {w C src dst : ℕ} {runs : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 4 ≤ src) (apart : src + 3 * runs.length ≤ dst)
    (fit : dst + 3 * runs.length < 2 ^ w)
    (lenCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w runs.length)))
    (srcCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w src)))
    (dstCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w dst)))
    (words : RunPairWords m src runs) :
    MemSpec (copyRuns C) m fun k m' ↦
      RunPairWords m' dst runs ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (src + 3 * runs.length))) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w (dst + 3 * runs.length))) ∧
      Keeps (C + 4) dst (dst + 3 * runs.length) m m' ∧ Same 0 C m m' ∧
      k ≤ 50 * runs.length + 3 :=
  copyRuns_gen ctrl (by omega) (Or.inr apart) (by omega) fit lenCell srcCell dstCell words

@[expose] public def rowListInit (C : ℕ) : Stmt :=
  .seq (subCells (C + 9) (C + 4) (C + 4))
  (.seq (storeWordDeref (C + 9) (C + 4) 0) (copyWordCell (C + 9) (C + 6)))

public theorem rowListInit_spec {w C b k : ℕ} {m : Mem w}
    (ctrl : C + 12 ≤ b) (fit : b + k + 1 < 2 ^ w)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k))) :
    MemSpec (rowListInit C) m fun c m' ↦
      RowListBuild74 m' b k [] ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w 0)) ∧
      Keeps (C + 12) b (b + 1) m m' ∧ Same 0 C m m' ∧ c = 18 := by
  unfold rowListInit
  mstep subCells_spec bCell bCell
  mstep storeWordDeref_spec (by cell_read) (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨⟨by simp, by simp [runsBefore]; omega, fun i hi ↦ ?_, fun i hi ↦ by simp at hi⟩,
    by cell_read, by cell_read, by cell_read [Nat.sub_self], by rl_keeps, by rl_same, rfl⟩
  obtain rfl : i = 0 := by simpa using hi
  cell_read [Holds, runsBefore_zero, Nat.sub_self]

@[expose] public def rowListAppend (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 9) (C + 4) (C + 6) 1)
  (.seq (derefWordCell (C + 9) 0 (C + 10))
  (.seq (bumpCell (C + 11) (C + 4) (C + 5) 1)
  (.seq (addConstCell (C + 11) (C + 11) 1)
  (.seq (bumpCell (C + 2) (C + 11) (C + 10) 3)
  (.seq (copyWordCell (C + 7) (C + 1))
  (.seq (copyWordCell (C + 8) C)
  (.seq (copyRuns C)
  (.seq (bumpCell (C + 10) (C + 10) (C + 8) 1)
  (.seq (storeWordDeref (C + 10) (C + 9) 1)
    (addConstCell (C + 6) (C + 6) 1))))))))))

private theorem rowListAppend_core {w C b k s : ℕ} {rows : List (List (ℕ × ℕ))}
    {row : List (ℕ × ℕ)} {m : Mem w}
    (ctrlB : C + 12 ≤ b) (ctrlS : C + 12 ≤ s)
    (sep : s + 3 * row.length ≤ b ∨
      b + k + 1 + 3 * (runsBefore rows rows.length + row.length) ≤ s)
    (room : rows.length < k)
    (fit : b + k + 1 + 3 * (runsBefore rows rows.length + row.length) < 2 ^ w)
    (srcFit : s + 3 * row.length < 2 ^ w)
    (list : RowListBuild74 m b k rows) (src : RunPairWords m s row)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w rows.length)))
    (sCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)))
    (rCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length))) :
    MemSpec (rowListAppend C) m fun c m' ↦
      RowListBuild74 m' b k (rows ++ [row]) ∧ RunPairWords m' s row ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (rows.length + 1))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length)) ∧
      Keeps (C + 12) (b + rows.length + 1)
        (b + k + 1 + 3 * (runsBefore rows rows.length + row.length)) m m' ∧
      Same 0 C m m' ∧ c ≤ 50 * row.length + 71 := by
  obtain ⟨len, -, hdr, words⟩ := list
  have h0 : Holds m (b + rows.length) (runsBefore rows rows.length) := hdr _ le_rfl
  unfold rowListAppend
  mstep bumpCell_spec (mult := 1) bCell iCell
  mstep derefWordCell_spec (p := b + rows.length) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (copyRuns_gen (src := s)
    (dst := b + k + 1 + 3 * runsBefore rows rows.length) (runs := row)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by cell_read) (by cell_read) (by cell_read)
    (runPairWords_of_same src (by rl_same) (by omega))) ?_
  rintro k₁ m₁ ⟨wordsNew, -, -, keep, same, hk₁⟩
  have keepAll : Keeps (C + 12) (b + k + 1 + 3 * runsBefore rows rows.length)
      (b + k + 1 + 3 * runsBefore rows rows.length + 3 * row.length) m m₁ :=
    Keeps.trans (by rl_keeps) (keep.mono (by omega) le_rfl le_rfl)
  have sameAll : Same 0 C m m₁ := Same.trans (by rl_same) same
  have k4 : m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) := by
    rw [keep.read (i := C + 4) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have k5 : m₁ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) := by
    rw [keep.read (i := C + 5) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have k6 : m₁ (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w rows.length)) := by
    rw [keep.read (i := C + 6) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have k7 : m₁ (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)) := by
    rw [keep.read (i := C + 7) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have k8 : m₁ (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length)) := by
    rw [keep.read (i := C + 8) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have k9 : m₁ (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (b + rows.length))) := by
    rw [keep.read (i := C + 9) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have k10 : m₁ (BitVec.ofNat w (C + 10)) =
      some (.word (BitVec.ofNat w (runsBefore rows rows.length))) := by
    rw [keep.read (i := C + 10) (by omega) (by omega) (Or.inl (by omega))]; cell_read
  have oldSame : Same b (b + k + 1 + 3 * runsBefore rows rows.length) m m₁ :=
    keepAll.same (by omega) (Or.inl le_rfl)
  have srcSame : Same s (s + 3 * row.length) m m₁ := keepAll.same (by omega) (by omega)
  mstep bumpCell_spec (mult := 1) k10 k8
  mstep storeWordDeref_spec (p := b + rows.length) (by cell_read) (by cell_read)
  mlast addConstCell_spec (by cell_read)
  have appLast := runsBefore_append_last rows row
  refine ⟨⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_, ?_⟩,
    runPairWords_of_same src (srcSame.trans (by rl_same)) (by omega),
    by cell_read, by cell_read, by cell_read, by cell_read, by cell_read, ?_,
    sameAll.trans (by rl_same), by omega⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i (rows.length + 1) with lt | ge
    · rw [runsBefore_append_le (by omega)]
      have := (hdr i (by omega)).of_same oldSame (by omega) (by omega) (by omega)
      cell_read [Holds]
    · obtain rfl : i = rows.length + 1 := by omega
      rw [appLast, show b + (rows.length + 1) = b + rows.length + 1 by omega]
      cell_read [Holds]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i rows.length with lt | ge
    · rw [List.getElem_append_left lt, runsBefore_append_le (by omega)]
      have e := runsBefore_succ lt
      have mo := runsBefore_mono (rows := rows) (show i + 1 ≤ rows.length by omega)
      refine runPairWords_of_same (words i lt) ((oldSame.mono (by omega) (by omega)).trans ?_)
        (by omega)
      rl_same
    · obtain rfl : i = rows.length := by omega
      rw [List.getElem_concat_length rfl, runsBefore_append_le le_rfl]
      exact runPairWords_of_same wordsNew (by rl_same) (by omega)
  · have := keepAll.mono (c' := C + 12) (lo' := b + rows.length + 1)
      (hi' := b + k + 1 + 3 * (runsBefore rows rows.length + row.length)) le_rfl (by omega)
      (by omega)
    rl_keeps

public theorem rowListAppend_spec_below {w C b k s : ℕ} {rows : List (List (ℕ × ℕ))}
    {row : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 12 ≤ s) (below : s + 3 * row.length ≤ b) (room : rows.length < k)
    (fit : b + k + 1 + 3 * (runsBefore rows rows.length + row.length) < 2 ^ w)
    (list : RowListBuild74 m b k rows) (src : RunPairWords m s row)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w rows.length)))
    (sCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)))
    (rCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length))) :
    MemSpec (rowListAppend C) m fun c m' ↦
      RowListBuild74 m' b k (rows ++ [row]) ∧ RunPairWords m' s row ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (rows.length + 1))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length)) ∧
      Keeps (C + 12) (b + rows.length + 1)
        (b + k + 1 + 3 * (runsBefore rows rows.length + row.length)) m m' ∧
      Same 0 C m m' ∧ c ≤ 50 * row.length + 71 :=
  rowListAppend_core (by omega) ctrl (Or.inl below) room fit (by omega) list src bCell kCell
    iCell sCell rCell

public theorem rowListAppend_spec_above {w C b k s : ℕ} {rows : List (List (ℕ × ℕ))}
    {row : List (ℕ × ℕ)} {m : Mem w}
    (ctrl : C + 12 ≤ b) (above : b + k + 1 + 3 * (runsBefore rows rows.length + row.length) ≤ s)
    (room : rows.length < k) (srcFit : s + 3 * row.length < 2 ^ w)
    (list : RowListBuild74 m b k rows) (src : RunPairWords m s row)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w rows.length)))
    (sCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)))
    (rCell : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length))) :
    MemSpec (rowListAppend C) m fun c m' ↦
      RowListBuild74 m' b k (rows ++ [row]) ∧ RunPairWords m' s row ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (rows.length + 1))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w s)) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w row.length)) ∧
      Keeps (C + 12) (b + rows.length + 1)
        (b + k + 1 + 3 * (runsBefore rows rows.length + row.length)) m m' ∧
      Same 0 C m m' ∧ c ≤ 50 * row.length + 71 :=
  rowListAppend_core ctrl (by omega) (Or.inr above) room (by omega) srcFit list src bCell kCell
    iCell sCell rCell

@[expose] public def rowListLocate (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 9) (C + 4) (C + 6) 1)
  (.seq (derefWordCell (C + 9) 0 (C + 10))
  (.seq (derefWordCell (C + 9) 1 (C + 11))
  (.seq (subCells C (C + 11) (C + 10))
  (.seq (bumpCell (C + 11) (C + 4) (C + 5) 1)
  (.seq (addConstCell (C + 11) (C + 11) 1)
    (bumpCell (C + 1) (C + 11) (C + 10) 3))))))

public theorem rowListLocate_spec {w C b k i : ℕ} {rows : List (List (ℕ × ℕ))} {m : Mem w}
    (ctrl : C + 12 ≤ b) (list : RowListBuild74 m b k rows) (hi : i < rows.length)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i))) :
    MemSpec (rowListLocate C) m fun c m' ↦
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w rows[i].length)) ∧
      m' (BitVec.ofNat w (C + 1)) =
        some (.word (BitVec.ofNat w (b + k + 1 + 3 * runsBefore rows i))) ∧
      RowListBuild74 m' b k rows ∧
      Keeps (C + 12) 0 0 m m' ∧ Same (C + 2) (C + 9) m m' ∧ Same 0 C m m' ∧ c = 53 := by
  have list0 := list
  obtain ⟨len, fitL, hdr, -⟩ := list
  have e := runsBefore_succ hi
  have mo := runsBefore_mono (rows := rows) (show i + 1 ≤ rows.length by omega)
  have h0 : Holds m (b + i) (runsBefore rows i) := hdr i (by omega)
  have h1 : Holds m (b + i + 1) (runsBefore rows (i + 1)) := hdr (i + 1) (by omega)
  unfold rowListLocate
  mstep bumpCell_spec (mult := 1) bCell iCell
  mstep derefWordCell_spec (p := b + i) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := b + i) (by cell_read) (by cell_read)
  mstep subCells_spec (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast bumpCell_spec (mult := 3) (by cell_read) (by cell_read)
  have ecount : runsBefore rows (i + 1) - runsBefore rows i = rows[i].length := by omega
  refine ⟨by cell_read [ecount], by cell_read, list0.of_same (by rl_same), by rl_keeps, by rl_same, by rl_same,
    rfl⟩

@[expose] public def rowListRead (C : ℕ) : Stmt :=
  .seq (rowListLocate C)
  (.seq (copyWordCell C (C + 8)) (.seq (copyWordCell (C + 7) (C + 2)) (copyRuns C)))

private theorem rowListRead_core {w C b k i d : ℕ} {rows : List (List (ℕ × ℕ))} {m : Mem w}
    (ctrl : C + 12 ≤ b) (ctrlD : C + 12 ≤ d) (list : RowListBuild74 m b k rows)
    (hi : i < rows.length)
    (sep : d + 3 * rows[i].length ≤ b ∨ b + k + 1 + 3 * runsBefore rows rows.length ≤ d)
    (dFit : d + 3 * rows[i].length < 2 ^ w)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)))
    (dCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d))) :
    MemSpec (rowListRead C) m fun c m' ↦
      RunPairWords m' d rows[i] ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w rows[i].length)) ∧
      RowListBuild74 m' b k rows ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d)) ∧
      Keeps (C + 12) d (d + 3 * rows[i].length) m m' ∧ Same 0 C m m' ∧
      c ≤ 50 * rows[i].length + 64 := by
  have fitL := list.2.1
  have e := runsBefore_succ hi
  have mo := runsBefore_mono (rows := rows) (show i + 1 ≤ rows.length by omega)
  have mi := runsBefore_mono (rows := rows) (show i ≤ rows.length by omega)
  unfold rowListRead
  refine MemSpec.bind (rowListLocate_spec ctrl list hi bCell kCell iCell) ?_
  rintro c₁ m₁ ⟨cnt, start, list₁, keep₁, mid₁, same₁, hc₁⟩
  have rowWords := list₁.row hi
  have d7 : m₁ (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d)) := by
    rw [mid₁.read (by omega) (by omega) (by omega)]; exact dCell
  have b4 : m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) := by
    rw [mid₁.read (by omega) (by omega) (by omega)]; exact bCell
  have k5 : m₁ (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) := by
    rw [mid₁.read (by omega) (by omega) (by omega)]; exact kCell
  have i6 : m₁ (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)) := by
    rw [mid₁.read (by omega) (by omega) (by omega)]; exact iCell
  mstep copyWordCell_spec cnt
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (copyRuns_gen (src := b + k + 1 + 3 * runsBefore rows i) (dst := d)
    (runs := rows[i]) (by omega) (by omega) (by omega) (by omega) dFit
    (by cell_read) (by cell_read) (by cell_read)
    (runPairWords_of_same rowWords (by rl_same) (by omega))) ?_
  rintro c₂ m₂ ⟨words, -, -, keep₂, same₂, hc₂⟩
  have listSame : Same b (b + k + 1 + 3 * runsBefore rows rows.length) m₁ m₂ :=
    Same.trans (by rl_same) (keep₂.same (by omega) (by omega))
  refine ⟨words, ?_, list₁.of_same listSame, ?_, ?_, ?_, ?_, ?_,
    same₁.trans (Same.trans (by rl_same) same₂), by omega⟩
  · rw [keep₂.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
  · rw [keep₂.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
  · rw [keep₂.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
  · rw [keep₂.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
  · rw [keep₂.read (by omega) (by omega) (Or.inl (by omega))]; cell_read
  · have k1 : Keeps (C + 12) d (d + 3 * rows[i].length) m m₁ := keep₁.of_empty
    have k2 := keep₂.mono (c' := C + 12) (by omega) le_rfl le_rfl
    exact Keeps.trans (Keeps.trans k1 (by rl_keeps)) k2

public theorem rowListRead_spec_below {w C b k i d : ℕ} {rows : List (List (ℕ × ℕ))}
    {m : Mem w} (ctrl : C + 12 ≤ d) (list : RowListBuild74 m b k rows) (hi : i < rows.length)
    (below : d + 3 * rows[i].length ≤ b)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)))
    (dCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d))) :
    MemSpec (rowListRead C) m fun c m' ↦
      RunPairWords m' d rows[i] ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w rows[i].length)) ∧
      RowListBuild74 m' b k rows ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d)) ∧
      Keeps (C + 12) d (d + 3 * rows[i].length) m m' ∧ Same 0 C m m' ∧
      c ≤ 50 * rows[i].length + 64 := by
  have fitL := list.2.1
  exact rowListRead_core (by omega) ctrl list hi (Or.inl below) (by omega) bCell kCell iCell dCell

public theorem rowListRead_spec_above {w C b k i d : ℕ} {rows : List (List (ℕ × ℕ))}
    {m : Mem w} (ctrl : C + 12 ≤ b) (list : RowListBuild74 m b k rows) (hi : i < rows.length)
    (above : b + k + 1 + 3 * runsBefore rows rows.length ≤ d)
    (dFit : d + 3 * rows[i].length < 2 ^ w)
    (bCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)))
    (kCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)))
    (iCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)))
    (dCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d))) :
    MemSpec (rowListRead C) m fun c m' ↦
      RunPairWords m' d rows[i] ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w rows[i].length)) ∧
      RowListBuild74 m' b k rows ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w b)) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w k)) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w d)) ∧
      Keeps (C + 12) d (d + 3 * rows[i].length) m m' ∧ Same 0 C m m' ∧
      c ≤ 50 * rows[i].length + 64 :=
  rowListRead_core ctrl (by omega) list hi (Or.inr above) dFit bCell kCell iCell dCell

#print axioms Keeps.of_empty
#print axioms runPairWords_iff
#print axioms canonicalRuns_length_le
#print axioms runsBefore_zero
#print axioms runsBefore_succ
#print axioms runsBefore_mono
#print axioms runsBefore_length
#print axioms runsBefore_append_le
#print axioms runsBefore_append_last
#print axioms RowListBuild74.row
#print axioms RowListBuild74.header
#print axioms RowListBuild74.of_same
#print axioms RowList74.of_same
#print axioms rowListCells_le
#print axioms rowListCells_le_slot
#print axioms rowListCells_le_wide
#print axioms rowListCells_sum_le
#print axioms StaticData74.pieceStart_add_card_le
#print axioms StaticData74.pieceRows74_length
#print axioms StaticData74.pieceRows74_getElem
#print axioms copyRuns_spec_down
#print axioms copyRuns_spec_apart
#print axioms rowListInit_spec
#print axioms rowListAppend_spec_below
#print axioms rowListAppend_spec_above
#print axioms rowListLocate_spec
#print axioms rowListRead_spec_below
#print axioms rowListRead_spec_above

end BaselineAudit
