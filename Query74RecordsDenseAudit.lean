module

public import Query74RecordsAudit
public import RankRunExpansionAudit
import all RealRam

namespace BaselineAudit
open UDG.Ram

section keys
variable {A : Type*} (start stop : A → ℕ) (xs : List A) (D : ℕ)

@[expose] public def denseKey74 (i : ℕ) : ℕ :=
  if i < 2 * xs.length then
    (if i % 2 = 0 then (xs.map start).getD (i / 2) 0 else (xs.map stop).getD (i / 2) 0)
  else if i = 2 * xs.length then 0 else D

@[expose] public def denseCuts74 : Finset ℕ :=
  ((List.range (2 * xs.length + 2)).map (denseKey74 start stop xs D)).toFinset

variable {start stop xs D}

public theorem denseKey74_start {j : ℕ} (h : j < xs.length) :
    denseKey74 start stop xs D (2 * j) = start xs[j] := by
  have c1 : 2 * j < 2 * xs.length := by omega
  have c2 : 2 * j % 2 = 0 := by omega
  have h2 : 2 * j / 2 = j := by omega
  simp only [denseKey74, c1, c2, ↓reduceIte, h2,
    List.getD_eq_getElem _ _ (by simpa using h : j < (xs.map start).length), List.getElem_map]

public theorem denseKey74_stop {j : ℕ} (h : j < xs.length) :
    denseKey74 start stop xs D (2 * j + 1) = stop xs[j] := by
  have c1 : 2 * j + 1 < 2 * xs.length := by omega
  have c2 : ¬(2 * j + 1) % 2 = 0 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp only [denseKey74, c1, c2, ↓reduceIte, h2,
    List.getD_eq_getElem _ _ (by simpa using h : j < (xs.map stop).length), List.getElem_map]

public theorem denseKey74_zero : denseKey74 start stop xs D (2 * xs.length) = 0 := by
  simp [denseKey74]

public theorem denseKey74_domain : denseKey74 start stop xs D (2 * xs.length + 1) = D := by
  simp [denseKey74]

public theorem denseKey74_cases {i : ℕ} (hi : i < 2 * xs.length + 2) :
    denseKey74 start stop xs D i = 0 ∨ denseKey74 start stop xs D i = D ∨
      ∃ r ∈ xs, start r = denseKey74 start stop xs D i ∨ stop r = denseKey74 start stop xs D i := by
  by_cases lo : i < 2 * xs.length
  · have hj : i / 2 < xs.length := by omega
    right; right
    refine ⟨xs[i / 2], List.getElem_mem hj, ?_⟩
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · left
      have := denseKey74_start (start := start) (stop := stop) (D := D) hj
      rw [show 2 * (i / 2) = i by omega] at this
      exact this.symm
    · right
      have := denseKey74_stop (start := start) (stop := stop) (D := D) hj
      rw [show 2 * (i / 2) + 1 = i by omega] at this
      exact this.symm
  · rcases (show i = 2 * xs.length ∨ i = 2 * xs.length + 1 by omega) with e | e
    · subst e; exact Or.inl denseKey74_zero
    · subst e; exact Or.inr (Or.inl denseKey74_domain)

public theorem mem_denseCuts74_iff_key {x : ℕ} :
    x ∈ denseCuts74 start stop xs D ↔ ∃ i < 2 * xs.length + 2, denseKey74 start stop xs D i = x := by
  simp [denseCuts74]

public theorem mem_denseCuts74 {x : ℕ} :
    x ∈ denseCuts74 start stop xs D ↔ x = 0 ∨ x = D ∨ ∃ r ∈ xs, start r = x ∨ stop r = x := by
  rw [mem_denseCuts74_iff_key]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases denseKey74_cases (start := start) (stop := stop) (D := D) hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | ⟨r, hr, h⟩)
    · exact ⟨_, by omega, denseKey74_zero⟩
    · exact ⟨_, by omega, denseKey74_domain⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
      rcases h with h | h
      · exact ⟨2 * j, by omega, (denseKey74_start hj).trans h⟩
      · exact ⟨2 * j + 1, by omega, (denseKey74_stop hj).trans h⟩

public theorem denseCuts74_eq_rankCuts [DecidableEq A] :
    denseCuts74 start stop xs D = rankCuts xs.toFinset D start stop := by
  ext x
  rw [mem_denseCuts74]
  simp only [rankCuts, Finset.mem_insert, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro (h | h | ⟨r, hr, h | h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨r, hr, h⟩))
  · rintro (h | h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨r, hr, Or.inl h⟩)
    · exact Or.inr (Or.inr ⟨r, hr, Or.inr h⟩)

public theorem denseCuts74_zero : 0 ∈ denseCuts74 start stop xs D :=
  mem_denseCuts74.mpr (Or.inl rfl)

public theorem denseCuts74_terminal : D ∈ denseCuts74 start stop xs D :=
  mem_denseCuts74.mpr (Or.inr (Or.inl rfl))

public theorem denseCuts74_allCuts {r : A} (hr : r ∈ xs) :
    start r ∈ denseCuts74 start stop xs D ∧ stop r ∈ denseCuts74 start stop xs D :=
  ⟨mem_denseCuts74.mpr (Or.inr (Or.inr ⟨r, hr, Or.inl rfl⟩)),
    mem_denseCuts74.mpr (Or.inr (Or.inr ⟨r, hr, Or.inr rfl⟩))⟩

public theorem denseCuts74_card : (denseCuts74 start stop xs D).card ≤ 2 * xs.length + 2 := by
  unfold denseCuts74
  exact (List.toFinset_card_le _).trans (by simp)

public theorem denseKey74_le (domain : ∀ r ∈ xs, start r ≤ D ∧ stop r ≤ D) {i : ℕ}
    (hi : i < 2 * xs.length + 2) : denseKey74 start stop xs D i ≤ D := by
  rcases denseKey74_cases (start := start) (stop := stop) (D := D) hi with h | h | ⟨r, hr, h | h⟩
  · omega
  · omega
  · rw [← h]; exact (domain r hr).1
  · rw [← h]; exact (domain r hr).2

end keys

public theorem rankCutIndex_lt_card {cuts : Finset ℕ} {x : ℕ} (hx : x ∈ cuts) :
    rankCutIndex cuts x < cuts.card := by
  rw [rankCutIndex, ← Finset.orderIsoOfFin_symm_apply cuts rfl ⟨x, hx⟩]
  exact Fin.isLt _

public theorem rankCutValue_rankCutIndex {cuts : Finset ℕ} {x : ℕ} (hx : x ∈ cuts) :
    rankCutValue cuts (rankCutIndex cuts x) = x := by
  obtain ⟨mem, idx⟩ := rankCutValue_mem_index (rankCutIndex_lt_card hx)
  exact le_antisymm ((rankCutIndex_le_iff mem hx).mp idx.le) ((rankCutIndex_le_iff hx mem).mp idx.ge)

public theorem rankCutIndex_succ {cuts : Finset ℕ} {a b : ℕ} (ha : a ∈ cuts) (hb : b ∈ cuts)
    (lt : a < b) (adjacent : ∀ c ∈ cuts, a < c → b ≤ c) :
    rankCutIndex cuts b = rankCutIndex cuts a + 1 := by
  have ab := (rankCutIndex_lt_iff ha hb).mpr lt
  have bc := rankCutIndex_lt_card hb
  obtain ⟨cm, ci⟩ := rankCutValue_mem_index (cuts := cuts) (i := rankCutIndex cuts a + 1) (by omega)
  have ac : a < rankCutValue cuts (rankCutIndex cuts a + 1) :=
    (rankCutIndex_lt_iff ha cm).mp (by omega)
  have bLe := (rankCutIndex_le_iff hb cm).mpr (adjacent _ cm ac)
  omega

public theorem rankCutIndex_eq_zero {cuts : Finset ℕ} {a : ℕ} (ha : a ∈ cuts)
    (least : ∀ c ∈ cuts, a ≤ c) : rankCutIndex cuts a = 0 := by
  by_contra ne
  have lt := rankCutIndex_lt_card ha
  obtain ⟨cm, ci⟩ := rankCutValue_mem_index (cuts := cuts) (i := 0) (by omega)
  have := (rankCutIndex_lt_iff cm ha).mp (by omega)
  exact absurd (least _ cm) (not_le.mpr this)

public theorem rankCutIndex_add_one_eq_card {cuts : Finset ℕ} {a : ℕ} (ha : a ∈ cuts)
    (greatest : ∀ c ∈ cuts, c ≤ a) : rankCutIndex cuts a + 1 = cuts.card := by
  have lt := rankCutIndex_lt_card ha
  by_contra ne
  obtain ⟨cm, ci⟩ :=
    rankCutValue_mem_index (cuts := cuts) (i := rankCutIndex cuts a + 1) (by omega)
  have := (rankCutIndex_lt_iff ha cm).mp (by omega)
  exact absurd (greatest _ cm) (not_le.mpr this)

section dense
variable {A : Type*} {start stop : A → ℕ} {xs : List A} {D : ℕ}

public theorem denseCuts74_len_le (domain : ∀ r ∈ xs, start r ≤ D ∧ stop r ≤ D) :
    rankCutIndex (denseCuts74 start stop xs D) D ≤ 2 * xs.length + 1 := by
  have e := rankCutIndex_add_one_eq_card (denseCuts74_terminal (start := start) (stop := stop)
    (xs := xs)) (fun c hc ↦ by
      obtain ⟨i, hi, rfl⟩ := mem_denseCuts74_iff_key.mp hc
      exact denseKey74_le domain hi)
  have := denseCuts74_card (start := start) (stop := stop) (xs := xs) (D := D)
  omega

public theorem denseCuts74_len_pos (pos : 0 < D) :
    0 < rankCutIndex (denseCuts74 start stop xs D) D := by
  have := (rankCutIndex_lt_iff (denseCuts74_zero (start := start) (stop := stop) (xs := xs)
    (D := D)) denseCuts74_terminal).mpr pos
  omega

public theorem denseCuts74_proper {r : A} (hr : r ∈ xs) (proper : start r < stop r) :
    rankCutIndex (denseCuts74 start stop xs D) (start r) <
      rankCutIndex (denseCuts74 start stop xs D) (stop r) :=
  (rankCutIndex_lt_iff (denseCuts74_allCuts hr).1 (denseCuts74_allCuts hr).2).mpr proper

public theorem denseCuts74_endpoint_le (domain : ∀ r ∈ xs, start r ≤ D ∧ stop r ≤ D) {r : A}
    (hr : r ∈ xs) :
    rankCutIndex (denseCuts74 start stop xs D) (start r) ≤
        rankCutIndex (denseCuts74 start stop xs D) D ∧
      rankCutIndex (denseCuts74 start stop xs D) (stop r) ≤
        rankCutIndex (denseCuts74 start stop xs D) D :=
  ⟨(rankCutIndex_le_iff (denseCuts74_allCuts hr).1 denseCuts74_terminal).mpr (domain r hr).1,
    (rankCutIndex_le_iff (denseCuts74_allCuts hr).2 denseCuts74_terminal).mpr (domain r hr).2⟩

end dense

section sorted
variable {cuts : Finset ℕ} {v : ℕ → ℕ} {k : ℕ}

private theorem sorted74_mem (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x) {r : ℕ} (hr : r < k) :
    v r ∈ cuts :=
  (memIff _).mpr ⟨r, hr, rfl⟩

private theorem sorted74_first (mono : ∀ r r', r ≤ r' → r' < k → v r ≤ v r')
    (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x) (hk : 0 < k) : rankCutIndex cuts (v 0) = 0 :=
  rankCutIndex_eq_zero (sorted74_mem memIff hk) fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := (memIff c).mp hc
    exact mono 0 r (Nat.zero_le _) hr

private theorem sorted74_next (mono : ∀ r r', r ≤ r' → r' < k → v r ≤ v r')
    (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x) {r : ℕ} (hr : r + 1 < k) (ne : v r ≠ v (r + 1)) :
    rankCutIndex cuts (v (r + 1)) = rankCutIndex cuts (v r) + 1 := by
  have le := mono r (r + 1) (by omega) hr
  refine rankCutIndex_succ (sorted74_mem memIff (by omega)) (sorted74_mem memIff hr) (by omega) ?_
  intro c hc lt
  obtain ⟨s, hs, rfl⟩ := (memIff c).mp hc
  by_cases h : s ≤ r
  · exact absurd (mono s r h (by omega)) (by omega)
  · exact mono (r + 1) s (by omega) hs

private theorem sorted74_last (mono : ∀ r r', r ≤ r' → r' < k → v r ≤ v r')
    (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x) (hk : 0 < k) :
    rankCutIndex cuts (v (k - 1)) + 1 = cuts.card :=
  rankCutIndex_add_one_eq_card (sorted74_mem memIff (by omega)) fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := (memIff c).mp hc
    exact mono r (k - 1) (by omega) (by omega)

@[expose] public def dense74K (cuts : Finset ℕ) (v : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 0 then 0 else rankCutIndex cuts (v (r - 1)) + 1

@[expose] public def dense74Last (D : ℕ) (v : ℕ → ℕ) (r : ℕ) : ℕ :=
  if r = 0 then D + 1 else v (r - 1)

private theorem dense74_step {D : ℕ} (mono : ∀ r r', r ≤ r' → r' < k → v r ≤ v r')
    (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x) (vle : ∀ r < k, v r ≤ D) {r : ℕ} (hr : r < k) :
    (if v r = dense74Last D v r then 1 else 0) ≤ dense74K cuts v r ∧
      dense74K cuts v r + 1 - (if v r = dense74Last D v r then 1 else 0) =
        rankCutIndex cuts (v r) + 1 := by
  rcases r with _ | s
  · have h0 := sorted74_first mono memIff hr
    have := vle 0 hr
    have ne : ¬v 0 = D + 1 := by omega
    have l0 : dense74Last D v 0 = D + 1 := rfl
    have k0 : dense74K cuts v 0 = 0 := rfl
    rw [l0, k0, h0]
    split_ifs
    omega
  · simp only [dense74Last, dense74K, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases e : v (s + 1) = v s
    · simp only [e, ↓reduceIte]
      omega
    · simp only [e, ↓reduceIte]
      rw [sorted74_next mono memIff hr (Ne.symm e)]
      omega

private theorem sorted74_card (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x) : cuts.card ≤ k := by
  have sub : cuts ⊆ (Finset.range k).image v := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := (memIff x).mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr)
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

end sorted

public theorem CacheRecordWords.get {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} : ∀ {xs : List A} {base : ℕ},
    CacheRecordWords m start stop center base xs → ∀ j (h : j < xs.length),
      Holds m (base + 4 * j) (start xs[j]) ∧ Holds m (base + 4 * j + 1) (stop xs[j]) ∧
      m (BitVec.ofNat w (base + 4 * j + 2)) = some (.real (center xs[j]).1) ∧
      m (BitVec.ofNat w (base + 4 * j + 3)) = some (.real (center xs[j]).2)
  | [], _, _, j, h => absurd h (by simp)
  | r :: rs, base, ⟨h0, h1, h2, h3, rest⟩, j, h => by
    cases j with
    | zero => exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3⟩
    | succ j =>
      have := CacheRecordWords.get rest j (by simpa using h)
      rw [show base + 4 * (j + 1) = base + 4 + 4 * j by ring]
      simpa using this

public theorem CacheRecordWords.of_get {w : ℕ} {A : Type*} {m : Mem w} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} : ∀ {xs : List A} {base : ℕ},
    (∀ j (h : j < xs.length),
      Holds m (base + 4 * j) (start xs[j]) ∧ Holds m (base + 4 * j + 1) (stop xs[j]) ∧
      m (BitVec.ofNat w (base + 4 * j + 2)) = some (.real (center xs[j]).1) ∧
      m (BitVec.ofNat w (base + 4 * j + 3)) = some (.real (center xs[j]).2)) →
    CacheRecordWords m start stop center base xs
  | [], _, _ => trivial
  | r :: rs, base, h => by
    obtain ⟨a, b, c, d⟩ := h 0 (by simp)
    refine ⟨by simpa using a, by simpa using b, by simpa using c, by simpa using d,
      CacheRecordWords.of_get fun j hj ↦ ?_⟩
    have := h (j + 1) (by simpa using hj)
    rw [show base + 4 * (j + 1) = base + 4 + 4 * j by ring] at this
    simpa using this

private theorem dense74Eq_eval {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .eq (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a = b then 1 else 0))) := by
  by_cases h : a = b
  · subst h
    simp [evalWordBinary, comparisonWord]
  · have ne : BitVec.ofNat w a ≠ BitVec.ofNat w b := by
      intro e
      have := congrArg BitVec.toNat e
      simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [evalWordBinary, comparisonWord, ne, h]

private theorem dense74EqCells_spec {w : ℕ} {m : Mem w} {dst aSlot bSlot a b e : ℕ}
    (aCell : Holds m aSlot a) (bCell : Holds m bSlot b) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (he : e = if a = b then 1 else 0)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .eq dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w e)))) := by
  subst he
  exact order74OpCells_spec aCell bCell (dense74Eq_eval ha hb) aFits bFits dstFits

@[expose] public def dense74Setup (C : ℕ) : Stmt :=
  .seq (order74OpCells .add C (C + 15) (C + 15))
  (.seq (addConstCell C C 2)
  (.seq (order74OpCells .sub (C + 1) C C)
  (.seq (copyWordCell 231 (C + 2))
  (.seq (copyWordCell 231 (C + 3))
  (.seq (order74OpCells .add (C + 4) 194 194)
  (.seq (order74OpCells .add (C + 4) (C + 4) 194)
  (.seq (order74OpCells .add (C + 5) (C + 2) C)
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (order74OpCells .add (C + 6) (C + 5) C)
  (.seq (addConstCell (C + 6) (C + 6) 3)
  (.seq (order74OpCells .add (C + 7) (C + 6) C) (addConstCell (C + 7) (C + 7) 2))))))))))))

@[expose] public def dense74GatherBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 21) 0 (C + 23))
  (.seq (storeWordDeref (C + 23) (C + 22) 0)
  (.seq (derefWordCell (C + 21) 1 (C + 23))
  (.seq (storeWordDeref (C + 23) (C + 22) 1)
  (.seq (addConstCell (C + 21) (C + 21) 4)
  (.seq (addConstCell (C + 22) (C + 22) 2) (subConstCell (C + 20) (C + 20) 1))))))

@[expose] public def dense74Gather (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 15) (C + 20))
  (.seq (copyWordCell (C + 16) (C + 21))
  (.seq (copyWordCell (C + 2) (C + 22))
  (.seq (whileCell (C + 20) (dense74GatherBody C))
  (.seq (order74OpCells .sub (C + 23) C C)
  (.seq (storeWordDeref (C + 23) (C + 22) 0) (storeWordDeref (C + 17) (C + 22) 1))))))

@[expose] public def dense74DedupBody (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 27) (C + 7) (C + 26))
  (.seq (order74OpCells .add (C + 27) (C + 27) C)
  (.seq (order74OpCells .add (C + 27) (C + 27) C)
  (.seq (derefWordCell (C + 27) 0 (C + 23))
  (.seq (order74OpCells .eq (C + 24) (C + 23) (C + 25))
  (.seq (addConstCell (C + 19) (C + 19) 1)
  (.seq (subCells (C + 19) (C + 19) (C + 24))
  (.seq (order74OpCells .add (C + 27) (C + 18) (C + 19))
  (.seq (subConstCell (C + 27) (C + 27) 1)
  (.seq (storeWordDeref (C + 23) (C + 27) 0)
  (.seq (subConstCell (C + 24) (C + 19) 1)
  (.seq (order74OpCells .add (C + 27) (C + 7) (C + 26))
  (.seq (storeWordDeref (C + 24) (C + 27) 0)
  (.seq (copyWordCell (C + 23) (C + 25))
  (.seq (addConstCell (C + 26) (C + 26) 1) (subConstCell (C + 20) (C + 20) 1)))))))))))))))

@[expose] public def dense74Dedup (C : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 20))
  (.seq (order74OpCells .sub (C + 19) C C)
  (.seq (order74OpCells .sub (C + 26) C C)
  (.seq (addConstCell (C + 25) (C + 17) 1) (whileCell (C + 20) (dense74DedupBody C)))))

@[expose] public def dense74RewriteBody (C : ℕ) : Stmt :=
  .seq (derefWordCell (C + 22) 0 (C + 23))
  (.seq (order74OpCells .add (C + 27) (C + 7) (C + 23))
  (.seq (derefWordCell (C + 27) 0 (C + 24))
  (.seq (storeWordDeref (C + 24) (C + 21) 0)
  (.seq (derefWordCell (C + 22) 1 (C + 23))
  (.seq (order74OpCells .add (C + 27) (C + 7) (C + 23))
  (.seq (derefWordCell (C + 27) 0 (C + 24))
  (.seq (storeWordDeref (C + 24) (C + 21) 1)
  (.seq (addConstCell (C + 21) (C + 21) 4)
  (.seq (addConstCell (C + 22) (C + 22) 2) (subConstCell (C + 20) (C + 20) 1))))))))))

@[expose] public def dense74Rewrite (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 15) (C + 20))
  (.seq (copyWordCell (C + 16) (C + 21))
  (.seq (order74OpCells .add (C + 22) (C + 7) C) (whileCell (C + 20) (dense74RewriteBody C))))

@[expose] public def query74DenseProgram (C : ℕ) : Stmt :=
  .seq (dense74Setup C) (.seq (dense74Gather C)
    (.seq (order74SortProgram C) (.seq (dense74Dedup C) (dense74Rewrite C))))

private theorem dense74Setup_spec {w C N ℓ S : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ 192) (big : 256 < 2 ^ w)
    (c15 : Holds m (C + 15) N) (cl : Holds m 194 ℓ) (cs : Holds m 231 S) :
    MemSpec (dense74Setup C) m fun c m' ↦
      m' (BitVec.ofNat w C) = some (.word (BitVec.ofNat w (2 * N + 2))) ∧
      m' (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w 0)) ∧
      m' (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w S)) ∧
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w S)) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (3 * ℓ))) ∧
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (S + (2 * N + 2) + 1))) ∧
      m' (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w (S + 2 * (2 * N + 2) + 4))) ∧
      m' (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w (S + 3 * (2 * N + 2) + 6))) ∧
      Keeps (C + 8) 0 0 m m' ∧ Same 0 C m m' ∧ c ≤ 81 := by
  unfold dense74Setup
  mstep order74AddCells_spec c15 c15
  mstep addConstCell_spec (by cell_read)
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
  refine ⟨by cell_read [show N + N + 2 = 2 * N + 2 by omega], by cell_read, by cell_read,
    by cell_read, by cell_read [show ℓ + ℓ + ℓ = 3 * ℓ by omega],
    by cell_read [show S + (N + N + 2) + 1 = S + (2 * N + 2) + 1 by omega],
    by cell_read [show S + (N + N + 2) + 1 + (N + N + 2) + 3 = S + 2 * (2 * N + 2) + 4 by omega],
    by cell_read [show S + (N + N + 2) + 1 + (N + N + 2) + 3 + (N + N + 2) + 2 =
      S + 3 * (2 * N + 2) + 6 by omega], ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

private theorem dense74GatherBody_spec {w C p q j x y : ℕ} {m : Mem w}
    (lowQ : C + 32 ≤ q) (qp : q + 2 ≤ p) (fits : p + 4 < 2 ^ w)
    (c20 : Holds m (C + 20) (j + 1)) (c21 : Holds m (C + 21) p) (c22 : Holds m (C + 22) q)
    (rx : Holds m p x) (ry : Holds m (p + 1) y) :
    MemSpec (dense74GatherBody C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w (p + 4))) ∧
      m' (BitVec.ofNat w (C + 22)) = some (.word (BitVec.ofNat w (q + 2))) ∧
      m' (BitVec.ofNat w q) = some (.word (BitVec.ofNat w x)) ∧
      m' (BitVec.ofNat w (q + 1)) = some (.word (BitVec.ofNat w y)) ∧
      Keeps (C + 32) q (q + 2) m m' ∧ Same 0 (C + 20) m m' ∧ c ≤ 46 := by
  unfold dense74GatherBody
  mstep derefWordCell_spec (off := 0) c21 (by simpa using rx)
  mstep storeWordDeref_spec (off := 0) (p := q) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (p := p) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := q) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := j + 1) (by cell_read)
  refine ⟨by cell_read [Nat.add_sub_cancel], by cell_read, by cell_read, by cell_read,
    by cell_read, ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

private theorem dense74Gather_spec {w C N S recBase D : ℕ} {A : Type*} {start stop : A → ℕ}
    {center : A → ℝ × ℝ} {xs : List A} {m : Mem w}
    (len : xs.length = N) (lowS : C + 32 ≤ S) (recAbove : S + 2 * N + 2 ≤ recBase)
    (fits : recBase + 4 * N < 2 ^ w)
    (c0 : Holds m C (2 * N + 2)) (c2 : Holds m (C + 2) S) (c15 : Holds m (C + 15) N)
    (c16 : Holds m (C + 16) recBase) (c17 : Holds m (C + 17) D)
    (recs : CacheRecordWords m start stop center recBase xs) :
    MemSpec (dense74Gather C) m fun c m' ↦
      (∀ i, i < 2 * N + 2 → m' (BitVec.ofNat w (S + i)) =
        some (.word (BitVec.ofNat w (denseKey74 start stop xs D i)))) ∧
      Keeps (C + 32) S (S + 2 * N + 2) m m' ∧ Same 0 (C + 20) m m' ∧ c ≤ 50 * N + 36 := by
  have get := recs.get
  unfold dense74Gather
  mstep copyWordCell_spec c15
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)

  refine MemSpec.bind (MemSpec.countdown_const (c := 46)
    (fun j m' ↦ j ≤ N ∧ m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w (recBase + 4 * (N - j)))) ∧
      m' (BitVec.ofNat w (C + 22)) = some (.word (BitVec.ofNat w (S + 2 * (N - j)))) ∧
      (∀ t, t < 2 * (N - j) → m' (BitVec.ofNat w (S + t)) =
        some (.word (BitVec.ofNat w (denseKey74 start stop xs D t)))) ∧
      Keeps (C + 32) S (S + 2 * N + 2) m m' ∧ Same 0 (C + 20) m m') (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hp, hq, done, keep, same⟩
    generalize hd : N - (j + 1) = d at hp hq done
    have hdN : d < xs.length := by omega
    obtain ⟨g0, g1, -, -⟩ := get d hdN
    have rx : Holds m₁ (recBase + 4 * d) (start xs[d]) := by
      rw [Holds, keep.read (by omega) (by omega) (Or.inr (by omega))]; exact g0
    have ry : Holds m₁ (recBase + 4 * d + 1) (stop xs[d]) := by
      rw [Holds, keep.read (by omega) (by omega) (Or.inr (by omega))]; exact g1
    refine MemSpec.mono (dense74GatherBody_spec (by omega) (by omega) (by omega) hc hp hq rx ry) ?_
    rintro c m₂ ⟨d20, d21, d22, dx, dy, keep2, same2, cost⟩
    refine ⟨⟨by omega, d20, ?_, ?_, ?_, ?_, same.trans same2⟩, cost⟩
    · rw [show N - j = d + 1 by omega, show recBase + 4 * (d + 1) = recBase + 4 * d + 4 by ring]
      exact d21
    · rw [show N - j = d + 1 by omega, show S + 2 * (d + 1) = S + 2 * d + 2 by ring]
      exact d22
    · intro t ht
      by_cases e0 : t = 2 * d
      · subst e0
        rw [denseKey74_start hdN]
        exact dx
      · by_cases e1 : t = 2 * d + 1
        · subst e1
          rw [denseKey74_stop hdN, show S + (2 * d + 1) = S + 2 * d + 1 by ring]
          exact dy
        · rw [keep2.read (by omega) (by omega) (by omega)]
          exact done t (by omega)
    · exact keep.trans (keep2.mono le_rfl (by omega) (by omega))
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self, Nat.mul_zero],
      by cell_read [Nat.sub_self, Nat.mul_zero], fun t ht ↦ by omega, ?_, ?_⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c₁ m₁ ⟨⟨-, -, -, hq, done, keep, same⟩, cost⟩
    rw [Nat.sub_zero] at hq done
    mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read [same.read])
      (by cell_read [same.read]) (by simp [evalWordBinary])
    mstep storeWordDeref_spec (off := 0) (p := S + 2 * N) (by cell_read) (by cell_read)
    mlast storeWordDeref_spec (off := 1) (p := S + 2 * N) (by cell_read [same.read])
      (by cell_read)
    have z : denseKey74 start stop xs D (2 * N) = 0 := by rw [← len]; exact denseKey74_zero
    have dm : denseKey74 start stop xs D (2 * N + 1) = D := by rw [← len]; exact denseKey74_domain
    refine ⟨?_, ?_, ?_, by omega⟩
    · intro i hi
      by_cases e0 : i = 2 * N
      · subst e0
        rw [z]
        cell_read
      · by_cases e1 : i = 2 * N + 1
        · subst e1
          rw [dm, show S + (2 * N + 1) = S + 2 * N + 1 by ring]
          cell_read
        · have := done i (by omega)
          cell_read
    · intro i fi ci wi
      cell_read [keep.read]
    · intro i fi li ui
      cell_read [same.read]

syntax "hold_read" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| hold_read) => `(tactic| ((try simp only [Holds]); cell_read))
  | `(tactic| hold_read [$ls,*]) => `(tactic| ((try simp only [Holds]); cell_read [$ls,*]))

private theorem dense74DedupBody_spec {w C k out cb r j K last v e : ℕ} {m : Mem w}
    (lowO : C + 32 ≤ out) (cbAbove : out + 3 * k ≤ cb) (fits : cb + k < 2 ^ w) (hr : r < k)
    (vLt : v < 2 ^ w) (lastLt : last < 2 ^ w) (he : e = if v = last then 1 else 0)
    (eK : e ≤ K) (Kk : K - e < k)
    (c0 : Holds m C k) (c7 : Holds m (C + 7) out) (c18 : Holds m (C + 18) cb)
    (c19 : Holds m (C + 19) K) (c20 : Holds m (C + 20) (j + 1)) (c25 : Holds m (C + 25) last)
    (c26 : Holds m (C + 26) r) (rv : Holds m (out + r + k + k) v) :
    MemSpec (dense74DedupBody C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 19)) = some (.word (BitVec.ofNat w (K + 1 - e))) ∧
      m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 25)) = some (.word (BitVec.ofNat w v)) ∧
      m' (BitVec.ofNat w (C + 26)) = some (.word (BitVec.ofNat w (r + 1))) ∧
      m' (BitVec.ofNat w (cb + (K - e))) = some (.word (BitVec.ofNat w v)) ∧
      m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w (K - e))) ∧
      (∀ i, i < 2 ^ w → C + 32 ≤ i → i ≠ cb + (K - e) → i ≠ out + r →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      Same 0 (C + 19) m m' ∧ c ≤ 104 := by
  have e1 : e ≤ 1 := by rw [he]; split <;> omega
  unfold dense74DedupBody
  mstep order74AddCells_spec c7 c26
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := out + r + k + k) (by cell_read) (by cell_read)
  mstep dense74EqCells_spec (a := v) (b := last) (by hold_read) (by hold_read) vLt lastLt he
  mstep addConstCell_spec (by cell_read)
  mstep subCells_spec (a := K + 1) (b := e) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep subConstCell_spec (a := cb + (K + 1 - e)) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := cb + (K - e)) (by cell_read)
    (by cell_read [show cb + (K + 1 - e) - 1 = cb + (K - e) by omega])
  mstep subConstCell_spec (a := K + 1 - e) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := out + r) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := j + 1) (by cell_read)
  refine ⟨by cell_read, by cell_read [Nat.add_sub_cancel], by cell_read, by cell_read,
    by cell_read, by cell_read [show K + 1 - e - 1 = K - e by omega], ?_, ?_, by omega⟩
  · intro i fi ci n1 n2
    cell_read
  · intro i fi li ui
    cell_read

private theorem dense74Dedup_spec {w C k out cb D : ℕ} {cuts : Finset ℕ} {v : ℕ → ℕ}
    {m : Mem w}
    (lowO : C + 32 ≤ out) (cbAbove : out + 3 * k ≤ cb) (fits : cb + k < 2 ^ w)
    (Dfit : D + 1 < 2 ^ w) (hk : 0 < k)
    (mono : ∀ r r', r ≤ r' → r' < k → v r ≤ v r') (memIff : ∀ x, x ∈ cuts ↔ ∃ r < k, v r = x)
    (vle : ∀ r < k, v r ≤ D)
    (c0 : Holds m C k) (c7 : Holds m (C + 7) out) (c17 : Holds m (C + 17) D)
    (c18 : Holds m (C + 18) cb) (vals : ∀ r < k, Holds m (out + 2 * k + r) (v r)) :
    MemSpec (dense74Dedup C) m fun c m' ↦
      Holds m' (C + 19) cuts.card ∧
      (∀ i < cuts.card, Holds m' (cb + i) (rankCutValue cuts i)) ∧
      (∀ r < k, Holds m' (out + r) (rankCutIndex cuts (v r))) ∧
      (∀ i, i < 2 ^ w → C + 32 ≤ i → (i < out ∨ out + k ≤ i) → (i < cb ∨ cb + k ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      Same 0 (C + 19) m m' ∧ c ≤ 108 * k + 27 := by
  have card := sorted74_card memIff
  unfold dense74Dedup
  mstep copyWordCell_spec c0
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  mstep addConstCell_spec (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 104)
    (fun j m' ↦ j ≤ k ∧ Holds m' (C + 20) j ∧ Holds m' (C + 26) (k - j) ∧
      Holds m' (C + 19) (dense74K cuts v (k - j)) ∧
      Holds m' (C + 25) (dense74Last D v (k - j)) ∧
      (∀ i < dense74K cuts v (k - j), Holds m' (cb + i) (rankCutValue cuts i)) ∧
      (∀ r < k - j, Holds m' (out + r) (rankCutIndex cuts (v r))) ∧
      (∀ i, i < 2 ^ w → C + 32 ≤ i → (i < out ∨ out + k ≤ i) → (i < cb ∨ cb + k ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      Same 0 (C + 19) m m') (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hr, hK, hL, cutsOk, dOk, frame, same⟩
    generalize hrr : k - (j + 1) = r at hr hK hL cutsOk dOk
    have hrk : r < k := by omega
    obtain ⟨eK, eq⟩ := dense74_step (cuts := cuts) (D := D) mono memIff vle hrk
    generalize he : (if v r = dense74Last D v r then 1 else 0) = e at eK eq
    have idxLt := rankCutIndex_lt_card (sorted74_mem memIff hrk)
    have vr := vle r hrk
    have lastLe : dense74Last D v r ≤ D + 1 := by
      unfold dense74Last
      split
      · omega
      · have := vle (r - 1) (by omega)
        omega
    have rv : Holds m₁ (out + r + k + k) (v r) := by
      rw [Holds, frame _ (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega)),
        show out + r + k + k = out + 2 * k + r by ring]
      exact vals r hrk
    refine MemSpec.mono (dense74DedupBody_spec (K := dense74K cuts v r)
      (last := dense74Last D v r) (v := v r) (e := e) lowO cbAbove fits hrk
      (by omega) (by omega) he.symm eK (by omega)
      ((same.read (by omega) (by omega) (by omega)).trans c0)
      ((same.read (by omega) (by omega) (by omega)).trans c7)
      ((same.read (by omega) (by omega) (by omega)).trans c18) hK hc hL hr rv) ?_
    rintro c m₂ ⟨d19, d20, d25, d26, dcut, dd, frame2, same2, cost⟩
    have kj : k - j = r + 1 := by omega
    have Knext : dense74K cuts v (r + 1) = rankCutIndex cuts (v r) + 1 := by
      simp [dense74K]
    have Lnext : dense74Last D v (r + 1) = v r := by simp [dense74Last]
    have Kidx : dense74K cuts v r - e = rankCutIndex cuts (v r) := by omega
    rw [Kidx] at dcut dd frame2
    refine ⟨⟨by omega, d20, ?_, ?_, ?_, ?_, ?_, ?_, same.trans same2⟩, cost⟩
    · rw [kj]; exact d26
    · rw [kj, Knext, ← eq]; exact d19
    · rw [kj, Lnext]; exact d25
    · intro i hi
      rw [kj, Knext] at hi
      by_cases ei : i = rankCutIndex cuts (v r)
      · subst ei
        rw [Holds, rankCutValue_rankCutIndex (sorted74_mem memIff hrk)]
        exact dcut
      · rw [Holds, frame2 _ (by omega) (by omega) (by omega) (by omega)]
        exact cutsOk i (by omega)
    · intro r' hr'
      rw [kj] at hr'
      by_cases er : r' = r
      · subst er
        exact dd
      · rw [Holds, frame2 _ (by omega) (by omega) (by omega) (by omega)]
        exact dOk r' (by omega)
    · intro i fi ci w1 w2
      rw [frame2 i fi ci (by omega) (by omega)]
      exact frame i fi ci w1 w2
  · have k0 : dense74K cuts v (k - k) = 0 := by simp [dense74K]
    have l0 : dense74Last D v (k - k) = D + 1 := by simp [dense74Last]
    refine ⟨le_rfl, by hold_read, by hold_read [Nat.sub_self], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k0]; hold_read
    · rw [l0]; hold_read
    · intro i hi
      rw [k0] at hi
      omega
    · intro r hr
      omega
    · intro i fi ci w1 w2
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, hK, -, cutsOk, dOk, frame, same⟩, cost⟩
    have last := sorted74_last mono memIff hk
    have kk : dense74K cuts v (k - 0) = cuts.card := by
      simp only [dense74K, Nat.sub_zero, show k ≠ 0 by omega, ↓reduceIte]
      exact last
    rw [kk] at hK cutsOk
    rw [Nat.sub_zero] at dOk
    exact ⟨hK, cutsOk, dOk, frame, same, by omega⟩

private theorem dense74RewriteBody_spec {w C out p q j x0 x1 d0 d1 : ℕ} {m : Mem w}
    (lowO : C + 32 ≤ out) (qo : out ≤ q) (hq : q + 2 ≤ p) (h0 : out + x0 < p) (h1 : out + x1 < p)
    (fits : p + 4 < 2 ^ w)
    (c7 : Holds m (C + 7) out) (c20 : Holds m (C + 20) (j + 1)) (c21 : Holds m (C + 21) p)
    (c22 : Holds m (C + 22) q) (r0 : Holds m q x0) (r1 : Holds m (q + 1) x1)
    (e0 : Holds m (out + x0) d0) (e1 : Holds m (out + x1) d1) :
    MemSpec (dense74RewriteBody C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 20)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 21)) = some (.word (BitVec.ofNat w (p + 4))) ∧
      m' (BitVec.ofNat w (C + 22)) = some (.word (BitVec.ofNat w (q + 2))) ∧
      m' (BitVec.ofNat w p) = some (.word (BitVec.ofNat w d0)) ∧
      m' (BitVec.ofNat w (p + 1)) = some (.word (BitVec.ofNat w d1)) ∧
      Keeps (C + 32) p (p + 2) m m' ∧ Same 0 (C + 20) m m' ∧ c ≤ 74 := by
  have qLow : C + 32 ≤ q := by omega
  unfold dense74RewriteBody
  mstep derefWordCell_spec (off := 0) c22 (by simpa using r0)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := out + x0) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 1) (p := q) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := out + x1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := p) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := j + 1) (by cell_read)
  refine ⟨by cell_read [Nat.add_sub_cancel], by cell_read, by cell_read, by cell_read,
    by cell_read, ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

private theorem dense74Rewrite_spec {w C k N out recBase : ℕ} {A : Type*}
    {start stop s' t' : A → ℕ} {center : A → ℝ × ℝ} {xs : List A} {dense : ℕ → ℕ} {m : Mem w}
    (len : xs.length = N) (hk : k = 2 * N + 2) (lowO : C + 32 ≤ out)
    (recAbove : out + 3 * k ≤ recBase) (fits : recBase + 4 * N < 2 ^ w)
    (c0 : Holds m C k) (c7 : Holds m (C + 7) out) (c15 : Holds m (C + 15) N)
    (c16 : Holds m (C + 16) recBase)
    (inv : ∀ i < k, ∃ r < k, Holds m (out + k + i) r ∧ Holds m (out + r) (dense i))
    (hs : ∀ j (h : j < xs.length), dense (2 * j) = s' xs[j])
    (ht : ∀ j (h : j < xs.length), dense (2 * j + 1) = t' xs[j])
    (recs : CacheRecordWords m start stop center recBase xs) :
    MemSpec (dense74Rewrite C) m fun c m' ↦
      CacheRecordWords m' s' t' center recBase xs ∧
      Keeps (C + 32) recBase (recBase + 4 * N) m m' ∧ Same 0 (C + 20) m m' ∧
      c ≤ 78 * N + 18 := by
  have get := recs.get
  unfold dense74Rewrite
  mstep copyWordCell_spec c15
  mstep copyWordCell_spec (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 74)
    (fun j m' ↦ j ≤ N ∧ Holds m' (C + 20) j ∧ Holds m' (C + 21) (recBase + 4 * (N - j)) ∧
      Holds m' (C + 22) (out + k + 2 * (N - j)) ∧
      (∀ j' (h : j' < xs.length), j' < N - j →
        Holds m' (recBase + 4 * j') (s' xs[j']) ∧ Holds m' (recBase + 4 * j' + 1) (t' xs[j'])) ∧
      (∀ j' (h : j' < xs.length),
        m' (BitVec.ofNat w (recBase + 4 * j' + 2)) = some (.real (center xs[j']).1) ∧
        m' (BitVec.ofNat w (recBase + 4 * j' + 3)) = some (.real (center xs[j']).2)) ∧
      Keeps (C + 32) recBase (recBase + 4 * N) m m' ∧ Same 0 (C + 20) m m')
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hp, hq, done, reals, keep, same⟩
    generalize hd : N - (j + 1) = d at hp hq done
    have hdN : d < xs.length := by omega
    obtain ⟨x0, x0k, i0, j0⟩ := inv (2 * d) (by omega)
    obtain ⟨x1, x1k, i1, j1⟩ := inv (2 * d + 1) (by omega)
    have rd (a v : ℕ) (h : Holds m a v) (ha : C + 32 ≤ a) (hb : a < recBase) : Holds m₁ a v := by
      rw [Holds, keep.read (by omega) ha (Or.inl hb)]; exact h
    refine MemSpec.mono (dense74RewriteBody_spec (d0 := dense (2 * d)) (d1 := dense (2 * d + 1))
      lowO (by omega) (by omega) (by omega) (by omega) (by omega)
      ((same.read (by omega) (by omega) (by omega)).trans c7) hc hp hq
      (rd _ _ i0 (by omega) (by omega))
      (rd _ _ (by rw [show out + k + 2 * d + 1 = out + k + (2 * d + 1) by ring]; exact i1)
        (by omega) (by omega))
      (rd _ _ j0 (by omega) (by omega)) (rd _ _ j1 (by omega) (by omega))) ?_
    rintro c m₂ ⟨d20, d21, d22, dp, dq, keep2, same2, cost⟩
    have Nj : N - j = d + 1 := by omega
    refine ⟨⟨by omega, d20, ?_, ?_, ?_, ?_, ?_, same.trans same2⟩, cost⟩
    · rw [Nj, show recBase + 4 * (d + 1) = recBase + 4 * d + 4 by ring]; exact d21
    · rw [Nj, show out + k + 2 * (d + 1) = out + k + 2 * d + 2 by ring]; exact d22
    · intro j' h hj'
      rw [Nj] at hj'
      by_cases e : j' = d
      · subst e
        rw [← hs j' h, ← ht j' h]
        exact ⟨dp, dq⟩
      · obtain ⟨a, b⟩ := done j' h (by omega)
        refine ⟨?_, ?_⟩
        · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact a
        · rw [Holds, keep2.read (by omega) (by omega) (by omega)]; exact b
    · intro j' h
      obtain ⟨a, b⟩ := reals j' h
      refine ⟨?_, ?_⟩
      · rw [keep2.read (by omega) (by omega) (by omega)]; exact a
      · rw [keep2.read (by omega) (by omega) (by omega)]; exact b
    · exact keep.trans (keep2.mono le_rfl (by omega) (by omega))
  · refine ⟨le_rfl, by hold_read, by hold_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero],
      by hold_read [Nat.sub_self, Nat.mul_zero, Nat.add_zero], fun j' h hj' ↦ by omega, ?_, ?_, ?_⟩
    · intro j' h
      obtain ⟨-, -, a, b⟩ := get j' h
      exact ⟨by cell_read, by cell_read⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, -, done, reals, keep, same⟩, cost⟩
    refine ⟨CacheRecordWords.of_get fun j' h ↦ ?_, keep, same, by omega⟩
    obtain ⟨a, b⟩ := done j' h (by omega)
    exact ⟨a, b, reals j' h⟩

public theorem query74Dense_spec {w C N D S cb recBase ℓ : ℕ} {A : Type*}
    {start stop : A → ℕ} {center : A → ℝ × ℝ} {xs : List A} {m : Mem w}
    (len : xs.length = N) (ctrl : C + 32 ≤ low74Dir) (sortLow : cstackBase ≤ S)
    (cutAbove : S + 6 * (2 * N + 2) + 6 ≤ cb) (recAbove : cb + (2 * N + 2) ≤ recBase)
    (fits : recBase + 4 * N < 2 ^ w) (digits : 3 * ℓ ≤ w)
    (keyRoom : (D + 1) * (2 * N + 2) ≤ 2 ^ (3 * ℓ))
    (domain : ∀ r ∈ xs, start r ≤ D ∧ stop r ≤ D)
    (recs : CacheRecordWords m start stop center recBase xs)
    (nCell : Holds m (C + 15) N) (rCell : Holds m (C + 16) recBase) (dCell : Holds m (C + 17) D)
    (cCell : Holds m (C + 18) cb) (clogCell : Holds m dir74Clog ℓ)
    (sortCell : Holds m (dir74Base .sort) S) :
    MemSpec (query74DenseProgram C) m fun c m' ↦
      CacheRecordWords m' (rankCutIndex (denseCuts74 start stop xs D) ∘ start)
        (rankCutIndex (denseCuts74 start stop xs D) ∘ stop) center recBase xs ∧
      Holds m' (C + 19) (denseCuts74 start stop xs D).card ∧
      (∀ i < (denseCuts74 start stop xs D).card,
        Holds m' (cb + i) (rankCutValue (denseCuts74 start stop xs D) i)) ∧
      Same (C + 14) (C + 19) m m' ∧ Same 0 C m m' ∧ Keeps (C + 32) S (recBase + 4 * N) m m' ∧
      Same (S + 6 * (2 * N + 2) + 6) cb m m' ∧ Same (cb + (2 * N + 2)) recBase m m' ∧
      c ≤ 229 * (2 * N + 3) * (3 * ℓ + 1) + 350 * N + 400 := by
  have dirC : dir74Clog = 194 := rfl
  have dirS : dir74Base .sort = 231 := rfl
  rw [dirC] at clogCell
  rw [dirS] at sortCell
  unfold low74Dir at ctrl
  unfold cstackBase at sortLow
  have pow : 2 ^ (3 * ℓ) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have Dfit : D + 1 < 2 ^ w := by nlinarith
  have big : 256 < 2 ^ w := by omega
  have cardLe : (denseCuts74 start stop xs D).card ≤ 2 * N + 2 := len ▸ denseCuts74_card
  have keysFit : ∀ i, i < 2 * N + 2 →
      (denseKey74 start stop xs D i * 0 + denseKey74 start stop xs D i) * (2 * N + 2) + i <
        2 ^ (3 * ℓ) := by
    intro i hi
    have le := denseKey74_le domain (show i < 2 * xs.length + 2 by omega)
    rw [show denseKey74 start stop xs D i * 0 + denseKey74 start stop xs D i =
      denseKey74 start stop xs D i by ring]
    calc _ < (denseKey74 start stop xs D i + 1) * (2 * N + 2) := by nlinarith
      _ ≤ (D + 1) * (2 * N + 2) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := keyRoom
  unfold query74DenseProgram

  refine MemSpec.bind (dense74Setup_spec ctrl big nCell clogCell sortCell) ?_
  rintro c₁ m₁ ⟨s0, s1, s2, s3, s4, s5, s6, s7, keep₁, same₁, cost₁⟩
  have up₁ (i : ℕ) (fi : i < 2 ^ w) (ci : C + 8 ≤ i) :
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    keep₁ i fi ci (Or.inr (Nat.zero_le _))
  have recs₁ : CacheRecordWords m₁ start stop center recBase xs :=
    CacheRecordWords.of_same (fun i fi li ui ↦ up₁ i fi (by omega)) (by omega) recs

  refine MemSpec.bind (dense74Gather_spec (D := D) len (by omega) (by omega) fits s0 s2
    ((up₁ (C + 15) (by omega) (by omega)).trans nCell)
    ((up₁ (C + 16) (by omega) (by omega)).trans rCell)
    ((up₁ (C + 17) (by omega) (by omega)).trans dCell) recs₁) ?_
  rintro c₂ m₂ ⟨keys, keep₂, same₂, cost₂⟩
  have rd₂ (i : ℕ) (hi : i < C + 20) : m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) :=
    same₂.read (by omega) (by omega) hi

  refine MemSpec.bind (order74Sort_spec (k := 2 * N + 2) (s := 0) (A := S) (B := S) (R := 3 * ℓ)
    (a := S + (2 * N + 2) + 1) (b := S + 2 * (2 * N + 2) + 4)
    (out := S + 3 * (2 * N + 2) + 6)
    (hi := denseKey74 start stop xs D) (lo := denseKey74 start stop xs D)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits keysFit
    ((rd₂ C (by omega)).trans s0) ((rd₂ (C + 1) (by omega)).trans s1)
    ((rd₂ (C + 2) (by omega)).trans s2) ((rd₂ (C + 3) (by omega)).trans s3)
    ((rd₂ (C + 4) (by omega)).trans s4) ((rd₂ (C + 5) (by omega)).trans s5)
    ((rd₂ (C + 6) (by omega)).trans s6) ((rd₂ (C + 7) (by omega)).trans s7) keys keys) ?_
  rintro c₃ m₃ ⟨ord, hord, outs, same₃, frame₃, cost₃⟩
  have ordLen : ord.length = 2 * N + 2 := hord.length
  let v : ℕ → ℕ := fun r ↦ denseKey74 start stop xs D (ord.getD r 0)
  have vget (r : ℕ) (h : r < ord.length) : v r = denseKey74 start stop xs D ord[r] := by
    simp only [v, List.getD_eq_getElem _ _ h]
  have mono : ∀ r r', r ≤ r' → r' < 2 * N + 2 → v r ≤ v r' := by
    intro r r' le lt
    rcases Nat.eq_or_lt_of_le le with e | e
    · rw [e]
    · have p := List.pairwise_iff_getElem.mp hord.2 r r' (by omega) (by omega) e
      rw [vget r (by omega), vget r' (by omega)]
      unfold StableBefore at p
      simp only [Nat.mul_zero, Nat.zero_add] at p
      omega
  have memIff : ∀ x, x ∈ denseCuts74 start stop xs D ↔ ∃ r < 2 * N + 2, v r = x := by
    intro x
    rw [mem_denseCuts74_iff_key, len]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have mem : i ∈ ord := hord.1.mem_iff.mpr (List.mem_range.mpr hi)
      obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp mem
      exact ⟨r, by omega, by rw [vget r hr, e]⟩
    · rintro ⟨r, hr, rfl⟩
      have mem := List.mem_range.mp
        (hord.1.mem_iff.mp (List.getElem_mem (show r < ord.length by omega)))
      exact ⟨ord[r]'(by omega), mem, (vget r (by omega)).symm⟩
  have vle : ∀ r < 2 * N + 2, v r ≤ D := by
    intro r hr
    have mem := List.mem_range.mp
      (hord.1.mem_iff.mp (List.getElem_mem (show r < ord.length by omega)))
    rw [vget r (by omega)]
    exact denseKey74_le domain (by omega)
  have vals : ∀ r < 2 * N + 2,
      Holds m₃ (S + 3 * (2 * N + 2) + 6 + 2 * (2 * N + 2) + r) (v r) := by
    intro r hr
    have := (outs r (by omega)).2.2
    rw [show denseKey74 start stop xs D ord[r] * 0 + denseKey74 start stop xs D ord[r] =
      denseKey74 start stop xs D ord[r] by ring, ← vget r (by omega)] at this
    exact this
  have rd₃ (i : ℕ) (hi : i < C + 8) : m₃ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    same₃.read (by omega) (by omega) hi
  have up₃ (i : ℕ) (fi : i < 2 ^ w) (ci : C + 14 ≤ i) (hi : i < S) :
      m₃ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    frame₃ i fi ci (Or.inl (by omega)) (Or.inl (by omega))

  refine MemSpec.bind (dense74Dedup_spec (k := 2 * N + 2) (out := S + 3 * (2 * N + 2) + 6)
    (cb := cb) (D := D) (cuts := denseCuts74 start stop xs D) (v := v) (by omega) (by omega)
    (by omega) Dfit (by omega) mono memIff vle
    ((rd₃ C (by omega)).trans ((rd₂ C (by omega)).trans s0))
    ((rd₃ (C + 7) (by omega)).trans ((rd₂ (C + 7) (by omega)).trans s7))
    ((up₃ (C + 17) (by omega) (by omega) (by omega)).trans ((rd₂ (C + 17) (by omega)).trans
      ((up₁ (C + 17) (by omega) (by omega)).trans dCell)))
    ((up₃ (C + 18) (by omega) (by omega) (by omega)).trans ((rd₂ (C + 18) (by omega)).trans
      ((up₁ (C + 18) (by omega) (by omega)).trans cCell))) vals) ?_
  rintro c₄ m₄ ⟨kc, cutv, dv, frame₄, same₄, cost₄⟩
  have rd₄ (i : ℕ) (hi : i < C + 19) : m₄ (BitVec.ofNat w i) = m₃ (BitVec.ofNat w i) :=
    same₄.read (by omega) (by omega) hi

  have recSame : Same recBase (recBase + 4 * xs.length) m₁ m₄ := by
    intro i fi li ui
    rw [frame₄ i fi (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
      frame₃ i fi (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
      keep₂.read fi (by omega) (Or.inr (by omega))]
  have recs₄ : CacheRecordWords m₄ start stop center recBase xs :=
    CacheRecordWords.of_same recSame (by omega) recs₁

  refine MemSpec.mono (dense74Rewrite_spec (k := 2 * N + 2) (out := S + 3 * (2 * N + 2) + 6)
    (dense := fun i ↦ rankCutIndex (denseCuts74 start stop xs D) (denseKey74 start stop xs D i))
    (s' := rankCutIndex (denseCuts74 start stop xs D) ∘ start)
    (t' := rankCutIndex (denseCuts74 start stop xs D) ∘ stop) len rfl (by omega) (by omega) fits
    ((rd₄ C (by omega)).trans ((rd₃ C (by omega)).trans ((rd₂ C (by omega)).trans s0)))
    ((rd₄ (C + 7) (by omega)).trans ((rd₃ (C + 7) (by omega)).trans
      ((rd₂ (C + 7) (by omega)).trans s7)))
    ((rd₄ (C + 15) (by omega)).trans ((up₃ (C + 15) (by omega) (by omega) (by omega)).trans
      ((rd₂ (C + 15) (by omega)).trans ((up₁ (C + 15) (by omega) (by omega)).trans nCell))))
    ((rd₄ (C + 16) (by omega)).trans ((up₃ (C + 16) (by omega) (by omega) (by omega)).trans
      ((rd₂ (C + 16) (by omega)).trans ((up₁ (C + 16) (by omega) (by omega)).trans rCell))))
    ?_ ?_ ?_ recs₄) ?_
  · intro i hi
    have mem : i ∈ ord := hord.1.mem_iff.mpr (List.mem_range.mpr hi)
    obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp mem
    refine ⟨r, by omega, ?_, ?_⟩
    · have := (outs r hr).2.1
      rw [e] at this
      rw [Holds, frame₄ _ (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))]
      exact this
    · have := dv r (by omega)
      rw [vget r hr, e] at this
      exact this
  · intro j h
    show rankCutIndex (denseCuts74 start stop xs D) (denseKey74 start stop xs D (2 * j)) =
      rankCutIndex (denseCuts74 start stop xs D) (start xs[j])
    rw [denseKey74_start h]
  · intro j h
    show rankCutIndex (denseCuts74 start stop xs D) (denseKey74 start stop xs D (2 * j + 1)) =
      rankCutIndex (denseCuts74 start stop xs D) (stop xs[j])
    rw [denseKey74_stop h]
  rintro c₅ m₅ ⟨recs₅, keep₅, same₅, cost₅⟩
  have rd₅ (i : ℕ) (hi : i < C + 20) : m₅ (BitVec.ofNat w i) = m₄ (BitVec.ofNat w i) :=
    same₅.read (by omega) (by omega) hi
  have sortCost : (20 * (2 * N + 2) + 23) * (3 * ℓ) + 186 * (2 * N + 2) + 41 ≤
      229 * (2 * N + 3) * (3 * ℓ + 1) := by
    nlinarith [Nat.zero_le (N * ℓ)]
  refine ⟨recs₅, (rd₅ (C + 19) (by omega)).trans kc, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    rw [Holds, keep₅.read (by omega) (by omega) (Or.inl (by omega))]
    exact cutv i hi
  · intro i fi li ui
    rw [rd₅ i (by omega), rd₄ i (by omega), up₃ i fi (by omega) (by omega), rd₂ i (by omega),
      up₁ i fi (by omega)]
  · intro i fi li ui
    rw [rd₅ i (by omega), rd₄ i (by omega), rd₃ i (by omega), rd₂ i (by omega),
      same₁.read fi li ui]
  · intro i fi ci wi
    rw [keep₅.read fi ci (by omega),
      frame₄ i fi ci (by omega) (by omega), frame₃ i fi (by omega) (by omega) (by omega),
      keep₂.read fi ci (by omega), up₁ i fi (by omega)]
  · intro i fi li ui
    rw [keep₅.read fi (by omega) (Or.inl (by omega)),
      frame₄ i fi (by omega) (Or.inr (by omega)) (Or.inl ui),
      frame₃ i fi (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
      keep₂.read fi (by omega) (Or.inr (by omega)), up₁ i fi (by omega)]
  · intro i fi li ui
    rw [keep₅.read fi (by omega) (Or.inl ui),
      frame₄ i fi (by omega) (Or.inr (by omega)) (Or.inr li),
      frame₃ i fi (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
      keep₂.read fi (by omega) (Or.inr (by omega)), up₁ i fi (by omega)]

public theorem query74Dense_low_frame {w S top : ℕ} {m m' : Mem w}
    (keep : Keeps (128 + 32) S top m m') (high : cstackBase ≤ S) : Same 160 256 m m' :=
  keep.same le_rfl (Or.inl (by unfold cstackBase at high; omega))

public theorem query74Dense_room {n N D : ℕ} (hD : D ≤ n) (hN : 2 * N ≤ n ^ 2 + 3 * n) :
    (D + 1) * (2 * N + 2) ≤ 2 ^ (3 * Nat.clog 2 (n + 2)) ∧
      3 * Nat.clog 2 (n + 2) ≤ wordWidth 96 n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  refine ⟨?_, by unfold wordWidth; omega⟩
  rw [pow_mul']
  calc (D + 1) * (2 * N + 2) ≤ (n + 1) * (n ^ 2 + 3 * n + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (n + 2) ^ 3 := by nlinarith
    _ ≤ (2 ^ Nat.clog 2 (n + 2)) ^ 3 := Nat.pow_le_pow_left nP 3

#print axioms denseKey74_start
#print axioms denseKey74_stop
#print axioms denseKey74_zero
#print axioms denseKey74_domain
#print axioms denseKey74_cases
#print axioms mem_denseCuts74_iff_key
#print axioms mem_denseCuts74
#print axioms denseCuts74_eq_rankCuts
#print axioms denseCuts74_zero
#print axioms denseCuts74_terminal
#print axioms denseCuts74_allCuts
#print axioms denseCuts74_card
#print axioms denseKey74_le
#print axioms rankCutIndex_lt_card
#print axioms rankCutValue_rankCutIndex
#print axioms rankCutIndex_succ
#print axioms rankCutIndex_eq_zero
#print axioms rankCutIndex_add_one_eq_card
#print axioms denseCuts74_len_le
#print axioms denseCuts74_len_pos
#print axioms denseCuts74_proper
#print axioms denseCuts74_endpoint_le
#print axioms CacheRecordWords.get
#print axioms CacheRecordWords.of_get
#print axioms query74Dense_spec
#print axioms query74Dense_low_frame
#print axioms query74Dense_room

end BaselineAudit
