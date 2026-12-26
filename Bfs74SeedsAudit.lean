module

public import Bfs74CellAudit

namespace BaselineAudit
open UDG.Ram Set

section seed
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}

public theorem bs74_seedDist_le {k : ℕ} {v : Fin n} : seedDist G S k v ≤ n := by
  unfold seedDist
  split_ifs with h
  · exact (seedLayer_lt (@Nat.find_spec _ (Classical.decPred _) h).2).le
  · exact le_rfl

public theorem bs74_reached_iff {V : Type*} {G : SimpleGraph V} {S : Set V} {k : ℕ} {v : V} :
    reachedBySeeds G S k v ↔ ∃ j ≤ k, seedLayer G S j v := by
  constructor
  · intro r
    by_contra hn
    exact not_reachedBySeeds_iff.mpr (fun j hj l ↦ hn ⟨j, hj, l⟩) r
  · rintro ⟨j, hj, l⟩
    obtain ⟨s, hs, d⟩ := l.1
    exact ⟨s, hs, d.trans (by exact_mod_cast hj)⟩

public theorem bs74_seedDist_eq_iff {k j : ℕ} {v : Fin n} (hj : j < n) :
    seedDist G S k v = j ↔ j ≤ k ∧ seedLayer G S j v := by
  constructor
  · intro e
    unfold seedDist at e
    split_ifs at e with h
    · have spec := @Nat.find_spec _ (Classical.decPred _) h
      rw [e] at spec
      exact spec
    · omega
  · rintro ⟨le, layer⟩
    exact seedDist_eq_of_seedLayer layer le

public theorem bs74_seedDist_eq_n_iff {k : ℕ} {v : Fin n} :
    seedDist G S k v = n ↔ ¬reachedBySeeds G S k v := by
  constructor
  · intro e r
    have := (seedDist_lt_iff (G := G) (seeds := S) (k := k) (v := v)).mpr
      (bs74_reached_iff.mp r)
    omega
  · exact seedDist_eq_of_not_reached

open Classical in

public theorem bs74_seedDist_succ {i : ℕ} {v : Fin n} :
    seedDist G S (i + 1) v = if seedLayer G S (i + 1) v then i + 1 else seedDist G S i v := by
  by_cases r : reachedBySeeds G S i v
  · obtain ⟨j, hj, l⟩ := bs74_reached_iff.mp r
    have nl : ¬seedLayer G S (i + 1) v := fun l' ↦ by
      have := seedLayer_unique l l'
      omega
    rw [if_neg nl, seedDist_eq_of_seedLayer l (by omega), seedDist_eq_of_seedLayer l hj]
  · by_cases l : seedLayer G S (i + 1) v
    · rw [if_pos l, seedDist_eq_of_seedLayer l le_rfl]
    · rw [if_neg l, seedDist_eq_of_not_reached r, seedDist_eq_of_not_reached]
      rw [not_reachedBySeeds_iff] at r ⊢
      intro j hj lj
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · exact r j (by omega) lj
      · obtain rfl : j = i + 1 := by omega
        exact l lj

public theorem bs74_seedDist_zero {mask : Fin n → ℕ} (v : Fin n) :
    seedDist G (maskSeeds mask) 0 v = if mask v = 1 then 0 else n := by
  split_ifs with h
  · exact seedDist_eq_of_seedLayer (seedLayer_zero_iff.mpr h) le_rfl
  · refine seedDist_eq_of_not_reached (not_reachedBySeeds_iff.mpr fun j hj l ↦ ?_)
    obtain rfl : j = 0 := by omega
    exact h (seedLayer_zero_iff.mp l : v ∈ maskSeeds mask)

end seed

public theorem bs74_seedLayer_exists_of_le {V : Type*} {G : SimpleGraph V} {S : Set V} {i : ℕ} :
    ∀ {j : ℕ} {v : V}, seedLayer G S j v → i ≤ j → ∃ u, seedLayer G S i u := by
  intro j
  induction j with
  | zero =>
    intro v h hij
    obtain rfl : i = 0 := by omega
    exact ⟨v, h⟩
  | succ j ih =>
    intro v h hij
    rcases Nat.lt_or_ge i (j + 1) with lt | ge
    · obtain ⟨-, u, lu, -⟩ := seedLayer_succ_iff.mp h
      exact ih lu (by omega)
    · obtain rfl : i = j + 1 := by omega
      exact ⟨v, h⟩

public theorem bs74_seedDist_eq_of_empty {n : ℕ} {G : SimpleGraph (Fin n)} {S : Set (Fin n)}
    {i k : ℕ} (hik : i ≤ k) (empty : ∀ u, ¬seedLayer G S i u) (v : Fin n) :
    seedDist G S k v = seedDist G S i v := by
  by_cases ex : ∃ j ≤ k, seedLayer G S j v
  · obtain ⟨j, hj, l⟩ := ex
    have lt : j < i := by
      by_contra ge
      obtain ⟨u, lu⟩ := bs74_seedLayer_exists_of_le (i := i) l (by omega)
      exact empty u lu
    rw [seedDist_eq_of_seedLayer l hj, seedDist_eq_of_seedLayer l (by omega)]
  · rw [seedDist_eq_of_not_reached (not_reachedBySeeds_iff.mpr fun j hj l ↦ ex ⟨j, hj, l⟩),
      seedDist_eq_of_not_reached (not_reachedBySeeds_iff.mpr fun j hj l ↦ ex ⟨j, by omega, l⟩)]

open Classical in

public theorem bs74_cellSize_eq {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) (c : Fin D.C) :
    D.cellSize c = (Finset.univ.filter fun v ↦ halfUnitCell (point v) = D.cellAt c).card := by
  unfold CellDict74.cellSize
  congr 1
  apply Finset.filter_congr
  intro v _
  constructor
  · intro e
    rw [← valid.cellAt_cellOf v, e]
  · intro e
    exact valid.cellAt_inj ((valid.cellAt_cellOf v).trans e)

section layer
variable {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n) (mask : Fin n → ℕ)

def bs74New (i : ℕ) (T : List (Fin D.C)) (v : Fin n) : Prop :=
  mask v ≠ 2 ∧
    ¬reachedBySeeds (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v ∧
    ∃ c ∈ T, D.cellOf v = c ∨ ∃ r, D.cellOf r = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i r ∧
      (maskedGraph (thresholdGraph point 1) mask).Adj r v

open Classical in

noncomputable def bs74Dist (i : ℕ) (T : List (Fin D.C)) (v : Fin n) : ℕ :=
  if bs74New point D mask i T v then i + 1
  else seedDist (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v

open Classical in

noncomputable def bs74Cells (j : ℕ) : Finset (Fin D.C) :=
  Finset.univ.filter fun c ↦ ∃ v, D.cellOf v = c ∧
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) j v

open Classical in

noncomputable def bs74Red (x : ℤ × ℤ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ halfUnitCell (point v) = x ∧
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) j v).card

open Classical in

noncomputable def bs74PC (i : ℕ) (c : Fin D.C) : ℕ :=
  bfsPairCost74 8000 400 150 (D.cellSize c) (bs74Red point mask (D.cellAt c) i)
    (cellOffs74.map fun d ↦ ((D.cellAt c, i), d))
    (fun b ↦ (Finset.univ.filter fun v ↦ halfUnitCell (point v) = b.1.1 + b.2).card)
    (fun _ ↦ bs74Red point mask (D.cellAt c) i)

variable {point D mask}

theorem bs74_mem_cells {j : ℕ} {c : Fin D.C} :
    c ∈ bs74Cells point D mask j ↔ ∃ v, D.cellOf v = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) j v := by
  classical
  unfold bs74Cells
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem bs74New_layer (valid : D.Valid point) {i : ℕ} {T : List (Fin D.C)}
    (hT : ∀ c ∈ T, ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u)
    {v : Fin n} (h : bs74New point D mask i T v) :
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v := by
  obtain ⟨alive, unseen, c, hc, same | ⟨r, -, lr, adj⟩⟩ := h
  · obtain ⟨u, hu, lu⟩ := hT c hc
    have ne : u ≠ v := by
      rintro rfl
      exact unseen lu.1
    have cell : halfUnitCell (point u) = halfUnitCell (point v) :=
      (valid.cellOf_eq_iff u v).mp (hu.trans same.symm)
    exact seedLayer_succ_iff.mpr ⟨unseen, u, lu,
      maskedGraph_adj_of_halfUnitCell_eq (maskedSeedLayer_survives lu) alive ne cell⟩
  · exact seedLayer_succ_iff.mpr ⟨unseen, r, lr, adj⟩

theorem bs74New_all (valid : D.Valid point) {i : ℕ} {T : List (Fin D.C)}
    (hT : ∀ c, c ∈ T ↔ ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u) (v : Fin n) :
    bs74New point D mask i T v ↔
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v := by
  constructor
  · exact bs74New_layer valid (fun c hc ↦ (hT c).mp hc)
  · intro l
    obtain ⟨unseen, u, lu, adj⟩ := seedLayer_succ_iff.mp l
    exact ⟨adj.2.2, unseen, D.cellOf u, (hT _).mpr ⟨u, rfl, lu⟩, Or.inr ⟨u, rfl, lu, adj⟩⟩

theorem bs74Dist_le {i : ℕ} (hi : i < n) (T : List (Fin D.C)) (v : Fin n) :
    bs74Dist point D mask i T v ≤ n := by
  unfold bs74Dist
  split
  · omega
  · exact bs74_seedDist_le

theorem bs74Dist_eq_i {i : ℕ} (hi : i < n) {T : List (Fin D.C)} {r : Fin n} :
    bs74Dist point D mask i T r = i ↔
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i r := by
  unfold bs74Dist
  split
  next h =>
    refine ⟨fun e ↦ by omega, fun l ↦ absurd l.1 h.2.1⟩
  next h =>
    rw [bs74_seedDist_eq_iff hi]
    exact ⟨fun h ↦ h.2, fun l ↦ ⟨le_rfl, l⟩⟩

theorem bs74Dist_eq_n (valid : D.Valid point) {i : ℕ} {T : List (Fin D.C)}
    (hT : ∀ c ∈ T, ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u) {v : Fin n} :
    bs74Dist point D mask i T v = n ↔ ¬bs74New point D mask i T v ∧
      ¬reachedBySeeds (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v := by
  unfold bs74Dist
  split
  next h =>
    have := seedLayer_lt (bs74New_layer valid hT h)
    exact ⟨fun e ↦ by omega, fun h' ↦ absurd h h'.1⟩
  next h =>
    rw [bs74_seedDist_eq_n_iff]
    exact ⟨fun h' ↦ ⟨h, h'⟩, fun h' ↦ h'.2⟩

theorem bs74_cellNew_iff (valid : D.Valid point) {i : ℕ} (hi : i < n) {T : List (Fin D.C)}
    (hT : ∀ c ∈ T, ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u)
    {c : Fin D.C} {v : Fin n} :
    cellNew74 point D mask (bs74Dist point D mask i T) c i v ↔
      ¬bs74New point D mask i T v ∧ mask v ≠ 2 ∧
      ¬reachedBySeeds (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v ∧
      (D.cellOf v = c ∨ ∃ r, D.cellOf r = c ∧
        seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i r ∧
        (maskedGraph (thresholdGraph point 1) mask).Adj r v) := by
  unfold cellNew74
  rw [bs74Dist_eq_n valid hT]
  have red : ∀ r, (D.cellOf r = c ∧ mask r ≠ 2 ∧ bs74Dist point D mask i T r = i) ↔
      (D.cellOf r = c ∧
        seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i r) := by
    intro r
    rw [bs74Dist_eq_i hi]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, maskedSeedLayer_survives h.2, h.2⟩⟩
  constructor
  · rintro ⟨⟨a, b⟩, alive, h | ⟨r, hr, adj⟩⟩
    · exact ⟨a, alive, b, Or.inl h⟩
    · exact ⟨a, alive, b, Or.inr ⟨r, ((red r).mp hr).1, ((red r).mp hr).2, adj⟩⟩
  · rintro ⟨a, alive, b, h | ⟨r, hr, lr, adj⟩⟩
    · exact ⟨⟨a, b⟩, alive, Or.inl h⟩
    · exact ⟨⟨a, b⟩, alive, Or.inr ⟨r, (red r).mpr ⟨hr, lr⟩, adj⟩⟩

theorem bs74New_append (valid : D.Valid point) {i : ℕ} (hi : i < n) {T : List (Fin D.C)}
    (hT : ∀ c ∈ T, ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u)
    {c : Fin D.C} {v : Fin n} :
    bs74New point D mask i (T ++ [c]) v ↔
      bs74New point D mask i T v ∨ cellNew74 point D mask (bs74Dist point D mask i T) c i v := by
  rw [bs74_cellNew_iff valid hi hT]
  unfold bs74New
  constructor
  · rintro ⟨alive, unseen, c', hc', h⟩
    rcases List.mem_append.mp hc' with h1 | h1
    · exact Or.inl ⟨alive, unseen, c', h1, h⟩
    · rw [List.mem_singleton] at h1
      subst h1
      by_cases old : ∃ c ∈ T, D.cellOf v = c ∨ ∃ r, D.cellOf r = c ∧
          seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i r ∧
          (maskedGraph (thresholdGraph point 1) mask).Adj r v
      · exact Or.inl ⟨alive, unseen, old⟩
      · exact Or.inr ⟨fun h' ↦ old h'.2.2, alive, unseen, h⟩
  · rintro (⟨alive, unseen, c', hc', h⟩ | ⟨-, alive, unseen, h⟩)
    · exact ⟨alive, unseen, c', List.mem_append_left _ hc', h⟩
    · exact ⟨alive, unseen, c, List.mem_append_right _ (List.mem_singleton_self c), h⟩

open Classical in

theorem bs74Dist_step (valid : D.Valid point) {i : ℕ} (hi : i < n) {T : List (Fin D.C)}
    (hT : ∀ c ∈ T, ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u)
    (c : Fin D.C) (v : Fin n) :
    (if cellNew74 point D mask (bs74Dist point D mask i T) c i v then i + 1
      else bs74Dist point D mask i T v) = bs74Dist point D mask i (T ++ [c]) v := by
  have app := bs74New_append valid hi hT (c := c) (v := v)
  by_cases h : cellNew74 point D mask (bs74Dist point D mask i T) c i v
  · rw [if_pos h]
    unfold bs74Dist
    rw [if_pos (app.mpr (Or.inr h))]
  · rw [if_neg h]
    have e : bs74New point D mask i (T ++ [c]) v ↔ bs74New point D mask i T v :=
      ⟨fun x ↦ (app.mp x).resolve_right h, fun x ↦ app.mpr (Or.inl x)⟩
    unfold bs74Dist
    simp only [e]

open Classical in

theorem bs74_reds_length (valid : D.Valid point) {i : ℕ} (hi : i < n) (T : List (Fin D.C))
    (c : Fin D.C) :
    (cellReds74 D mask (bs74Dist point D mask i T) c i).length =
      bs74Red point mask (D.cellAt c) i := by
  rw [cellReds74_length valid]
  unfold bs74Red
  congr 1
  apply Finset.filter_congr
  intro v _
  rw [bs74Dist_eq_i hi]
  constructor
  · rintro ⟨e, -, l⟩
    exact ⟨by rw [← valid.cellAt_cellOf v, e], l⟩
  · rintro ⟨e, l⟩
    exact ⟨valid.cellAt_inj ((valid.cellAt_cellOf v).trans e), maskedSeedLayer_survives l, l⟩

theorem bs74_next_mem (valid : D.Valid point) {i : ℕ} (hi : i < n) {T : List (Fin D.C)}
    (hT : ∀ c ∈ T, ∃ u, D.cellOf u = c ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u)
    {c : Fin D.C} {NL : List (Fin D.C)} {st : Fin D.C → ℕ}
    (nlMem : ∀ t, t ∈ NL ↔ ∃ v, D.cellOf v = t ∧ bs74New point D mask i T v)
    (stIff : ∀ t, st t = i + 1 ↔ t ∈ NL) (t : Fin D.C) :
    t ∈ NL ++ cellExtra74 point D mask (bs74Dist point D mask i T) st c i ↔
      ∃ v, D.cellOf v = t ∧ bs74New point D mask i (T ++ [c]) v := by
  rw [List.mem_append, mem_cellExtra74 valid, nlMem]
  constructor
  · rintro (⟨v, hv, h⟩ | ⟨-, v, hv, h⟩)
    · exact ⟨v, hv, (bs74New_append valid hi hT).mpr (Or.inl h)⟩
    · exact ⟨v, hv, (bs74New_append valid hi hT).mpr (Or.inr h)⟩
  · rintro ⟨v, hv, h⟩
    by_cases old : ∃ v, D.cellOf v = t ∧ bs74New point D mask i T v
    · exact Or.inl old
    · rcases (bs74New_append valid hi hT).mp h with h1 | h1
      · exact absurd ⟨v, hv, h1⟩ old
      · refine Or.inr ⟨fun e ↦ old ?_, v, hv, h1⟩
        exact (nlMem t).mp ((stIff t).mp e)

end layer

theorem bs74_iteWord {w slot k : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (cell : Holds m slot k) (kLt : k < 2 ^ w) (fits : slot < 2 ^ w)
    (hx : k = 0 → MemSpec x m (fun c m' ↦ Q (c + 4) m'))
    (hy : k ≠ 0 → MemSpec y m (fun c m' ↦ Q (c + 3) m')) : MemSpec (iteCell slot x y) m Q := by
  by_cases h : k = 0
  · subst h
    exact MemSpec.iteCell_zero cell (hx rfl) fits
  · exact MemSpec.iteCell_nonzero cell (ofNat_word_ne_zero (Nat.pos_of_ne_zero h) kLt) (hy h) fits

theorem bs74_word_zero {w slot r : ℕ} {m : Mem w} (h : Holds m slot r) (hr : r < 2 ^ w)
    (z : m (BitVec.ofNat w slot) = some (.word 0)) : r = 0 := by
  by_contra pos
  rw [h] at z
  exact ofNat_word_ne_zero (Nat.pos_of_ne_zero pos) hr (Value.word.inj (Option.some.inj z))

@[expose] public def bs74Base : Stmt :=
  .seq (copyWordCell 193 40)
  (.seq (copyWordCell 228 41)
  (.seq (addConstCell 42 41 16)
  (.seq (bumpCell 43 42 40 1)
  (.seq (addConstCell 43 43 1)
  (.seq (bumpCell 44 43 40 1)
  (.seq (addConstCell 44 44 1) (derefWordCell 44 10 45)))))))

theorem bs74Base_spec {w n R4 P F : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (fit : P + 11 < 2 ^ w) (low : 256 ≤ R4)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F) :
    MemSpec bs74Base m fun k m' ↦ Holds m' 40 n ∧ Holds m' 41 R4 ∧ Holds m' 42 (R4 + 16) ∧
      Holds m' 43 (R4 + 16 + n + 1) ∧ Holds m' 44 P ∧ Holds m' 45 F ∧ Keeps 0 40 46 m m' ∧
      k = 49 := by
  subst hp
  unfold bs74Base
  mstep copyWordCell_spec (v := BitVec.ofNat w n) h193
  mstep copyWordCell_spec (src := 228) (dst := 41) (v := BitVec.ofNat w R4) (by cell_read)
  mstep addConstCell_spec (a := R4) (k := 16) (dst := 42) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 43) (a := R4 + 16) (b := n) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (a := R4 + 16 + n) (k := 1) (dst := 43) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 44) (a := R4 + 16 + n + 1) (b := n) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (a := R4 + 16 + n + 1 + n) (k := 1) (dst := 44) (by cell_read)
  mlast derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1) (off := 10) (dst := 45)
    (v := BitVec.ofNat w F) (by cell_read) (by cell_read)
  exact ⟨by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by hold_read,
    by pj_keeps, rfl⟩

@[expose] public def bs74FlagTail : Stmt :=
  .seq (bq74EqCells 70 68 69) (iteCell 70 (storeConstCell 1 30) (storeConstCell 0 99))

@[expose] public def bs74Flag : Stmt :=
  .seq bs74Base
  (.seq (derefWordCell 45 5 67)
  (.seq (derefWordCell 45 1 68)
  (.seq (derefWordCell 41 0 69)
  (.seq (storeConstCell 0 30) (iteCell 67 (storeConstCell 0 99) bs74FlagTail)))))

theorem bs74Flag_spec {w n R4 P F len i k : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (PF : P + 11 ≤ F) (fit : F + 7 < 2 ^ w) (low : 256 ≤ R4)
    (lenLt : len < 2 ^ w) (iLt : i < 2 ^ w) (kLt : k < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (h5 : Holds m (F + 5) len) (h1 : Holds m (F + 1) i) (hk : Holds m R4 k) :
    MemSpec bs74Flag m fun c m' ↦ Holds m' 30 (if len ≠ 0 ∧ i ≠ k then 1 else 0) ∧
      Same 128 (2 ^ w) m m' ∧ c ≤ 100 := by
  unfold bs74Flag
  refine MemSpec.bind (bs74Base_spec hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, b45, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa la ↦ s128.read fa la fa
  mstep derefWordCell_spec (p := F) (off := 5) (dst := 67) (v := BitVec.ofNat w len) b45
    (by cell_read [rd])
  mstep derefWordCell_spec (p := F) (off := 1) (dst := 68) (v := BitVec.ofNat w i)
    (by cell_read) (by cell_read [rd])
  mstep derefWordCell_spec (p := R4) (off := 0) (dst := 69) (v := BitVec.ofNat w k)
    (by cell_read) (by cell_read [rd])
  mstep storeConstCell_spec (k := 0) (dst := 30)
  refine bs74_iteWord (k := len) (by hold_read) lenLt (by omega) (fun h0 ↦ ?_) (fun h0 ↦ ?_)
  · mlast storeConstCell_spec (k := 0) (dst := 99)
    refine ⟨by rw [if_neg (fun h ↦ h.1 h0)]; hold_read, by pj_same, by omega⟩
  · unfold bs74FlagTail
    mstep bq74EqCells_spec (dst := 70) (a := i) (b := k) (by hold_read) (by hold_read) iLt kLt
    refine bq74_iteCmp (P := i = k) (by cell_read) (by omega) (by omega) ?_ ?_
    · intro ne
      mlast storeConstCell_spec (k := 1) (dst := 30)
      refine ⟨by rw [if_pos ⟨h0, ne⟩]; hold_read, by pj_same, by omega⟩
    · intro eq
      mlast storeConstCell_spec (k := 0) (dst := 99)
      refine ⟨by rw [if_neg (fun h ↦ h.2 eq)]; hold_read, by pj_same, by omega⟩

@[expose] public def bs74ClearBody : Stmt :=
  .seq (storeWordDeref 49 48 0) (.seq (addConstCell 48 48 1) (subConstCell 31 31 1))

@[expose] public def bs74Clear : Stmt :=
  .seq (copyWordCell 46 31) (.seq (copyWordCell 47 48) (whileCell 31 bs74ClearBody))

theorem bs74Clear_spec {w S C : ℕ} {m : Mem w} (hS : 128 ≤ S) (fit : S + C < 2 ^ w)
    (h46 : Holds m 46 C) (h47 : Holds m 47 S) (h49 : Holds m 49 0) :
    MemSpec bs74Clear m fun k m' ↦ (∀ t, t < C → Holds m' (S + t) 0) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (a < S ∨ S + C ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 0 31 m m' ∧ Same 32 48 m m' ∧ Same 49 128 m m' ∧ k ≤ 23 * C + 11 := by
  unfold bs74Clear
  mstep copyWordCell_spec (src := 46) (dst := 31) (v := BitVec.ofNat w C) h46
  mstep copyWordCell_spec (src := 47) (dst := 48) (v := BitVec.ofNat w S) (by cell_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 19)
    (fun r m' ↦ r ≤ C ∧ Holds m' 31 r ∧ Holds m' 48 (S + (C - r)) ∧
      (∀ t, t < C - r → Holds m' (S + t) 0) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (a < S ∨ S + C ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 0 31 m m' ∧ Same 32 48 m m' ∧ Same 49 128 m m')
    (by omega) ?_ ?_ (N := C) ?_) ?_
  · rintro r m' ⟨hr, h31, -⟩
    exact ⟨by omega, h31⟩
  · rintro r m1 ⟨hr, h31, h48, hz, fr, s1, s2, s3⟩
    have z : Holds m1 49 0 := h49.of_same s3 (by omega) le_rfl (by omega)
    unfold bs74ClearBody
    mstep storeWordDeref_spec (src := 49) (ptrSlot := 48) (off := 0) (p := S + (C - (r + 1)))
      (v := BitVec.ofNat w 0) z h48
    mstep addConstCell_spec (dst := 48) (a := S + (C - (r + 1))) (k := 1) (by cell_read)
    mlast subConstCell_spec (dst := 31) (a := r + 1) (k := 1) (by cell_read)
    refine ⟨⟨by omega, by hold_read [Nat.add_sub_cancel], ?_, ?_, ?_, by pj_same, by pj_same,
      by pj_same⟩, by omega⟩
    · rw [show S + (C - r) = S + (C - (r + 1)) + 1 by omega]
      hold_read
    · intro t ht
      by_cases e : t = C - (r + 1)
      · subst e
        hold_read
      · have := hz t (by omega)
        hold_read
    · intro a fa la wa
      rw [← fr a fa la wa]
      cell_read
  · exact ⟨le_rfl, by hold_read, by hold_read [Nat.sub_self, Nat.add_zero],
      fun t ht ↦ by omega, fun a fa la _ ↦ by cell_read, by pj_same, by pj_same, by pj_same⟩
  · rintro k m' ⟨⟨-, -, -, hz, fr, s1, s2, s3⟩, cost⟩
    exact ⟨fun t ht ↦ hz t (by omega), fr, s1, s2, s3, by omega⟩

@[expose] public def bs74Append : Stmt :=
  .seq (storeWordDeref 55 62 0)
  (.seq (bumpCell 65 50 51 1)
  (.seq (storeWordDeref 61 65 0) (addConstCell 51 51 1)))

@[expose] public def bs74Seed : Stmt :=
  .seq (storeWordDeref 49 57 0)
  (.seq (bumpCell 60 53 52 1)
  (.seq (derefWordCell 60 0 61)
  (.seq (bumpCell 62 47 61 1)
  (.seq (derefWordCell 62 0 63)
  (.seq (bq74EqCells 64 63 55) (iteCell 64 bs74Append (storeConstCell 0 99)))))))

@[expose] public def bs74VertBody : Stmt :=
  .seq (bumpCell 57 42 52 1)
  (.seq (derefWordCell 57 0 58)
  (.seq (bq74EqCells 59 58 55)
  (.seq (bumpCell 57 43 52 1)
  (.seq (iteCell 59 (storeWordDeref 40 57 0) bs74Seed)
  (.seq (addConstCell 52 52 1) (subConstCell 32 32 1))))))

theorem bs74Seed_spec {w dB S LA CB u t st len : ℕ} {m : Mem w}
    (hdB : 128 ≤ dB) (hS : 128 ≤ S) (hLA : 128 ≤ LA) (hCB : 128 ≤ CB)
    (fd : dB + u < 2 ^ w) (fS : S + t < 2 ^ w) (fL : LA + len < 2 ^ w) (fC : CB + u < 2 ^ w)
    (stLt : st < 2 ^ w) (_lenLt : len + 1 < 2 ^ w)
    (d1 : dB + u ≠ CB + u) (d2 : dB + u ≠ S + t) (d3 : dB + u ≠ LA + len) (d4 : S + t ≠ LA + len)
    (c47 : Holds m 47 S) (c49 : Holds m 49 0) (c50 : Holds m 50 LA) (c51 : Holds m 51 len)
    (c52 : Holds m 52 u) (c53 : Holds m 53 CB) (c55 : Holds m 55 1) (c57 : Holds m 57 (dB + u))
    (ct : Holds m (CB + u) t) (cs : Holds m (S + t) st) :
    MemSpec bs74Seed m fun k m' ↦ Holds m' (dB + u) 0 ∧
      (st ≠ 1 → Holds m' (S + t) 1 ∧ Holds m' (LA + len) t ∧ Holds m' 51 (len + 1)) ∧
      (st = 1 → Holds m' 51 len) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ dB + u → (st ≠ 1 → a ≠ S + t ∧ a ≠ LA + len) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 0 51 m m' ∧ Same 52 57 m m' ∧ k ≤ 80 := by
  unfold bs74Seed
  mstep storeWordDeref_spec (src := 49) (ptrSlot := 57) (off := 0) (p := dB + u)
    (v := BitVec.ofNat w 0) c49 c57
  mstep bumpCell_spec (mult := 1) (dst := 60) (a := CB) (b := u) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := CB + u) (off := 0) (dst := 61) (v := BitVec.ofNat w t)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 62) (a := S) (b := t) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := S + t) (off := 0) (dst := 63) (v := BitVec.ofNat w st)
    (by cell_read) (by cell_read)
  mstep bq74EqCells_spec (dst := 64) (a := st) (b := 1) (by hold_read) (by hold_read) stLt
    (by omega)
  refine bq74_iteCmp (P := st = 1) (by cell_read) (by omega) (by omega) ?_ ?_
  · intro ne
    unfold bs74Append
    mstep storeWordDeref_spec (src := 55) (ptrSlot := 62) (off := 0) (p := S + t)
      (v := BitVec.ofNat w 1) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (dst := 65) (a := LA) (b := len) (by cell_read)
      (by cell_read)
    mstep storeWordDeref_spec (src := 61) (ptrSlot := 65) (off := 0) (p := LA + len)
      (v := BitVec.ofNat w t) (by cell_read) (by cell_read)
    mlast addConstCell_spec (dst := 51) (a := len) (k := 1) (by cell_read)
    exact ⟨by hold_read, fun _ ↦ ⟨by hold_read, by hold_read, by hold_read⟩,
      fun h ↦ absurd h ne, fun a fa la n1 n2 ↦ by have := n2 ne; cell_read, by pj_same,
      by pj_same, by omega⟩
  · intro eq
    mlast storeConstCell_spec (k := 0) (dst := 99)
    exact ⟨by hold_read, fun h ↦ absurd eq h, fun _ ↦ by hold_read,
      fun a fa la n1 _ ↦ by cell_read, by pj_same, by pj_same, by omega⟩

theorem bs74VertBody_spec {w n sB dB S LA CB u mk t st len r : ℕ} {m : Mem w}
    (hsB : 128 ≤ sB) (hdB : 128 ≤ dB) (hS : 128 ≤ S) (hLA : 128 ≤ LA) (hCB : 128 ≤ CB)
    (fs : sB + u < 2 ^ w) (fd : dB + u < 2 ^ w) (fS : S + t < 2 ^ w) (fL : LA + len < 2 ^ w)
    (fC : CB + u < 2 ^ w) (_nLt : n < 2 ^ w) (_uLt : u + 1 < 2 ^ w) (mkLt : mk < 2 ^ w)
    (stLt : st < 2 ^ w) (lenLt : len + 1 < 2 ^ w) (rLt : r + 1 < 2 ^ w)
    (_d0 : sB + u ≠ dB + u) (d1 : dB + u ≠ CB + u) (d2 : dB + u ≠ S + t)
    (d3 : dB + u ≠ LA + len) (d4 : S + t ≠ LA + len)
    (c32 : Holds m 32 (r + 1)) (c40 : Holds m 40 n) (c42 : Holds m 42 sB) (c43 : Holds m 43 dB)
    (c47 : Holds m 47 S) (c49 : Holds m 49 0) (c50 : Holds m 50 LA) (c51 : Holds m 51 len)
    (c52 : Holds m 52 u) (c53 : Holds m 53 CB) (c55 : Holds m 55 1)
    (cm : Holds m (sB + u) mk) (ct : Holds m (CB + u) t) (cs : Holds m (S + t) st) :
    MemSpec bs74VertBody m fun k m' ↦ Holds m' 32 r ∧ Holds m' 52 (u + 1) ∧
      Holds m' (dB + u) (if mk = 1 then 0 else n) ∧
      ((mk = 1 ∧ st ≠ 1) → Holds m' (S + t) 1 ∧ Holds m' (LA + len) t ∧ Holds m' 51 (len + 1)) ∧
      (¬(mk = 1 ∧ st ≠ 1) → Holds m' 51 len) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ dB + u → ((mk = 1 ∧ st ≠ 1) → a ≠ S + t ∧ a ≠ LA + len) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 40 51 m m' ∧ Same 53 57 m m' ∧ k ≤ 125 := by
  unfold bs74VertBody
  mstep bumpCell_spec (mult := 1) (dst := 57) (a := sB) (b := u) c42 c52
  mstep derefWordCell_spec (p := sB + u) (off := 0) (dst := 58) (v := BitVec.ofNat w mk)
    (by cell_read) (by cell_read)
  mstep bq74EqCells_spec (dst := 59) (a := mk) (b := 1) (by hold_read) (by hold_read) mkLt
    (by omega)
  mstep bumpCell_spec (mult := 1) (dst := 57) (a := dB) (b := u) (by cell_read) (by cell_read)
  refine MemSpec.bind (Q₁ := fun k m' ↦ Holds m' (dB + u) (if mk = 1 then 0 else n) ∧
      ((mk = 1 ∧ st ≠ 1) → Holds m' (S + t) 1 ∧ Holds m' (LA + len) t ∧
        Holds m' 51 (len + 1)) ∧
      (¬(mk = 1 ∧ st ≠ 1) → Holds m' 51 len) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ dB + u → ((mk = 1 ∧ st ≠ 1) → a ≠ S + t ∧ a ≠ LA + len) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 32 33 m m' ∧ Same 40 51 m m' ∧ Holds m' 52 u ∧ Same 53 57 m m' ∧ k ≤ 83) ?_ ?_
  · refine bq74_iteCmp (P := mk = 1) (by cell_read) (by omega) (by omega) ?_ ?_
    · intro ne
      mlast storeWordDeref_spec (src := 40) (ptrSlot := 57) (off := 0) (p := dB + u)
        (v := BitVec.ofNat w n) (by cell_read) (by cell_read)
      refine ⟨by rw [if_neg ne]; hold_read, fun h ↦ absurd h.1 ne, fun _ ↦ by hold_read,
        fun a fa la n1 _ ↦ by cell_read, by pj_same, by pj_same, by hold_read, by pj_same,
        by omega⟩
    · intro eq
      refine MemSpec.mono (bs74Seed_spec (dB := dB) (S := S) (LA := LA) (CB := CB) (u := u)
        (t := t) (st := st) (len := len) hdB hS hLA hCB fd fS fL fC stLt lenLt d1 d2 d3 d4
        (by hold_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read)
        (by hold_read) (by hold_read) (by hold_read) (by hold_read) (by hold_read)) ?_
      rintro k m' ⟨e0, app, noapp, fr, s1, s2, ck⟩
      refine ⟨by rw [if_pos eq]; exact e0, fun h ↦ app h.2, fun h ↦ noapp (by
        by_contra hn; exact h ⟨eq, hn⟩), fun a fa la n1 n2 ↦ ?_, ?_, ?_,
        by have := s2; hold_read [s2.read], ?_, by omega⟩
      · rw [fr a fa la n1 (fun h ↦ n2 ⟨eq, h⟩)]
        cell_read
      · intro a fa la ua
        rw [s1.read fa (by omega) (by omega)]
        cell_read
      · intro a fa la ua
        rw [s1.read fa (by omega) (by omega)]
        cell_read
      · intro a fa la ua
        rw [s2.read fa (by omega) (by omega)]
        cell_read
  · rintro k1 m5 ⟨q0, qa, qn, qf, qs1, qs2, q52, qs3, qk⟩
    mstep addConstCell_spec (dst := 52) (a := u) (k := 1) q52
    mlast subConstCell_spec (dst := 32) (a := r + 1) (k := 1)
      (by have := c32.of_same qs1 (by omega) le_rfl (by omega); cell_read)
    refine ⟨by hold_read [Nat.add_sub_cancel], by hold_read, by have := q0; hold_read,
      fun h ↦ ?_, fun h ↦ by have := qn h; hold_read, fun a fa la n1 n2 ↦ ?_, by pj_same,
      by pj_same, by omega⟩
    · obtain ⟨x1, x2, x3⟩ := qa h
      exact ⟨by hold_read, by hold_read, by hold_read⟩
    · rw [← qf a fa la n1 n2]
      cell_read

theorem bs74VertLoop_spec {w n C sB dB S LA CB : ℕ} {mask : Fin n → ℕ} {cellOf : Fin n → Fin C}
    {m : Mem w}
    (hsB : 128 ≤ sB) (o1 : sB + n < dB) (o2 : dB + n < CB) (o3 : CB + n ≤ S) (o4 : S + C ≤ LA)
    (fit : LA + n + 1 < 2 ^ w) (hC : C ≤ n) (maskLe : ∀ u, mask u ≤ 2)
    (c32 : Holds m 32 n) (c40 : Holds m 40 n) (c42 : Holds m 42 sB) (c43 : Holds m 43 dB)
    (c47 : Holds m 47 S) (c49 : Holds m 49 0) (c50 : Holds m 50 LA) (c51 : Holds m 51 0)
    (c52 : Holds m 52 0) (c53 : Holds m 53 CB) (c55 : Holds m 55 1)
    (marks : ∀ u : Fin n, Holds m (sB + u) (mask u))
    (cells : ∀ u : Fin n, Holds m (CB + u) (cellOf u))
    (zero : ∀ t : Fin C, Holds m (S + t) 0) :
    MemSpec (whileCell 32 bs74VertBody) m fun k m' ↦ ∃ L : List (Fin C), L.Nodup ∧
      (∀ t, t ∈ L ↔ ∃ u, mask u = 1 ∧ cellOf u = t) ∧ Holds m' 51 L.length ∧
      (∀ j (h : j < L.length), Holds m' (LA + j) L[j]) ∧
      (∀ t : Fin C, Holds m' (S + t) (if t ∈ L then 1 else 0)) ∧
      (∀ u : Fin n, Holds m' (dB + u) (if mask u = 1 then 0 else n)) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (a < dB ∨ dB + n ≤ a) → (a < S ∨ LA + n + 1 ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 40 51 m m' ∧ Same 53 57 m m' ∧ k ≤ 129 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 125)
    (fun r m' ↦ r ≤ n ∧ Holds m' 32 r ∧ Holds m' 52 (n - r) ∧
      (∃ L : List (Fin C), L.Nodup ∧
        (∀ t, t ∈ L ↔ ∃ u : Fin n, (u : ℕ) < n - r ∧ mask u = 1 ∧ cellOf u = t) ∧
        Holds m' 51 L.length ∧ (∀ j (h : j < L.length), Holds m' (LA + j) L[j]) ∧
        (∀ t : Fin C, Holds m' (S + t) (if t ∈ L then 1 else 0))) ∧
      (∀ u : Fin n, (u : ℕ) < n - r → Holds m' (dB + u) (if mask u = 1 then 0 else n)) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (a < dB ∨ dB + n ≤ a) → (a < S ∨ LA + n + 1 ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 40 51 m m' ∧ Same 53 57 m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro r m' ⟨hr, h32, -⟩
    exact ⟨by omega, h32⟩
  · rintro r m1 ⟨hr, h32, h52, ⟨L, nd, mem, h51, lst, stp⟩, dst, fr, s1, s2⟩
    have dlt : n - (r + 1) < n := by omega
    set u : Fin n := ⟨n - (r + 1), dlt⟩ with hu
    have huv : (u : ℕ) = n - (r + 1) := rfl
    set t : Fin C := cellOf u with ht
    have tC := t.isLt
    have lenC : L.length ≤ C := by simpa using nd.length_le_card
    have rd : ∀ a v, a < 2 ^ w → 128 ≤ a → (a < dB ∨ dB + n ≤ a) → (a < S ∨ LA + n + 1 ≤ a) →
        Holds m a v → Holds m1 a v := fun a v fa la w1 w2 h ↦ (fr a fa la w1 w2).trans h
    have mkLe := maskLe u
    refine MemSpec.mono (bs74VertBody_spec (n := n) (sB := sB) (dB := dB) (S := S) (LA := LA)
      (CB := CB) (u := (u : ℕ)) (mk := mask u) (t := t) (st := if t ∈ L then 1 else 0)
      (len := L.length) (r := r) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by split <;> omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) h32 (c40.of_same s1 (by omega) le_rfl (by omega))
      (c42.of_same s1 (by omega) (by omega) (by omega))
      (c43.of_same s1 (by omega) (by omega) (by omega))
      (c47.of_same s1 (by omega) (by omega) (by omega))
      (c49.of_same s1 (by omega) (by omega) (by omega))
      (c50.of_same s1 (by omega) (by omega) (by omega)) h51 h52
      (c53.of_same s2 (by omega) le_rfl (by omega))
      (c55.of_same s2 (by omega) (by omega) (by omega))
      (rd _ _ (by omega) (by omega) (by omega) (by omega) (marks u))
      (rd _ _ (by omega) (by omega) (by omega) (by omega) (cells u)) (stp t)) ?_
    rintro k m2 ⟨b32, b52, bd, bapp, bno, bfr, bs1, bs2, bk⟩
    have kd : ∀ a v, a < 2 ^ w → 128 ≤ a → a ≠ dB + u → a ≠ S + t → a ≠ LA + L.length →
        Holds m1 a v → Holds m2 a v := fun a v fa la n1 n2 n3 h ↦
      (bfr a fa la n1 (fun _ ↦ ⟨n2, n3⟩)).trans h
    have stE : (if t ∈ L then 1 else 0) ≠ 1 ↔ t ∉ L := by split <;> simp_all
    refine ⟨⟨by omega, b32, by rw [show n - r = n - (r + 1) + 1 by omega]; exact b52, ?_, ?_, ?_,
      s1.trans bs1, s2.trans bs2⟩, bk⟩
    · by_cases h : mask u = 1 ∧ t ∉ L
      · obtain ⟨w1, w2, w3⟩ := bapp ⟨h.1, stE.mpr h.2⟩
        refine ⟨L ++ [t], List.nodup_append.mpr ⟨nd, List.nodup_singleton t, ?_⟩, fun t' ↦ ?_,
          by rw [List.length_append, List.length_singleton]; exact w3, fun j hj ↦ ?_,
          fun t' ↦ ?_⟩
        · intro a ha b hb e
          rw [List.mem_singleton] at hb
          subst hb e
          exact h.2 ha
        · rw [List.mem_append, List.mem_singleton, mem]
          constructor
          · rintro (⟨u', hu', mk', ct'⟩ | rfl)
            · exact ⟨u', by omega, mk', ct'⟩
            · exact ⟨u, by omega, h.1, rfl⟩
          · rintro ⟨u', hu', mk', ct'⟩
            by_cases e : (u' : ℕ) < n - (r + 1)
            · exact Or.inl ⟨u', e, mk', ct'⟩
            · have : u' = u := Fin.ext (by rw [huv]; omega)
              subst this
              exact Or.inr ct'.symm
        · rw [List.length_append, List.length_singleton] at hj
          by_cases lt : j < L.length
          · rw [List.getElem_append_left lt]
            exact kd _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (lst j lt)
          · have e : j = L.length := by omega
            rw [List.getElem_concat_length e]
            subst e
            exact w2
        · by_cases et : t' = t
          · subst et
            rw [if_pos (List.mem_append_right _ (List.mem_singleton_self _))]
            exact w1
          · have ne : (t' : ℕ) ≠ t := fun e ↦ et (Fin.ext e)
            have mm : t' ∈ L ++ [t] ↔ t' ∈ L := by
              rw [List.mem_append, List.mem_singleton]
              exact ⟨fun h ↦ h.resolve_right et, Or.inl⟩
            simp only [mm]
            have := t'.isLt
            exact kd _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (stp t')
      · have nst : ¬(mask u = 1 ∧ (if t ∈ L then 1 else 0) ≠ 1) := fun h' ↦ h ⟨h'.1, stE.mp h'.2⟩
        have kd' : ∀ a v, a < 2 ^ w → 128 ≤ a → a ≠ dB + u → Holds m1 a v → Holds m2 a v :=
          fun a v fa la n1 h ↦ (bfr a fa la n1 (fun h' ↦ absurd h' nst)).trans h
        refine ⟨L, nd, fun t' ↦ ?_, bno nst, fun j hj ↦ ?_, fun t' ↦ ?_⟩
        · rw [mem]
          constructor
          · rintro ⟨u', hu', mk', ct'⟩
            exact ⟨u', by omega, mk', ct'⟩
          · rintro ⟨u', hu', mk', ct'⟩
            by_cases e : (u' : ℕ) < n - (r + 1)
            · exact ⟨u', e, mk', ct'⟩
            · have : u' = u := Fin.ext (by rw [huv]; omega)
              subst this
              have tL : t ∈ L := by
                by_contra hn
                exact h ⟨mk', hn⟩
              rw [← ct']
              exact (mem t).mp tL
        · exact kd' _ _ (by omega) (by omega) (by omega) (lst j hj)
        · have := t'.isLt
          exact kd' _ _ (by omega) (by omega) (by omega) (stp t')
    · intro u' hu'
      by_cases e : u' = u
      · subst e
        exact bd
      · have ne : (u' : ℕ) ≠ u := fun h ↦ e (Fin.ext h)
        have := u'.isLt
        refine (bfr _ (by omega) (by omega) (by omega) (fun _ ↦ ⟨by omega, by omega⟩)).trans
          (dst u' (by omega))
    · intro a fa la w1 w2
      rw [bfr a fa la (by omega) (fun _ ↦ ⟨by omega, by omega⟩)]
      exact fr a fa la w1 w2
  · refine ⟨le_rfl, c32, by rw [Nat.sub_self]; exact c52, ⟨[], List.nodup_nil, fun t ↦ ?_,
      c51, fun j hj ↦ absurd hj (by simp), fun t ↦ by simpa using zero t⟩,
      fun u hu ↦ absurd hu (by omega), fun a _ _ _ _ ↦ rfl, Same.refl _ _ _, Same.refl _ _ _⟩
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro u hu
    omega
  · rintro k m' ⟨⟨-, -, -, ⟨L, nd, mem, h51, lst, stp⟩, dst, fr, s1, s2⟩, cost⟩
    refine ⟨L, nd, fun t ↦ ?_, h51, lst, stp, fun u ↦ dst u (by have := u.isLt; omega), fr, s1,
      s2, by omega⟩
    rw [mem]
    exact ⟨fun ⟨u, _, a, b⟩ ↦ ⟨u, a, b⟩, fun ⟨u, a, b⟩ ↦ ⟨u, by have := u.isLt; omega, a, b⟩⟩

@[expose] public def bs74InitPre : Stmt :=
  .seq bs74Base
  (.seq (derefWordCell 44 0 46)
  (.seq (derefWordCell 44 6 47)
  (.seq (storeConstCell 0 49)
  (.seq (storeConstCell 1 55)
  (.seq (derefWordCell 44 7 50)
  (.seq (storeConstCell 0 51)
  (.seq (storeConstCell 0 52)
  (.seq (copyWordCell 40 32) (derefWordCell 44 1 53)))))))))

theorem bs74InitPre_spec {w n R4 P F C S LA CB : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (fit : P + 11 < 2 ^ w) (low : 256 ≤ R4)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (hC : Holds m P C) (hS : Holds m (P + 6) S) (hLA : Holds m (P + 7) LA)
    (hCB : Holds m (P + 1) CB) :
    MemSpec bs74InitPre m fun k m' ↦ Holds m' 32 n ∧ Holds m' 40 n ∧ Holds m' 41 R4 ∧
      Holds m' 42 (R4 + 16) ∧ Holds m' 43 (R4 + 16 + n + 1) ∧ Holds m' 44 P ∧ Holds m' 45 F ∧
      Holds m' 46 C ∧ Holds m' 47 S ∧ Holds m' 49 0 ∧ Holds m' 50 LA ∧ Holds m' 51 0 ∧
      Holds m' 52 0 ∧ Holds m' 53 CB ∧ Holds m' 55 1 ∧ Same 128 (2 ^ w) m m' ∧ k = 93 := by
  unfold bs74InitPre
  refine MemSpec.bind (bs74Base_spec hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, b45, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa la ↦ s128.read fa la fa
  mstep derefWordCell_spec (p := P) (off := 0) (dst := 46) (v := BitVec.ofNat w C) b44
    (by cell_read [rd])
  mstep derefWordCell_spec (p := P) (off := 6) (dst := 47) (v := BitVec.ofNat w S)
    (by cell_read) (by cell_read [rd])
  mstep storeConstCell_spec (k := 0) (dst := 49)
  mstep storeConstCell_spec (k := 1) (dst := 55)
  mstep derefWordCell_spec (p := P) (off := 7) (dst := 50) (v := BitVec.ofNat w LA)
    (by cell_read) (by cell_read [rd])
  mstep storeConstCell_spec (k := 0) (dst := 51)
  mstep storeConstCell_spec (k := 0) (dst := 52)
  mstep copyWordCell_spec (src := 40) (dst := 32) (v := BitVec.ofNat w n) (by cell_read)
  mlast derefWordCell_spec (p := P) (off := 1) (dst := 53) (v := BitVec.ofNat w CB)
    (by cell_read) (by cell_read [rd])
  exact ⟨by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by hold_read,
    by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by hold_read,
    by hold_read, by hold_read, by hold_read, by pj_same, rfl⟩

@[expose] public def bs74Setup : Stmt :=
  .seq (storeWordDeref 49 45 1)
  (.seq (storeWordDeref 50 45 4)
  (.seq (storeWordDeref 51 45 5)
  (.seq (derefWordCell 44 8 66) (storeWordDeref 66 45 2))))

theorem bs74Setup_spec {w P F LA LB len : ℕ} {m : Mem w}
    (PF : P + 11 ≤ F) (fit : F + 7 < 2 ^ w) (lowP : 128 ≤ P)
    (c44 : Holds m 44 P) (c45 : Holds m 45 F) (c49 : Holds m 49 0) (c50 : Holds m 50 LA)
    (c51 : Holds m 51 len) (hLB : Holds m (P + 8) LB) :
    MemSpec bs74Setup m fun k m' ↦ Holds m' (F + 1) 0 ∧ Holds m' (F + 4) LA ∧
      Holds m' (F + 5) len ∧ Holds m' (F + 2) LB ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ F + 1 → a ≠ F + 2 → a ≠ F + 4 → a ≠ F + 5 →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧ k = 35 := by
  unfold bs74Setup
  mstep storeWordDeref_spec (src := 49) (ptrSlot := 45) (off := 1) (p := F)
    (v := BitVec.ofNat w 0) c49 c45
  mstep storeWordDeref_spec (src := 50) (ptrSlot := 45) (off := 4) (p := F)
    (v := BitVec.ofNat w LA) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (src := 51) (ptrSlot := 45) (off := 5) (p := F)
    (v := BitVec.ofNat w len) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P) (off := 8) (dst := 66) (v := BitVec.ofNat w LB)
    (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (src := 66) (ptrSlot := 45) (off := 2) (p := F)
    (v := BitVec.ofNat w LB) (by cell_read) (by cell_read)
  exact ⟨by hold_read, by hold_read, by hold_read, by hold_read,
    fun a fa la n1 n2 n3 n4 ↦ by cell_read, rfl⟩

theorem bs74_lay (n : ℕ) :
    bp74CellOf n = 32 ∧ bp74Stamp n = 61 + 29 * n ∧ bp74ListA n = 62 + 30 * n ∧
    bp74ListB n = 63 + 31 * n ∧ bp74Spare n = 64 + 32 * n ∧ bp74Frame n = 68 + 36 * n ∧
    bp74Lens n = 196 + 36 * n ∧ bp74Lens n ≤ bp74Cells n ∧
    bfsDepth74 n = regionBase n .bfsWork ∧ bfsSeed74 n = regionBase n .bfsWork + 16 ∧
    bfsDist74 n = regionBase n .bfsWork + 16 + n + 1 ∧
    bfsPrivate74 n = regionBase n .bfsWork + 16 + n + 1 + n + 1 ∧
    regionBase n .input = seg n ∧ regionBase n .bfsWork = 4 * seg n ∧ 256 + n ≤ seg n ∧
    bfsPrivate74 n + bp74Cells n ≤ regionBase n .bfsWork + seg n ∧
    regionBase n .bfsWork + seg n ≤ 2 ^ wordWidth 96 n := by
  obtain ⟨_, _, _, _, hSt, hLA, hSp, hFr, hLe, _, hCe, hSeed, hDi, hP, hIn, hB, lo, -⟩ :=
    bc74_lay n
  refine ⟨rfl, hSt, hLA, by unfold bp74ListB; omega, hSp, hFr, hLe, by omega, rfl, hSeed, hDi,
    hP, hIn, hB, lo, bfs74_private_fits n, static74_fits n⟩

theorem bs74_header {n : ℕ} {m : Mem (wordWidth 96 n)} {D : CellDict74 n} (h : BfsDictAt m D) :
    Holds m (bfsPrivate74 n) D.C ∧
    Holds m (bfsPrivate74 n + 1) (bfsPrivate74 n + bp74CellOf n) ∧
    Holds m (bfsPrivate74 n + 6) (bfsPrivate74 n + bp74Stamp n) ∧
    Holds m (bfsPrivate74 n + 7) (bfsPrivate74 n + bp74ListA n) ∧
    Holds m (bfsPrivate74 n + 8) (bfsPrivate74 n + bp74ListB n) ∧
    Holds m (bfsPrivate74 n + 10) (bfsPrivate74 n + bp74Frame n) := by
  have g : ∀ k : Fin 15,
      Holds m (bfsPrivate74 n + ((k : ℕ) + 1)) (bfsPrivate74 n + bp74Sub n k) := by
    intro k
    have := h.header k
    rwa [show bfsPrivate74 n + bp74Hdr + 1 + (k : ℕ) = bfsPrivate74 n + ((k : ℕ) + 1) by
      unfold bp74Hdr; omega] at this
  exact ⟨h.count, g 0, g 5, g 6, g 7, g 9⟩

structure Bs74GF {n : ℕ} (m0 m : Mem (wordWidth 96 n)) : Prop where
  f1 : Same 128 (bfsDist74 n) m0 m
  f2 : Same (bfsDist74 n + n) (bfsPrivate74 n + bp74Stamp n) m0 m
  f3 : Same (bfsPrivate74 n + bp74Cells n) (2 ^ wordWidth 96 n) m0 m

theorem Bs74GF.refl {n : ℕ} (m : Mem (wordWidth 96 n)) : Bs74GF m m :=
  ⟨Same.refl _ _ _, Same.refl _ _ _, Same.refl _ _ _⟩

theorem Bs74GF.trans {n : ℕ} {m0 m1 m2 : Mem (wordWidth 96 n)} (a : Bs74GF m0 m1)
    (b : Bs74GF m1 m2) : Bs74GF m0 m2 :=
  ⟨a.f1.trans b.f1, a.f2.trans b.f2, a.f3.trans b.f3⟩

theorem Bs74GF.of_frame {n : ℕ} {m0 m m' : Mem (wordWidth 96 n)} (g : Bs74GF m0 m)
    (h : ∀ a, a < 2 ^ wordWidth 96 n → 128 ≤ a → (a < bfsDist74 n ∨
      (bfsDist74 n + n ≤ a ∧ a < bfsPrivate74 n + bp74Stamp n) ∨
      bfsPrivate74 n + bp74Cells n ≤ a) → m' (BitVec.ofNat _ a) = m (BitVec.ofNat _ a)) :
    Bs74GF m0 m' :=
  ⟨fun a fa la ua ↦ (h a fa la (Or.inl ua)).trans (g.f1 a fa la ua),
    fun a fa la ua ↦ (h a fa (by have := bs74_lay n; omega) (Or.inr (Or.inl ⟨la, ua⟩))).trans
      (g.f2 a fa la ua),
    fun a fa la ua ↦ (h a fa (by have := bs74_lay n; omega) (Or.inr (Or.inr la))).trans
      (g.f3 a fa la ua)⟩

structure Bs74Env {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n) (mask : Fin n → ℕ)
    (Δ k : ℕ) (m0 : Mem (wordWidth 96 n)) : Prop where
  valid : D.Valid point
  dict : BfsDictAt m0 D
  dir : Dir74 m0 n Δ
  input : InputAt m0 (regionBase n .input) point
  marks : ∀ v : Fin n, Holds m0 (bfsSeed74 n + v) (mask v)
  markLe : ∀ v, mask v ≤ 2
  depth : Holds m0 (bfsDepth74 n) k
  kLt : k < 2 ^ wordWidth 96 n

theorem Bs74Env.at {n Δ k : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n} {mask : Fin n → ℕ}
    {m0 m : Mem (wordWidth 96 n)} (E : Bs74Env point D mask Δ k m0) (g : Bs74GF m0 m) :
    BfsDictAt m D ∧ Dir74 m n Δ ∧ InputAt m (regionBase n .input) point ∧
      (∀ v : Fin n, Holds m (bfsSeed74 n + v) (mask v)) ∧ Holds m (bfsDepth74 n) k ∧
      Holds m 193 n ∧ Holds m 228 (regionBase n .bfsWork) := by
  obtain ⟨-, hSt, -, -, -, -, -, -, hDe, hSeed, hDi, hP, hIn, hB, lo, -, fit⟩ := bs74_lay n
  have dir : Dir74 m n Δ := Dir74.of_same E.dir (g.f1.mono (by unfold low74Dir; omega)
    (by unfold cstackBase; omega)) (by unfold cstackBase; omega)
  refine ⟨bq74_dict_of_same E.valid E.dict (g.f2.mono (by omega) (by unfold bp74Stamp; omega)),
    dir, ⟨?_, fun j hj ↦ ?_⟩, fun v ↦ ?_, ?_, dir.1, dir.2.2.2.2 .bfsWork⟩
  · rw [g.f1.read (by omega) (by omega) (by omega)]
    exact E.input.size
  · rw [g.f1.read (by omega) (by omega) (by omega)]
    exact E.input.coords j hj
  · have := v.isLt
    exact (E.marks v).of_same g.f1 (by omega) (by omega) (by omega)
  · exact E.depth.of_same g.f1 (by omega) (by omega) (by omega)

@[expose] public def bs74Init : Stmt :=
  .seq bs74InitPre (.seq bs74Clear (.seq (whileCell 32 bs74VertBody) (.seq bs74Clear bs74Setup)))

theorem bs74Init_spec {n Δ k : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n} {mask : Fin n → ℕ}
    {m0 : Mem (wordWidth 96 n)} (E : Bs74Env point D mask Δ k m0) :
    MemSpec bs74Init m0 fun c m' ↦ Bs74GF m0 m' ∧ ∃ CL : List (Fin D.C), CL.Nodup ∧
      (∀ t, t ∈ CL ↔ ∃ v, D.cellOf v = t ∧
        seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) 0 v) ∧
      (∀ j (h : j < CL.length), Holds m' (bfsPrivate74 n + bp74ListA n + j) CL[j]) ∧
      (∀ v : Fin n, Holds m' (bfsDist74 n + v)
        (seedDist (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) 0 v)) ∧
      (∀ t : Fin D.C, Holds m' (bfsPrivate74 n + bp74Stamp n + t) 0) ∧
      Holds m' (bfsPrivate74 n + bp74Frame n + 1) 0 ∧
      Holds m' (bfsPrivate74 n + bp74Frame n + 2) (bfsPrivate74 n + bp74ListB n) ∧
      Holds m' (bfsPrivate74 n + bp74Frame n + 4) (bfsPrivate74 n + bp74ListA n) ∧
      Holds m' (bfsPrivate74 n + bp74Frame n + 5) CL.length ∧ c ≤ 175 * n + 153 := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  obtain ⟨dict, dir, inp, marks, depth, h193, h228⟩ := E.at (Bs74GF.refl m0)
  obtain ⟨hC, hCB, hS, hLA', hLB', hF⟩ := bs74_header dict
  have cN := E.valid.C_le
  unfold bs74Init
  refine MemSpec.bind (bs74InitPre_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (C := D.C) (S := bfsPrivate74 n + bp74Stamp n)
    (LA := bfsPrivate74 n + bp74ListA n) (CB := bfsPrivate74 n + bp74CellOf n)
    (by omega) (by omega) (by omega) h193 h228 hF hC hS hLA' hCB) ?_
  rintro k1 m1 ⟨a32, a40, -, a42, a43, a44, a45, a46, a47, a49, a50, a51, a52, a53, a55, as, rfl⟩
  refine MemSpec.bind (bs74Clear_spec (S := bfsPrivate74 n + bp74Stamp n) (C := D.C) (by omega)
    (by omega) a46 a47 a49) ?_
  rintro k2 m2 ⟨z2, fr2, -, s2b, s2c, ck2⟩
  have rd2 : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n →
      (a < bfsPrivate74 n + bp74Stamp n ∨ bfsPrivate74 n + bp74Stamp n + D.C ≤ a) →
      Holds m0 a v → Holds m2 a v := fun a v la fa w h ↦
    (fr2 a fa la w).trans ((as.read fa la fa).trans h)
  refine MemSpec.bind (bs74VertLoop_spec (n := n) (C := D.C) (sB := regionBase n .bfsWork + 16)
    (dB := regionBase n .bfsWork + 16 + n + 1) (S := bfsPrivate74 n + bp74Stamp n)
    (LA := bfsPrivate74 n + bp74ListA n) (CB := bfsPrivate74 n + bp74CellOf n) (mask := mask)
    (cellOf := D.cellOf) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) cN
    E.markLe (a32.of_same s2b (by omega) le_rfl (by omega))
    (a40.of_same s2b (by omega) (by omega) (by omega))
    (a42.of_same s2b (by omega) (by omega) (by omega))
    (a43.of_same s2b (by omega) (by omega) (by omega))
    (a47.of_same s2b (by omega) (by omega) (by omega))
    (a49.of_same s2c (by omega) le_rfl (by omega))
    (a50.of_same s2c (by omega) (by omega) (by omega))
    (a51.of_same s2c (by omega) (by omega) (by omega))
    (a52.of_same s2c (by omega) (by omega) (by omega))
    (a53.of_same s2c (by omega) (by omega) (by omega))
    (a55.of_same s2c (by omega) (by omega) (by omega)) (fun u ↦ ?_) (fun u ↦ ?_)
    (fun t ↦ z2 t t.isLt)) ?_
  · have := u.isLt
    have h := marks u
    rw [hSeed] at h
    exact rd2 _ _ (by omega) (by omega) (by omega) h
  · have := u.isLt
    have h := dict.cellOf u
    exact rd2 _ _ (by omega) (by omega) (by omega) h
  rintro k3 m3 ⟨L, nd, mem, h51, lst, stp, dst, fr3, s3a, s3b, ck3⟩
  have b46 : Holds m3 46 D.C :=
    (a46.of_same s2b (by omega) (by omega) (by omega)).of_same s3a (by omega) (by omega) (by omega)
  have b47 : Holds m3 47 (bfsPrivate74 n + bp74Stamp n) :=
    (a47.of_same s2b (by omega) (by omega) (by omega)).of_same s3a (by omega) (by omega) (by omega)
  have b49 : Holds m3 49 0 :=
    (a49.of_same s2c (by omega) le_rfl (by omega)).of_same s3a (by omega) (by omega) (by omega)
  refine MemSpec.bind (bs74Clear_spec (S := bfsPrivate74 n + bp74Stamp n) (C := D.C) (by omega)
    (by omega) b46 b47 b49) ?_
  rintro k4 m4 ⟨z4, fr4, -, s4b, s4c, ck4⟩
  have rd4 : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n →
      (a < bfsPrivate74 n + bp74Stamp n ∨ bfsPrivate74 n + bp74Stamp n + D.C ≤ a) →
      Holds m3 a v → Holds m4 a v := fun a v la fa w h ↦ (fr4 a fa la w).trans h
  have c44 : Holds m4 44 (bfsPrivate74 n) := ((a44.of_same s2b (by omega) (by omega) (by omega)).of_same
    s3a (by omega) (by omega) (by omega)).of_same s4b (by omega) (by omega) (by omega)
  have c45 : Holds m4 45 (bfsPrivate74 n + bp74Frame n) := ((a45.of_same s2b (by omega) (by omega)
    (by omega)).of_same s3a (by omega) (by omega) (by omega)).of_same s4b (by omega) (by omega)
    (by omega)
  have c49 : Holds m4 49 0 := b49.of_same s4c (by omega) le_rfl (by omega)
  have c50 : Holds m4 50 (bfsPrivate74 n + bp74ListA n) := ((a50.of_same s2c (by omega) (by omega)
    (by omega)).of_same s3a (by omega) (by omega) (by omega)).of_same s4c (by omega) (by omega)
    (by omega)
  have c51 : Holds m4 51 L.length := h51.of_same s4c (by omega) (by omega) (by omega)
  have cLB : Holds m4 (bfsPrivate74 n + 8) (bfsPrivate74 n + bp74ListB n) :=
    rd4 _ _ (by omega) (by omega) (by omega) ((fr3 _ (by omega) (by omega) (by omega)
      (by omega)).trans (rd2 _ _ (by omega) (by omega) (by omega) hLB'))
  refine MemSpec.mono (bs74Setup_spec (P := bfsPrivate74 n) (F := bfsPrivate74 n + bp74Frame n)
    (LA := bfsPrivate74 n + bp74ListA n) (LB := bfsPrivate74 n + bp74ListB n) (len := L.length)
    (by omega) (by omega) (by omega) c44 c45 c49 c50 c51 cLB) ?_
  rintro k5 m5 ⟨f1, f4, f5, f2, fr5, rfl⟩
  have lenC0 : L.length ≤ D.C := by simpa using nd.length_le_card
  have lenC : L.length ≤ n := lenC0.trans cN
  have tr5 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → (a < bfsPrivate74 n + bp74Frame n + 1 ∨
      bfsPrivate74 n + bp74Frame n + 6 ≤ a) → Holds m4 a v → Holds m5 a v :=
    fun a v fa la w h ↦ (fr5 a fa la (by omega) (by omega) (by omega) (by omega)).trans h
  refine ⟨Bs74GF.of_frame (Bs74GF.refl m0) fun a fa la ha ↦ ?_, L, nd, fun t ↦ ?_, fun j hj ↦ ?_,
    fun v ↦ ?_, fun t ↦ ?_, f1, f2, f4, f5, by omega⟩
  · rw [fr5 a fa la (by omega) (by omega) (by omega) (by omega), fr4 a fa la (by omega),
      fr3 a fa la (by omega) (by omega), fr2 a fa la (by omega), as.read fa la fa]
  · rw [mem]
    constructor
    · rintro ⟨u, a, b⟩
      exact ⟨u, b, maskedSeedLayer_zero_iff.mpr a⟩
    · rintro ⟨u, b, a⟩
      exact ⟨u, maskedSeedLayer_zero_iff.mp a, b⟩
  · exact tr5 _ _ (by omega) (by omega) (by omega)
      (rd4 _ _ (by omega) (by omega) (by omega) (lst j hj))
  · have := v.isLt
    rw [bs74_seedDist_zero, hDi]
    exact tr5 _ _ (by omega) (by omega) (by omega)
      (rd4 _ _ (by omega) (by omega) (by omega) (dst v))
  · have := t.isLt
    exact tr5 _ _ (by omega) (by omega) (by omega) (z4 t t.isLt)

@[expose] public def bs74PairPre : Stmt :=
  .seq bs74Base
  (.seq (derefWordCell 45 6 76)
  (.seq (derefWordCell 45 5 77)
  (.seq (subCells 78 77 76)
  (.seq (derefWordCell 45 4 79)
  (.seq (bumpCell 79 79 78 1)
  (.seq (derefWordCell 79 0 80) (storeWordDeref 80 45 0)))))))

theorem bs74PairPre_spec {w n R4 P F r len cb c : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (PF : P + 11 ≤ F) (fit : F + 7 < 2 ^ w) (low : 256 ≤ R4)
    (hcb : 128 ≤ cb) (cbFit : cb + len < 2 ^ w) (hr : r ≤ len) (_lenLt : len < 2 ^ w)
    (_cLt : c < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (h6 : Holds m (F + 6) r) (h5 : Holds m (F + 5) len) (h4 : Holds m (F + 4) cb)
    (hc : Holds m (cb + (len - r)) c) :
    MemSpec bs74PairPre m fun k m' ↦ Holds m' F c ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ F → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      k = 99 := by
  unfold bs74PairPre
  refine MemSpec.bind (bs74Base_spec hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, b45, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa la ↦ s128.read fa la fa
  mstep derefWordCell_spec (p := F) (off := 6) (dst := 76) (v := BitVec.ofNat w r) b45
    (by cell_read [rd])
  mstep derefWordCell_spec (p := F) (off := 5) (dst := 77) (v := BitVec.ofNat w len)
    (by cell_read) (by cell_read [rd])
  mstep subCells_spec (dst := 78) (aSlot := 77) (bSlot := 76) (a := len) (b := r) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (p := F) (off := 4) (dst := 79) (v := BitVec.ofNat w cb)
    (by cell_read) (by cell_read [rd])
  mstep bumpCell_spec (mult := 1) (dst := 79) (a := cb) (b := len - r) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (p := cb + (len - r)) (off := 0) (dst := 80) (v := BitVec.ofNat w c)
    (by cell_read) (by cell_read [rd])
  mlast storeWordDeref_spec (src := 80) (ptrSlot := 45) (off := 0) (p := F)
    (v := BitVec.ofNat w c) (by cell_read) (by cell_read)
  exact ⟨by hold_read, fun a fa la ne ↦ by cell_read [rd], rfl⟩

@[expose] public def bs74PairPost : Stmt :=
  .seq bs74Base
  (.seq (derefWordCell 45 6 76)
  (.seq (subConstCell 76 76 1)
  (.seq (storeWordDeref 76 45 6) (copyWordCell 76 31))))

theorem bs74PairPost_spec {w n R4 P F r : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (PF : P + 11 ≤ F) (fit : F + 7 < 2 ^ w) (low : 256 ≤ R4)
    (_rLt : r + 1 < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (h6 : Holds m (F + 6) (r + 1)) :
    MemSpec bs74PairPost m fun k m' ↦ Holds m' (F + 6) r ∧ Holds m' 31 r ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ F + 6 → m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      k = 73 := by
  unfold bs74PairPost
  refine MemSpec.bind (bs74Base_spec hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, b45, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa la ↦ s128.read fa la fa
  mstep derefWordCell_spec (p := F) (off := 6) (dst := 76) (v := BitVec.ofNat w (r + 1)) b45
    (by cell_read [rd])
  mstep subConstCell_spec (dst := 76) (a := r + 1) (k := 1) (by cell_read)
  mstep storeWordDeref_spec (src := 76) (ptrSlot := 45) (off := 6) (p := F)
    (v := BitVec.ofNat w (r + 1 - 1)) (by cell_read) (by cell_read)
  mlast copyWordCell_spec (src := 76) (dst := 31) (v := BitVec.ofNat w (r + 1 - 1))
    (by cell_read)
  exact ⟨by hold_read [Nat.add_sub_cancel], by hold_read [Nat.add_sub_cancel],
    fun a fa la ne ↦ by cell_read [rd], rfl⟩

@[expose] public def bs74Pair : Stmt := .seq bs74PairPre (.seq bfsCell74 bs74PairPost)

structure Bs74LS {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n) (mask : Fin n → ℕ)
    (i cb nb : ℕ) (CL : List (Fin D.C)) : Prop where
  hi : i < n
  cbnb : (cb = bfsPrivate74 n + bp74ListA n ∧ nb = bfsPrivate74 n + bp74ListB n) ∨
    (cb = bfsPrivate74 n + bp74ListB n ∧ nb = bfsPrivate74 n + bp74ListA n)
  clNodup : CL.Nodup
  clMem : ∀ t, t ∈ CL ↔ ∃ v, D.cellOf v = t ∧
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v

structure Bs74PI {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n) (mask : Fin n → ℕ)
    (m0 : Mem (wordWidth 96 n)) (i cb nb : ℕ) (CL : List (Fin D.C)) (r : ℕ)
    (NL : List (Fin D.C)) (st : Fin D.C → ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  gf : Bs74GF m0 m
  hr : r ≤ CL.length
  dists : ∀ v : Fin n, Holds m (bfsDist74 n + v)
    (bs74Dist point D mask i (CL.take (CL.length - r)) v)
  cl : ∀ j (h : j < CL.length), Holds m (cb + j) CL[j]
  fi : Holds m (bfsPrivate74 n + bp74Frame n + 1) i
  fnb : Holds m (bfsPrivate74 n + bp74Frame n + 2) nb
  fnl : Holds m (bfsPrivate74 n + bp74Frame n + 3) NL.length
  fcb : Holds m (bfsPrivate74 n + bp74Frame n + 4) cb
  flen : Holds m (bfsPrivate74 n + bp74Frame n + 5) CL.length
  fr : Holds m (bfsPrivate74 n + bp74Frame n + 6) r
  c31 : Holds m 31 r
  nlNodup : NL.Nodup
  nlMem : ∀ t, t ∈ NL ↔ ∃ v, D.cellOf v = t ∧
    bs74New point D mask i (CL.take (CL.length - r)) v
  nl : ∀ j (h : j < NL.length), Holds m (nb + j) NL[j]
  stamps : ∀ t : Fin D.C, Holds m (bfsPrivate74 n + bp74Stamp n + t) (st t)
  stLe : ∀ t, st t ≤ i + 1
  stIff : ∀ t, st t = i + 1 ↔ t ∈ NL

theorem bs74Pair_step {n Δ k : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {mask : Fin n → ℕ} {m0 : Mem (wordWidth 96 n)} (E : Bs74Env point D mask Δ k m0)
    {i cb nb : ℕ} {CL : List (Fin D.C)} (LS : Bs74LS point D mask i cb nb CL) {r : ℕ}
    {NL : List (Fin D.C)} {st : Fin D.C → ℕ} {m : Mem (wordWidth 96 n)}
    (I : Bs74PI point D mask m0 i cb nb CL (r + 1) NL st m)
    (hidx : CL.length - (r + 1) < CL.length) :
    MemSpec bs74Pair m fun c m' ↦ (∃ NL' st', Bs74PI point D mask m0 i cb nb CL r NL' st' m') ∧
      c ≤ 172 + bs74PC point D mask i CL[CL.length - (r + 1)] := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  have hr := I.hr
  have cN := E.valid.C_le
  have hi := LS.hi
  have cbnb := LS.cbnb
  have clLen0 : CL.length ≤ D.C := by simpa using LS.clNodup.length_le_card
  have clLen : CL.length ≤ n := clLen0.trans cN
  have nlLen0 : NL.length ≤ D.C := by simpa using I.nlNodup.length_le_card
  have nlLen : NL.length ≤ n := nlLen0.trans cN
  set c := CL[CL.length - (r + 1)] with hc
  have cC := c.isLt
  have hTe : CL.take (CL.length - r) = CL.take (CL.length - (r + 1)) ++ [c] := by
    rw [show CL.length - r = CL.length - (r + 1) + 1 by omega, List.take_add_one,
      List.getElem?_eq_getElem hidx]
    rfl
  have hTsub : ∀ c' ∈ CL.take (CL.length - (r + 1)), ∃ u, D.cellOf u = c' ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i u :=
    fun c' h ↦ (LS.clMem c').mp (List.mem_of_mem_take h)
  obtain ⟨dict, -, -, -, -, h193, h228⟩ := E.at I.gf
  obtain ⟨-, -, -, -, -, hF⟩ := bs74_header dict
  unfold bs74Pair
  refine MemSpec.bind (bs74PairPre_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (r := r + 1) (len := CL.length) (cb := cb) (c := c)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr (by omega) (by omega)
    h193 h228 hF I.fr I.flen I.fcb (I.cl _ hidx)) ?_
  rintro k1 m1 ⟨w0, fr1, rfl⟩
  have tr1 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → a ≠ bfsPrivate74 n + bp74Frame n →
      Holds m a v → Holds m1 a v := fun a v fa la ne h ↦ (fr1 a fa la ne).trans h
  have g1 : Bs74GF m0 m1 := I.gf.of_frame (fun a fa la ha ↦ fr1 a fa la (by omega))
  obtain ⟨dict1, dir1, inp1, marks1, -, -, -⟩ := E.at g1
  refine MemSpec.bind (bfsCell74_spec (Δ := Δ) (nb := nb) (i := i) (point := point) (D := D)
    (c := c) (mask := mask) (dist := bs74Dist point D mask i (CL.take (CL.length - (r + 1))))
    (stamp := st) (L := NL) E.valid dict1 dir1 inp1 marks1 E.markLe
    (fun v ↦ tr1 _ _ (by have := v.isLt; omega) (by omega) (by have := v.isLt; omega)
      (I.dists v))
    (bs74Dist_le hi _) hi
    (fun t ↦ tr1 _ _ (by have := t.isLt; omega) (by omega) (by have := t.isLt; omega)
      (I.stamps t))
    (fun t ↦ (I.stLe t).trans (by omega)) (by omega) (by omega) I.nlNodup
    (fun t ht ↦ (I.stIff t).mpr ht)
    (fun j h ↦ tr1 _ _ (by omega) (by omega) (by omega) (I.nl j h)) w0
    (tr1 _ _ (by omega) (by omega) (by omega) I.fi) (tr1 _ _ (by omega) (by omega) (by omega) I.fnb)
    (tr1 _ _ (by omega) (by omega) (by omega) I.fnl)) ?_
  rintro k2 m2 ⟨d2, len2, lst2, st2, s1, s2, s3, s4, s5, s6, s7, cost2⟩
  have g2 : Bs74GF m0 m2 := g1.trans ⟨s1, s2, s7⟩
  obtain ⟨dict2, -, -, -, -, h193', h228'⟩ := E.at g2
  obtain ⟨-, -, -, -, -, hF2⟩ := bs74_header dict2
  have h6 : Holds m2 (bfsPrivate74 n + bp74Frame n + 6) (r + 1) :=
    (tr1 _ _ (by omega) (by omega) (by omega) I.fr).of_same s6 (by omega) (by omega) (by omega)
  refine MemSpec.mono (bs74PairPost_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (r := r) (by omega) (by omega) (by omega) (by omega)
    (by omega) h193' h228' hF2 h6) ?_
  rintro k3 m3 ⟨p6, p31, fr3, rfl⟩
  have tr3 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → a ≠ bfsPrivate74 n + bp74Frame n + 6 →
      Holds m2 a v → Holds m3 a v := fun a v fa la ne h ↦ (fr3 a fa la ne).trans h
  have nd' := cellExtra74_append_nodup E.valid (c := c) (mask := mask)
    (dist := bs74Dist point D mask i (CL.take (CL.length - (r + 1)))) I.nlNodup
    (fun t ht ↦ (I.stIff t).mpr ht)
  have nl'Len : (NL ++ cellExtra74 point D mask
      (bs74Dist point D mask i (CL.take (CL.length - (r + 1)))) st c i).length ≤ n :=
    le_trans (by simpa using nd'.length_le_card) cN
  have hmid1 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a →
      bfsPrivate74 n + bp74Frame n + 1 ≤ a → a < bfsPrivate74 n + bp74Frame n + 3 →
      Holds m a v → Holds m3 a v := fun a v fa la l u h ↦
    tr3 _ _ fa la (by omega) ((tr1 _ _ fa la (by omega) h).of_same s5 fa (by omega) u)
  have hmid2 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a →
      bfsPrivate74 n + bp74Frame n + 4 ≤ a → a < bfsPrivate74 n + bp74Lens n →
      a ≠ bfsPrivate74 n + bp74Frame n + 6 → Holds m a v → Holds m3 a v := fun a v fa la l u ne h ↦
    tr3 _ _ fa la ne ((tr1 _ _ fa la (by omega) h).of_same s6 fa l u)
  refine ⟨⟨NL ++ cellExtra74 point D mask
      (bs74Dist point D mask i (CL.take (CL.length - (r + 1)))) st c i,
    fun t ↦ if t ∈ cellExtra74 point D mask
      (bs74Dist point D mask i (CL.take (CL.length - (r + 1)))) st c i then i + 1 else st t,
    ⟨g2.of_frame (fun a fa la ha ↦ fr3 a fa la (by omega)), by omega, fun v ↦ ?_, fun j h ↦ ?_,
      hmid1 _ _ (by omega) (by omega) (by omega) (by omega) I.fi,
      hmid1 _ _ (by omega) (by omega) (by omega) (by omega) I.fnb,
      tr3 _ _ (by omega) (by omega) (by omega) len2,
      hmid2 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) I.fcb,
      hmid2 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) I.flen, p6, p31, nd',
      fun t ↦ ?_, fun j h ↦ tr3 _ _ (by omega) (by omega) (by omega) (lst2 j h),
      fun t ↦ tr3 _ _ (by have := t.isLt; omega) (by omega) (by have := t.isLt; omega) (st2 t),
      fun t ↦ ?_, fun t ↦ ?_⟩⟩, ?_⟩
  · have := v.isLt
    rw [hTe, ← bs74Dist_step E.valid hi hTsub c v]
    exact tr3 _ _ (by omega) (by omega) (by omega) (d2 v)
  · have x := tr1 _ _ (by omega) (by omega) (by omega) (I.cl j h)
    rcases cbnb with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact tr3 _ _ (by omega) (by omega) (by omega) (x.of_same s3 (by omega) (by omega) (by omega))
    · exact tr3 _ _ (by omega) (by omega) (by omega) (x.of_same s4 (by omega) (by omega) (by omega))
  · rw [hTe]
    exact bs74_next_mem E.valid hi hTsub I.nlMem I.stIff t
  · show (if _ then i + 1 else st t) ≤ i + 1
    split_ifs
    · exact le_rfl
    · exact I.stLe t
  · show (if _ then i + 1 else st t) = i + 1 ↔ _
    rw [List.mem_append]
    split_ifs with h
    · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩
    · rw [I.stIff t]
      exact ⟨Or.inl, fun h' ↦ h'.resolve_right h⟩
  · rw [bs74_reds_length E.valid hi _ c] at cost2
    have : k2 ≤ bs74PC point D mask i c := cost2
    omega

@[expose] public def bs74LayerPre : Stmt :=
  .seq bs74Base
  (.seq (storeConstCell 0 70)
  (.seq (storeWordDeref 70 45 3)
  (.seq (derefWordCell 45 5 71)
  (.seq (storeWordDeref 71 45 6) (copyWordCell 71 31)))))

theorem bs74LayerPre_spec {w n R4 P F len : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (PF : P + 11 ≤ F) (fit : F + 7 < 2 ^ w) (low : 256 ≤ R4)
    (_lenLt : len < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (h5 : Holds m (F + 5) len) :
    MemSpec bs74LayerPre m fun k m' ↦ Holds m' (F + 3) 0 ∧ Holds m' (F + 6) len ∧
      Holds m' 31 len ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ F + 3 → a ≠ F + 6 →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧ k = 77 := by
  unfold bs74LayerPre
  refine MemSpec.bind (bs74Base_spec hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, b45, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa la ↦ s128.read fa la fa
  mstep storeConstCell_spec (k := 0) (dst := 70)
  mstep storeWordDeref_spec (src := 70) (ptrSlot := 45) (off := 3) (p := F)
    (v := BitVec.ofNat w 0) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := F) (off := 5) (dst := 71) (v := BitVec.ofNat w len)
    (by cell_read) (by cell_read [rd])
  mstep storeWordDeref_spec (src := 71) (ptrSlot := 45) (off := 6) (p := F)
    (v := BitVec.ofNat w len) (by cell_read) (by cell_read)
  mlast copyWordCell_spec (src := 71) (dst := 31) (v := BitVec.ofNat w len) (by cell_read)
  exact ⟨by hold_read, by hold_read, by hold_read, fun a fa la n1 n2 ↦ by cell_read [rd], rfl⟩

@[expose] public def bs74Swap : Stmt :=
  .seq bs74Base
  (.seq (derefWordCell 45 4 72)
  (.seq (derefWordCell 45 2 73)
  (.seq (storeWordDeref 73 45 4)
  (.seq (storeWordDeref 72 45 2)
  (.seq (derefWordCell 45 3 74)
  (.seq (storeWordDeref 74 45 5)
  (.seq (derefWordCell 45 1 75)
  (.seq (addConstCell 75 75 1) (storeWordDeref 75 45 1)))))))))

theorem bs74Swap_spec {w n R4 P F cb nb nl i : ℕ} {m : Mem w}
    (hp : R4 + 16 + n + 1 + n + 1 = P) (PF : P + 11 ≤ F) (fit : F + 7 < 2 ^ w) (low : 256 ≤ R4)
    (_iLt : i + 1 < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (h4 : Holds m (F + 4) cb) (h2 : Holds m (F + 2) nb) (h3 : Holds m (F + 3) nl)
    (h1 : Holds m (F + 1) i) :
    MemSpec bs74Swap m fun k m' ↦ Holds m' (F + 4) nb ∧ Holds m' (F + 2) cb ∧
      Holds m' (F + 5) nl ∧ Holds m' (F + 1) (i + 1) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ F + 1 → a ≠ F + 2 → a ≠ F + 4 → a ≠ F + 5 →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧ k = 111 := by
  unfold bs74Swap
  refine MemSpec.bind (bs74Base_spec hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, b45, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
    fun a fa la ↦ s128.read fa la fa
  mstep derefWordCell_spec (p := F) (off := 4) (dst := 72) (v := BitVec.ofNat w cb) b45
    (by cell_read [rd])
  mstep derefWordCell_spec (p := F) (off := 2) (dst := 73) (v := BitVec.ofNat w nb)
    (by cell_read) (by cell_read [rd])
  mstep storeWordDeref_spec (src := 73) (ptrSlot := 45) (off := 4) (p := F)
    (v := BitVec.ofNat w nb) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (src := 72) (ptrSlot := 45) (off := 2) (p := F)
    (v := BitVec.ofNat w cb) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := F) (off := 3) (dst := 74) (v := BitVec.ofNat w nl)
    (by cell_read) (by cell_read [rd])
  mstep storeWordDeref_spec (src := 74) (ptrSlot := 45) (off := 5) (p := F)
    (v := BitVec.ofNat w nl) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := F) (off := 1) (dst := 75) (v := BitVec.ofNat w i)
    (by cell_read) (by cell_read [rd])
  mstep addConstCell_spec (dst := 75) (a := i) (k := 1) (by cell_read)
  mlast storeWordDeref_spec (src := 75) (ptrSlot := 45) (off := 1) (p := F)
    (v := BitVec.ofNat w (i + 1)) (by cell_read) (by cell_read)
  exact ⟨by hold_read, by hold_read, by hold_read, by hold_read,
    fun a fa la n1 n2 n3 n4 ↦ by cell_read [rd], rfl⟩

@[expose] public def bs74Layer : Stmt :=
  .seq bs74LayerPre (.seq (whileCell 31 bs74Pair) (.seq bs74Swap bs74Flag))

structure Bs74LI {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n) (mask : Fin n → ℕ)
    (k : ℕ) (m0 : Mem (wordWidth 96 n)) (i cb nb : ℕ) (CL : List (Fin D.C))
    (st : Fin D.C → ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  gf : Bs74GF m0 m
  hik : i ≤ k
  cbnb : (cb = bfsPrivate74 n + bp74ListA n ∧ nb = bfsPrivate74 n + bp74ListB n) ∨
    (cb = bfsPrivate74 n + bp74ListB n ∧ nb = bfsPrivate74 n + bp74ListA n)
  dists : ∀ v : Fin n, Holds m (bfsDist74 n + v)
    (seedDist (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v)
  clNodup : CL.Nodup
  clMem : ∀ t, t ∈ CL ↔ ∃ v, D.cellOf v = t ∧
    seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v
  cl : ∀ j (h : j < CL.length), Holds m (cb + j) CL[j]
  fi : Holds m (bfsPrivate74 n + bp74Frame n + 1) i
  fnb : Holds m (bfsPrivate74 n + bp74Frame n + 2) nb
  fcb : Holds m (bfsPrivate74 n + bp74Frame n + 4) cb
  flen : Holds m (bfsPrivate74 n + bp74Frame n + 5) CL.length
  stamps : ∀ t : Fin D.C, Holds m (bfsPrivate74 n + bp74Stamp n + t) (st t)
  stLe : ∀ t, st t ≤ i

noncomputable def bs74LayerCost {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n)
    (mask : Fin n → ℕ) (i : ℕ) : ℕ :=
  320 + ∑ c ∈ bs74Cells point D mask i, (bs74PC point D mask i c + 200)

theorem bs74_layer_lt {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n} {mask : Fin n → ℕ}
    {i : ℕ} {CL : List (Fin D.C)}
    (clMem : ∀ t, t ∈ CL ↔ ∃ v, D.cellOf v = t ∧
      seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v)
    (ne : CL.length ≠ 0) : i < n ∧ (bs74Cells point D mask i).Nonempty := by
  have hpos : 0 < CL.length := Nat.pos_of_ne_zero ne
  obtain ⟨v, hv, l⟩ := (clMem CL[0]).mp (List.getElem_mem hpos)
  exact ⟨seedLayer_lt l, CL[0], bs74_mem_cells.mpr ⟨v, hv, l⟩⟩

theorem bs74Layer_step {n Δ k : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {mask : Fin n → ℕ} {m0 : Mem (wordWidth 96 n)} (E : Bs74Env point D mask Δ k m0)
    {i cb nb : ℕ} {CL : List (Fin D.C)} {st : Fin D.C → ℕ} {m : Mem (wordWidth 96 n)}
    (I : Bs74LI point D mask k m0 i cb nb CL st m) (go : CL.length ≠ 0 ∧ i ≠ k) :
    MemSpec bs74Layer m fun c m' ↦ (∃ cb' nb' CL' st',
      Bs74LI point D mask k m0 (i + 1) cb' nb' CL' st' m' ∧
      Holds m' 30 (if CL'.length ≠ 0 ∧ i + 1 ≠ k then 1 else 0)) ∧
      c ≤ bs74LayerCost point D mask i := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  have cN := E.valid.C_le
  have clLen0 : CL.length ≤ D.C := by simpa using I.clNodup.length_le_card
  have hik := I.hik
  have kLt := E.kLt
  obtain ⟨hi, -⟩ := bs74_layer_lt I.clMem go.1
  have LS : Bs74LS point D mask i cb nb CL := ⟨hi, I.cbnb, I.clNodup, I.clMem⟩
  have cbnb := I.cbnb
  obtain ⟨dict, -, -, -, -, h193, h228⟩ := E.at I.gf
  obtain ⟨-, -, -, -, -, hF⟩ := bs74_header dict
  unfold bs74Layer
  refine MemSpec.bind (bs74LayerPre_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (len := CL.length) (by omega) (by omega) (by omega)
    (by omega) (by omega) h193 h228 hF I.flen) ?_
  rintro k1 m1 ⟨q3, q6, q31, fr1, rfl⟩
  have tr1 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → a ≠ bfsPrivate74 n + bp74Frame n + 3 →
      a ≠ bfsPrivate74 n + bp74Frame n + 6 → Holds m a v → Holds m1 a v :=
    fun a v fa la n1 n2 h ↦ (fr1 a fa la n1 n2).trans h
  have P0 : Bs74PI point D mask m0 i cb nb CL CL.length [] st m1 := by
    refine ⟨I.gf.of_frame (fun a fa la ha ↦ fr1 a fa la (by omega) (by omega)), le_rfl,
      fun v ↦ ?_, fun j h ↦ ?_, tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.fi,
      tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.fnb, q3,
      tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.fcb,
      tr1 _ _ (by omega) (by omega) (by omega) (by omega) I.flen, q6, q31, List.nodup_nil,
      fun t ↦ ?_, fun j h ↦ absurd h (by simp),
      fun t ↦ tr1 _ _ (by have := t.isLt; omega) (by omega) (by have := t.isLt; omega)
        (by have := t.isLt; omega) (I.stamps t), fun t ↦ (I.stLe t).trans (by omega),
      fun t ↦ ⟨fun e ↦ absurd e (by have := I.stLe t; omega), fun h ↦ absurd h (by simp)⟩⟩
    · have := v.isLt
      have e : bs74Dist point D mask i (CL.take (CL.length - CL.length)) v =
          seedDist (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) i v := by
        unfold bs74Dist bs74New
        rw [Nat.sub_self, List.take_zero, if_neg (fun h ↦ by simp at h)]
      rw [e]
      exact tr1 _ _ (by omega) (by omega) (by omega) (by omega) (I.dists v)
    · rcases cbnb with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        exact tr1 _ _ (by omega) (by omega) (by omega) (by omega) (I.cl j h)
    · rw [Nat.sub_self, List.take_zero]
      simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro v _ h
      unfold bs74New at h
      simp at h
  refine MemSpec.bind (MemSpec.whileCell (G := ℕ)
    (fun r m' ↦ ∃ NL st', Bs74PI point D mask m0 i cb nb CL r NL st' m') id
    (fun r ↦ ((CL.drop (CL.length - r)).map fun c ↦ bs74PC point D mask i c + 200).sum)
    (by omega) ?_ ?_ ⟨[], st, P0⟩) ?_
  · rintro g m' ⟨NL, st', J⟩
    exact ⟨_, J.c31⟩
  · rintro g m' v ⟨NL, st', J⟩ hv hz
    cases g with
    | zero =>
      exfalso
      rw [J.c31] at hv
      apply hz
      rw [← Value.word.inj (Option.some.inj hv)]
      rfl
    | succ r =>
      have hidx : CL.length - (r + 1) < CL.length := by have := J.hr; omega
      refine MemSpec.mono (bs74Pair_step E LS J hidx) ?_
      rintro c m'' ⟨⟨NL', st'', J'⟩, cost⟩
      refine ⟨r, ⟨NL', st'', J'⟩, Nat.lt_succ_self r, ?_⟩
      have e : CL.drop (CL.length - (r + 1)) =
          CL[CL.length - (r + 1)] :: CL.drop (CL.length - r) := by
        rw [List.drop_eq_getElem_cons hidx,
          show CL.length - (r + 1) + 1 = CL.length - r by have := J.hr; omega]
      rw [e, List.map_cons, List.sum_cons]
      omega
  rintro k2 m2 ⟨g', ⟨NL, st', J⟩, z31, cost2⟩
  have nlLen0 : NL.length ≤ D.C := by simpa using J.nlNodup.length_le_card
  have g0 : g' = 0 := bs74_word_zero J.c31 (by have := J.hr; omega) z31
  subst g0
  obtain ⟨dict2, -, -, -, -, h193', h228'⟩ := E.at J.gf
  obtain ⟨-, -, -, -, -, hF2⟩ := bs74_header dict2
  refine MemSpec.bind (bs74Swap_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (cb := cb) (nb := nb) (nl := NL.length) (i := i)
    (by omega) (by omega) (by omega) (by omega) (by omega) h193' h228' hF2 J.fcb J.fnb J.fnl
    J.fi) ?_
  rintro k3 m3 ⟨w4, w2, w5, w1, fr3, rfl⟩
  have g3 : Bs74GF m0 m3 :=
    J.gf.of_frame (fun a fa la ha ↦ fr3 a fa la (by omega) (by omega) (by omega) (by omega))
  obtain ⟨dict3, -, -, -, depth3, h193'', h228''⟩ := E.at g3
  obtain ⟨-, -, -, -, -, hF3⟩ := bs74_header dict3
  refine MemSpec.mono (bs74Flag_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (len := NL.length) (i := i + 1) (k := k) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) kLt h193'' h228'' hF3 w5 w1
    depth3) ?_
  rintro k4 m4 ⟨fl, s4, ck4⟩
  have tr4 : ∀ a v, a < 2 ^ wordWidth 96 n → 128 ≤ a → a ≠ bfsPrivate74 n + bp74Frame n + 1 →
      a ≠ bfsPrivate74 n + bp74Frame n + 2 → a ≠ bfsPrivate74 n + bp74Frame n + 4 →
      a ≠ bfsPrivate74 n + bp74Frame n + 5 → Holds m2 a v → Holds m4 a v :=
    fun a v fa la n1 n2 n3 n4 h ↦ Holds.of_same (m := m3) ((fr3 a fa la n1 n2 n3 n4).trans h) s4 fa la fa
  have hfull : CL.take (CL.length - 0) = CL := by simp
  have cbnb' : (nb = bfsPrivate74 n + bp74ListA n ∧ cb = bfsPrivate74 n + bp74ListB n) ∨
      (nb = bfsPrivate74 n + bp74ListB n ∧ cb = bfsPrivate74 n + bp74ListA n) := by
    rcases cbnb with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inr ⟨e2, e1⟩
    · exact Or.inl ⟨e2, e1⟩
  refine ⟨⟨nb, cb, NL, st', ⟨g3.of_frame (fun a fa la _ ↦ s4.read fa la fa), by omega, cbnb',
    fun v ↦ ?_, J.nlNodup, fun t ↦ ?_, fun j h ↦ ?_, w1.of_same s4 (by omega) (by omega) (by omega),
    w2.of_same s4 (by omega) (by omega) (by omega), w4.of_same s4 (by omega) (by omega) (by omega),
    w5.of_same s4 (by omega) (by omega) (by omega),
    fun t ↦ tr4 _ _ (by have := t.isLt; omega) (by omega) (by have := t.isLt; omega)
      (by have := t.isLt; omega) (by have := t.isLt; omega) (by have := t.isLt; omega)
      (J.stamps t), J.stLe⟩, fl⟩, ?_⟩
  · have := v.isLt
    have e : bs74Dist point D mask i (CL.take (CL.length - 0)) v =
        seedDist (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v := by
      rw [hfull, bs74_seedDist_succ]
      unfold bs74Dist
      by_cases h : seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) (i + 1) v
      · rw [if_pos h, if_pos ((bs74New_all E.valid I.clMem v).mpr h)]
      · rw [if_neg h, if_neg (fun h' ↦ h ((bs74New_all E.valid I.clMem v).mp h'))]
    rw [← e]
    exact tr4 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (J.dists v)
  · rw [J.nlMem t, hfull]
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ bs74New_all E.valid I.clMem v
  · rcases cbnb with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      exact tr4 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (J.nl j h)
  · have hsum : ((CL.drop (CL.length - CL.length)).map
        fun c ↦ bs74PC point D mask i c + 200).sum =
        ∑ c ∈ bs74Cells point D mask i, (bs74PC point D mask i c + 200) := by
      rw [Nat.sub_self, List.drop_zero, ← List.sum_toFinset _ I.clNodup]
      congr 1
      ext t
      rw [List.mem_toFinset, bs74_mem_cells, I.clMem]
    have c2 : k2 ≤ ((CL.drop (CL.length - CL.length)).map
        fun c ↦ bs74PC point D mask i c + 200).sum + 3 := cost2
    rw [hsum] at c2
    unfold bs74LayerCost
    omega

open Classical in

noncomputable def bs74Phi {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n)
    (mask : Fin n → ℕ) (k j : ℕ) : ℕ :=
  if j < k ∧ (bs74Cells point D mask j).Nonempty then bs74LayerCost point D mask j + 4 else 0

@[expose] public def bfs74 : Stmt := .seq bs74Init (.seq bs74Flag (whileCell 30 bs74Layer))

theorem bfs74_run {n Δ k : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n} {mask : Fin n → ℕ}
    {m0 : Mem (wordWidth 96 n)} (E : Bs74Env point D mask Δ k m0) :
    MemSpec bfs74 m0 fun c m' ↦ (∀ v : Fin n, Holds m' (bfsDist74 n + v)
        (seedDist (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) k v)) ∧
      Bs74GF m0 m' ∧ c ≤ 175 * n + 256 + ∑ j ∈ Finset.range n, bs74Phi point D mask k j := by
  obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit, fit⟩ :=
    bs74_lay n
  have cN := E.valid.C_le
  have kLt := E.kLt
  unfold bfs74
  refine MemSpec.bind (bs74Init_spec E) ?_
  rintro k1 m1 ⟨g1, CL, nd, mem, lst, dst, stp, f1, f2, f4, f5, ck1⟩
  have clLen0 : CL.length ≤ D.C := by simpa using nd.length_le_card
  obtain ⟨dict1, -, -, -, depth1, h193, h228⟩ := E.at g1
  obtain ⟨-, -, -, -, -, hF⟩ := bs74_header dict1
  refine MemSpec.bind (bs74Flag_spec (R4 := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (F := bfsPrivate74 n + bp74Frame n) (len := CL.length) (i := 0) (k := k) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) kLt h193 h228 hF f5 f1 depth1) ?_
  rintro k2 m2 ⟨fl, s2, ck2⟩
  have tr2 : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n → Holds m1 a v → Holds m2 a v :=
    fun a v la fa h ↦ h.of_same s2 fa la fa
  have LI0 : Bs74LI point D mask k m0 0 (bfsPrivate74 n + bp74ListA n)
      (bfsPrivate74 n + bp74ListB n) CL (fun _ ↦ 0) m2 :=
    ⟨g1.of_frame (fun a fa la _ ↦ s2.read fa la fa), Nat.zero_le _, Or.inl ⟨rfl, rfl⟩,
      fun v ↦ tr2 _ _ (by omega) (by have := v.isLt; omega) (dst v), nd, mem,
      fun j h ↦ tr2 _ _ (by omega) (by omega) (lst j h), tr2 _ _ (by omega) (by omega) f1,
      tr2 _ _ (by omega) (by omega) f2, tr2 _ _ (by omega) (by omega) f4,
      tr2 _ _ (by omega) (by omega) f5,
      fun t ↦ tr2 _ _ (by omega) (by have := t.isLt; omega) (stp t), fun _ ↦ le_rfl⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ)
    (fun i m' ↦ ∃ cb nb CL st, Bs74LI point D mask k m0 i cb nb CL st m' ∧
      Holds m' 30 (if CL.length ≠ 0 ∧ i ≠ k then 1 else 0))
    (fun i ↦ n + 1 - i) (fun i ↦ ∑ j ∈ Finset.Ico i n, bs74Phi point D mask k j) (by omega) ?_ ?_
    (g := 0) ⟨_, _, CL, _, LI0, fl⟩) ?_
  · rintro i m' ⟨cb, nb, CL', st, J, fl'⟩
    exact ⟨_, fl'⟩
  · rintro i m' v ⟨cb, nb, CL', st, J, fl'⟩ hv hz
    have go : CL'.length ≠ 0 ∧ i ≠ k := by
      by_contra h
      rw [if_neg h] at fl'
      rw [fl'] at hv
      apply hz
      rw [← Value.word.inj (Option.some.inj hv)]
      rfl
    obtain ⟨hi, ne⟩ := bs74_layer_lt J.clMem go.1
    refine MemSpec.mono (bs74Layer_step E J go) ?_
    rintro c m'' ⟨⟨cb', nb', CL'', st', J', fl''⟩, cost⟩
    refine ⟨i + 1, ⟨cb', nb', CL'', st', J', fl''⟩, by omega, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hi]
    have e : bs74Phi point D mask k i = bs74LayerCost point D mask i + 4 := by
      unfold bs74Phi
      rw [if_pos ⟨by have := J.hik; omega, ne⟩]
    omega
  · rintro c m' ⟨i, ⟨cb, nb, CL', st, J, fl'⟩, z30, cost⟩
    have stop : CL'.length = 0 ∨ i = k := by
      by_contra h
      rw [not_or] at h
      rw [if_pos ⟨h.1, h.2⟩] at fl'
      rw [fl'] at z30
      exact ofNat_word_ne_zero (by norm_num) (by omega) (Value.word.inj (Option.some.inj z30))
    refine ⟨fun v ↦ ?_, J.gf, ?_⟩
    · have hd := J.dists v
      rcases stop with h0 | hk
      · have empty : ∀ u, ¬seedLayer (maskedGraph (thresholdGraph point 1) mask)
            (maskSeeds mask) i u := fun u lu ↦ by
          have hm := (J.clMem _).mpr ⟨u, rfl, lu⟩
          rw [List.eq_nil_of_length_eq_zero h0] at hm
          exact List.not_mem_nil hm
        rw [bs74_seedDist_eq_of_empty J.hik empty v]
        exact hd
      · subst hk
        exact hd
    · rw [← Finset.range_eq_Ico] at cost
      omega

open Classical in

noncomputable def bs74Layers {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n)
    (mask : Fin n → ℕ) (k : ℕ) : List ℕ :=
  (List.range n).filter fun j ↦ decide (j < k ∧ (bs74Cells point D mask j).Nonempty)

noncomputable def bs74PairsOf {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n)
    (mask : Fin n → ℕ) (j : ℕ) : List ((ℤ × ℤ) × ℕ) :=
  (bs74Cells point D mask j).toList.map fun c ↦ (D.cellAt c, j)

theorem bs74_sum_filter (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) (n : ℕ) :
    (((List.range n).filter fun j ↦ decide (p j)).map f).sum =
      ∑ j ∈ Finset.range n, if p j then f j else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem bs74_phi_sum {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n) (mask : Fin n → ℕ)
    (k : ℕ) :
    ∑ j ∈ Finset.range n, bs74Phi point D mask k j =
      ((bs74Layers point D mask k).map fun j ↦ bs74LayerCost point D mask j + 4).sum := by
  unfold bs74Phi bs74Layers
  rw [bs74_sum_filter]

open Classical in

theorem bs74_pair_le {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n} {mask : Fin n → ℕ}
    (valid : D.Valid point) (j : ℕ) (c : Fin D.C) :
    bs74PC point D mask j c + 200 ≤
      bfsPairCost74 8200 400 150
        (Finset.univ.filter fun v ↦ halfUnitCell (point v) = (D.cellAt c, j).1).card
        (bs74Red point mask (D.cellAt c, j).1 (D.cellAt c, j).2)
        (cellOffs74.map fun o ↦ ((D.cellAt c, j), o))
        (fun b ↦ (Finset.univ.filter fun v ↦ halfUnitCell (point v) = b.1.1 + b.2).card)
        (fun b ↦ bs74Red point mask b.1.1 b.1.2) := by
  unfold bs74PC bfsPairCost74
  rw [bs74_cellSize_eq valid c]
  simp only [List.map_map]
  have key : ∀ s x : ℕ, 8000 * (s + 1) + x + 200 ≤ 8200 * (s + 1) + x := fun s x ↦ by omega
  exact key _ _

@[expose] public def bs74CB : ℕ := 300 + 2 * 324 + 4 * 8200 + 72 * 400 + 50 * 150 + 56650

public theorem bs74CB_eq : bs74CB = 126698 := by
  unfold bs74CB
  norm_num

theorem bs74_cost_le {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n} {mask : Fin n → ℕ}
    (valid : D.Valid point) (k : ℕ) :
    300 * (n + 1) + ∑ j ∈ Finset.range n, bs74Phi point D mask k j ≤ bfsSteps74 bs74CB n := by
  classical
  have hne : ∀ l ∈ bs74Layers point D mask k, bs74PairsOf point D mask l ≠ [] := by
    intro j hj
    have hj' := (List.mem_filter.mp hj).2
    obtain ⟨c, hc⟩ := (of_decide_eq_true hj').2
    unfold bs74PairsOf
    exact List.ne_nil_of_mem (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)
  have hnd : ((bs74Layers point D mask k).flatMap (bs74PairsOf point D mask)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · unfold bs74PairsOf
      exact List.Nodup.map (fun a b e ↦ valid.cellAt_inj (congrArg Prod.fst e))
        (Finset.nodup_toList _)
    · refine List.Pairwise.imp ?_ (List.nodup_range.filter _)
      intro a b hab x hx hy
      unfold bs74PairsOf at hx hy
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨c', -, e⟩ := List.mem_map.mp hy
      exact hab (congrArg Prod.snd e).symm
  have hact : ∀ a ∈ (bs74Layers point D mask k).flatMap (bs74PairsOf point D mask),
      ∃ v, halfUnitCell (point v) = a.1 ∧
        seedLayer (maskedGraph (thresholdGraph point 1) mask) (maskSeeds mask) a.2 v := by
    intro a ha
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp ha
    unfold bs74PairsOf at hj
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hj
    obtain ⟨v, hv, lv⟩ := bs74_mem_cells.mp (Finset.mem_toList.mp hc)
    exact ⟨v, by rw [← valid.cellAt_cellOf v, hv], lv⟩
  have hpl : ∀ a ∈ (bs74Layers point D mask k).flatMap (bs74PairsOf point D mask),
      ∀ o ∈ cellOffs74, (fun a (_ : ℤ × ℤ) ↦ bs74Red point mask a.1 a.2) a o ≤ n :=
    fun _ _ _ _ ↦ (Finset.card_le_univ _).trans (by simp)
  have main := bfsMaskedCallCost74_le point mask Finset.univ (fun v _ ↦ Finset.mem_univ v)
    cellOffs74 cellOffs74_nodup cellOffs74_near (bs74Layers point D mask k)
    (bs74PairsOf point D mask) hne hnd hact (fun a _ ↦ bs74Red point mask a.1 a.2) hpl
    300 324 8200 400 150
  unfold bfsSteps74 bs74CB
  refine le_trans ?_ main
  unfold bfsCallCost74
  rw [bs74_phi_sum]
  apply Nat.add_le_add_left
  apply List.sum_le_sum
  intro j _
  unfold bs74LayerCost bs74PairsOf
  rw [List.map_map, Finset.sum_map_toList]
  have h2 := Finset.sum_le_sum (s := bs74Cells point D mask j)
    (fun c _ ↦ bs74_pair_le (mask := mask) valid j c)
  have e : ∀ x y : ℕ, x ≤ y → 320 + x + 4 ≤ 324 + y := fun x y h ↦ by omega
  exact e _ _ h2

public theorem bfs74_core : BfsCore74 bfs74 (bfsSteps74 bs74CB) where
  spec := by
    intro n ctx m mask k hk markLe dir inp ready depth marks
    obtain ⟨D, valid, dict⟩ := ready
    have E : Bs74Env ctx.point D mask ctx.Δ k m :=
      ⟨valid, dict, dir, inp, marks, markLe, depth, hk⟩
    obtain ⟨hCO, hSt, hLA, hLB, hSp, hFr, hLe, hCe, hDe, hSeed, hDi, hP, hIn, hB, lo, pfit,
      fit⟩ := bs74_lay n
    refine MemSpec.mono (bfs74_run E) ?_
    rintro c m' ⟨dist, gf, cost⟩
    have acc := bs74_cost_le (mask := mask) valid k
    refine ⟨dist, gf.f2.mono (by omega) (by unfold bp74Stamp; omega),
      gf.f1.mono (by unfold low74Query; omega) (by unfold cstackBase; omega),
      gf.f1.mono (by omega) le_rfl, gf.f3.mono (by omega) le_rfl, by omega⟩

public theorem bfs74_seeds :
    BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs74 (bfsSteps74 bs74CB) :=
  bfs74_core.toBfsSeeds74

public theorem bfs74_steps_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (bfsSteps74 bs74CB n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (1 + ε) :=
  bfsSteps74_asymptotic bs74CB hε

#print axioms bs74_seedDist_le
#print axioms bs74_reached_iff
#print axioms bs74_seedDist_eq_iff
#print axioms bs74_seedDist_eq_n_iff
#print axioms bs74_seedDist_succ
#print axioms bs74_seedDist_zero
#print axioms bs74_seedLayer_exists_of_le
#print axioms bs74_seedDist_eq_of_empty
#print axioms bs74_cellSize_eq
#print axioms bs74CB_eq
#print axioms bfs74_core
#print axioms bfs74_seeds
#print axioms bfs74_steps_asymptotic
#print axioms bs74Dist_step
#print axioms bs74_next_mem
#print axioms bs74_reds_length
#print axioms bs74VertLoop_spec
#print axioms bs74Init_spec
#print axioms bs74Pair_step
#print axioms bs74Layer_step
#print axioms bfs74_run
#print axioms bs74_cost_le

end BaselineAudit
