module

public import Geom74KeysAudit
public import Order74SortAudit
public import Query74RecordsDenseAudit

namespace BaselineAudit
open UDG.Ram

section math
variable {n : ℕ}

@[expose] public noncomputable def dictKey74 (point : Fin n → ℝ × ℝ) (i : ℕ) : ℕ :=
  if h : i < n then geomKey74 point ⟨i, h⟩ else 0

public theorem dictKey74_fin (point : Fin n → ℝ × ℝ) (v : Fin n) :
    dictKey74 point v = geomKey74 point v := by
  simp [dictKey74, v.isLt]

@[expose] public noncomputable def dictCuts74 (point : Fin n → ℝ × ℝ) : Finset ℕ :=
  Finset.univ.image (geomKey74 point)

public theorem geomKey74_mem_cuts (point : Fin n → ℝ × ℝ) (v : Fin n) :
    geomKey74 point v ∈ dictCuts74 point :=
  Finset.mem_image_of_mem _ (Finset.mem_univ v)

public theorem mem_dictCuts74 {point : Fin n → ℝ × ℝ} {x : ℕ} :
    x ∈ dictCuts74 point ↔ ∃ v, geomKey74 point v = x := by
  simp [dictCuts74]

public theorem geomKey74_decode {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point) (v : Fin n) :
    geomKey74 point v / (2 * n + 1) = (cellX74 point v - geomMin74 (cellX74 point)).toNat ∧
      geomKey74 point v % (2 * n + 1) = (cellY74 point v - geomMin74 (cellY74 point)).toNat := by
  obtain ⟨-, -, y0, y1⟩ := geomKey74_coord_bounds ok v
  have hb : (cellY74 point v - geomMin74 (cellY74 point)).toNat < 2 * n + 1 := by omega
  unfold geomKey74
  generalize (cellX74 point v - geomMin74 (cellX74 point)).toNat = a
  generalize (cellY74 point v - geomMin74 (cellY74 point)).toNat = b at hb
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

public theorem dictCuts74_lt {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point) {x : ℕ}
    (hx : x ∈ dictCuts74 point) : x < (2 * n + 1) * (2 * n + 1) := by
  obtain ⟨v, rfl⟩ := mem_dictCuts74.mp hx
  have := geomKey74_lt ok v
  rw [sq] at this
  exact this

@[expose] public noncomputable def dictCellAt74 (point : Fin n → ℝ × ℝ) (c : ℕ) : ℤ × ℤ :=
  (geomMin74 (cellX74 point) + ((rankCutValue (dictCuts74 point) c / (2 * n + 1) : ℕ) : ℤ),
    geomMin74 (cellY74 point) + ((rankCutValue (dictCuts74 point) c % (2 * n + 1) : ℕ) : ℤ))

public theorem dictCellAt74_key {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point) (v : Fin n) :
    dictCellAt74 point (rankCutIndex (dictCuts74 point) (geomKey74 point v)) =
      halfUnitCell (point v) := by
  obtain ⟨x0, -, y0, -⟩ := geomKey74_coord_bounds ok v
  obtain ⟨dx, dy⟩ := geomKey74_decode ok v
  unfold dictCellAt74
  rw [rankCutValue_rankCutIndex (geomKey74_mem_cuts point v), dx, dy, Int.toNat_of_nonneg x0,
    Int.toNat_of_nonneg y0]
  refine Prod.ext ?_ ?_
  · show geomMin74 (cellX74 point) + (cellX74 point v - geomMin74 (cellX74 point)) = _
    simp only [cellX74]
    omega
  · show geomMin74 (cellY74 point) + (cellY74 point v - geomMin74 (cellY74 point)) = _
    simp only [cellY74]
    omega

public theorem ord74_length {ord : List ℕ} (h : ord.Perm (List.range n)) : ord.length = n := by
  simpa using h.length_eq

public theorem ord74_lt {ord : List ℕ} (h : ord.Perm (List.range n)) {r : ℕ}
    (hr : r < ord.length) : ord[r] < n :=
  List.mem_range.mp (h.mem_iff.mp (List.getElem_mem hr))

@[expose] public def ordFin74 {ord : List ℕ} (h : ord.Perm (List.range n)) (i : Fin n) : Fin n :=
  ⟨ord[(i : ℕ)]'(by rw [ord74_length h]; exact i.isLt), ord74_lt h _⟩

public theorem ordFin74_injective {ord : List ℕ} (h : ord.Perm (List.range n)) :
    Function.Injective (ordFin74 h) := by
  intro i j e
  have nd : ord.Nodup := h.nodup_iff.mpr List.nodup_range
  have e' := congrArg Fin.val e
  simp only [ordFin74] at e'
  exact Fin.ext ((List.Nodup.getElem_inj_iff nd).mp e')

@[expose] public noncomputable def ordEquiv74 {ord : List ℕ} (h : ord.Perm (List.range n)) :
    Fin n ≃ Fin n :=
  Equiv.ofBijective (ordFin74 h)
    ⟨ordFin74_injective h, Finite.injective_iff_surjective.mp (ordFin74_injective h)⟩

public theorem ordEquiv74_val {ord : List ℕ} (h : ord.Perm (List.range n)) (i : Fin n) :
    ((ordEquiv74 h i : Fin n) : ℕ) = ord.getD i 0 := by
  have hi : (i : ℕ) < ord.length := by rw [ord74_length h]; exact i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  rfl

public theorem ord74_exists {ord : List ℕ} (h : ord.Perm (List.range n)) (v : Fin n) :
    ∃ r, r < n ∧ ord.getD r 0 = v := by
  have mem : (v : ℕ) ∈ ord := h.mem_iff.mpr (List.mem_range.mpr v.isLt)
  obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp mem
  exact ⟨r, by rw [← ord74_length h]; exact hr, by rw [List.getD_eq_getElem _ _ hr, e]⟩

@[expose] public noncomputable def geomDict74 (point : Fin n → ℝ × ℝ) {ord : List ℕ}
    (h : ord.Perm (List.range n)) : CellDict74 n where
  C := (dictCuts74 point).card
  cellOf v := ⟨rankCutIndex (dictCuts74 point) (geomKey74 point v),
    rankCutIndex_lt_card (geomKey74_mem_cuts point v)⟩
  cellAt c := dictCellAt74 point c
  vert := ordEquiv74 h

@[expose] public noncomputable def dictSorted74 (point : Fin n → ℝ × ℝ) (ord : List ℕ)
    (r : ℕ) : ℕ :=
  dictKey74 point (ord.getD r 0)

@[expose] public noncomputable def dictDense74 (point : Fin n → ℝ × ℝ) (ord : List ℕ)
    (r : ℕ) : ℕ :=
  rankCutIndex (dictCuts74 point) (dictSorted74 point ord r)

public theorem dictSorted74_fin {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) {r : ℕ} (hr : r < n) :
    dictSorted74 point ord r = geomKey74 point (ordFin74 h ⟨r, hr⟩) := by
  have hr' : r < ord.length := by rw [ord74_length h]; exact hr
  unfold dictSorted74
  rw [List.getD_eq_getElem _ _ hr', ← dictKey74_fin]
  rfl

public theorem dictSorted74_mono {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (hs : IsStableOrder (dictKey74 point) n ord) {r r' : ℕ} (le : r ≤ r') (lt : r' < n) :
    dictSorted74 point ord r ≤ dictSorted74 point ord r' := by
  rcases Nat.eq_or_lt_of_le le with e | e
  · rw [e]
  · have len := ord74_length hs.1
    have p := List.pairwise_iff_getElem.mp hs.2 r r' (by omega) (by omega) e
    unfold StableBefore at p
    unfold dictSorted74
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    omega

public theorem dictSorted74_mem {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) {r : ℕ} (hr : r < n) :
    dictSorted74 point ord r ∈ dictCuts74 point := by
  rw [dictSorted74_fin h hr]
  exact geomKey74_mem_cuts point _

public theorem dictCuts74_iff {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) (x : ℕ) :
    x ∈ dictCuts74 point ↔ ∃ r < n, dictSorted74 point ord r = x := by
  constructor
  · intro hx
    obtain ⟨v, rfl⟩ := mem_dictCuts74.mp hx
    obtain ⟨r, hr, e⟩ := ord74_exists h v
    refine ⟨r, hr, ?_⟩
    unfold dictSorted74
    rw [e, dictKey74_fin]
  · rintro ⟨r, hr, rfl⟩
    exact dictSorted74_mem h hr

public theorem geomDict74_cellOf_vert {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) (i : Fin n) :
    (((geomDict74 point h).cellOf ((geomDict74 point h).vert i) : Fin _) : ℕ) =
      dictDense74 point ord i := by
  show rankCutIndex (dictCuts74 point) (geomKey74 point (ordFin74 h i)) = _
  unfold dictDense74
  rw [dictSorted74_fin h i.isLt]

public theorem geomDict74_valid {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point)
    {ord : List ℕ} (hs : IsStableOrder (dictKey74 point) n ord) :
    (geomDict74 point hs.1).Valid point where
  cellAt_cellOf v := dictCellAt74_key ok v
  cellAt_inj := by
    intro c c' e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [geomDict74, dictCellAt74] at e1 e2
    have d : rankCutValue (dictCuts74 point) c / (2 * n + 1) =
        rankCutValue (dictCuts74 point) c' / (2 * n + 1) := by omega
    have r : rankCutValue (dictCuts74 point) c % (2 * n + 1) =
        rankCutValue (dictCuts74 point) c' % (2 * n + 1) := by omega
    have v : rankCutValue (dictCuts74 point) c = rankCutValue (dictCuts74 point) c' := by
      rw [← Nat.div_add_mod (rankCutValue (dictCuts74 point) c) (2 * n + 1), d, r,
        Nat.div_add_mod]
    obtain ⟨-, i1⟩ := rankCutValue_mem_index (cuts := dictCuts74 point) c.isLt
    obtain ⟨-, i2⟩ := rankCutValue_mem_index (cuts := dictCuts74 point) c'.isLt
    exact Fin.ext (by rw [← i1, ← i2, v])
  cellOf_surj := by
    intro c
    obtain ⟨mem, idx⟩ := rankCutValue_mem_index (cuts := dictCuts74 point) c.isLt
    obtain ⟨v, hv⟩ := mem_dictCuts74.mp mem
    exact ⟨v, Fin.ext (by show rankCutIndex _ (geomKey74 point v) = _; rw [hv, idx])⟩
  vert_sorted := by
    intro i j hij
    rw [Fin.le_iff_val_le_val, Function.comp_apply, Function.comp_apply,
      geomDict74_cellOf_vert, geomDict74_cellOf_vert]
    unfold dictDense74
    exact (rankCutIndex_le_iff (dictSorted74_mem hs.1 i.isLt) (dictSorted74_mem hs.1 j.isLt)).mpr
      (dictSorted74_mono hs hij j.isLt)

public theorem geomDict74_card_filter {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v ↦ P ((geomDict74 point h).cellOf v)).card =
      ∑ r ∈ Finset.range n, if P (dictDense74 point ord r) then 1 else 0 := by
  have bij : (Finset.univ.filter fun v ↦ P ((geomDict74 point h).cellOf v)).card =
      (Finset.univ.filter fun i ↦ P ((geomDict74 point h).cellOf
        ((geomDict74 point h).vert i))).card := by
    refine (Finset.card_bij (fun j _ ↦ (geomDict74 point h).vert j) ?_ ?_ ?_).symm
    · intro j hj
      simpa using hj
    · intro a _ b _ e
      exact (geomDict74 point h).vert.injective e
    · intro v hv
      exact ⟨(geomDict74 point h).vert.symm v, by simpa using hv, by simp⟩
  rw [bij, Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ if P (dictDense74 point ord r) then 1 else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [geomDict74_cellOf_vert]

public theorem geomDict74_cellStart {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) (c : Fin (geomDict74 point h).C) :
    (geomDict74 point h).cellStart c =
      ∑ r ∈ Finset.range n, if dictDense74 point ord r < c then 1 else 0 := by
  unfold CellDict74.cellStart
  rw [← geomDict74_card_filter h (fun x ↦ x < (c : ℕ))]
  congr 1

public theorem geomDict74_cellSize {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    (h : ord.Perm (List.range n)) (c : Fin (geomDict74 point h).C) :
    (geomDict74 point h).cellSize c =
      ∑ r ∈ Finset.range n, if dictDense74 point ord r = c then 1 else 0 := by
  unfold CellDict74.cellSize
  rw [← geomDict74_card_filter h (fun x ↦ x = (c : ℕ))]
  congr 1

section scan
variable {point : Fin n → ℝ × ℝ} {ord : List ℕ}

public theorem dictDense74_first (hs : IsStableOrder (dictKey74 point) n ord) (hn : 0 < n) :
    dictDense74 point ord 0 = 0 :=
  rankCutIndex_eq_zero (dictSorted74_mem hs.1 hn) fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := (dictCuts74_iff hs.1 c).mp hc
    exact dictSorted74_mono hs (Nat.zero_le _) hr

public theorem dictDense74_next (hs : IsStableOrder (dictKey74 point) n ord) {r : ℕ}
    (hr : r + 1 < n) (ne : dictSorted74 point ord r ≠ dictSorted74 point ord (r + 1)) :
    dictDense74 point ord (r + 1) = dictDense74 point ord r + 1 := by
  have le := dictSorted74_mono hs (show r ≤ r + 1 by omega) hr
  refine rankCutIndex_succ (dictSorted74_mem hs.1 (by omega)) (dictSorted74_mem hs.1 hr)
    (by omega) ?_
  intro c hc lt
  obtain ⟨s, hs', rfl⟩ := (dictCuts74_iff hs.1 c).mp hc
  by_cases h : s ≤ r
  · exact absurd (dictSorted74_mono hs h (by omega)) (by omega)
  · exact dictSorted74_mono hs (by omega) hs'

public theorem dictDense74_mono (hs : IsStableOrder (dictKey74 point) n ord) {r r' : ℕ}
    (le : r ≤ r') (lt : r' < n) : dictDense74 point ord r ≤ dictDense74 point ord r' :=
  (rankCutIndex_le_iff (dictSorted74_mem hs.1 (by omega)) (dictSorted74_mem hs.1 lt)).mpr
    (dictSorted74_mono hs le lt)

public theorem dictDense74_last (hs : IsStableOrder (dictKey74 point) n ord) (hn : 0 < n) :
    dictDense74 point ord (n - 1) + 1 = (dictCuts74 point).card :=
  rankCutIndex_add_one_eq_card (dictSorted74_mem hs.1 (by omega)) fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := (dictCuts74_iff hs.1 c).mp hc
    exact dictSorted74_mono hs (by omega) (by omega)

public theorem dictDense74_lt_card (hs : IsStableOrder (dictKey74 point) n ord) {r : ℕ}
    (hr : r < n) : dictDense74 point ord r < (dictCuts74 point).card :=
  rankCutIndex_lt_card (dictSorted74_mem hs.1 hr)

@[expose] public noncomputable def dictLt74 (point : Fin n → ℝ × ℝ) (ord : List ℕ) (j c : ℕ) :
    ℕ :=
  ∑ r ∈ Finset.range j, if dictDense74 point ord r < c then 1 else 0

@[expose] public noncomputable def dictEq74 (point : Fin n → ℝ × ℝ) (ord : List ℕ) (j c : ℕ) :
    ℕ :=
  ∑ r ∈ Finset.range j, if dictDense74 point ord r = c then 1 else 0

public theorem dictLt74_succ (j c : ℕ) : dictLt74 point ord (j + 1) c =
    dictLt74 point ord j c + if dictDense74 point ord j < c then 1 else 0 :=
  Finset.sum_range_succ _ _

public theorem dictEq74_succ (j c : ℕ) : dictEq74 point ord (j + 1) c =
    dictEq74 point ord j c + if dictDense74 point ord j = c then 1 else 0 :=
  Finset.sum_range_succ _ _

public theorem dictLt74_add_eq {j d : ℕ} (below : ∀ r < j, dictDense74 point ord r ≤ d) :
    dictLt74 point ord j d + dictEq74 point ord j d = j := by
  induction j with
  | zero => simp [dictLt74, dictEq74]
  | succ j ih =>
    rw [dictLt74_succ, dictEq74_succ]
    have := ih (fun r hr ↦ below r (by omega))
    have b := below j (by omega)
    split_ifs <;> omega

public theorem dictEq74_eq_zero {j d : ℕ} (below : ∀ r < j, dictDense74 point ord r < d) :
    dictEq74 point ord j d = 0 := by
  unfold dictEq74
  apply Finset.sum_eq_zero
  intro r hr
  have := below r (Finset.mem_range.mp hr)
  rw [ite_eq_right (by omega)]

@[expose] public noncomputable def dictK74 (point : Fin n → ℝ × ℝ) (ord : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else dictDense74 point ord (j - 1) + 1

@[expose] public noncomputable def dictLast74 (point : Fin n → ℝ × ℝ) (ord : List ℕ)
    (L j : ℕ) : ℕ :=
  if j = 0 then L else dictSorted74 point ord (j - 1)

@[expose] public noncomputable def dictLen74 (point : Fin n → ℝ × ℝ) (ord : List ℕ) (j : ℕ) :
    ℕ :=
  if j = 0 then 0 else dictEq74 point ord j (dictDense74 point ord (j - 1))

public theorem dict74_scan_step (hs : IsStableOrder (dictKey74 point) n ord) {L j : ℕ}
    (big : ∀ r < n, dictSorted74 point ord r < L) (hj : j < n) :
    (if dictSorted74 point ord j = dictLast74 point ord L j then 1 else 0) ≤
        dictK74 point ord j ∧
      dictK74 point ord j + 1 -
          (if dictSorted74 point ord j = dictLast74 point ord L j then 1 else 0) =
        dictDense74 point ord j + 1 ∧
      dictLen74 point ord j *
          (if dictSorted74 point ord j = dictLast74 point ord L j then 1 else 0) + 1 =
        dictEq74 point ord (j + 1) (dictDense74 point ord j) ∧
      dictDense74 point ord j ≤ dictK74 point ord j := by
  rcases j with _ | s
  · have h0 := dictDense74_first hs hj
    have b := big 0 hj
    have ne : dictSorted74 point ord 0 ≠ dictLast74 point ord L 0 := by
      simp only [dictLast74, ↓reduceIte]
      omega
    have q : dictEq74 point ord (0 + 1) (dictDense74 point ord 0) = 1 := by
      rw [dictEq74_succ]
      simp [dictEq74]
    rw [ite_eq_right ne, q]
    refine ⟨by simp [dictK74], by simp [dictK74, h0], by simp [dictLen74], by simp [dictK74, h0]⟩
  · have hl : dictLast74 point ord L (s + 1) = dictSorted74 point ord s := by simp [dictLast74]
    have hK : dictK74 point ord (s + 1) = dictDense74 point ord s + 1 := by simp [dictK74]
    have hL : dictLen74 point ord (s + 1) =
        dictEq74 point ord (s + 1) (dictDense74 point ord s) := by simp [dictLen74]
    rw [hl, hK, hL, dictEq74_succ (s + 1) (dictDense74 point ord (s + 1)), ite_eq_left rfl]
    by_cases eq : dictSorted74 point ord (s + 1) = dictSorted74 point ord s
    · have dd : dictDense74 point ord (s + 1) = dictDense74 point ord s := by
        unfold dictDense74; rw [eq]
      rw [ite_eq_left eq, dd]
      omega
    · have dd := dictDense74_next hs hj (Ne.symm eq)
      have z : dictEq74 point ord (s + 1) (dictDense74 point ord (s + 1)) = 0 :=
        dictEq74_eq_zero fun r hr ↦ by
          have := dictDense74_mono hs (show r ≤ s by omega) (by omega)
          omega
      rw [ite_eq_right eq, z, dd]
      omega

end scan

public theorem dict74_offset_iff {W x y x' y' o : ℕ} (hy' : y' < W) :
    (x' + 2 = x + o / 5 ∧ y' + 2 = y + o % 5) ↔
      ((2 ≤ y + o % 5 ∧ y + o % 5 < W + 2) ∧
        W * x' + y' + (2 * W + 2) = W * x + y + (o / 5 * W + o % 5)) := by
  rw [Nat.mul_comm (o / 5) W]
  constructor
  · rintro ⟨hx, hy2⟩
    have m := congrArg (W * ·) hx
    simp only [mul_add] at m
    omega
  · rintro ⟨⟨r1, r2⟩, e⟩
    have hx : x' + 2 = x + o / 5 := by
      rcases lt_trichotomy (x' + 2) (x + o / 5) with l | l | l
      · have m := Nat.mul_le_mul_left W (show x' + 2 + 1 ≤ x + o / 5 by omega)
        simp only [mul_add] at m
        omega
      · exact l
      · have m := Nat.mul_le_mul_left W (show x + o / 5 + 1 ≤ x' + 2 by omega)
        simp only [mul_add] at m
        omega
    have m := congrArg (W * ·) hx
    simp only [mul_add] at m
    omega

public theorem dictCellAt74_offset_iff {point : Fin n → ℝ × ℝ} (c c' o : ℕ) :
    dictCellAt74 point c' = gridOffsetCell (dictCellAt74 point c) o ↔
      ((2 ≤ rankCutValue (dictCuts74 point) c % (2 * n + 1) + o % 5 ∧
          rankCutValue (dictCuts74 point) c % (2 * n + 1) + o % 5 < 2 * n + 1 + 2) ∧
        rankCutValue (dictCuts74 point) c' + (2 * (2 * n + 1) + 2) =
          rankCutValue (dictCuts74 point) c + (o / 5 * (2 * n + 1) + o % 5)) := by
  have hv := Nat.div_add_mod (rankCutValue (dictCuts74 point) c) (2 * n + 1)
  have hv' := Nat.div_add_mod (rankCutValue (dictCuts74 point) c') (2 * n + 1)
  have hy := Nat.mod_lt (rankCutValue (dictCuts74 point) c) (show 0 < 2 * n + 1 by omega)
  have hy' := Nat.mod_lt (rankCutValue (dictCuts74 point) c') (show 0 < 2 * n + 1 by omega)
  have core := dict74_offset_iff (o := o) (x := rankCutValue (dictCuts74 point) c / (2 * n + 1))
    (x' := rankCutValue (dictCuts74 point) c' / (2 * n + 1))
    (y := rankCutValue (dictCuts74 point) c % (2 * n + 1)) hy'
  unfold dictCellAt74 gridOffsetCell
  rw [Prod.ext_iff]
  simp only
  constructor
  · rintro ⟨e1, e2⟩
    obtain ⟨r, e⟩ := core.mp ⟨by omega, by omega⟩
    exact ⟨r, by omega⟩
  · rintro ⟨r, e⟩
    obtain ⟨e1, e2⟩ := core.mpr ⟨r, by omega⟩
    exact ⟨by omega, by omega⟩

public theorem geomDict74_nbr {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point) {ord : List ℕ}
    (hs : IsStableOrder (dictKey74 point) n ord) (c : Fin (geomDict74 point hs.1).C) {o p kp : ℕ}
    (ho : o < 25) (hp : p ≤ (dictCuts74 point).card)
    (lower : ∀ q < p, rankCutValue (dictCuts74 point) q + (2 * (2 * n + 1) + 2) <
      rankCutValue (dictCuts74 point) c + (o / 5 * (2 * n + 1) + o % 5))
    (upper : p < (dictCuts74 point).card →
      rankCutValue (dictCuts74 point) c + (o / 5 * (2 * n + 1) + o % 5) ≤
        rankCutValue (dictCuts74 point) p + (2 * (2 * n + 1) + 2))
    (hk : (p < (dictCuts74 point).card ∧ kp = rankCutValue (dictCuts74 point) p) ∨
      (p = (dictCuts74 point).card ∧ kp = (2 * n + 1 + 2) * (2 * n + 1 + 2))) :
    (geomDict74 point hs.1).nbr c o =
      (p + 1) * (if 2 ≤ rankCutValue (dictCuts74 point) c % (2 * n + 1) + o % 5 then 1 else 0) *
        (if rankCutValue (dictCuts74 point) c % (2 * n + 1) + o % 5 < 2 * n + 1 + 2 then 1
          else 0) *
        (if kp + (2 * (2 * n + 1) + 2) =
            rankCutValue (dictCuts74 point) c + (o / 5 * (2 * n + 1) + o % 5) then 1 else 0) := by
  have valid := geomDict74_valid ok hs
  have cC : (c : ℕ) < (dictCuts74 point).card := c.isLt
  have cLt : rankCutValue (dictCuts74 point) c < (2 * n + 1) * (2 * n + 1) :=
    dictCuts74_lt ok (rankCutValue_mem_index cC).1
  have o5 : o / 5 * (2 * n + 1) ≤ 4 * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
  have sq : (2 * n + 1 + 2) * (2 * n + 1 + 2) = (2 * n + 1) * (2 * n + 1) + 4 * (2 * n + 1) + 4 := by
    ring
  by_cases ex : ∃ c' : Fin (geomDict74 point hs.1).C,
      (geomDict74 point hs.1).cellAt c' = gridOffsetCell ((geomDict74 point hs.1).cellAt c) o
  · obtain ⟨c', e⟩ := ex
    rw [valid.nbr_eq e]
    obtain ⟨⟨r1, r2⟩, eq⟩ := (dictCellAt74_offset_iff (point := point) c c' o).mp e
    have c'C : (c' : ℕ) < (dictCuts74 point).card := c'.isLt
    have cp : (c' : ℕ) = p := by
      rcases lt_trichotomy (c' : ℕ) p with l | l | l
      · have := lower c' l
        omega
      · exact l
      · have := upper (by omega)
        have := rankCutValue_lt l c'C
        omega
    rcases hk with ⟨-, hk⟩ | ⟨hp', -⟩
    · rw [ite_eq_left r1, ite_eq_left r2, ite_eq_left (by rw [hk, ← cp]; exact eq), cp]
      ring
    · omega
  · have z : (geomDict74 point hs.1).nbr c o = 0 := by
      unfold CellDict74.nbr
      rw [dite_eq_right ex]
    rw [z]
    by_cases r1 : 2 ≤ rankCutValue (dictCuts74 point) c % (2 * n + 1) + o % 5
    · by_cases r2 : rankCutValue (dictCuts74 point) c % (2 * n + 1) + o % 5 < 2 * n + 1 + 2
      · rw [ite_eq_left r1, ite_eq_left r2, ite_eq_right]
        · ring
        · intro eq
          rcases hk with ⟨pC, hk⟩ | ⟨-, hk⟩
          · exact ex ⟨⟨p, pC⟩, (dictCellAt74_offset_iff (point := point) c p o).mpr
              ⟨⟨r1, r2⟩, by rw [← hk]; exact eq⟩⟩
          · have := Nat.mod_lt (o) (show 0 < 5 by omega)
            rw [sq] at hk
            generalize (2 * n + 1) * (2 * n + 1) = X at hk cLt
            omega
      · rw [ite_eq_right r2]
        ring
    · rw [ite_eq_right r1]
      ring

end math

section helpers
variable {w : ℕ} {m : Mem w}

private theorem dict74_evalEq {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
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

private theorem dict74_evalLt {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .lt (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a < b then 1 else 0))) := by
  by_cases h : a < b <;>
    simp [evalWordBinary, comparisonWord, BitVec.ult_eq_decide, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, h]

private theorem dict74_evalLe {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    evalWordBinary .le (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (if a ≤ b then 1 else 0))) := by
  by_cases h : a ≤ b <;>
    simp [evalWordBinary, comparisonWord, BitVec.ule_eq_decide, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, h]

public theorem dict74EqCells_spec {dst aSlot bSlot a b e : ℕ}
    (aCell : Holds m aSlot a) (bCell : Holds m bSlot b) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (he : e = if a = b then 1 else 0)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .eq dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w e)))) := by
  subst he
  exact order74OpCells_spec aCell bCell (dict74_evalEq ha hb) aFits bFits dstFits

public theorem dict74LtCells_spec {dst aSlot bSlot a b e : ℕ}
    (aCell : Holds m aSlot a) (bCell : Holds m bSlot b) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (he : e = if a < b then 1 else 0)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .lt dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w e)))) := by
  subst he
  exact order74OpCells_spec aCell bCell (dict74_evalLt ha hb) aFits bFits dstFits

public theorem dict74LeCells_spec {dst aSlot bSlot a b e : ℕ}
    (aCell : Holds m aSlot a) (bCell : Holds m bSlot b) (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (he : e = if a ≤ b then 1 else 0)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (order74OpCells .le dst aSlot bSlot) m
      (Writes 7 (cellUpdate m dst (.word (BitVec.ofNat w e)))) := by
  subst he
  exact order74OpCells_spec aCell bCell (dict74_evalLe ha hb) aFits bFits dstFits

end helpers

@[expose] public def DictFrame74 {w : ℕ} (C lo hi : ℕ) (m m' : Mem w) : Prop :=
  ∀ i, i < 2 ^ w → (i < C ∨ C + 32 ≤ i) → (i < lo ∨ hi ≤ i) →
    m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)

namespace DictFrame74

variable {w C lo hi : ℕ}

public theorem refl (m : Mem w) : DictFrame74 C lo hi m m := fun _ _ _ _ ↦ rfl

public theorem trans {m₁ m₂ m₃ : Mem w} (h₁ : DictFrame74 C lo hi m₁ m₂)
    (h₂ : DictFrame74 C lo hi m₂ m₃) : DictFrame74 C lo hi m₁ m₃ :=
  fun i fi a b ↦ (h₂ i fi a b).trans (h₁ i fi a b)

public theorem mono {m m' : Mem w} (h : DictFrame74 C lo hi m m') {lo' hi' : ℕ}
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : DictFrame74 C lo' hi' m m' :=
  fun i fi a b ↦ h i fi a (by omega)

public theorem same {m m' : Mem w} (h : DictFrame74 C lo hi m m') {a b : ℕ}
    (hc : b ≤ C ∨ C + 32 ≤ a) (hw : b ≤ lo ∨ hi ≤ a) : Same a b m m' :=
  fun i fi li ui ↦ h i fi (by omega) (by omega)

end DictFrame74

@[expose] public def dictSetup74 (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N (C + 14))
  (.seq (copyWordCell (dir74Base .bfsWork) (C + 15))
  (.seq (bumpCell (C + 15) (C + 15) (C + 14) 2)
  (.seq (addConstCell (C + 15) (C + 15) 18)
  (.seq (order74OpCells .add (C + 16) (C + 14) (C + 14))
  (.seq (addConstCell (C + 16) (C + 16) 1)
  (.seq (bumpCell (C + 17) (C + 15) (C + 14) 29)
  (.seq (addConstCell (C + 17) (C + 17) 61)
  (.seq (copyWordCell (C + 14) C)
  (.seq (storeConstCell 0 (C + 1))
  (.seq (bumpCell (C + 2) (C + 15) (C + 14) 32)
  (.seq (addConstCell (C + 2) (C + 2) 64)
  (.seq (copyWordCell (C + 2) (C + 3))
  (.seq (bumpCell (C + 4) (C + 1) dir74Clog 3)
  (.seq (addConstCell (C + 4) (C + 4) 2)
  (.seq (order74OpCells .add (C + 5) (C + 2) (C + 14))
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (order74OpCells .add (C + 6) (C + 5) (C + 14))
  (.seq (addConstCell (C + 6) (C + 6) 3)
  (.seq (order74OpCells .add (C + 7) (C + 6) (C + 14))
    (addConstCell (C + 7) (C + 7) 2))))))))))))))))))))

public theorem dictSetup74_spec {w C n ℓ B : ℕ} {m : Mem w} (ctrl : C + 32 ≤ 192)
    (lowB : 256 ≤ B) (top : B + 40 * n + 100 < 2 ^ w)
    (nCell : Holds m dir74N n) (lCell : Holds m dir74Clog ℓ)
    (bCell : Holds m (dir74Base .bfsWork) B) :
    MemSpec (dictSetup74 C) m fun c m' ↦
      Holds m' C n ∧ Holds m' (C + 1) 0 ∧ Holds m' (C + 2) (B + 2 * n + 18 + 32 * n + 64) ∧
      Holds m' (C + 3) (B + 2 * n + 18 + 32 * n + 64) ∧ Holds m' (C + 4) (3 * ℓ + 2) ∧
      Holds m' (C + 5) (B + 2 * n + 18 + 32 * n + 64 + n + 1) ∧
      Holds m' (C + 6) (B + 2 * n + 18 + 32 * n + 64 + n + 1 + n + 3) ∧
      Holds m' (C + 7) (B + 2 * n + 18 + 32 * n + 64 + n + 1 + n + 3 + n + 2) ∧
      Holds m' (C + 14) n ∧ Holds m' (C + 15) (B + 2 * n + 18) ∧
      Holds m' (C + 16) (2 * n + 1) ∧ Holds m' (C + 17) (B + 2 * n + 18 + 29 * n + 61) ∧
      DictFrame74 C 0 0 m m' ∧ c ≤ 300 := by
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  have hB : dir74Base .bfsWork = 228 := rfl
  rw [hN] at nCell
  rw [hL] at lCell
  rw [hB] at bCell
  unfold dictSetup74
  rw [hN, hL, hB]
  mstep copyWordCell_spec nCell
  mstep copyWordCell_spec (by cell_read [Holds])
  mstep bumpCell_spec (a := B) (b := n) (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := n) (b := n) (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep bumpCell_spec (a := B + 2 * n + 18) (b := n) (by cell_read [Holds])
    (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep copyWordCell_spec (by cell_read [Holds])
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := B + 2 * n + 18) (b := n) (by cell_read [Holds])
    (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep copyWordCell_spec (by cell_read [Holds])
  mstep bumpCell_spec (a := 0) (b := ℓ) (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := B + 2 * n + 18 + 32 * n + 64) (b := n) (by cell_read [Holds])
    (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := B + 2 * n + 18 + 32 * n + 64 + n + 1) (b := n)
    (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := B + 2 * n + 18 + 32 * n + 64 + n + 1 + n + 3) (b := n)
    (by cell_read [Holds]) (by cell_read [Holds])
  mlast addConstCell_spec (by cell_read [Holds])
  have e2 : n + n + 1 = 2 * n + 1 := by omega
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds, Nat.zero_add], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds, e2], by cell_read [Holds], ?_, by omega⟩
  intro i fi ci wi
  cell_read

@[expose] public def dictInit74 (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 1) (C + 15) 32)
  (.seq (order74OpCells .add (C + 2) (C + 1) (C + 14))
  (.seq (addConstCell (C + 2) (C + 2) 1)
  (.seq (order74OpCells .add (C + 3) (C + 2) (C + 14))
  (.seq (addConstCell (C + 3) (C + 3) 1)
  (.seq (order74OpCells .add (C + 4) (C + 3) (C + 14))
  (.seq (addConstCell (C + 4) (C + 4) 1)
  (.seq (order74OpCells .add (C + 5) (C + 4) (C + 14))
  (.seq (addConstCell (C + 5) (C + 5) 1)
  (.seq (copyWordCell (C + 14) (C + 18))
  (.seq (storeConstCell 0 (C + 19))
  (.seq (order74OpCells .mul (C + 20) (C + 16) (C + 16))
  (.seq (storeConstCell 0 (C + 21)) (storeConstCell 0 (C + 22))))))))))))))

public theorem dictInit74_spec {w C n P W : ℕ} {m : Mem w} (ctrl : C + 32 ≤ 192)
    (lowP : 256 ≤ P) (top : P + 4 * n + 40 < 2 ^ w)
    (c14 : Holds m (C + 14) n) (c15 : Holds m (C + 15) P) (c16 : Holds m (C + 16) W) :
    MemSpec (dictInit74 C) m fun c m' ↦
      Holds m' (C + 1) (P + 32) ∧ Holds m' (C + 2) (P + 32 + n + 1) ∧
      Holds m' (C + 3) (P + 32 + n + 1 + n + 1) ∧ Holds m' (C + 4) (P + 32 + n + 1 + n + 1 + n + 1) ∧
      Holds m' (C + 5) (P + 32 + n + 1 + n + 1 + n + 1 + n + 1) ∧
      Holds m' (C + 18) n ∧ Holds m' (C + 19) 0 ∧ Holds m' (C + 20) (W * W) ∧
      Holds m' (C + 21) 0 ∧ Holds m' (C + 22) 0 ∧
      DictFrame74 C 0 0 m m' ∧ Same C (C + 1) m m' ∧ Same (C + 6) (C + 18) m m' ∧
      Same (C + 23) (C + 32) m m' ∧ c ≤ 100 := by
  unfold dictInit74
  mstep addConstCell_spec c15
  mstep order74AddCells_spec (a := P + 32) (b := n) (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := P + 32 + n + 1) (b := n) (by cell_read [Holds])
    (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := P + 32 + n + 1 + n + 1) (b := n) (by cell_read [Holds])
    (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep order74AddCells_spec (a := P + 32 + n + 1 + n + 1 + n + 1) (b := n)
    (by cell_read [Holds]) (by cell_read [Holds])
  mstep addConstCell_spec (by cell_read [Holds])
  mstep copyWordCell_spec (by cell_read [Holds])
  mstep storeConstCell_spec
  mstep order74MulCells_spec (a := W) (b := W) (by cell_read [Holds]) (by cell_read [Holds])
  mstep storeConstCell_spec
  mlast storeConstCell_spec
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], ?_, ?_, ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read
  · intro i fi li ui
    cell_read
  · intro i fi li ui
    cell_read

@[expose] public def dictScanA74 (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 26) (C + 7) (C + 22))
  (.seq (derefWordCell (C + 26) 0 (C + 23))
  (.seq (order74OpCells .add (C + 26) (C + 26) (C + 14))
  (.seq (order74OpCells .add (C + 26) (C + 26) (C + 14))
  (.seq (derefWordCell (C + 26) 0 (C + 24))
  (.seq (order74OpCells .eq (C + 25) (C + 24) (C + 20))
  (.seq (addConstCell (C + 19) (C + 19) 1)
  (.seq (subCells (C + 19) (C + 19) (C + 25))
  (.seq (order74OpCells .mul (C + 21) (C + 21) (C + 25))
  (.seq (addConstCell (C + 21) (C + 21) 1)
  (.seq (copyWordCell (C + 24) (C + 20)) (subConstCell (C + 25) (C + 19) 1)))))))))))

@[expose] public def dictScanB74 (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 26) (C + 4) (C + 22))
  (.seq (storeWordDeref (C + 23) (C + 26) 0)
  (.seq (order74OpCells .add (C + 26) (C + 1) (C + 23))
  (.seq (storeWordDeref (C + 25) (C + 26) 0)
  (.seq (order74OpCells .add (C + 26) (C + 17) (C + 25))
  (.seq (storeWordDeref (C + 24) (C + 26) 0)
  (.seq (order74OpCells .add (C + 26) (C + 3) (C + 25)) (storeWordDeref (C + 21) (C + 26) 0)))))))

@[expose] public def dictScanC74 (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 23) (C + 22) 1)
  (.seq (subCells (C + 23) (C + 23) (C + 21))
  (.seq (order74OpCells .add (C + 26) (C + 2) (C + 25))
  (.seq (storeWordDeref (C + 23) (C + 26) 0)
  (.seq (addConstCell (C + 22) (C + 22) 1) (subConstCell (C + 18) (C + 18) 1)))))

@[expose] public def dictScanBody74 (C : ℕ) : Stmt :=
  .seq (dictScanA74 C) (.seq (dictScanB74 C) (dictScanC74 C))

public theorem dictScanA74_spec {w C n out K last len r v key e : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ out) (fits : out + 3 * n < 2 ^ w) (hr : r < n)
    (keyLt : key < 2 ^ w) (lastLt : last < 2 ^ w)
    (he : e = if key = last then 1 else 0) (eK : e ≤ K)
    (c7 : Holds m (C + 7) out) (c14 : Holds m (C + 14) n) (c19 : Holds m (C + 19) K)
    (c20 : Holds m (C + 20) last) (c21 : Holds m (C + 21) len) (c22 : Holds m (C + 22) r)
    (rv : Holds m (out + r) v) (rk : Holds m (out + r + n + n) key) :
    MemSpec (dictScanA74 C) m fun c m' ↦
      Holds m' (C + 19) (K + 1 - e) ∧ Holds m' (C + 20) key ∧ Holds m' (C + 21) (len * e + 1) ∧
      Holds m' (C + 23) v ∧ Holds m' (C + 24) key ∧ Holds m' (C + 25) (K - e) ∧
      (∀ i, i < 2 ^ w → (i < C + 19 ∨ i = C + 22 ∨ C + 27 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ c ≤ 80 := by
  have e1 : e ≤ 1 := by rw [he]; split <;> omega
  have hc : K + 1 - e - 1 = K - e := by omega
  unfold dictScanA74
  mstep order74AddCells_spec c7 c22
  mstep derefWordCell_spec (off := 0) (p := out + r) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := out + r) (b := n) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := out + r + n) (b := n) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := out + r + n + n) (by cell_read) (by cell_read)
  mstep dict74EqCells_spec (a := key) (b := last) (by hold_read) (by hold_read) keyLt lastLt he
  mstep addConstCell_spec (by cell_read)
  mstep subCells_spec (a := K + 1) (b := e) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (a := len) (b := e) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast subConstCell_spec (a := K + 1 - e) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds, hc], ?_, by omega⟩
  intro i fi ci
  cell_read

public theorem dictScanB74_spec {w C n cO zB vB KS r v key c len : ℕ} {m : Mem w}
    (lay1 : C + 32 ≤ cO) (lay3 : cO + n ≤ zB) (lay4 : zB + n ≤ vB)
    (lay5 : vB + n ≤ KS) (fits : KS + n < 2 ^ w) (hr : r < n) (hv : v < n) (hc : c < n)
    (c1 : Holds m (C + 1) cO) (c3 : Holds m (C + 3) zB) (c4 : Holds m (C + 4) vB)
    (c17 : Holds m (C + 17) KS) (c21 : Holds m (C + 21) len) (c22 : Holds m (C + 22) r)
    (c23 : Holds m (C + 23) v) (c24 : Holds m (C + 24) key) (c25 : Holds m (C + 25) c) :
    MemSpec (dictScanB74 C) m fun k m' ↦
      Holds m' (vB + r) v ∧ Holds m' (cO + v) c ∧ Holds m' (KS + c) key ∧ Holds m' (zB + c) len ∧
      (∀ i, i < 2 ^ w → (i < C + 26 ∨ C + 27 ≤ i) → i ≠ vB + r → i ≠ cO + v →
        i ≠ KS + c → i ≠ zB + c → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 60 := by
  unfold dictScanB74
  mstep order74AddCells_spec c4 c22
  mstep storeWordDeref_spec (off := 0) (p := vB + r) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := cO) (b := v) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := cO + v) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := KS) (b := c) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := KS + c) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := zB) (b := c) (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (off := 0) (p := zB + c) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    ?_, by omega⟩
  intro i fi ci n1 n2 n3 n4
  cell_read

public theorem dictScanC74_spec {w C sB j r len c : ℕ} {m : Mem w}
    (lay : C + 32 ≤ sB) (fits : sB + c < 2 ^ w) (rfit : r + 1 < 2 ^ w) (lenLe : len ≤ r + 1)
    (c2 : Holds m (C + 2) sB) (c18 : Holds m (C + 18) (j + 1)) (c21 : Holds m (C + 21) len)
    (c22 : Holds m (C + 22) r) (c25 : Holds m (C + 25) c) :
    MemSpec (dictScanC74 C) m fun k m' ↦
      Holds m' (sB + c) (r + 1 - len) ∧ Holds m' (C + 22) (r + 1) ∧ Holds m' (C + 18) j ∧
      (∀ i, i < 2 ^ w → (i < C + 18 ∨ (C + 19 ≤ i ∧ i < C + 22) ∨ i = C + 24 ∨ i = C + 25 ∨
        C + 27 ≤ i) → i ≠ sB + c → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 40 := by
  unfold dictScanC74
  mstep addConstCell_spec c22
  mstep subCells_spec (a := r + 1) (b := len) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := sB) (b := c) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := sB + c) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := j + 1) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds, Nat.add_sub_cancel],
    ?_, by omega⟩
  intro i fi ci n1
  cell_read

public theorem dictScanBody74_spec {w C n cO sB zB vB KS out j K last len r v key e : ℕ}
    {m : Mem w}
    (lay1 : C + 32 ≤ cO) (lay2 : cO + n ≤ sB) (lay3 : sB + n ≤ zB) (lay4 : zB + n ≤ vB)
    (lay5 : vB + n ≤ KS) (lay6 : KS + n ≤ out) (fits : out + 3 * n < 2 ^ w)
    (hr : r < n) (hv : v < n) (keyLt : key < 2 ^ w) (lastLt : last < 2 ^ w)
    (he : e = if key = last then 1 else 0) (eK : e ≤ K) (cn : K - e < n)
    (lenLe : len * e + 1 ≤ r + 1)
    (c1 : Holds m (C + 1) cO) (c2 : Holds m (C + 2) sB) (c3 : Holds m (C + 3) zB)
    (c4 : Holds m (C + 4) vB) (c7 : Holds m (C + 7) out) (c14 : Holds m (C + 14) n)
    (c17 : Holds m (C + 17) KS) (c18 : Holds m (C + 18) (j + 1)) (c19 : Holds m (C + 19) K)
    (c20 : Holds m (C + 20) last) (c21 : Holds m (C + 21) len) (c22 : Holds m (C + 22) r)
    (rv : Holds m (out + r) v) (rk : Holds m (out + r + n + n) key) :
    MemSpec (dictScanBody74 C) m fun c m' ↦
      Holds m' (C + 18) j ∧ Holds m' (C + 19) (K + 1 - e) ∧ Holds m' (C + 20) key ∧
      Holds m' (C + 21) (len * e + 1) ∧ Holds m' (C + 22) (r + 1) ∧
      Holds m' (vB + r) v ∧ Holds m' (cO + v) (K - e) ∧ Holds m' (KS + (K - e)) key ∧
      Holds m' (zB + (K - e)) (len * e + 1) ∧
      Holds m' (sB + (K - e)) (r + 1 - (len * e + 1)) ∧
      (∀ i, i < 2 ^ w → (i < C + 18 ∨ C + 32 ≤ i) → i ≠ vB + r → i ≠ cO + v →
        i ≠ KS + (K - e) → i ≠ zB + (K - e) → i ≠ sB + (K - e) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ c ≤ 180 := by
  unfold dictScanBody74
  refine MemSpec.bind (dictScanA74_spec (by omega) fits hr keyLt lastLt he eK c7 c14 c19 c20 c21
    c22 rv rk) ?_
  rintro k₁ m₁ ⟨a19, a20, a21, a23, a24, a25, fa, ka⟩
  have ra (i : ℕ) (h : i < C + 19 ∨ i = C + 22 ∨ C + 27 ≤ i) (fi : i < 2 ^ w := by omega) :
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := fa i fi h
  refine MemSpec.bind (dictScanB74_spec (r := r) (v := v) (key := key) (c := K - e)
    (len := len * e + 1) lay1 (by omega) lay4 (by omega) (by omega) hr hv cn
    (by rw [Holds, ra _ (by omega)]; exact c1) (by rw [Holds, ra _ (by omega)]; exact c3)
    (by rw [Holds, ra _ (by omega)]; exact c4) (by rw [Holds, ra _ (by omega)]; exact c17)
    a21 (by rw [Holds, ra _ (by omega)]; exact c22) a23 a24 a25) ?_
  rintro k₂ m₂ ⟨bV, bO, bK, bZ, fb, kb⟩
  have rb (i : ℕ) (h : i < C + 26 ∨ C + 27 ≤ i) (h1 : i ≠ vB + r) (h2 : i ≠ cO + v)
      (h3 : i ≠ KS + (K - e)) (h4 : i ≠ zB + (K - e)) (fi : i < 2 ^ w := by omega) :
      m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) := fb i fi h h1 h2 h3 h4
  refine MemSpec.mono (dictScanC74_spec (sB := sB) (j := j) (r := r) (len := len * e + 1)
    (c := K - e) (by omega) (by omega) (by omega) lenLe
    (by rw [Holds, rb _ (by omega) (by omega) (by omega) (by omega) (by omega),
      ra _ (by omega)]; exact c2)
    (by rw [Holds, rb _ (by omega) (by omega) (by omega) (by omega) (by omega),
      ra _ (by omega)]; exact c18)
    (by rw [Holds, rb _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact a21)
    (by rw [Holds, rb _ (by omega) (by omega) (by omega) (by omega) (by omega),
      ra _ (by omega)]; exact c22)
    (by rw [Holds, rb _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact a25)) ?_
  rintro k₃ m₃ ⟨cS, c22', c18', fc, kc⟩
  have rc (i : ℕ) (h : i < C + 18 ∨ (C + 19 ≤ i ∧ i < C + 22) ∨ i = C + 24 ∨ i = C + 25 ∨
      C + 27 ≤ i) (h1 : i ≠ sB + (K - e)) (fi : i < 2 ^ w := by omega) :
      m₃ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) := fc i fi h h1
  refine ⟨c18', ?_, ?_, ?_, c22', ?_, ?_, ?_, ?_, cS, ?_, by omega⟩
  · rw [Holds, rc _ (by omega) (by omega), rb _ (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact a19
  · rw [Holds, rc _ (by omega) (by omega), rb _ (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact a20
  · rw [Holds, rc _ (by omega) (by omega), rb _ (by omega) (by omega) (by omega) (by omega)
      (by omega)]; exact a21
  · rw [Holds, rc _ (by omega) (by omega)]; exact bV
  · rw [Holds, rc _ (by omega) (by omega)]; exact bO
  · rw [Holds, rc _ (by omega) (by omega)]; exact bK
  · rw [Holds, rc _ (by omega) (by omega)]; exact bZ
  · intro i fi ci n1 n2 n3 n4 n5
    rw [rc _ (by omega) n5, rb _ (by omega) n1 n2 n3 n4, ra _ (by omega)]

@[expose] public def DictScanInv74 {w : ℕ} (C n cO sB zB vB KS out L : ℕ)
    (point : Fin n → ℝ × ℝ) (ord : List ℕ) (m0 : Mem w) (j : ℕ) (m : Mem w) : Prop :=
  j ≤ n ∧ Holds m (C + 18) j ∧ Holds m (C + 22) (n - j) ∧
  Holds m (C + 19) (dictK74 point ord (n - j)) ∧
  Holds m (C + 20) (dictLast74 point ord L (n - j)) ∧
  Holds m (C + 21) (dictLen74 point ord (n - j)) ∧
  (∀ c < dictK74 point ord (n - j), Holds m (KS + c) (rankCutValue (dictCuts74 point) c) ∧
    Holds m (sB + c) (dictLt74 point ord (n - j) c) ∧
    Holds m (zB + c) (dictEq74 point ord (n - j) c)) ∧
  (∀ r < n - j, Holds m (vB + r) (ord.getD r 0) ∧
    Holds m (cO + ord.getD r 0) (dictDense74 point ord r)) ∧
  (∀ i, i < 2 ^ w → (i < C + 18 ∨ C + 32 ≤ i) → (i < cO ∨ out ≤ i) →
    m (BitVec.ofNat w i) = m0 (BitVec.ofNat w i))

public theorem dictCuts74_card_le (point : Fin n → ℝ × ℝ) : (dictCuts74 point).card ≤ n := by
  unfold dictCuts74
  exact Finset.card_image_le.trans (by simp)

public theorem dictScanStep74 {w C n cO sB zB vB KS out L : ℕ} {point : Fin n → ℝ × ℝ}
    {ord : List ℕ} {m0 : Mem w} (hs : IsStableOrder (dictKey74 point) n ord)
    (lay1 : C + 32 ≤ cO) (lay2 : cO + n ≤ sB) (lay3 : sB + n ≤ zB) (lay4 : zB + n ≤ vB)
    (lay5 : vB + n ≤ KS) (lay6 : KS + n ≤ out) (fits : out + 3 * n < 2 ^ w)
    (big : ∀ r < n, dictSorted74 point ord r < L) (Lfit : L < 2 ^ w)
    (c1 : Holds m0 (C + 1) cO) (c2 : Holds m0 (C + 2) sB) (c3 : Holds m0 (C + 3) zB)
    (c4 : Holds m0 (C + 4) vB) (c7 : Holds m0 (C + 7) out) (c14 : Holds m0 (C + 14) n)
    (c17 : Holds m0 (C + 17) KS)
    (data : ∀ r < n, Holds m0 (out + r) (ord.getD r 0) ∧
      Holds m0 (out + 2 * n + r) (dictSorted74 point ord r))
    (j : ℕ) (m : Mem w) (inv : DictScanInv74 C n cO sB zB vB KS out L point ord m0 (j + 1) m) :
    MemSpec (dictScanBody74 C) m fun k m' ↦
      DictScanInv74 C n cO sB zB vB KS out L point ord m0 j m' ∧ k ≤ 180 := by
  obtain ⟨hj, c18, c22, c19, c20, c21, cells, ranks, frame⟩ := inv
  generalize hr : n - (j + 1) = r at c22 c19 c20 c21 cells ranks
  have hrn : r < n := by omega
  have nr : n - j = r + 1 := by omega
  have len := ord74_length hs.1
  have nd : ord.Nodup := hs.1.nodup_iff.mpr List.nodup_range
  have hv : ord.getD r 0 < n := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact ord74_lt hs.1 _
  obtain ⟨eK, eq1, eq2, dK⟩ := dict74_scan_step hs big hrn
  generalize he : (if dictSorted74 point ord r = dictLast74 point ord L r then 1 else 0) = e
    at eK eq1 eq2
  have dLt := dictDense74_lt_card hs hrn
  have cardLe := dictCuts74_card_le point
  have cE : dictK74 point ord r - e = dictDense74 point ord r := by omega
  have below : ∀ r' < r + 1, dictDense74 point ord r' ≤ dictDense74 point ord r :=
    fun r' h' ↦ dictDense74_mono hs (by omega) hrn
  have sum := dictLt74_add_eq (point := point) (ord := ord) below
  have keyLt : dictSorted74 point ord r < 2 ^ w := by have := big r hrn; omega
  have lastLt : dictLast74 point ord L r < 2 ^ w := by
    unfold dictLast74; split
    · exact Lfit
    · have := big (r - 1) (by omega); omega
  have rd (i : ℕ) (fi : i < 2 ^ w) (h : i < C + 18 ∨ C + 32 ≤ i) (h' : i < cO ∨ out ≤ i) :
      m (BitVec.ofNat w i) = m0 (BitVec.ofNat w i) := frame i fi h h'
  have rv : Holds m (out + r) (ord.getD r 0) := by
    rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact (data r hrn).1
  have rk : Holds m (out + r + n + n) (dictSorted74 point ord r) := by
    rw [Holds, rd _ (by omega) (by omega) (by omega),
      show out + r + n + n = out + 2 * n + r by ring]; exact (data r hrn).2
  refine MemSpec.mono (dictScanBody74_spec (j := j) lay1 lay2 lay3 lay4 lay5 lay6 fits hrn hv
    keyLt lastLt he.symm eK (by omega) (by omega)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c1)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c2)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c3)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c4)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c7)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c14)
    (by rw [Holds, rd _ (by omega) (by omega) (by omega)]; exact c17)
    c18 c19 c20 c21 c22 rv rk) ?_
  rintro k m' ⟨d18, d19, d20, d21, d22, dV, dO, dK', dZ, dS, fr, cost⟩
  rw [cE] at dO dK' dZ dS fr
  have Knext : dictK74 point ord (r + 1) = dictDense74 point ord r + 1 := by simp [dictK74]
  have Lnext : dictLast74 point ord L (r + 1) = dictSorted74 point ord r := by
    simp [dictLast74]
  have Nnext : dictLen74 point ord (r + 1) =
      dictEq74 point ord (r + 1) (dictDense74 point ord r) := by simp [dictLen74]
  have val : rankCutValue (dictCuts74 point) (dictDense74 point ord r) =
      dictSorted74 point ord r :=
    rankCutValue_rankCutIndex (dictSorted74_mem hs.1 hrn)
  refine ⟨⟨by omega, d18, by rw [nr]; exact d22, by rw [nr, Knext, ← eq1]; exact d19,
    by rw [nr, Lnext]; exact d20, by rw [nr, Nnext, ← eq2]; exact d21, ?_, ?_, ?_⟩, cost⟩
  · rw [nr, Knext]
    intro c hc
    by_cases ec : c = dictDense74 point ord r
    · subst ec
      refine ⟨by rw [val]; exact dK', ?_, by rw [← eq2]; exact dZ⟩
      rw [show dictLt74 point ord (r + 1) (dictDense74 point ord r) =
        r + 1 - (dictK74 point ord r * 0 + dictLen74 point ord r * e + 1) by
          rw [Nat.mul_zero, Nat.zero_add, eq2]; omega]
      rw [Nat.mul_zero, Nat.zero_add]
      exact dS
    · have cK : c < dictK74 point ord r := by omega
      obtain ⟨o1, o2, o3⟩ := cells c cK
      have lt1 : ¬ dictDense74 point ord r < c := by omega
      have ne1 : ¬ dictDense74 point ord r = c := fun h ↦ ec h.symm
      refine ⟨?_, ?_, ?_⟩
      · rw [Holds, fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact o1
      · rw [Holds, fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), dictLt74_succ, ite_eq_right lt1, Nat.add_zero]; exact o2
      · rw [Holds, fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega), dictEq74_succ, ite_eq_right ne1, Nat.add_zero]; exact o3
  · rw [nr]
    intro r' hr'
    by_cases er : r' = r
    · subst er
      exact ⟨dV, dO⟩
    · obtain ⟨o1, o2⟩ := ranks r' (by omega)
      have hv' : ord.getD r' 0 < n := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact ord74_lt hs.1 _
      have ne : ord.getD r' 0 ≠ ord.getD r 0 := by
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        intro e'
        exact er ((List.Nodup.getElem_inj_iff nd).mp e')
      refine ⟨?_, ?_⟩
      · rw [Holds, fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact o1
      · rw [Holds, fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]; exact o2
  · intro i fi ci wi
    rw [fr _ fi ci (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact frame i fi ci wi

public theorem dictScanLoop74 {w C n cO sB zB vB KS out L : ℕ} {point : Fin n → ℝ × ℝ}
    {ord : List ℕ} {m0 m : Mem w} (hs : IsStableOrder (dictKey74 point) n ord)
    (lay1 : C + 32 ≤ cO) (lay2 : cO + n ≤ sB) (lay3 : sB + n ≤ zB) (lay4 : zB + n ≤ vB)
    (lay5 : vB + n ≤ KS) (lay6 : KS + n ≤ out) (fits : out + 3 * n < 2 ^ w)
    (big : ∀ r < n, dictSorted74 point ord r < L) (Lfit : L < 2 ^ w)
    (c1 : Holds m0 (C + 1) cO) (c2 : Holds m0 (C + 2) sB) (c3 : Holds m0 (C + 3) zB)
    (c4 : Holds m0 (C + 4) vB) (c7 : Holds m0 (C + 7) out) (c14 : Holds m0 (C + 14) n)
    (c17 : Holds m0 (C + 17) KS)
    (data : ∀ r < n, Holds m0 (out + r) (ord.getD r 0) ∧
      Holds m0 (out + 2 * n + r) (dictSorted74 point ord r))
    (start : DictScanInv74 C n cO sB zB vB KS out L point ord m0 n m) :
    MemSpec (whileCell (C + 18) (dictScanBody74 C)) m fun k m' ↦
      DictScanInv74 C n cO sB zB vB KS out L point ord m0 0 m' ∧ k ≤ 184 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 180)
    (DictScanInv74 C n cO sB zB vB KS out L point ord m0) (by omega)
    (fun i m h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m h ↦ dictScanStep74 hs lay1 lay2 lay3 lay4 lay5 lay6 fits big Lfit c1 c2 c3 c4 c7 c14
      c17 data j m h) start) ?_
  rintro k m' ⟨h, hk⟩
  exact ⟨h, by omega⟩

@[expose] public def dictFinish74 (C : ℕ) : Stmt :=
  .seq (storeWordDeref (C + 19) (C + 15) 0)
  (.seq (addConstCell (C + 23) (C + 16) 2)
  (.seq (order74OpCells .mul (C + 23) (C + 23) (C + 23))
  (.seq (order74OpCells .add (C + 26) (C + 17) (C + 19))
  (.seq (storeWordDeref (C + 23) (C + 26) 0)
  (.seq (order74OpCells .add (C + 31) (C + 16) (C + 16))
  (.seq (addConstCell (C + 31) (C + 31) 2) (storeConstCell 25 (C + 18))))))))

public theorem dictFinish74_spec {w C P W KS K : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ P) (lay : P < KS) (fits : KS + K < 2 ^ w)
    (c15 : Holds m (C + 15) P) (c16 : Holds m (C + 16) W) (c17 : Holds m (C + 17) KS)
    (c19 : Holds m (C + 19) K) :
    MemSpec (dictFinish74 C) m fun c m' ↦
      Holds m' P K ∧ Holds m' (KS + K) ((W + 2) * (W + 2)) ∧ Holds m' (C + 31) (W + W + 2) ∧
      Holds m' (C + 18) 25 ∧
      (∀ i, i < 2 ^ w → (i < C + 18 ∨ (C + 19 ≤ i ∧ i < C + 23) ∨ i = C + 24 ∨ i = C + 25 ∨
        (C + 27 ≤ i ∧ i < C + 31) ∨ C + 32 ≤ i) → i ≠ P → i ≠ KS + K →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ c ≤ 60 := by
  unfold dictFinish74
  mstep storeWordDeref_spec (off := 0) (p := P) c19 c15
  mstep addConstCell_spec (a := W) (by cell_read)
  mstep order74MulCells_spec (a := W + 2) (b := W + 2) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := KS) (b := K) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := KS + K) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := W) (b := W) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast storeConstCell_spec
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    ?_, by omega⟩
  intro i fi ci n1 n2
  cell_read

@[expose] public def dictNbrPre74 (C : ℕ) : Stmt :=
  .seq (order74OpCells .add (C + 26) (C + 17) (C + 27))
  (.seq (derefWordCell (C + 26) 0 (C + 23))
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 31))
  (.seq (order74OpCells .add (C + 26) (C + 17) (C + 22))
  (.seq (derefWordCell (C + 26) 0 (C + 9))
  (.seq (order74OpCells .add (C + 24) (C + 9) (C + 29))
    (order74OpCells .lt (C + 25) (C + 23) (C + 24)))))))

@[expose] public def dictNbrWrite74 (C : ℕ) : Stmt :=
  .seq (order74OpCells .rem (C + 10) (C + 9) (C + 16))
  (.seq (order74OpCells .add (C + 10) (C + 10) (C + 30))
  (.seq (storeConstCell 2 (C + 11))
  (.seq (order74OpCells .le (C + 11) (C + 11) (C + 10))
  (.seq (addConstCell (C + 12) (C + 16) 2)
  (.seq (order74OpCells .lt (C + 12) (C + 10) (C + 12))
  (.seq (order74OpCells .eq (C + 13) (C + 23) (C + 24))
  (.seq (addConstCell (C + 10) (C + 27) 1)
  (.seq (order74OpCells .mul (C + 10) (C + 10) (C + 11))
  (.seq (order74OpCells .mul (C + 10) (C + 10) (C + 12))
  (.seq (order74OpCells .mul (C + 10) (C + 10) (C + 13))
  (.seq (storeConstCell 25 (C + 11))
  (.seq (order74OpCells .mul (C + 26) (C + 22) (C + 11))
  (.seq (order74OpCells .add (C + 26) (C + 26) (C + 28))
  (.seq (order74OpCells .add (C + 26) (C + 26) (C + 5))
  (.seq (storeWordDeref (C + 10) (C + 26) 0)
  (.seq (addConstCell (C + 22) (C + 22) 1) (subConstCell (C + 21) (C + 21) 1)))))))))))))))))

@[expose] public def dictNbrBody74 (C : ℕ) : Stmt :=
  .seq (dictNbrPre74 C) (iteCell (C + 25) (dictNbrWrite74 C) (addConstCell (C + 27) (C + 27) 1))

public theorem dictNbrPre74_spec {w C KS ci p kp val B0 δ f : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ KS) (fits : KS + ci < 2 ^ w) (fitp : KS + p < 2 ^ w)
    (t1Lt : kp + B0 < 2 ^ w) (t2Lt : val + δ < 2 ^ w)
    (hf : f = if kp + B0 < val + δ then 1 else 0)
    (c17 : Holds m (C + 17) KS) (c22 : Holds m (C + 22) ci) (c27 : Holds m (C + 27) p)
    (c29 : Holds m (C + 29) δ) (c31 : Holds m (C + 31) B0)
    (rp : Holds m (KS + p) kp) (rc : Holds m (KS + ci) val) :
    MemSpec (dictNbrPre74 C) m fun c m' ↦
      Holds m' (C + 9) val ∧ Holds m' (C + 23) (kp + B0) ∧ Holds m' (C + 24) (val + δ) ∧
      Holds m' (C + 25) f ∧
      (∀ i, i < 2 ^ w → (i < C + 9 ∨ (C + 10 ≤ i ∧ i < C + 23) ∨ C + 27 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ c ≤ 49 := by
  unfold dictNbrPre74
  mstep order74AddCells_spec c17 c27
  mstep derefWordCell_spec (off := 0) (p := KS + p) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := kp) (b := B0) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := KS) (b := ci) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := KS + ci) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := val) (b := δ) (by cell_read) (by cell_read)
  mlast dict74LtCells_spec (a := kp + B0) (b := val + δ) (by hold_read) (by hold_read) t1Lt t2Lt hf
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    ?_, by omega⟩
  intro i fi ci
  cell_read

public theorem dictNbrWrite74_spec {w C nbrB W val dj t1 t2 p ci o rem v1 v2 mt : ℕ} {m : Mem w}
    (ctrl : C + 32 ≤ nbrB) (fits : nbrB + 25 * ci + o < 2 ^ w) (hW : 0 < W)
    (wFit : W + 2 < 2 ^ w) (valLt : val < 2 ^ w) (yLt : val % W + dj < 2 ^ w)
    (t1Lt : t1 < 2 ^ w) (t2Lt : t2 < 2 ^ w) (pFit : p + 1 < 2 ^ w) (remPos : 1 ≤ rem)
    (h1 : v1 = if 2 ≤ val % W + dj then 1 else 0)
    (h2 : v2 = if val % W + dj < W + 2 then 1 else 0) (h3 : mt = if t1 = t2 then 1 else 0)
    (c5 : Holds m (C + 5) nbrB) (c9 : Holds m (C + 9) val) (c16 : Holds m (C + 16) W)
    (c21 : Holds m (C + 21) rem) (c22 : Holds m (C + 22) ci) (c23 : Holds m (C + 23) t1)
    (c24 : Holds m (C + 24) t2) (c27 : Holds m (C + 27) p) (c28 : Holds m (C + 28) o)
    (c30 : Holds m (C + 30) dj) :
    MemSpec (dictNbrWrite74 C) m fun c m' ↦
      Holds m' (nbrB + 25 * ci + o) ((p + 1) * v1 * v2 * mt) ∧ Holds m' (C + 22) (ci + 1) ∧
      Holds m' (C + 21) (rem - 1) ∧
      (∀ i, i < 2 ^ w → (i < C + 10 ∨ (C + 14 ≤ i ∧ i < C + 21) ∨ (C + 23 ≤ i ∧ i < C + 26) ∨
        C + 27 ≤ i) → i ≠ nbrB + 25 * ci + o → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      c ≤ 120 := by
  have hA : ci * 25 + o + nbrB + 0 = nbrB + 25 * ci + o := by ring
  unfold dictNbrWrite74
  mstep order74RemCells_spec (a := val) (b := W) c9 c16
  mstep order74AddCells_spec (a := val % W) (b := dj) (by cell_read) (by cell_read)
  mstep storeConstCell_spec
  mstep dict74LeCells_spec (a := 2) (b := val % W + dj) (by hold_read) (by hold_read)
    (by omega) yLt h1
  mstep addConstCell_spec (a := W) (by cell_read)
  mstep dict74LtCells_spec (a := val % W + dj) (b := W + 2) (by hold_read) (by hold_read)
    yLt wFit h2
  mstep dict74EqCells_spec (a := t1) (b := t2) (by hold_read) (by hold_read) t1Lt t2Lt h3
  mstep addConstCell_spec (a := p) (by cell_read)
  mstep order74MulCells_spec (a := p + 1) (b := v1) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (a := (p + 1) * v1) (b := v2) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (a := (p + 1) * v1 * v2) (b := mt) (by cell_read) (by cell_read)
  mstep storeConstCell_spec
  mstep order74MulCells_spec (a := ci) (b := 25) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := ci * 25) (b := o) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := ci * 25 + o) (b := nbrB) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := ci * 25 + o + nbrB) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (a := rem) (by cell_read)
  rw [hA]
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, by omega⟩
  intro i fi ci n1
  cell_read

@[expose] public def DictNbrInv74 {w : ℕ} (C Cc nbrB B0 δ o : ℕ) (val F : ℕ → ℕ) (m0 : Mem w)
    (g : ℕ × ℕ) (m : Mem w) : Prop :=
  g.1 ≤ Cc ∧ g.2 ≤ Cc ∧ Holds m (C + 22) g.1 ∧ Holds m (C + 27) g.2 ∧
  Holds m (C + 21) (Cc - g.1) ∧
  (∀ q < g.2, ∀ c, g.1 ≤ c → c < Cc → val q + B0 < val c + δ) ∧
  (∀ c < g.1, Holds m (nbrB + 25 * c + o) (F c)) ∧
  (∀ i, i < 2 ^ w → (i < C + 9 ∨ (C + 14 ≤ i ∧ i < C + 21) ∨ C + 28 ≤ i) →
    (∀ c < Cc, i ≠ nbrB + 25 * c + o) → m (BitVec.ofNat w i) = m0 (BitVec.ofNat w i))

public theorem dictNbrInner74 {w C Cc KS nbrB W B0 δ dj o S : ℕ} {val F : ℕ → ℕ}
    {m0 m : Mem w}
    (lay1 : C + 32 ≤ nbrB) (lay2 : nbrB + 25 * Cc ≤ KS) (fits : KS + Cc < 2 ^ w)
    (hW : 0 < W) (wFit : W + 5 < 2 ^ w) (ho : o < 25) (dj5 : dj < 5)
    (valMono : ∀ q q', q < q' → q' < Cc → val q < val q')
    (valFit : ∀ q < Cc, val q + B0 + δ < 2 ^ w) (sFit : S + B0 + δ < 2 ^ w)
    (sent : ∀ c < Cc, val c + δ ≤ S + B0)
    (correct : ∀ c < Cc, ∀ p kp, p ≤ Cc → (∀ q < p, val q + B0 < val c + δ) →
      (p < Cc → val c + δ ≤ val p + B0) → ((p < Cc ∧ kp = val p) ∨ (p = Cc ∧ kp = S)) →
      F c = (p + 1) * (if 2 ≤ val c % W + dj then 1 else 0) *
        (if val c % W + dj < W + 2 then 1 else 0) * (if kp + B0 = val c + δ then 1 else 0))
    (c5 : Holds m0 (C + 5) nbrB) (c16 : Holds m0 (C + 16) W) (c17 : Holds m0 (C + 17) KS)
    (c28 : Holds m0 (C + 28) o) (c29 : Holds m0 (C + 29) δ) (c30 : Holds m0 (C + 30) dj)
    (c31 : Holds m0 (C + 31) B0)
    (keys : ∀ q < Cc, Holds m0 (KS + q) (val q)) (sentCell : Holds m0 (KS + Cc) S)
    (start : DictNbrInv74 C Cc nbrB B0 δ o val F m0 (0, 0) m) :
    MemSpec (whileCell (C + 21) (dictNbrBody74 C)) m fun k m' ↦
      (∀ c < Cc, Holds m' (nbrB + 25 * c + o) (F c)) ∧
      (∀ i, i < 2 ^ w → (i < C + 9 ∨ (C + 14 ≤ i ∧ i < C + 21) ∨ C + 28 ≤ i) →
        (∀ c < Cc, i ≠ nbrB + 25 * c + o) → m' (BitVec.ofNat w i) = m0 (BitVec.ofNat w i)) ∧
      k ≤ 184 * (2 * Cc) + 3 := by
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ × ℕ) (DictNbrInv74 C Cc nbrB B0 δ o val F m0)
    (fun g ↦ (Cc - g.1) + (Cc - g.2)) (fun g ↦ 184 * ((Cc - g.1) + (Cc - g.2))) (by omega)
    (fun g m h ↦ ⟨_, h.2.2.2.2.1⟩) ?_ start) ?_
  · rintro ⟨ci, p⟩ m v ⟨hci, hp, c22, c27, c21, mono, done, frame⟩ hv hz
    simp only at hci hp c22 c27 c21 mono done frame
    have ciC : ci < Cc := by
      by_contra hc
      apply hz
      have e : Cc - ci = 0 := by omega
      rw [Holds, e] at c21
      rw [c21] at hv
      have := (Value.word.inj (Option.some.inj hv)).symm
      rw [this]
      rfl
    have rd (i : ℕ) (fi : i < 2 ^ w) (h : i < C + 9 ∨ (C + 14 ≤ i ∧ i < C + 21) ∨ C + 28 ≤ i)
        (h' : ∀ c < Cc, i ≠ nbrB + 25 * c + o) :
        m (BitVec.ofNat w i) = m0 (BitVec.ofNat w i) := frame i fi h h'
    have offK (q : ℕ) (hq : q ≤ Cc) : ∀ c < Cc, KS + q ≠ nbrB + 25 * c + o := by
      intro c hc; omega
    have offC (x : ℕ) (hx : x < 32) : ∀ c < Cc, C + x ≠ nbrB + 25 * c + o := by
      intro c hc; omega
    let kp := if p < Cc then val p else S
    have hk : (p < Cc ∧ kp = val p) ∨ (p = Cc ∧ kp = S) := by
      by_cases h : p < Cc
      · exact Or.inl ⟨h, by simp [kp, h]⟩
      · exact Or.inr ⟨by omega, by simp [kp, h]⟩
    have rp : Holds m (KS + p) kp := by
      rw [Holds, rd _ (by omega) (by omega) (offK p hp)]
      rcases hk with ⟨h, e⟩ | ⟨h, e⟩
      · rw [e]; exact keys p h
      · rw [e, h]; exact sentCell
    have rc : Holds m (KS + ci) (val ci) := by
      rw [Holds, rd _ (by omega) (by omega) (offK ci (by omega))]; exact keys ci ciC
    have t1Lt : kp + B0 < 2 ^ w := by
      rcases hk with ⟨h, e⟩ | ⟨h, e⟩
      · have := valFit p h; omega
      · omega
    have t2Lt : val ci + δ < 2 ^ w := by have := valFit ci ciC; omega
    have r17 : Holds m (C + 17) KS := by
      rw [Holds, rd _ (by omega) (by omega) (offC 17 (by omega))]; exact c17
    have r29 : Holds m (C + 29) δ := by
      rw [Holds, rd _ (by omega) (by omega) (offC 29 (by omega))]; exact c29
    have r31 : Holds m (C + 31) B0 := by
      rw [Holds, rd _ (by omega) (by omega) (offC 31 (by omega))]; exact c31
    unfold dictNbrBody74
    refine MemSpec.bind (dictNbrPre74_spec (f := if kp + B0 < val ci + δ then 1 else 0)
      (by omega) (by omega) (by omega) t1Lt t2Lt rfl r17 c22 c27 r29 r31 rp rc) ?_
    rintro k₁ m₁ ⟨p9, p23, p24, p25, pf, pk⟩
    have r1 (i : ℕ) (fi : i < 2 ^ w) (h : i < C + 9 ∨ (C + 10 ≤ i ∧ i < C + 23) ∨ C + 27 ≤ i) :
        m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := pf i fi h
    by_cases hlt : kp + B0 < val ci + δ
    ·
      have pC : p < Cc := by
        rcases hk with ⟨h, -⟩ | ⟨-, e⟩
        · exact h
        · have := sent ci ciC; omega
      have kpv : kp = val p := by simp [kp, pC]
      rw [ite_eq_left hlt] at p25
      refine MemSpec.iteCell_nonzero (v := BitVec.ofNat w 1) p25
        (ofNat_word_ne_zero one_pos (by omega)) ?_
      refine MemSpec.mono (addConstCell_spec (a := p)
        (by rw [r1 _ (by omega) (by omega)]; exact c27)) ?_
      rintro k m' ⟨rfl, rfl⟩
      refine ⟨(ci, p + 1), ⟨by omega, by omega, ?_, by cell_read [Holds], ?_, ?_, ?_, ?_⟩,
        by simp only; omega, by simp only; omega⟩
      · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
          r1 _ (by omega) (by omega)]; exact c22
      · rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
          r1 _ (by omega) (by omega)]; exact c21
      · intro q hq c hc1 hc2
        by_cases eq : q = p
        · subst eq
          rw [← kpv]
          rcases Nat.eq_or_lt_of_le hc1 with e | e
          · subst e; exact hlt
          · have := valMono ci c e hc2; omega
        · exact mono q (by omega) c hc1 hc2
      · intro c hc
        rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega),
          r1 _ (by omega) (by omega)]; exact done c hc
      · intro i fi h h'
        rw [cellUpdate_other _ _ fi (by omega) (by omega), r1 _ fi (by omega)]
        exact frame i fi h h'
    ·
      rw [ite_eq_right hlt] at p25
      refine MemSpec.iteCell_zero (by rw [p25]; rfl) ?_
      have r5 : Holds m₁ (C + 5) nbrB := by
        rw [Holds, r1 _ (by omega) (by omega), rd _ (by omega) (by omega) (offC 5 (by omega))]
        exact c5
      have r16 : Holds m₁ (C + 16) W := by
        rw [Holds, r1 _ (by omega) (by omega), rd _ (by omega) (by omega) (offC 16 (by omega))]
        exact c16
      have r28 : Holds m₁ (C + 28) o := by
        rw [Holds, r1 _ (by omega) (by omega), rd _ (by omega) (by omega) (offC 28 (by omega))]
        exact c28
      have r30 : Holds m₁ (C + 30) dj := by
        rw [Holds, r1 _ (by omega) (by omega), rd _ (by omega) (by omega) (offC 30 (by omega))]
        exact c30
      have q21 : Holds m₁ (C + 21) (Cc - ci) := by
        rw [Holds, r1 _ (by omega) (by omega)]; exact c21
      have q22 : Holds m₁ (C + 22) ci := by
        rw [Holds, r1 _ (by omega) (by omega)]; exact c22
      have q27 : Holds m₁ (C + 27) p := by
        rw [Holds, r1 _ (by omega) (by omega)]; exact c27
      have valLt : val ci < 2 ^ w := by omega
      have yLt : val ci % W + dj < 2 ^ w := by
        have := Nat.mod_lt (val ci) hW; omega
      refine MemSpec.mono (dictNbrWrite74_spec (o := o) (p := p) (ci := ci) (rem := Cc - ci)
        (v1 := if 2 ≤ val ci % W + dj then 1 else 0)
        (v2 := if val ci % W + dj < W + 2 then 1 else 0)
        (mt := if kp + B0 = val ci + δ then 1 else 0) (by omega) (by omega) hW (by omega) valLt
        yLt t1Lt t2Lt (by omega) (by omega) rfl rfl rfl r5 p9 r16 q21 q22 p23 p24 q27 r28 r30) ?_
      rintro k m' ⟨wE, w22, w21, wf, wk⟩
      have Fci := correct ci ciC p kp hp (fun q hq ↦ mono q hq ci le_rfl ciC)
        (fun h ↦ by have e : kp = val p := by simp [kp, h]
                    omega) hk
      refine ⟨(ci + 1, p), ⟨by omega, hp, w22, ?_, ?_, ?_, ?_, ?_⟩,
        by simp only; omega, by simp only; omega⟩
      · rw [Holds, wf _ (by omega) (by omega) (by omega), r1 _ (by omega) (by omega)]; exact c27
      · rw [show Cc - (ci + 1) = Cc - ci - 1 by omega]; exact w21
      · intro q hq c hc1 hc2
        exact mono q hq c (by omega) hc2
      · intro c hc
        by_cases ec : c = ci
        · subst ec; rw [Fci]; exact wE
        · rw [Holds, wf _ (by omega) (by omega) (by omega), r1 _ (by omega) (by omega)]
          exact done c (by omega)
      · intro i fi h h'
        rw [wf _ fi (by omega) (h' ci ciC), r1 _ fi (by omega)]
        exact frame i fi h h'
  · rintro k m' ⟨⟨ci, p⟩, ⟨hci, hp, c22, c27, c21, mono, done, frame⟩, hz, hk⟩
    simp only at hci hp c22 c27 c21 mono done frame hk
    have e : Cc - ci = 0 := by
      by_contra ne
      rw [Holds] at c21
      rw [c21] at hz
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero ne) (by omega)
        (Value.word.inj (Option.some.inj hz))
    refine ⟨fun c hc ↦ done c (by omega), frame, by omega⟩

@[expose] public def dictNbrSetup74 (C : ℕ) : Stmt :=
  .seq (subConstCell (C + 28) (C + 18) 1)
  (.seq (storeConstCell 5 (C + 8))
  (.seq (order74OpCells .div (C + 29) (C + 28) (C + 8))
  (.seq (order74OpCells .rem (C + 30) (C + 28) (C + 8))
  (.seq (order74OpCells .mul (C + 29) (C + 29) (C + 16))
  (.seq (order74OpCells .add (C + 29) (C + 29) (C + 30))
  (.seq (storeConstCell 0 (C + 22))
  (.seq (storeConstCell 0 (C + 27)) (copyWordCell (C + 19) (C + 21)))))))))

@[expose] public def dictNbrOuterBody74 (C : ℕ) : Stmt :=
  .seq (dictNbrSetup74 C)
    (.seq (whileCell (C + 21) (dictNbrBody74 C)) (subConstCell (C + 18) (C + 18) 1))

@[expose] public def dictNbr74 (C : ℕ) : Stmt := whileCell (C + 18) (dictNbrOuterBody74 C)

public theorem dictNbrSetup74_spec {w C i W Cc : ℕ} {m : Mem w} (ctrl : C + 32 ≤ 192)
    (wbig : 256 ≤ 2 ^ w) (hi : i < 25)
    (c16 : Holds m (C + 16) W) (c18 : Holds m (C + 18) (i + 1)) (c19 : Holds m (C + 19) Cc) :
    MemSpec (dictNbrSetup74 C) m fun k m' ↦
      Holds m' (C + 28) i ∧ Holds m' (C + 29) (i / 5 * W + i % 5) ∧ Holds m' (C + 30) (i % 5) ∧
      Holds m' (C + 22) 0 ∧ Holds m' (C + 27) 0 ∧ Holds m' (C + 21) Cc ∧
      (∀ x, x < 2 ^ w → (x < C + 8 ∨ (C + 9 ≤ x ∧ x < C + 21) ∨ (C + 23 ≤ x ∧ x < C + 27) ∨
        x = C + 31 ∨ C + 32 ≤ x) → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧ k ≤ 50 := by
  unfold dictNbrSetup74
  mstep subConstCell_spec (a := i + 1) c18
  mstep storeConstCell_spec
  mstep order74DivCells_spec (a := i) (b := 5) (by cell_read) (by cell_read)
  mstep order74RemCells_spec (a := i) (b := 5) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (a := i / 5) (b := W) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := i / 5 * W) (b := i % 5) (by cell_read) (by cell_read)
  mstep storeConstCell_spec
  mstep storeConstCell_spec
  mlast copyWordCell_spec (by cell_read)
  refine ⟨by cell_read [Holds, Nat.add_sub_cancel], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, by omega⟩
  intro x fx hx
  cell_read

@[expose] public def DictNbrOuterInv74 {w : ℕ} (C Cc nbrB : ℕ) (F : ℕ → ℕ → ℕ) (m1 : Mem w)
    (i : ℕ) (m : Mem w) : Prop :=
  i ≤ 25 ∧ Holds m (C + 18) i ∧
  (∀ c < Cc, ∀ o, i ≤ o → o < 25 → Holds m (nbrB + 25 * c + o) (F c o)) ∧
  (∀ x, x < 2 ^ w → (x < C + 8 ∨ (C + 14 ≤ x ∧ x < C + 18) ∨ (C + 19 ≤ x ∧ x < C + 21) ∨
    C + 31 ≤ x) → (x < nbrB ∨ nbrB + 25 * Cc ≤ x) → m (BitVec.ofNat w x) = m1 (BitVec.ofNat w x))

public theorem dictNbr74_spec {w C Cc KS nbrB W B0 S : ℕ} {val : ℕ → ℕ} {F : ℕ → ℕ → ℕ}
    {m : Mem w} (ctrl : C + 32 ≤ 192) (wbig : 256 ≤ 2 ^ w) (lay1 : C + 32 ≤ nbrB)
    (lay2 : nbrB + 25 * Cc ≤ KS)
    (fits : KS + Cc < 2 ^ w) (hW : 0 < W) (wFit : W + 5 < 2 ^ w)
    (valMono : ∀ q q', q < q' → q' < Cc → val q < val q')
    (valFit : ∀ q < Cc, val q + B0 + (4 * W + 4) < 2 ^ w) (sFit : S + B0 + (4 * W + 4) < 2 ^ w)
    (sent : ∀ c < Cc, val c + (4 * W + 4) ≤ S + B0)
    (correct : ∀ o < 25, ∀ c < Cc, ∀ p kp, p ≤ Cc →
      (∀ q < p, val q + B0 < val c + (o / 5 * W + o % 5)) →
      (p < Cc → val c + (o / 5 * W + o % 5) ≤ val p + B0) →
      ((p < Cc ∧ kp = val p) ∨ (p = Cc ∧ kp = S)) →
      F c o = (p + 1) * (if 2 ≤ val c % W + o % 5 then 1 else 0) *
        (if val c % W + o % 5 < W + 2 then 1 else 0) *
        (if kp + B0 = val c + (o / 5 * W + o % 5) then 1 else 0))
    (c5 : Holds m (C + 5) nbrB) (c16 : Holds m (C + 16) W) (c17 : Holds m (C + 17) KS)
    (c18 : Holds m (C + 18) 25) (c19 : Holds m (C + 19) Cc) (c31 : Holds m (C + 31) B0)
    (keys : ∀ q < Cc, Holds m (KS + q) (val q)) (sentCell : Holds m (KS + Cc) S) :
    MemSpec (dictNbr74 C) m fun k m' ↦
      (∀ c < Cc, ∀ o < 25, Holds m' (nbrB + 25 * c + o) (F c o)) ∧
      (∀ x, x < 2 ^ w → (x < C + 8 ∨ (C + 14 ≤ x ∧ x < C + 18) ∨ (C + 19 ≤ x ∧ x < C + 21) ∨
        C + 31 ≤ x) → (x < nbrB ∨ nbrB + 25 * Cc ≤ x) →
        m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧
      k ≤ 25 * (368 * Cc + 64) + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 368 * Cc + 60)
    (DictNbrOuterInv74 C Cc nbrB F m) (by omega)
    (fun i m h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_ (N := 25)
    ⟨le_rfl, c18, fun c _ o h1 h2 ↦ absurd h2 (by omega), fun _ _ _ _ ↦ rfl⟩) ?_
  · rintro i m₁ ⟨hi, h18, done, frame⟩
    have hi' : i < 25 := by omega
    have rf (x : ℕ) (fx : x < 2 ^ w) (h : x < C + 8 ∨ (C + 14 ≤ x ∧ x < C + 18) ∨
        (C + 19 ≤ x ∧ x < C + 21) ∨ C + 31 ≤ x) (h' : x < nbrB ∨ nbrB + 25 * Cc ≤ x) :
        m₁ (BitVec.ofNat w x) = m (BitVec.ofNat w x) := frame x fx h h'
    have o5 : i / 5 * W ≤ 4 * W := Nat.mul_le_mul_right _ (by omega)
    have o5' : i % 5 < 5 := Nat.mod_lt _ (by omega)
    unfold dictNbrOuterBody74
    refine MemSpec.bind (dictNbrSetup74_spec (i := i) ctrl wbig hi'
      (by rw [Holds, rf _ (by omega) (by omega) (by omega)]; exact c16) h18
      (by rw [Holds, rf _ (by omega) (by omega) (by omega)]; exact c19)) ?_
    rintro k₁ m₂ ⟨s28, s29, s30, s22, s27, s21, sf, sk⟩
    have r2 (x : ℕ) (fx : x < 2 ^ w) (h : x < C + 8 ∨ (C + 9 ≤ x ∧ x < C + 21) ∨
        (C + 23 ≤ x ∧ x < C + 27) ∨ x = C + 31 ∨ C + 32 ≤ x) :
        m₂ (BitVec.ofNat w x) = m₁ (BitVec.ofNat w x) := sf x fx h
    refine MemSpec.bind (dictNbrInner74 (m0 := m₂) (o := i) (dj := i % 5) (S := S)
      (F := fun c ↦ F c i) (val := val) (δ := i / 5 * W + i % 5) lay1 lay2 fits hW wFit hi' o5'
      valMono (fun q hq ↦ by have := valFit q hq; omega) (by omega)
      (fun c hc ↦ by have := sent c hc; omega) (correct i hi')
      (by rw [Holds, r2 _ (by omega) (by omega), rf _ (by omega) (by omega) (by omega)]; exact c5)
      (by rw [Holds, r2 _ (by omega) (by omega), rf _ (by omega) (by omega) (by omega)]; exact c16)
      (by rw [Holds, r2 _ (by omega) (by omega), rf _ (by omega) (by omega) (by omega)]; exact c17)
      s28 s29 s30
      (by rw [Holds, r2 _ (by omega) (by omega), rf _ (by omega) (by omega) (by omega)]; exact c31)
      (fun q hq ↦ by
        rw [Holds, r2 _ (by omega) (by omega), rf _ (by omega) (by omega) (by omega)]
        exact keys q hq)
      (by rw [Holds, r2 _ (by omega) (by omega), rf _ (by omega) (by omega) (by omega)]
          exact sentCell)
      ⟨Nat.zero_le _, Nat.zero_le _, s22, s27, by rw [Nat.sub_zero]; exact s21,
        fun q hq ↦ absurd hq (by omega), fun c hc ↦ absurd hc (by omega),
        fun _ _ _ _ ↦ rfl⟩) ?_
    rintro k₂ m₃ ⟨entries, inf, ik⟩
    have r3 (x : ℕ) (fx : x < 2 ^ w) (h : x < C + 9 ∨ (C + 14 ≤ x ∧ x < C + 21) ∨ C + 28 ≤ x)
        (h' : ∀ c < Cc, x ≠ nbrB + 25 * c + i) :
        m₃ (BitVec.ofNat w x) = m₂ (BitVec.ofNat w x) := inf x fx h h'
    have offC (x : ℕ) (hx : x < 32) : ∀ c < Cc, C + x ≠ nbrB + 25 * c + i := by
      intro c hc; omega
    refine MemSpec.mono (subConstCell_spec (a := i + 1)
      (by rw [r3 _ (by omega) (by omega) (offC 18 (by omega)),
        r2 _ (by omega) (by omega)]; exact h18)) ?_
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨⟨by omega, by cell_read [Holds, Nat.add_sub_cancel], ?_, ?_⟩, by omega⟩
    · intro c hc o h1 h2
      rw [Holds, cellUpdate_other _ _ (by omega) (by omega) (by omega)]
      by_cases eo : o = i
      · subst eo; exact entries c hc
      · rw [r3 _ (by omega) (by omega) (fun c' _ ↦ by omega), r2 _ (by omega) (by omega)]
        exact done c hc o (by omega) h2
    · intro x fx h h'
      rw [cellUpdate_other _ _ fx (by omega) (by omega),
        r3 _ fx (by omega) (fun c' _ ↦ by omega), r2 _ fx (by omega)]
      exact frame x fx h h'
  · rintro k m' ⟨⟨-, -, done, frame⟩, hk⟩
    refine ⟨fun c hc o ho ↦ done c hc o (Nat.zero_le _) ho, frame, ?_⟩
    have e : (368 * Cc + 60 + 4) * 25 + 3 = 25 * (368 * Cc + 64) + 3 := by ring
    rw [e] at hk
    exact hk

@[expose] public def dictHeaderA74 (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 24) (C + 14) 1)
  (.seq (addConstCell (C + 23) (C + 15) 32)
  (.seq (storeWordDeref (C + 23) (C + 15) 1)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
  (.seq (storeWordDeref (C + 23) (C + 15) 2)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
  (.seq (storeWordDeref (C + 23) (C + 15) 3)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
  (.seq (storeWordDeref (C + 23) (C + 15) 4)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
    (storeWordDeref (C + 23) (C + 15) 5))))))))))

@[expose] public def dictHeaderB74 (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 23) (C + 23) (C + 24) 25)
  (.seq (storeWordDeref (C + 23) (C + 15) 6)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
  (.seq (storeWordDeref (C + 23) (C + 15) 7)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
  (.seq (storeWordDeref (C + 23) (C + 15) 8)
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 24))
  (.seq (storeWordDeref (C + 23) (C + 15) 9)
  (.seq (bumpCell (C + 23) (C + 23) (C + 24) 4)
  (.seq (storeWordDeref (C + 23) (C + 15) 10)
  (.seq (addConstCell (C + 23) (C + 23) 128) (storeWordDeref (C + 23) (C + 15) 11)))))))))))

@[expose] public def dictHeaderC74 (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 25) dir74Clog 1)
  (.seq (order74OpCells .mul (C + 25) (C + 25) (C + 16))
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 25))
  (.seq (storeWordDeref (C + 23) (C + 15) 12)
  (.seq (storeConstCell 0 (C + 26))
  (.seq (bumpCell (C + 25) (C + 26) dir74Clog 9)
  (.seq (addConstCell (C + 25) (C + 25) 3)
  (.seq (order74OpCells .mul (C + 25) (C + 25) (C + 16))
  (.seq (order74OpCells .add (C + 23) (C + 23) (C + 25))
  (.seq (storeWordDeref (C + 23) (C + 15) 13)
  (.seq (bumpCell (C + 23) (C + 23) (C + 24) 2)
  (.seq (storeWordDeref (C + 23) (C + 15) 14)
  (.seq (addConstCell (C + 23) (C + 23) 4) (storeWordDeref (C + 23) (C + 15) 15)))))))))))))

@[expose] public def dictHeader74 (C : ℕ) : Stmt :=
  .seq (dictHeaderA74 C) (.seq (dictHeaderB74 C) (dictHeaderC74 C))

public theorem dictHeaderA74_spec {w C n P : ℕ} {m : Mem w} (ctrl : C + 32 ≤ P)
    (fits : P + 4 * n + 40 < 2 ^ w) (c14 : Holds m (C + 14) n) (c15 : Holds m (C + 15) P) :
    MemSpec (dictHeaderA74 C) m fun k m' ↦
      Holds m' (P + 1) (P + 32) ∧ Holds m' (P + 2) (P + 32 + (n + 1)) ∧
      Holds m' (P + 3) (P + 32 + (n + 1) + (n + 1)) ∧
      Holds m' (P + 4) (P + 32 + (n + 1) + (n + 1) + (n + 1)) ∧
      Holds m' (P + 5) (P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1)) ∧
      Holds m' (C + 23) (P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1)) ∧
      Holds m' (C + 24) (n + 1) ∧
      (∀ i, i < 2 ^ w → i ≠ C + 23 → i ≠ C + 24 → (i < P + 1 ∨ P + 6 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 80 := by
  unfold dictHeaderA74
  mstep addConstCell_spec c14
  mstep addConstCell_spec (a := P) (by cell_read)
  mstep storeWordDeref_spec (off := 1) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := P + 32) (b := n + 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 2) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := P + 32 + (n + 1)) (b := n + 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 3) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := P + 32 + (n + 1) + (n + 1)) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 4) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := P + 32 + (n + 1) + (n + 1) + (n + 1)) (b := n + 1)
    (by cell_read) (by cell_read)
  mlast storeWordDeref_spec (off := 5) (p := P) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, by omega⟩
  intro i fi n1 n2 h
  cell_read

public theorem dictHeaderB74_spec {w C n P X : ℕ} {m : Mem w} (ctrl : C + 32 ≤ P) (lay : P + 6 ≤ X)
    (fits : X + 36 * (n + 1) + 128 < 2 ^ w)
    (c15 : Holds m (C + 15) P) (c23 : Holds m (C + 23) X) (c24 : Holds m (C + 24) (n + 1)) :
    MemSpec (dictHeaderB74 C) m fun k m' ↦
      Holds m' (P + 6) (X + 25 * (n + 1)) ∧ Holds m' (P + 7) (X + 25 * (n + 1) + (n + 1)) ∧
      Holds m' (P + 8) (X + 25 * (n + 1) + (n + 1) + (n + 1)) ∧
      Holds m' (P + 9) (X + 25 * (n + 1) + (n + 1) + (n + 1) + (n + 1)) ∧
      Holds m' (P + 10) (X + 25 * (n + 1) + (n + 1) + (n + 1) + (n + 1) + 4 * (n + 1)) ∧
      Holds m' (P + 11) (X + 25 * (n + 1) + (n + 1) + (n + 1) + (n + 1) + 4 * (n + 1) + 128) ∧
      Holds m' (C + 23) (X + 25 * (n + 1) + (n + 1) + (n + 1) + (n + 1) + 4 * (n + 1) + 128) ∧
      (∀ i, i < 2 ^ w → i ≠ C + 23 → (i < P + 6 ∨ P + 12 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 140 := by
  unfold dictHeaderB74
  mstep bumpCell_spec c23 c24
  mstep storeWordDeref_spec (off := 6) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := X + 25 * (n + 1)) (b := n + 1) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 7) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := X + 25 * (n + 1) + (n + 1)) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 8) (p := P) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := X + 25 * (n + 1) + (n + 1) + (n + 1)) (b := n + 1)
    (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 9) (p := P) (by cell_read) (by cell_read)
  mstep bumpCell_spec (a := X + 25 * (n + 1) + (n + 1) + (n + 1) + (n + 1)) (b := n + 1)
    (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 10) (p := P) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast storeWordDeref_spec (off := 11) (p := P) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], ?_, by omega⟩
  intro i fi n1 h
  cell_read

public theorem dictHeaderC74_spec {w C n P Y ℓ W : ℕ} {m : Mem w} (ctrl : C + 32 ≤ 192)
    (lay0 : 256 ≤ P) (lay : P + 12 ≤ Y)
    (fits : Y + (ℓ + 1) * W + (0 + 9 * ℓ + 3) * W + 2 * (n + 1) + 4 < 2 ^ w)
    (c15 : Holds m (C + 15) P) (c16 : Holds m (C + 16) W) (c23 : Holds m (C + 23) Y)
    (c24 : Holds m (C + 24) (n + 1)) (lCell : Holds m dir74Clog ℓ) :
    MemSpec (dictHeaderC74 C) m fun k m' ↦
      Holds m' (P + 12) (Y + (ℓ + 1) * W) ∧
      Holds m' (P + 13) (Y + (ℓ + 1) * W + (0 + 9 * ℓ + 3) * W) ∧
      Holds m' (P + 14) (Y + (ℓ + 1) * W + (0 + 9 * ℓ + 3) * W + 2 * (n + 1)) ∧
      Holds m' (P + 15) (Y + (ℓ + 1) * W + (0 + 9 * ℓ + 3) * W + 2 * (n + 1) + 4) ∧
      (∀ i, i < 2 ^ w → i ≠ C + 23 → i ≠ C + 25 → i ≠ C + 26 → (i < P + 12 ∨ P + 16 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 120 := by
  have hL : dir74Clog = 194 := rfl
  rw [hL] at lCell
  unfold dictHeaderC74
  rw [hL]
  have l1 : (ℓ + 1) * W ≤ Y + (ℓ + 1) * W := Nat.le_add_left _ _
  mstep addConstCell_spec lCell
  mstep order74MulCells_spec (a := ℓ + 1) (b := W) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := Y) (b := (ℓ + 1) * W) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 12) (p := P) (by cell_read) (by cell_read)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := 0) (b := ℓ) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep order74MulCells_spec (a := 0 + 9 * ℓ + 3) (b := W) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := Y + (ℓ + 1) * W) (b := (0 + 9 * ℓ + 3) * W) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 13) (p := P) (by cell_read) (by cell_read)
  mstep bumpCell_spec (a := Y + (ℓ + 1) * W + (0 + 9 * ℓ + 3) * W) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep storeWordDeref_spec (off := 14) (p := P) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast storeWordDeref_spec (off := 15) (p := P) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    ?_, by omega⟩
  intro i fi n1 n2 n3 h
  cell_read

public theorem dict74_digits (n : ℕ) : 3 * Nat.clog 2 (n + 2) + 2 ≤ wordWidth 96 n := by
  have h := segments_fit n
  rw [seg_eq, ← pow_mul, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_add] at h
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h
  omega

public theorem dict74_keysFit {n : ℕ} {point : Fin n → ℝ × ℝ} (ok : geomSpanOk74 point)
    {i : ℕ} (hi : i < n) :
    (dictKey74 point i * 0 + dictKey74 point i) * n + i < 2 ^ (3 * Nat.clog 2 (n + 2) + 2) := by
  have hk : dictKey74 point i < (2 * n + 1) * (2 * n + 1) := by
    rw [dictKey74, dite_eq_left hi]
    exact dictCuts74_lt ok (geomKey74_mem_cuts _ _)
  have T := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  have e : 2 ^ (3 * Nat.clog 2 (n + 2) + 2) = 4 * (2 ^ Nat.clog 2 (n + 2)) ^ 3 := by ring
  rw [e, Nat.mul_zero, Nat.zero_add]
  generalize 2 ^ Nat.clog 2 (n + 2) = X at T
  generalize dictKey74 point i = k at hk
  have h1 : k * n + i < (2 * n + 1) * (2 * n + 1) * n := by
    have : (k + 1) * n ≤ (2 * n + 1) * (2 * n + 1) * n := Nat.mul_le_mul_right _ hk
    nlinarith
  have h2 : (2 * n + 1) * (2 * n + 1) * n ≤ (2 * X) * (2 * X) * X :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  nlinarith

public theorem dict74_layout (n : ℕ) :
    bp74Spare n = 64 + 32 * n ∧ bp74Stamp n = 61 + 29 * n ∧
      bp74Cells n = 205 + 41 * n + (10 * Nat.clog 2 (n + 2) + 4) * (2 * n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bp74Spare bp74ListB bp74ListA bp74Stamp; rw [bp74Static_eq]; ring
  · unfold bp74Stamp; rw [bp74Static_eq]; ring
  · rw [bp74Cells_eq]; ring

@[expose] public def dictScanPhase74 (C : ℕ) : Stmt :=
  .seq (dictSetup74 C) (.seq (order74SortProgram C) (.seq (dictInit74 C)
    (whileCell (C + 18) (dictScanBody74 C))))

@[expose] public def dictTablePhase74 (C : ℕ) : Stmt := .seq (dictFinish74 C) (dictNbr74 C)

@[expose] public def geomDictProg74 (C : ℕ) : Stmt :=
  .seq (dictScanPhase74 C) (.seq (dictTablePhase74 C) (dictHeader74 C))

public theorem dictScanPhase74_spec {w C n ℓ B P : ℕ} {point : Fin n → ℝ × ℝ} {m : Mem w}
    (hn : 0 < n) (ctrl : C + 32 ≤ 192) (hP : P = B + 2 * n + 18) (lowB : 256 ≤ B)
    (top : P + 41 * n + 205 ≤ 2 ^ w) (sq : (2 * n + 1) * (2 * n + 1) < 2 ^ w)
    (digits : 3 * ℓ + 2 ≤ w) (ok : geomSpanOk74 point)
    (keysFit : ∀ i, i < n →
      (dictKey74 point i * 0 + dictKey74 point i) * n + i < 2 ^ (3 * ℓ + 2))
    (nCell : Holds m dir74N n) (lCell : Holds m dir74Clog ℓ)
    (bCell : Holds m (dir74Base .bfsWork) B)
    (keys : ∀ i, i < n → Holds m (P + 32 * n + 64 + i) (dictKey74 point i)) :
    MemSpec (dictScanPhase74 C) m fun k m' ↦ ∃ ord : List ℕ,
      IsStableOrder (dictKey74 point) n ord ∧
      Holds m' (C + 5) (P + 32 + n + 1 + n + 1 + n + 1 + n + 1) ∧ Holds m' (C + 14) n ∧
      Holds m' (C + 15) P ∧ Holds m' (C + 16) (2 * n + 1) ∧
      Holds m' (C + 17) (P + 29 * n + 61) ∧ Holds m' (C + 19) (dictCuts74 point).card ∧
      (∀ c < (dictCuts74 point).card,
        Holds m' (P + 29 * n + 61 + c) (rankCutValue (dictCuts74 point) c) ∧
        Holds m' (P + 32 + n + 1 + c) (dictLt74 point ord n c) ∧
        Holds m' (P + 32 + n + 1 + n + 1 + c) (dictEq74 point ord n c)) ∧
      (∀ r < n, Holds m' (P + 32 + n + 1 + n + 1 + n + 1 + r) (ord.getD r 0) ∧
        Holds m' (P + 32 + ord.getD r 0) (dictDense74 point ord r)) ∧
      DictFrame74 C P (P + 38 * n + 71) m m' ∧
      k ≤ (20 * n + 23) * (3 * ℓ + 2) + 1000 * (n + 1) := by
  unfold dictScanPhase74
  refine MemSpec.bind (dictSetup74_spec (n := n) (ℓ := ℓ) (B := B) ctrl lowB (by omega) nCell
    lCell bCell) ?_
  rintro k1 m1 ⟨s0, s1, s2, s3, s4, s5, s6, s7, s14, s15, s16, s17, f1, k1le⟩
  rw [← hP] at s2 s3 s5 s6 s7 s15 s17
  have keys1 : ∀ i, i < n → m1 (BitVec.ofNat w (P + 32 * n + 64 + i)) =
      some (.word (BitVec.ofNat w (dictKey74 point i))) := by
    intro i hi
    rw [f1 _ (by omega) (by omega) (by omega)]
    exact keys i hi
  refine MemSpec.bind (order74Sort_spec (k := n) (s := 0) (A := P + 32 * n + 64)
    (B := P + 32 * n + 64) (R := 3 * ℓ + 2) (a := P + 32 * n + 64 + n + 1)
    (b := P + 32 * n + 64 + n + 1 + n + 3) (out := P + 32 * n + 64 + n + 1 + n + 3 + n + 2)
    (hi := dictKey74 point) (lo := dictKey74 point)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits
    keysFit s0 s1 s2 s3 s4 s5 s6 s7 keys1 keys1) ?_
  rintro k2 m2 ⟨ord, hord, outs, same2, frame2, k2le⟩
  have hfun : (fun i ↦ dictKey74 point i * 0 + dictKey74 point i) = dictKey74 point := by
    funext i; simp
  rw [hfun] at hord
  have hs : IsStableOrder (dictKey74 point) n ord := hord
  have len := ord74_length hs.1
  generalize hO : P + 32 * n + 64 + n + 1 + n + 3 + n + 2 = O at outs frame2 s7
  have r2 (i : ℕ) (fi : i < 2 ^ w) (h : C + 14 ≤ i) (h' : i < P + 32 * n + 64 + n) :
      m2 (BitVec.ofNat w i) = m1 (BitVec.ofNat w i) :=
    frame2 i fi h (Or.inl (by omega)) (Or.inl (by omega))
  refine MemSpec.bind (dictInit74_spec (n := n) (P := P) (W := 2 * n + 1) ctrl (by omega)
    (by omega)
    (by rw [Holds, r2 _ (by omega) (by omega) (by omega)]; exact s14)
    (by rw [Holds, r2 _ (by omega) (by omega) (by omega)]; exact s15)
    (by rw [Holds, r2 _ (by omega) (by omega) (by omega)]; exact s16)) ?_
  rintro k3 m3 ⟨i1, i2, i3, i4, i5, i18, i19, i20, i21, i22, f3, sa3, sb3, sc3, k3le⟩
  have r3 (i : ℕ) (fi : i < 2 ^ w) (h : C + 6 ≤ i) (h' : i < C + 18) :
      m3 (BitVec.ofNat w i) = m2 (BitVec.ofNat w i) := sb3 i fi h h'
  have c7 : Holds m3 (C + 7) O := by
    rw [Holds, r3 _ (by omega) (by omega) (by omega), same2.read (by omega) (by omega) (by omega)]
    exact s7
  have c14 : Holds m3 (C + 14) n := by
    rw [Holds, r3 _ (by omega) (by omega) (by omega), r2 _ (by omega) (by omega) (by omega)]
    exact s14
  have c15 : Holds m3 (C + 15) P := by
    rw [Holds, r3 _ (by omega) (by omega) (by omega), r2 _ (by omega) (by omega) (by omega)]
    exact s15
  have c16 : Holds m3 (C + 16) (2 * n + 1) := by
    rw [Holds, r3 _ (by omega) (by omega) (by omega), r2 _ (by omega) (by omega) (by omega)]
    exact s16
  have c17 : Holds m3 (C + 17) (P + 29 * n + 61) := by
    rw [Holds, r3 _ (by omega) (by omega) (by omega), r2 _ (by omega) (by omega) (by omega)]
    exact s17
  have big : ∀ r < n, dictSorted74 point ord r < (2 * n + 1) * (2 * n + 1) :=
    fun r hr ↦ dictCuts74_lt ok (dictSorted74_mem hs.1 hr)
  have data : ∀ r < n, Holds m3 (O + r) (ord.getD r 0) ∧
      Holds m3 (O + 2 * n + r) (dictSorted74 point ord r) := by
    intro r hr
    obtain ⟨o1, -, o3⟩ := outs r (by omega)
    have g : ord.getD r 0 = ord[r]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    refine ⟨?_, ?_⟩
    · rw [Holds, f3 _ (by omega) (by omega) (by omega), g]; exact o1
    · rw [Holds, f3 _ (by omega) (by omega) (by omega)]
      unfold dictSorted74
      rw [g]
      simpa using o3
  refine MemSpec.mono (dictScanLoop74 (m0 := m3) (cO := P + 32) (sB := P + 32 + n + 1)
    (zB := P + 32 + n + 1 + n + 1) (vB := P + 32 + n + 1 + n + 1 + n + 1)
    (KS := P + 29 * n + 61) (out := O) (L := (2 * n + 1) * (2 * n + 1)) hs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) big
    sq i1 i2 i3 i4 c7 c14 c17 data
    ⟨le_rfl, i18, by rw [Nat.sub_self]; exact i22,
      by rw [Nat.sub_self, show dictK74 point ord 0 = 0 by simp [dictK74]]; exact i19,
      by rw [Nat.sub_self, show dictLast74 point ord ((2 * n + 1) * (2 * n + 1)) 0 =
        (2 * n + 1) * (2 * n + 1) by simp [dictLast74]]; exact i20,
      by rw [Nat.sub_self, show dictLen74 point ord 0 = 0 by simp [dictLen74]]; exact i21,
      fun c hc ↦ absurd hc (by rw [Nat.sub_self]; simp [dictK74]),
      fun r hr ↦ absurd hr (by omega), fun _ _ _ _ ↦ rfl⟩) ?_
  rintro k4 m4 ⟨⟨-, -, -, h19, -, -, cellsF, ranksF, f4⟩, k4le⟩
  rw [Nat.sub_zero] at h19 cellsF ranksF
  have Kn : dictK74 point ord n = (dictCuts74 point).card := by
    simp only [dictK74, ite_eq_right hn.ne']; exact dictDense74_last hs hn
  rw [Kn] at h19 cellsF
  have r4 (i : ℕ) (fi : i < 2 ^ w) (h : i < C + 18) :
      m4 (BitVec.ofNat w i) = m3 (BitVec.ofNat w i) := f4 i fi (by omega) (by omega)
  refine ⟨ord, hs, ?_, ?_, ?_, ?_, ?_, h19, cellsF, ranksF, ?_, by omega⟩
  · rw [Holds, r4 _ (by omega) (by omega)]; exact i5
  · rw [Holds, r4 _ (by omega) (by omega)]; exact c14
  · rw [Holds, r4 _ (by omega) (by omega)]; exact c15
  · rw [Holds, r4 _ (by omega) (by omega)]; exact c16
  · rw [Holds, r4 _ (by omega) (by omega)]; exact c17
  · intro i fi hc hw
    rw [f4 _ fi (by omega) (by omega), f3 _ fi (by omega) (by omega)]
    by_cases lowC : i < C
    · rw [same2.read fi (by omega) (by omega), f1 _ fi (by omega) (by omega)]
    · rw [frame2 _ fi (by omega) (by omega) (by omega), f1 _ fi (by omega) (by omega)]

public theorem dictTablePhase74_spec {w C n P : ℕ} {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    {m : Mem w} (ok : geomSpanOk74 point) (hs : IsStableOrder (dictKey74 point) n ord)
    (ctrl : C + 32 ≤ 192) (lowP : 256 ≤ P) (top : P + 38 * n + 71 ≤ 2 ^ w)
    (sq : (2 * n + 1 + 2) * (2 * n + 1 + 2) + 20 * (2 * n + 1) + 100 ≤ 2 ^ w)
    (c5 : Holds m (C + 5) (P + 32 + n + 1 + n + 1 + n + 1 + n + 1))
    (c15 : Holds m (C + 15) P) (c16 : Holds m (C + 16) (2 * n + 1))
    (c17 : Holds m (C + 17) (P + 29 * n + 61)) (c19 : Holds m (C + 19) (dictCuts74 point).card)
    (keyCells : ∀ c < (dictCuts74 point).card,
      Holds m (P + 29 * n + 61 + c) (rankCutValue (dictCuts74 point) c)) :
    MemSpec (dictTablePhase74 C) m fun k m' ↦
      Holds m' P (dictCuts74 point).card ∧
      (∀ c (hc : c < (dictCuts74 point).card), ∀ o < 25,
        Holds m' (P + 32 + n + 1 + n + 1 + n + 1 + n + 1 + 25 * c + o)
          ((geomDict74 point hs.1).nbr ⟨c, hc⟩ o)) ∧
      (∀ i, i < 2 ^ w → (i < C + 8 ∨ (C + 14 ≤ i ∧ i < C + 18) ∨ C + 32 ≤ i) → i ≠ P →
        (i < P + 32 + n + 1 + n + 1 + n + 1 + n + 1 ∨ P + 29 * n + 61 ≤ i) →
        i ≠ P + 29 * n + 61 + (dictCuts74 point).card →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
      k ≤ 25 * (368 * n + 64) + 63 := by
  have cardLe := dictCuts74_card_le point
  have valLt : ∀ q < (dictCuts74 point).card, rankCutValue (dictCuts74 point) q <
      (2 * n + 1) * (2 * n + 1) := fun q hq ↦ dictCuts74_lt ok (rankCutValue_mem_index hq).1
  generalize hSq : (2 * n + 1 + 2) * (2 * n + 1 + 2) = Sq at sq
  have hWW : (2 * n + 1) * (2 * n + 1) + 4 * (2 * n + 1) + 4 = Sq := by rw [← hSq]; ring
  unfold dictTablePhase74
  refine MemSpec.bind (dictFinish74_spec (P := P) (W := 2 * n + 1) (KS := P + 29 * n + 61)
    (K := (dictCuts74 point).card) (by omega) (by omega) (by omega) c15 c16 c17 c19) ?_
  rintro k5 m5 ⟨fP, fS, f31, f18, ff5, k5le⟩
  have r5 (i : ℕ) (fi : i < 2 ^ w) (h : i < C + 18 ∨ (C + 19 ≤ i ∧ i < C + 23) ∨
      C + 32 ≤ i) (h1 : i ≠ P) (h2 : i ≠ P + 29 * n + 61 + (dictCuts74 point).card) :
      m5 (BitVec.ofNat w i) = m (BitVec.ofNat w i) := ff5 i fi (by omega) h1 h2
  refine MemSpec.mono (dictNbr74_spec (Cc := (dictCuts74 point).card) (KS := P + 29 * n + 61)
    (nbrB := P + 32 + n + 1 + n + 1 + n + 1 + n + 1) (W := 2 * n + 1)
    (B0 := 2 * (2 * n + 1) + 2) (S := Sq) (val := rankCutValue (dictCuts74 point))
    (F := fun c o ↦ if h : c < (dictCuts74 point).card then
      (geomDict74 point hs.1).nbr ⟨c, h⟩ o else 0)
    ctrl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun q q' h h' ↦ rankCutValue_lt h h')
    (fun q hq ↦ by have := valLt q hq; omega) (by omega)
    (fun c hc ↦ by have := valLt c hc; omega)
    (fun o ho c hc p kp hp lower upper hk ↦ by
      simp only [dite_eq_left hc]
      rw [← hSq] at hk
      exact geomDict74_nbr ok hs ⟨c, hc⟩ ho hp lower upper hk)
    (by rw [Holds, r5 _ (by omega) (by omega) (by omega) (by omega)]; exact c5)
    (by rw [Holds, r5 _ (by omega) (by omega) (by omega) (by omega)]; exact c16)
    (by rw [Holds, r5 _ (by omega) (by omega) (by omega) (by omega)]; exact c17)
    f18 (by rw [Holds, r5 _ (by omega) (by omega) (by omega) (by omega)]; exact c19)
    (by rw [show 2 * (2 * n + 1) + 2 = 2 * n + 1 + (2 * n + 1) + 2 by ring]; exact f31)
    (fun q hq ↦ by
      rw [Holds, r5 _ (by omega) (by omega) (by omega) (by omega)]; exact keyCells q hq)
    (by rw [← hSq]; exact fS)) ?_
  rintro k6 m6 ⟨nbrE, nf6, k6le⟩
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [Holds, nf6 _ (by omega) (by omega) (by omega)]; exact fP
  · intro c hc o ho
    have := nbrE c hc o ho
    simp only [dite_eq_left hc] at this
    exact this
  · intro i fi h1 h2 h3 h4
    rw [nf6 _ fi (by omega) (by omega), r5 _ fi (by omega) h2 h4]

public theorem dictHeader74_spec {w C n ℓ P : ℕ} {m : Mem w} (hℓ : Nat.clog 2 (n + 2) = ℓ)
    (ctrl : C + 32 ≤ 192) (lowP : 256 ≤ P) (top : P + bp74Cells n ≤ 2 ^ w)
    (c14 : Holds m (C + 14) n) (c15 : Holds m (C + 15) P) (c16 : Holds m (C + 16) (2 * n + 1))
    (lCell : Holds m dir74Clog ℓ) :
    MemSpec (dictHeader74 C) m fun k m' ↦
      (∀ j : Fin 15, Holds m' (P + bp74Hdr + 1 + j) (P + bp74Sub n j)) ∧
      (∀ i, i < 2 ^ w → (i < C ∨ C + 32 ≤ i) → (i < P + 1 ∨ P + 16 ≤ i) →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ k ≤ 340 := by
  obtain ⟨spare, stamp, cells⟩ := dict74_layout n
  rw [hℓ] at cells
  rw [cells] at top
  have split : (ℓ + 1) * (2 * n + 1) + (0 + 9 * ℓ + 3) * (2 * n + 1) =
      (10 * ℓ + 4) * (2 * n + 1) := by ring
  generalize (10 * ℓ + 4) * (2 * n + 1) = Xc at top split
  have hL : dir74Clog = 194 := rfl
  unfold dictHeader74
  refine MemSpec.bind (dictHeaderA74_spec (P := P) (n := n) (by omega) (by omega) c14 c15) ?_
  rintro k7 m7 ⟨hA1, hA2, hA3, hA4, hA5, hA23, hA24, fa, k7le⟩
  refine MemSpec.bind (dictHeaderB74_spec (P := P) (n := n)
    (X := P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1)) (by omega) (by omega) (by omega)
    (by rw [Holds, fa _ (by omega) (by omega) (by omega) (by omega)]; exact c15) hA23 hA24) ?_
  rintro k8 m8 ⟨hB6, hB7, hB8, hB9, hB10, hB11, hB23, fb, k8le⟩
  refine MemSpec.mono (dictHeaderC74_spec (P := P) (n := n) (ℓ := ℓ) (W := 2 * n + 1)
    (Y := P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
      (n + 1) + 4 * (n + 1) + 128) ctrl (by omega) (by omega) (by omega)
    (by rw [Holds, fb _ (by omega) (by omega) (by omega), fa _ (by omega) (by omega) (by omega)
      (by omega)]; exact c15)
    (by rw [Holds, fb _ (by omega) (by omega) (by omega), fa _ (by omega) (by omega) (by omega)
      (by omega)]; exact c16) hB23
    (by rw [Holds, fb _ (by omega) (by omega) (by omega)]; exact hA24)
    (by rw [hL] at lCell ⊢; rw [Holds, fb _ (by omega) (by omega) (by omega),
      fa _ (by omega) (by omega) (by omega) (by omega)]; exact lCell)) ?_
  rintro k9 m9 ⟨hC12, hC13, hC14, hC15, fc, k9le⟩
  have g7 : ∀ a v, Holds m7 a v → a < P + 6 → P + 1 ≤ a → Holds m9 a v := fun a v h ha hb ↦ by
    rw [Holds, fc _ (by omega) (by omega) (by omega) (by omega) (by omega),
      fb _ (by omega) (by omega) (by omega)]; exact h
  have g8 : ∀ a v, Holds m8 a v → a < P + 12 → P + 1 ≤ a → Holds m9 a v := fun a v h ha hb ↦ by
    rw [Holds, fc _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h
  simp only [Nat.zero_add] at hC13 hC14 hC15
  refine ⟨?_, ?_, by omega⟩
  · rintro ⟨j, hj⟩
    rw [show P + bp74Hdr + 1 + ((⟨j, hj⟩ : Fin 15) : ℕ) = P + (j + 1) by
      unfold bp74Hdr; simp only; omega]
    interval_cases j
    · show Holds m9 (P + (0 + 1)) (P + 32)
      exact g7 _ _ hA1 (by omega) (by omega)
    · show Holds m9 (P + (1 + 1)) (P + (32 + (n + 1)))
      rw [show P + (32 + (n + 1)) = P + 32 + (n + 1) by ring]
      exact g7 _ _ hA2 (by omega) (by omega)
    · show Holds m9 (P + (2 + 1)) (P + (32 + (n + 1) + (n + 1)))
      rw [show P + (32 + (n + 1) + (n + 1)) = P + 32 + (n + 1) + (n + 1) by ring]
      exact g7 _ _ hA3 (by omega) (by omega)
    · show Holds m9 (P + (3 + 1)) (P + (32 + (n + 1) + (n + 1) + (n + 1)))
      rw [show P + (32 + (n + 1) + (n + 1) + (n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) by ring]
      exact g7 _ _ hA4 (by omega) (by omega)
    · show Holds m9 (P + (4 + 1)) (P + (32 + (n + 1) + (n + 1) + (n + 1) + (n + 1)))
      rw [show P + (32 + (n + 1) + (n + 1) + (n + 1) + (n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) by ring]
      exact g7 _ _ hA5 (by omega) (by omega)
    · show Holds m9 (P + (5 + 1)) (P + bp74Stamp n)
      rw [stamp, show P + (61 + 29 * n) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) by ring]
      exact g8 _ _ hB6 (by omega) (by omega)
    · show Holds m9 (P + (6 + 1)) (P + (bp74Stamp n + (n + 1)))
      rw [stamp, show P + (61 + 29 * n + (n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) by ring]
      exact g8 _ _ hB7 (by omega) (by omega)
    · show Holds m9 (P + (7 + 1)) (P + (bp74Stamp n + (n + 1) + (n + 1)))
      rw [stamp, show P + (61 + 29 * n + (n + 1) + (n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) by
          ring]
      exact g8 _ _ hB8 (by omega) (by omega)
    · show Holds m9 (P + (8 + 1)) (P + bp74Spare n)
      rw [spare, show P + (64 + 32 * n) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) by ring]
      exact g8 _ _ hB9 (by omega) (by omega)
    · show Holds m9 (P + (9 + 1)) (P + (bp74Spare n + 4 * (n + 1)))
      rw [spare, show P + (64 + 32 * n + 4 * (n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) + 4 * (n + 1) by ring]
      exact g8 _ _ hB10 (by omega) (by omega)
    · show Holds m9 (P + (10 + 1)) (P + (bp74Spare n + 4 * (n + 1) + 128))
      rw [spare, show P + (64 + 32 * n + 4 * (n + 1) + 128) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) + 4 * (n + 1) + 128 by ring]
      exact g8 _ _ hB11 (by omega) (by omega)
    · show Holds m9 (P + (11 + 1))
        (P + (bp74Spare n + 4 * (n + 1) + 128 + (Nat.clog 2 (n + 2) + 1) * (2 * n + 1)))
      rw [spare, hℓ, show P + (64 + 32 * n + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) by ring]
      exact hC12
    · show Holds m9 (P + (12 + 1))
        (P + (bp74Spare n + 4 * (n + 1) + 128 + (Nat.clog 2 (n + 2) + 1) * (2 * n + 1) +
          (9 * Nat.clog 2 (n + 2) + 3) * (2 * n + 1)))
      rw [spare, hℓ, show P + (64 + 32 * n + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) +
          (9 * ℓ + 3) * (2 * n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) + (9 * ℓ + 3) * (2 * n + 1) by
            ring]
      exact hC13
    · show Holds m9 (P + (13 + 1))
        (P + (bp74Spare n + 4 * (n + 1) + 128 + (Nat.clog 2 (n + 2) + 1) * (2 * n + 1) +
          (9 * Nat.clog 2 (n + 2) + 3) * (2 * n + 1) + 2 * (n + 1)))
      rw [spare, hℓ, show P + (64 + 32 * n + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) +
          (9 * ℓ + 3) * (2 * n + 1) + 2 * (n + 1)) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) + (9 * ℓ + 3) * (2 * n + 1) +
          2 * (n + 1) by ring]
      exact hC14
    · show Holds m9 (P + (14 + 1))
        (P + (bp74Spare n + 4 * (n + 1) + 128 + (Nat.clog 2 (n + 2) + 1) * (2 * n + 1) +
          (9 * Nat.clog 2 (n + 2) + 3) * (2 * n + 1) + 2 * (n + 1) + 4))
      rw [spare, hℓ, show P + (64 + 32 * n + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) +
          (9 * ℓ + 3) * (2 * n + 1) + 2 * (n + 1) + 4) =
        P + 32 + (n + 1) + (n + 1) + (n + 1) + (n + 1) + 25 * (n + 1) + (n + 1) + (n + 1) +
          (n + 1) + 4 * (n + 1) + 128 + (ℓ + 1) * (2 * n + 1) + (9 * ℓ + 3) * (2 * n + 1) +
          2 * (n + 1) + 4 by ring]
      exact hC15
  · intro i fi h1 h2
    rw [fc _ fi (by omega) (by omega) (by omega) (by omega), fb _ fi (by omega) (by omega),
      fa _ fi (by omega) (by omega) (by omega)]

public theorem geomDict74_at {n : ℕ} {point : Fin n → ℝ × ℝ} {ord : List ℕ}
    {m : Mem (wordWidth 96 n)} (hs : IsStableOrder (dictKey74 point) n ord)
    (count : Holds m (bfsPrivate74 n) (dictCuts74 point).card)
    (hdr : ∀ j : Fin 15, Holds m (bfsPrivate74 n + bp74Hdr + 1 + j) (bfsPrivate74 n + bp74Sub n j))
    (cellsF : ∀ c < (dictCuts74 point).card,
      Holds m (bfsPrivate74 n + 32 + n + 1 + c) (dictLt74 point ord n c) ∧
      Holds m (bfsPrivate74 n + 32 + n + 1 + n + 1 + c) (dictEq74 point ord n c))
    (ranksF : ∀ r < n, Holds m (bfsPrivate74 n + 32 + n + 1 + n + 1 + n + 1 + r) (ord.getD r 0) ∧
      Holds m (bfsPrivate74 n + 32 + ord.getD r 0) (dictDense74 point ord r))
    (nbrE : ∀ c (hc : c < (dictCuts74 point).card), ∀ o < 25,
      Holds m (bfsPrivate74 n + 32 + n + 1 + n + 1 + n + 1 + n + 1 + 25 * c + o)
        ((geomDict74 point hs.1).nbr ⟨c, hc⟩ o)) :
    BfsDictAt m (geomDict74 point hs.1) := by
  refine ⟨count, hdr, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    obtain ⟨-, o2⟩ := ranksF r hr
    show Holds m (bfsPrivate74 n + 32 + v) (rankCutIndex (dictCuts74 point) (geomKey74 point v))
    have dv : dictDense74 point ord r = rankCutIndex (dictCuts74 point) (geomKey74 point v) := by
      unfold dictDense74 dictSorted74; rw [e, dictKey74_fin]
    rw [← dv, ← e]
    exact o2
  · intro c
    rw [geomDict74_cellStart]
    obtain ⟨o2, -⟩ := cellsF c c.isLt
    rw [show bfsPrivate74 n + bp74Start n + c = bfsPrivate74 n + 32 + n + 1 + c by
      unfold bp74Start bp74CellOf; omega]
    exact o2
  · intro c
    rw [geomDict74_cellSize]
    obtain ⟨-, o3⟩ := cellsF c c.isLt
    rw [show bfsPrivate74 n + bp74Size n + c = bfsPrivate74 n + 32 + n + 1 + n + 1 + c by
      unfold bp74Size bp74Start bp74CellOf; omega]
    exact o3
  · intro i
    obtain ⟨o1, -⟩ := ranksF i i.isLt
    show Holds m (bfsPrivate74 n + bp74Vert n + i) ((ordEquiv74 hs.1 i : Fin n) : ℕ)
    rw [ordEquiv74_val, show bfsPrivate74 n + bp74Vert n + i =
      bfsPrivate74 n + 32 + n + 1 + n + 1 + n + 1 + i by
      unfold bp74Vert bp74Size bp74Start bp74CellOf; omega]
    exact o1
  · intro c o
    rw [show bfsPrivate74 n + bp74Nbr n + 25 * (c : ℕ) + o =
      bfsPrivate74 n + 32 + n + 1 + n + 1 + n + 1 + n + 1 + 25 * (c : ℕ) + o by
      unfold bp74Nbr bp74Vert bp74Size bp74Start bp74CellOf; omega]
    exact nbrE c c.isLt o o.isLt

public theorem ord74_getD_lt {n : ℕ} {ord : List ℕ} (h : ord.Perm (List.range n)) {r : ℕ}
    (hr : r < n) : ord.getD r 0 < n := by
  rw [List.getD_eq_getElem _ _ (by rw [ord74_length h]; exact hr)]
  exact ord74_lt h _

public theorem geomDictProg74_spec {n C Δ : ℕ} {point : Fin n → ℝ × ℝ}
    {m : Mem (wordWidth 96 n)} (hn : 0 < n) (ctrl : C + 32 ≤ 192) (dir : Dir74 m n Δ)
    (ok : geomSpanOk74 point)
    (keys : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74Spare n + v) (geomKey74 point v)) :
    MemSpec (geomDictProg74 C) m fun k m' ↦
      BfsReady74 point m' ∧
      DictFrame74 C (bfsPrivate74 n) (bfsPrivate74 n + bp74Cells n) m m' ∧
      k ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 10000 * (n + 1) := by
  obtain ⟨dn, dc, -, -, db⟩ := dir
  have dB := db .bfsWork
  have fit := bfs74_private_fits n
  have sfit := static74_fits n
  have low := low_le_seg n
  have quad := quadratic_le_seg n
  obtain ⟨-, -, -, hbw, -⟩ := static74_bases n
  have digits := dict74_digits n
  obtain ⟨spare, -, cells⟩ := dict74_layout n
  have cardLe := dictCuts74_card_le point
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 2 * n + 18 := by unfold bfsPrivate74; ring
  have top : bfsPrivate74 n + bp74Cells n ≤ 2 ^ wordWidth 96 n := by omega
  have top' : bfsPrivate74 n + 41 * n + 205 ≤ 2 ^ wordWidth 96 n := by rw [cells] at top; omega
  have sq2 : (2 * n + 1 + 2) * (2 * n + 1 + 2) + 20 * (2 * n + 1) + 100 ≤
      2 ^ wordWidth 96 n := by
    have : (2 * n + 1 + 2) * (2 * n + 1 + 2) + 20 * (2 * n + 1) + 100 ≤ 512 * (n + 2) ^ 2 := by
      nlinarith
    omega
  have sq1 : (2 * n + 1) * (2 * n + 1) < 2 ^ wordWidth 96 n := by
    have : (2 * n + 1) * (2 * n + 1) ≤ (2 * n + 1 + 2) * (2 * n + 1 + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have lowB : 256 ≤ regionBase n .bfsWork := by omega
  have keysW : ∀ i, i < n → Holds m (bfsPrivate74 n + 32 * n + 64 + i) (dictKey74 point i) := by
    intro i hi
    have := keys ⟨i, hi⟩
    rw [spare] at this
    rw [dictKey74, dite_eq_left hi, show bfsPrivate74 n + 32 * n + 64 + i =
      bfsPrivate74 n + (64 + 32 * n) + ((⟨i, hi⟩ : Fin n) : ℕ) by simp only; ring]
    exact this
  unfold geomDictProg74
  refine MemSpec.bind (dictScanPhase74_spec (B := regionBase n .bfsWork) (P := bfsPrivate74 n)
    (ℓ := Nat.clog 2 (n + 2)) hn ctrl hP lowB top' sq1 digits ok
    (fun i hi ↦ dict74_keysFit ok hi) dn dc dB keysW) ?_
  rintro k1 m1 ⟨ord, hs, a5, a14, a15, a16, a17, a19, cellsF, ranksF, fA, kA⟩
  refine MemSpec.bind (dictTablePhase74_spec ok hs ctrl (by omega) (by omega) sq2 a5 a15 a16 a17
    a19 (fun c hc ↦ (cellsF c hc).1)) ?_
  rintro k2 m2 ⟨cnt, nbrE, fB, kB⟩
  have hL : dir74Clog = 194 := rfl
  have rB (i : ℕ) (fi : i < 2 ^ wordWidth 96 n) (h : C + 14 ≤ i ∧ i < C + 18) :
      m2 (BitVec.ofNat _ i) = m1 (BitVec.ofNat _ i) :=
    fB i fi (by omega) (by omega) (by omega) (by omega)
  refine MemSpec.mono (dictHeader74_spec (P := bfsPrivate74 n) (ℓ := Nat.clog 2 (n + 2)) rfl
    ctrl (by omega) top
    (by rw [Holds, rB _ (by omega) (by omega)]; exact a14)
    (by rw [Holds, rB _ (by omega) (by omega)]; exact a15)
    (by rw [Holds, rB _ (by omega) (by omega)]; exact a16)
    (by rw [hL] at dc ⊢; rw [Holds, fB _ (by omega) (by omega) (by omega) (by omega) (by omega),
      fA _ (by omega) (by omega) (by omega)]; exact dc)) ?_
  rintro k3 m3 ⟨hdr, fC, kC⟩
  have tr : ∀ a v, Holds m1 a v → bfsPrivate74 n + 32 ≤ a →
      a < bfsPrivate74 n + 32 + n + 1 + n + 1 + n + 1 + n + 1 → Holds m3 a v := by
    intro a v h h1 h2
    rw [Holds, fC _ (by omega) (by omega) (by omega),
      fB _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h
  refine ⟨⟨geomDict74 point hs.1, geomDict74_valid ok hs, geomDict74_at hs ?_ hdr ?_ ?_ ?_⟩,
    ?_, ?_⟩
  · rw [Holds, fC _ (by omega) (by omega) (by omega)]; exact cnt
  · intro c hc
    obtain ⟨-, o2, o3⟩ := cellsF c hc
    exact ⟨tr _ _ o2 (by omega) (by omega), tr _ _ o3 (by omega) (by omega)⟩
  · intro r hr
    obtain ⟨o1, o2⟩ := ranksF r hr
    have := ord74_getD_lt hs.1 hr
    exact ⟨tr _ _ o1 (by omega) (by omega), tr _ _ o2 (by omega) (by omega)⟩
  · intro c hc o ho
    have := nbrE c hc o ho
    rw [Holds, fC _ (by omega) (by omega) (by omega)]
    exact this
  · intro i fi hc hw
    rw [fC _ fi hc (by omega), fB _ fi (by omega) (by omega) (by omega) (by omega),
      fA _ fi hc (by omega)]
  · have hsort : (20 * n + 23) * (3 * Nat.clog 2 (n + 2) + 2) + 600 * n ≤
        229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) := by nlinarith
    generalize (20 * n + 23) * (3 * Nat.clog 2 (n + 2) + 2) = A at hsort kA
    generalize 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) = Bc at hsort ⊢
    omega

public theorem geomDict74_frame_regions {n C : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : DictFrame74 C (bfsPrivate74 n) (bfsPrivate74 n + bp74Cells n) m m')
    (ctrl : C + 32 ≤ 192) :
    Same low74Dir cstackBase m m' ∧ Same (regionBase n .input) (bfsPrivate74 n) m m' ∧
      Same (bfsPrivate74 n + bp74Cells n) (2 ^ wordWidth 96 n) m m' := by
  have low := low_le_seg n
  obtain ⟨hin, -, -, hbw, -⟩ := static74_bases n
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 2 * n + 18 := by unfold bfsPrivate74; ring
  unfold low74Dir cstackBase
  exact ⟨h.same (by omega) (by omega), h.same (by omega) (Or.inl le_rfl),
    h.same (by omega) (Or.inr le_rfl)⟩

public theorem geomDict74_dir74 {n C Δ : ℕ} {m m' : Mem (wordWidth 96 n)}
    (h : DictFrame74 C (bfsPrivate74 n) (bfsPrivate74 n + bp74Cells n) m m')
    (ctrl : C + 32 ≤ 192) (d : Dir74 m n Δ) : Dir74 m' n Δ := by
  have low := low_le_seg n
  have s := seg_lt n
  exact d.of_same (geomDict74_frame_regions h ctrl).1 (by unfold cstackBase; omega)

#print axioms dictKey74_fin
#print axioms geomKey74_mem_cuts
#print axioms mem_dictCuts74
#print axioms geomKey74_decode
#print axioms dictCuts74_lt
#print axioms dictCellAt74_key
#print axioms ord74_length
#print axioms ord74_lt
#print axioms ordFin74_injective
#print axioms ordEquiv74_val
#print axioms ord74_exists
#print axioms dictSorted74_fin
#print axioms dictSorted74_mono
#print axioms dictSorted74_mem
#print axioms dictCuts74_iff
#print axioms geomDict74_cellOf_vert
#print axioms geomDict74_valid
#print axioms geomDict74_card_filter
#print axioms geomDict74_cellStart
#print axioms geomDict74_cellSize
#print axioms dictDense74_first
#print axioms dictDense74_next
#print axioms dictDense74_mono
#print axioms dictDense74_last
#print axioms dictDense74_lt_card
#print axioms dictLt74_succ
#print axioms dictEq74_succ
#print axioms dictLt74_add_eq
#print axioms dictEq74_eq_zero
#print axioms dict74_scan_step
#print axioms dict74_offset_iff
#print axioms dictCellAt74_offset_iff
#print axioms geomDict74_nbr
#print axioms dict74EqCells_spec
#print axioms dict74LtCells_spec
#print axioms dict74LeCells_spec
#print axioms DictFrame74.refl
#print axioms DictFrame74.trans
#print axioms DictFrame74.mono
#print axioms DictFrame74.same
#print axioms dictSetup74_spec
#print axioms dictInit74_spec
#print axioms dictScanA74_spec
#print axioms dictScanB74_spec
#print axioms dictScanC74_spec
#print axioms dictScanBody74_spec
#print axioms dictCuts74_card_le
#print axioms dictScanStep74
#print axioms dictScanLoop74
#print axioms dictFinish74_spec
#print axioms dictNbrPre74_spec
#print axioms dictNbrWrite74_spec
#print axioms dictNbrInner74
#print axioms dictNbrSetup74_spec
#print axioms dictNbr74_spec
#print axioms dictHeaderA74_spec
#print axioms dictHeaderB74_spec
#print axioms dictHeaderC74_spec
#print axioms dict74_digits
#print axioms dict74_keysFit
#print axioms dict74_layout
#print axioms dictScanPhase74_spec
#print axioms dictTablePhase74_spec
#print axioms dictHeader74_spec
#print axioms geomDict74_at
#print axioms ord74_getD_lt
#print axioms geomDictProg74_spec
#print axioms geomDict74_frame_regions
#print axioms geomDict74_dir74

end BaselineAudit
