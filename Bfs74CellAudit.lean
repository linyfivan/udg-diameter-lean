module

public import Bfs74BatchRamAudit
public import Bfs74LayerLogicAudit
import all GeometryAudit

namespace BaselineAudit
open UDG.Ram Set

@[expose] public def cl74Offs : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

public theorem cl74Offs_mem {o : ℕ} : o ∈ cl74Offs ↔ o < 25 ∧ o ≠ 12 := by
  unfold cl74Offs
  simp only [List.mem_cons, List.mem_nil_iff, or_false]
  omega

public theorem cl74Offs_nodup : cl74Offs.Nodup := by decide

@[expose] public def cellOffs74 : List (ℤ × ℤ) :=
  cl74Offs.map fun o ↦ (((o / 5 : ℕ) : ℤ) - 2, ((o % 5 : ℕ) : ℤ) - 2)

public theorem cellOffs74_nodup : cellOffs74.Nodup := by decide

public theorem cellOffs74_near :
    ∀ d ∈ cellOffs74, d ≠ (0, 0) ∧ -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2 := by decide

public theorem gridOffsetCell_eq_add (x : ℤ × ℤ) (o : ℕ) :
    gridOffsetCell x o = x + (((o / 5 : ℕ) : ℤ) - 2, ((o % 5 : ℕ) : ℤ) - 2) := by
  unfold gridOffsetCell
  exact Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

public theorem gridOffsetCell_offset_inj {x : ℤ × ℤ} {o o' : ℕ}
    (e : gridOffsetCell x o = gridOffsetCell x o') : o = o' := by
  unfold gridOffsetCell at e
  simp only [Prod.mk.injEq] at e
  omega

public theorem gridOffsetCell_ne_self {x : ℤ × ℤ} {o : ℕ} (h12 : o ≠ 12) :
    gridOffsetCell x o ≠ x := by
  intro e
  unfold gridOffsetCell at e
  simp only [Prod.ext_iff] at e
  omega

@[expose] public noncomputable def tgt74 {n : ℕ} (D : CellDict74 n) (c : Fin D.C) (o : ℕ) :
    List (Fin D.C) :=
  if h : D.nbr c o = 0 then [] else [⟨D.nbr c o - 1, by have := D.nbr_le c o; omega⟩]

public theorem nbr_cellAt {n : ℕ} {D : CellDict74 n} {c : Fin D.C} {o : ℕ} (h : D.nbr c o ≠ 0) :
    ∃ t : Fin D.C, D.nbr c o = (t : ℕ) + 1 ∧ D.cellAt t = gridOffsetCell (D.cellAt c) o := by
  unfold CellDict74.nbr at h ⊢
  split at h
  next hh =>
    rw [dite_eq_left hh]
    exact ⟨Classical.choose hh, rfl, Classical.choose_spec hh⟩
  next => exact absurd rfl h

public theorem tgt74_mem {n : ℕ} {D : CellDict74 n} {point : Fin n → ℝ × ℝ} (valid : D.Valid point)
    {c : Fin D.C} {o : ℕ} {t : Fin D.C} :
    t ∈ tgt74 D c o ↔ D.cellAt t = gridOffsetCell (D.cellAt c) o := by
  unfold tgt74
  split
  next h =>
    simp only [List.not_mem_nil, false_iff]
    intro e
    have := valid.nbr_eq e
    omega
  next h =>
    obtain ⟨t0, e0, a0⟩ := nbr_cellAt h
    simp only [List.mem_singleton]
    constructor
    · intro e
      have : t = t0 := by
        apply Fin.ext
        rw [e]
        simp only
        omega
      rw [this]
      exact a0
    · intro e
      apply Fin.ext
      have := valid.nbr_eq e
      simp only
      omega

public theorem tgt74_eq_of_ne {n : ℕ} {D : CellDict74 n} {c : Fin D.C} {o : ℕ}
    (h : D.nbr c o ≠ 0) : ∃ t : Fin D.C, D.nbr c o = (t : ℕ) + 1 ∧ tgt74 D c o = [t] := by
  obtain ⟨t, e, -⟩ := nbr_cellAt h
  refine ⟨t, e, ?_⟩
  unfold tgt74
  rw [dite_eq_right h]
  congr 1
  apply Fin.ext
  simp only
  omega

public theorem tgt74_eq_nil {n : ℕ} {D : CellDict74 n} {c : Fin D.C} {o : ℕ}
    (h : D.nbr c o = 0) : tgt74 D c o = [] := by
  unfold tgt74
  rw [dite_eq_left h]

@[expose] public noncomputable def cellTouched74 {n : ℕ} (D : CellDict74 n) (c : Fin D.C) :
    List (Fin D.C) :=
  c :: cl74Offs.flatMap (tgt74 D c)

public theorem cellTouched74_nodup {n : ℕ} {D : CellDict74 n} {point : Fin n → ℝ × ℝ}
    (valid : D.Valid point) (c : Fin D.C) : (cellTouched74 D c).Nodup := by
  unfold cellTouched74
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro h
    obtain ⟨o, ho, ht⟩ := List.mem_flatMap.mp h
    have e := (tgt74_mem valid).mp ht
    obtain ⟨a, b⟩ := cl74Offs_mem.mp ho
    exact gridOffsetCell_ne_self b e.symm
  · refine List.nodup_flatMap.mpr ⟨fun o _ ↦ ?_, ?_⟩
    · unfold tgt74
      split <;> simp
    · refine List.Pairwise.imp_of_mem ?_ cl74Offs_nodup
      intro a b ha hb ne t hta htb
      have ea := (tgt74_mem valid).mp hta
      have eb := (tgt74_mem valid).mp htb
      exact ne (gridOffsetCell_offset_inj (ea.symm.trans eb))

@[expose] public def cellReds74 {n : ℕ} (D : CellDict74 n) (mask dist : Fin n → ℕ) (c : Fin D.C)
    (i : ℕ) : List (Fin n) :=
  (bq74Blue D c).filter fun v ↦ decide (mask v ≠ 2 ∧ dist v = i)

public theorem mem_cellReds74 {n : ℕ} {D : CellDict74 n} {point : Fin n → ℝ × ℝ}
    (valid : D.Valid point) {mask dist : Fin n → ℕ} {c : Fin D.C} {i : ℕ} {r : Fin n} :
    r ∈ cellReds74 D mask dist c i ↔ D.cellOf r = c ∧ mask r ≠ 2 ∧ dist r = i := by
  unfold cellReds74
  rw [List.mem_filter, bq74Blue_mem valid, decide_eq_true_iff]

public theorem cellReds74_nodup {n : ℕ} (D : CellDict74 n) (mask dist : Fin n → ℕ) (c : Fin D.C)
    (i : ℕ) : (cellReds74 D mask dist c i).Nodup :=
  (bq74Blue_nodup D c).filter _

public theorem cellReds74_length_le {n : ℕ} (D : CellDict74 n) (mask dist : Fin n → ℕ)
    (c : Fin D.C) (i : ℕ) : (cellReds74 D mask dist c i).length ≤ D.cellSize c := by
  unfold cellReds74
  exact (List.length_filter_le _ _).trans (bq74Blue_length D c).le

open Classical in

public theorem cellReds74_length {n : ℕ} {D : CellDict74 n} {point : Fin n → ℝ × ℝ}
    (valid : D.Valid point) (mask dist : Fin n → ℕ) (c : Fin D.C) (i : ℕ) :
    (cellReds74 D mask dist c i).length =
      (Finset.univ.filter fun v ↦ D.cellOf v = c ∧ mask v ≠ 2 ∧ dist v = i).card := by
  rw [← List.toFinset_card_of_nodup (cellReds74_nodup D mask dist c i)]
  congr 1
  ext v
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_cellReds74 valid

@[expose] public def cellNew74 {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n)
    (mask dist : Fin n → ℕ) (c : Fin D.C) (i : ℕ) (v : Fin n) : Prop :=
  dist v = n ∧ mask v ≠ 2 ∧ (D.cellOf v = c ∨ ∃ r, (D.cellOf r = c ∧ mask r ≠ 2 ∧ dist r = i) ∧
    (maskedGraph (thresholdGraph point 1) mask).Adj r v)

public theorem cellNew74_same {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {mask dist : Fin n → ℕ} {c : Fin D.C} {i : ℕ} {v : Fin n} (hv : D.cellOf v = c) :
    cellNew74 point D mask dist c i v ↔ mask v ≠ 2 ∧ dist v = n := by
  unfold cellNew74
  constructor
  · rintro ⟨a, b, -⟩
    exact ⟨b, a⟩
  · rintro ⟨a, b⟩
    exact ⟨b, a, Or.inl hv⟩

public theorem cellNew74_other {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) {mask dist : Fin n → ℕ} {c : Fin D.C} {i : ℕ} {v : Fin n}
    (hv : D.cellOf v ≠ c) :
    cellNew74 point D mask dist c i v ↔ dist v = n ∧
      ∃ r ∈ cellReds74 D mask dist c i, (maskedGraph (thresholdGraph point 1) mask).Adj r v := by
  unfold cellNew74
  constructor
  · rintro ⟨a, -, h | ⟨r, hr, adj⟩⟩
    · exact absurd h hv
    · exact ⟨a, r, (mem_cellReds74 valid).mpr hr, adj⟩
  · rintro ⟨a, r, hr, adj⟩
    exact ⟨a, adj.2.2, Or.inr ⟨r, (mem_cellReds74 valid).mp hr, adj⟩⟩

public theorem cellNew74_mem_touched {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) {mask dist : Fin n → ℕ} {c : Fin D.C} {i : ℕ} {v : Fin n}
    (h : cellNew74 point D mask dist c i v) : D.cellOf v ∈ cellTouched74 D c := by
  unfold cellTouched74
  rcases h with ⟨-, -, hc | ⟨r, ⟨hr, -, -⟩, adj⟩⟩
  · rw [hc]
    exact List.mem_cons_self
  · by_cases hc : D.cellOf v = c
    · rw [hc]
      exact List.mem_cons_self
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ?_)
    have close : squaredSeparation (point r) (point v) ≤ 1 := adj.1.2
    obtain ⟨a, b, a', b'⟩ := halfUnitCell_stencil close
    have cr : halfUnitCell (point r) = D.cellAt c := by rw [← valid.cellAt_cellOf r, hr]
    have cv := valid.cellAt_cellOf v
    set d := halfUnitCell (point v) - halfUnitCell (point r) with hd
    refine ⟨5 * (d.1 + 2).toNat + (d.2 + 2).toNat, ?_, ?_⟩
    · refine cl74Offs_mem.mpr ⟨by simp only [hd, Prod.fst_sub, Prod.snd_sub]; omega, ?_⟩
      intro h12
      apply hc
      apply valid.cellAt_inj
      rw [cv, ← cr]
      simp only [hd, Prod.fst_sub, Prod.snd_sub] at h12
      exact Prod.ext (by omega) (by omega)
    · rw [tgt74_mem valid, cv, ← cr]
      unfold gridOffsetCell
      simp only [hd, Prod.fst_sub, Prod.snd_sub]
      exact Prod.ext (by omega) (by omega)

open Classical in

@[expose] public noncomputable def cellExtra74 {n : ℕ} (point : Fin n → ℝ × ℝ) (D : CellDict74 n)
    (mask dist : Fin n → ℕ) (stamp : Fin D.C → ℕ) (c : Fin D.C) (i : ℕ) : List (Fin D.C) :=
  (cellTouched74 D c).filter fun t ↦
    decide (stamp t ≠ i + 1 ∧ ∃ v, D.cellOf v = t ∧ cellNew74 point D mask dist c i v)

public theorem cellExtra74_nodup {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) (mask dist : Fin n → ℕ) (stamp : Fin D.C → ℕ) (c : Fin D.C) (i : ℕ) :
    (cellExtra74 point D mask dist stamp c i).Nodup :=
  (cellTouched74_nodup valid c).filter _

public theorem mem_cellExtra74 {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) {mask dist : Fin n → ℕ} {stamp : Fin D.C → ℕ} {c : Fin D.C} {i : ℕ}
    {t : Fin D.C} :
    t ∈ cellExtra74 point D mask dist stamp c i ↔
      stamp t ≠ i + 1 ∧ ∃ v, D.cellOf v = t ∧ cellNew74 point D mask dist c i v := by
  classical
  unfold cellExtra74
  rw [List.mem_filter, decide_eq_true_iff]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨s, v, hv, new⟩
    refine ⟨?_, s, v, hv, new⟩
    rw [← hv]
    exact cellNew74_mem_touched valid new

public theorem cellExtra74_append_nodup {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) {mask dist : Fin n → ℕ} {stamp : Fin D.C → ℕ} {c : Fin D.C} {i : ℕ}
    {L : List (Fin D.C)} (nodup : L.Nodup) (stamped : ∀ t ∈ L, stamp t = i + 1) :
    (L ++ cellExtra74 point D mask dist stamp c i).Nodup := by
  refine List.nodup_append.mpr ⟨nodup, cellExtra74_nodup valid mask dist stamp c i, ?_⟩
  intro a ha b hb e
  subst e
  exact ((mem_cellExtra74 valid).mp hb).1 (stamped a ha)

public theorem cellNew74_iff_gridOffset {n : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    (valid : D.Valid point) {mask dist : Fin n → ℕ} {c : Fin D.C} {i : ℕ} {v : Fin n}
    (hv : D.cellOf v ≠ c) :
    cellNew74 point D mask dist c i v ↔ dist v = n ∧ mask v ≠ 2 ∧
      ∃ o < 25, o ≠ 12 ∧ ∃ u, (D.cellOf u = c ∧ mask u ≠ 2 ∧ dist u = i) ∧
        halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point u)) o ∧
        squaredSeparation (point u) (point v) ≤ 1 := by
  have cu : ∀ u, D.cellOf u = c → halfUnitCell (point u) = D.cellAt c := fun u hu ↦ by
    rw [← valid.cellAt_cellOf u, hu]
  constructor
  · intro h
    have mem := cellNew74_mem_touched valid h
    obtain ⟨a, b, hc | ⟨r, hr, adj⟩⟩ := h
    · exact absurd hc hv
    refine ⟨a, b, ?_⟩
    unfold cellTouched74 at mem
    rcases List.mem_cons.mp mem with e | mem
    · exact absurd e hv
    obtain ⟨o, ho, ht⟩ := List.mem_flatMap.mp mem
    obtain ⟨o25, o12⟩ := cl74Offs_mem.mp ho
    refine ⟨o, o25, o12, r, hr, ?_, adj.1.2⟩
    rw [cu r hr.1, ← valid.cellAt_cellOf v]
    exact (tgt74_mem valid).mp ht
  · rintro ⟨a, b, o, o25, o12, u, hu, cell, close⟩
    refine ⟨a, b, Or.inr ⟨u, hu, ⟨⟨fun e ↦ ?_, close⟩, hu.2.1, b⟩⟩⟩
    subst e
    exact gridOffsetCell_ne_self o12 cell.symm

public theorem bc74_lay (n : ℕ) :
    bp74Start n = 33 + n ∧ bp74Size n = 34 + 2 * n ∧ bp74Vert n = 35 + 3 * n ∧
    bp74Nbr n = 36 + 4 * n ∧ bp74Stamp n = 61 + 29 * n ∧ bp74ListA n = 62 + 30 * n ∧
    bp74Spare n = 64 + 32 * n ∧ bp74Frame n = 68 + 36 * n ∧ bp74Lens n = 196 + 36 * n ∧
    bp74Static n = 61 + 29 * n ∧ bp74Lens n + 3 * (n + 1) ≤ bp74Cells n ∧
    bfsSeed74 n = regionBase n .bfsWork + 16 ∧
    bfsDist74 n = regionBase n .bfsWork + 16 + n + 1 ∧
    bfsPrivate74 n = regionBase n .bfsWork + 16 + n + 1 + n + 1 ∧
    regionBase n .input = seg n ∧ regionBase n .bfsWork = 4 * seg n ∧ 256 + n ≤ seg n ∧
    bfsPrivate74 n + bp74Cells n ≤ 2 ^ wordWidth 96 n := by
  have st := bp74Static_eq n
  obtain ⟨bI, -, -, bB, -⟩ := static74_bases n
  have lo := low_le_seg n
  have f := bfs74_private_fits n
  have g := static74_fits n
  have cl : bp74Lens n + 3 * (n + 1) ≤ bp74Cells n := by
    unfold bp74Cells bp74Pieces bp74Desc bp74Src bp74OwnBase
    omega
  refine ⟨by unfold bp74Start bp74CellOf; ring, by unfold bp74Size bp74Start bp74CellOf; ring,
    by unfold bp74Vert bp74Size bp74Start bp74CellOf; ring,
    by unfold bp74Nbr bp74Vert bp74Size bp74Start bp74CellOf; ring,
    by unfold bp74Stamp; omega, by unfold bp74ListA bp74Stamp; omega,
    by unfold bp74Spare bp74ListB bp74ListA bp74Stamp; omega,
    by unfold bp74Frame bp74Spare bp74ListB bp74ListA bp74Stamp; omega,
    by unfold bp74Lens bp74Frame bp74Spare bp74ListB bp74ListA bp74Stamp; omega, by rw [st]; ring, cl, rfl,
    by unfold bfsDist74; ring, by unfold bfsPrivate74; ring, bI, bB, lo, by omega⟩

structure Bc74 (n : ℕ) where
  point : Fin n → ℝ × ℝ
  D : CellDict74 n
  mask : Fin n → ℕ
  dist : Fin n → ℕ
  stamp : Fin D.C → ℕ
  c : Fin D.C
  i : ℕ
  nb : ℕ
  L : List (Fin D.C)

namespace Bc74

variable {n : ℕ} (X : Bc74 n)

def new (v : Fin n) : Prop := cellNew74 X.point X.D X.mask X.dist X.c X.i v

def reds : List (Fin n) := cellReds74 X.D X.mask X.dist X.c X.i

def adj (r v : Fin n) : Prop := (maskedGraph (thresholdGraph X.point 1) X.mask).Adj r v

open Classical in

noncomputable def dK (T : List (Fin X.D.C)) (v : Fin n) : ℕ :=
  if X.D.cellOf v ∈ T ∧ X.new v then X.i + 1 else X.dist v

open Classical in

noncomputable def ex (T : List (Fin X.D.C)) : List (Fin X.D.C) :=
  T.filter fun t ↦ decide (X.stamp t ≠ X.i + 1 ∧ ∃ v, X.D.cellOf v = t ∧ X.new v)

open Classical in

noncomputable def stK (T : List (Fin X.D.C)) (t : Fin X.D.C) : ℕ :=
  if t ∈ X.ex T then X.i + 1 else X.stamp t

variable {X}

theorem dK_le (T : List (Fin X.D.C)) (hi : X.i < n) (distLe : ∀ v, X.dist v ≤ n) (v : Fin n) :
    X.dK T v ≤ n := by
  unfold dK
  split
  · omega
  · exact distLe v

theorem stK_le (T : List (Fin X.D.C)) (hi : X.i < n) (stampLe : ∀ t, X.stamp t ≤ n)
    (t : Fin X.D.C) : X.stK T t ≤ n := by
  unfold stK
  split
  · omega
  · exact stampLe t

open Classical in
theorem ex_append (T : List (Fin X.D.C)) (t : Fin X.D.C) :
    X.ex (T ++ [t]) = X.ex T ++
      (if X.stamp t ≠ X.i + 1 ∧ ∃ v, X.D.cellOf v = t ∧ X.new v then [t] else []) := by
  classical
  unfold ex
  rw [List.filter_append]
  congr 1
  by_cases h : X.stamp t ≠ X.i + 1 ∧ ∃ v, X.D.cellOf v = t ∧ X.new v
  · rw [if_pos h]
    simp only [List.filter_cons, List.filter_nil]
    rw [if_pos (by simpa using h)]
  · rw [if_neg h]
    simp only [List.filter_cons, List.filter_nil]
    rw [if_neg (by simpa using h)]

theorem mem_ex {T : List (Fin X.D.C)} {t : Fin X.D.C} :
    t ∈ X.ex T ↔ t ∈ T ∧ X.stamp t ≠ X.i + 1 ∧ ∃ v, X.D.cellOf v = t ∧ X.new v := by
  classical
  unfold ex
  rw [List.mem_filter, decide_eq_true_iff]

theorem ex_nodup {T : List (Fin X.D.C)} (h : T.Nodup) : (X.ex T).Nodup := h.filter _

theorem list_nodup {T : List (Fin X.D.C)} (h : T.Nodup) (nodup : X.L.Nodup)
    (stamped : ∀ t ∈ X.L, X.stamp t = X.i + 1) : (X.L ++ X.ex T).Nodup := by
  refine List.nodup_append.mpr ⟨nodup, ex_nodup h, ?_⟩
  intro a ha b hb e
  subst e
  exact (mem_ex.mp hb).2.1 (stamped a ha)

theorem list_length_le {T : List (Fin X.D.C)} (h : T.Nodup) (nodup : X.L.Nodup)
    (stamped : ∀ t ∈ X.L, X.stamp t = X.i + 1) (valid : X.D.Valid X.point) :
    (X.L ++ X.ex T).length ≤ n := by
  have := (list_nodup h nodup stamped).length_le_card
  simp only [Fintype.card_fin] at this
  exact this.trans valid.C_le

theorem stK_of_not_mem {T : List (Fin X.D.C)} {t : Fin X.D.C} (h : t ∉ T) :
    X.stK T t = X.stamp t := by
  unfold stK
  rw [if_neg (fun hh ↦ h (mem_ex.mp hh).1)]

theorem dK_of_not_mem {T : List (Fin X.D.C)} {v : Fin n} (h : X.D.cellOf v ∉ T) :
    X.dK T v = X.dist v := by
  unfold dK
  exact if_neg fun hh ↦ h hh.1

open Classical in
theorem dK_of_mem {T : List (Fin X.D.C)} {v : Fin n} (h : X.D.cellOf v ∈ T) :
    X.dK T v = if X.new v then X.i + 1 else X.dist v := by
  classical
  unfold dK
  by_cases hn : X.new v
  · rw [if_pos (show X.D.cellOf v ∈ T ∧ X.new v from ⟨h, hn⟩), if_pos hn]
  · rw [if_neg (show ¬(X.D.cellOf v ∈ T ∧ X.new v) from fun hh ↦ hn hh.2), if_neg hn]

theorem dK_append_of_ne {T : List (Fin X.D.C)} {t : Fin X.D.C} {v : Fin n}
    (h : X.D.cellOf v ≠ t) : X.dK (T ++ [t]) v = X.dK T v := by
  classical
  unfold dK
  have e : X.D.cellOf v ∈ T ++ [t] ↔ X.D.cellOf v ∈ T := by
    rw [List.mem_append, List.mem_singleton]
    exact ⟨fun hh ↦ hh.resolve_right h, Or.inl⟩
  simp only [e]

open Classical in

theorem dK_step (valid : X.D.Valid X.point) {T : List (Fin X.D.C)} {t : Fin X.D.C}
    (tT : t ∉ T) (tc : t ≠ X.c) (v : Fin n) :
    (if X.D.cellOf v = t ∧ X.dK T v = n ∧ ∃ r ∈ X.reds, X.adj r v then X.i + 1 else X.dK T v) =
      X.dK (T ++ [t]) v := by
  by_cases hv : X.D.cellOf v = t
  · have nT : X.D.cellOf v ∉ T := hv ▸ tT
    have new : X.new v ↔ X.dist v = n ∧ ∃ r ∈ X.reds, X.adj r v :=
      cellNew74_other valid (hv ▸ tc)
    have mem : X.D.cellOf v ∈ T ++ [t] :=
      List.mem_append.mpr (Or.inr (List.mem_singleton.mpr hv))
    rw [dK_of_mem mem, dK_of_not_mem nT]
    by_cases hn : X.new v
    · rw [if_pos (show X.D.cellOf v = t ∧ X.dist v = n ∧ ∃ r ∈ X.reds, X.adj r v from
        ⟨hv, new.mp hn⟩), if_pos hn]
    · rw [if_neg (show ¬(X.D.cellOf v = t ∧ X.dist v = n ∧ ∃ r ∈ X.reds, X.adj r v) from
        fun h ↦ hn (new.mpr h.2)), if_neg hn]
  · rw [dK_append_of_ne hv, if_neg (show ¬(X.D.cellOf v = t ∧ X.dK T v = n ∧
      ∃ r ∈ X.reds, X.adj r v) from fun h ↦ hv h.1)]

theorem hit_iff (valid : X.D.Valid X.point) {T : List (Fin X.D.C)} {t : Fin X.D.C}
    (tT : t ∉ T) (tc : t ≠ X.c) (v : Fin n) :
    (X.D.cellOf v = t ∧ X.dK T v = n ∧ ∃ r ∈ X.reds, X.adj r v) ↔
      (X.D.cellOf v = t ∧ X.new v) := by
  classical
  constructor
  · rintro ⟨hv, d, h⟩
    have nT : X.D.cellOf v ∉ T := hv ▸ tT
    rw [dK_of_not_mem nT] at d
    exact ⟨hv, (cellNew74_other valid (hv ▸ tc)).mpr ⟨d, h⟩⟩
  · rintro ⟨hv, hn⟩
    have nT : X.D.cellOf v ∉ T := hv ▸ tT
    obtain ⟨d, h⟩ := (cellNew74_other valid (hv ▸ tc)).mp hn
    exact ⟨hv, by rw [dK_of_not_mem nT]; exact d, h⟩

end Bc74

structure Bc74Start {n : ℕ} (X : Bc74 n) (Δ : ℕ) (m : Mem (wordWidth 96 n)) : Prop where
  valid : X.D.Valid X.point
  dict : BfsDictAt m X.D
  dir : Dir74 m n Δ
  input : InputAt m (regionBase n .input) X.point
  marks : ∀ v : Fin n, Holds m (bfsSeed74 n + v) (X.mask v)
  markLe : ∀ v, X.mask v ≤ 2
  dists : ∀ v : Fin n, Holds m (bfsDist74 n + v) (X.dist v)
  distLe : ∀ v, X.dist v ≤ n
  hi : X.i < n
  stamps : ∀ t : Fin X.D.C, Holds m (bfsPrivate74 n + bp74Stamp n + t) (X.stamp t)
  stampLe : ∀ t, X.stamp t ≤ n
  nbLow : bfsPrivate74 n + bp74ListA n ≤ X.nb
  nbHigh : X.nb + (n + 1) ≤ bfsPrivate74 n + bp74Spare n
  listNodup : X.L.Nodup
  stamped : ∀ t ∈ X.L, X.stamp t = X.i + 1
  list : ∀ k (h : k < X.L.length), Holds m (X.nb + k) X.L[k]
  fc : Holds m (bfsPrivate74 n + bp74Frame n) X.c
  fi : Holds m (bfsPrivate74 n + bp74Frame n + 1) X.i
  fnb : Holds m (bfsPrivate74 n + bp74Frame n + 2) X.nb
  flen : Holds m (bfsPrivate74 n + bp74Frame n + 3) X.L.length

structure Bc74Frames {n : ℕ} (X : Bc74 n) (len : ℕ) (m0 m : Mem (wordWidth 96 n)) : Prop where
  f1 : Same 128 (bfsDist74 n) m0 m
  f2 : Same (bfsDist74 n + n) (bfsPrivate74 n + bp74Stamp n) m0 m
  f3 : Same (bfsPrivate74 n + bp74Stamp n + X.D.C) (X.nb + X.L.length) m0 m
  f4 : Same (X.nb + len) (bfsPrivate74 n + bp74Spare n) m0 m
  f5 : Same (bfsPrivate74 n + bp74Spare n + n) (bfsPrivate74 n + bp74Frame n + 3) m0 m
  f6 : Same (bfsPrivate74 n + bp74Frame n + 4) (bfsPrivate74 n + bp74Lens n) m0 m
  f7 : Same (bfsPrivate74 n + bp74Cells n) (2 ^ wordWidth 96 n) m0 m

structure Bc74Inv {n : ℕ} (X : Bc74 n) (m0 : Mem (wordWidth 96 n)) (Td Ts : List (Fin X.D.C))
    (m : Mem (wordWidth 96 n)) : Prop where
  dists : ∀ v : Fin n, Holds m (bfsDist74 n + v) (X.dK Td v)
  reds : ∀ k (h : k < X.reds.length), Holds m (bfsPrivate74 n + bp74Spare n + k) X.reds[k]
  c91 : Holds m 91 X.reds.length
  c92 : Holds m 92 (bfsPrivate74 n + bp74Spare n)
  c96 : Holds m 96 (X.i + 1)
  len : Holds m (bfsPrivate74 n + bp74Frame n + 3) (X.L ++ X.ex Ts).length
  list : ∀ k (h : k < (X.L ++ X.ex Ts).length), Holds m (X.nb + k) (X.L ++ X.ex Ts)[k]
  stamps : ∀ t : Fin X.D.C, Holds m (bfsPrivate74 n + bp74Stamp n + t) (X.stK Ts t)
  lenLe : (X.L ++ X.ex Ts).length ≤ n
  frames : Bc74Frames X (X.L ++ X.ex Ts).length m0 m

section env
variable {n Δ : ℕ} {X : Bc74 n} {m0 m : Mem (wordWidth 96 n)}

theorem Bc74Start.env (S : Bc74Start X Δ m0) {len : ℕ} (F : Bc74Frames X len m0 m) :
    Dir74 m n Δ ∧ InputAt m (regionBase n .input) X.point ∧ BfsDictAt m X.D ∧
      (∀ v : Fin n, Holds m (bfsSeed74 n + v) (X.mask v)) ∧
      Holds m (bfsPrivate74 n + bp74Frame n) X.c ∧
      Holds m (bfsPrivate74 n + bp74Frame n + 1) X.i ∧
      Holds m (bfsPrivate74 n + bp74Frame n + 2) X.nb := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hSt, _, hSeed, hDist, hP, hIn, hB, lo, fit⟩ := bc74_lay n
  have nlt : X.nb + (n + 1) ≤ bfsPrivate74 n + bp74Spare n := S.nbHigh
  refine ⟨Dir74.of_same S.dir (F.f1.mono (by unfold low74Dir; omega)
    (by unfold cstackBase; omega)) (by unfold cstackBase; omega), ⟨?_, fun j hj ↦ ?_⟩,
    bq74_dict_of_same S.valid S.dict (F.f2.mono (by omega) (by omega)), fun v ↦ ?_,
    S.fc.of_same F.f5 (by omega) (by omega) (by omega),
    S.fi.of_same F.f5 (by omega) (by omega) (by omega),
    S.fnb.of_same F.f5 (by omega) (by omega) (by omega)⟩
  · rw [F.f1.read (by omega) (by omega) (by omega)]
    exact S.input.size
  · rw [F.f1.read (by omega) (by omega) (by omega)]
    exact S.input.coords j hj
  · have := v.isLt
    exact (S.marks v).of_same F.f1 (by omega) (by omega) (by omega)

theorem Bc74Start.bounds (S : Bc74Start X Δ m0) :
    X.reds.length ≤ n ∧ X.D.C ≤ n ∧ X.D.cellSize X.c ≤ n ∧
      X.D.cellStart X.c + X.D.cellSize X.c ≤ n := by
  have a := cellReds74_length_le X.D X.mask X.dist X.c X.i
  have b := X.D.cellStart_add_cellSize_le X.c
  exact ⟨by unfold Bc74.reds; omega, S.valid.C_le, by omega, b⟩

theorem Bc74Inv.of_low (S : Bc74Start X Δ m0) {Td Ts : List (Fin X.D.C)}
    {m' : Mem (wordWidth 96 n)}
    (I : Bc74Inv X m0 Td Ts m) (s1 : Same 91 93 m m') (s2 : Same 96 97 m m')
    (s3 : Same 128 (2 ^ wordWidth 96 n) m m') : Bc74Inv X m0 Td Ts m' := by
  obtain ⟨_, _, _, _, hSt, hLA, hSp, hFr, hLe, _, hCe, _, hDi, hP, _, hB, lo, fit⟩ := bc74_lay n
  obtain ⟨rl, cl, -, -⟩ := S.bounds
  have nbL := S.nbLow
  have nbH := S.nbHigh
  have r : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n → Holds m a v → Holds m' a v :=
    fun a v la fa h ↦ h.of_same s3 fa la fa
  have tr : ∀ {lo hi}, Same lo hi m0 m → 128 ≤ lo → Same lo hi m0 m' := fun s l ↦
    fun a fa la ua ↦ (s3.read fa (by omega) fa).trans (s a fa la ua)
  obtain ⟨d, rd, c91, c92, c96, len, list, st, lenLe, ⟨f1, f2, f3, f4, f5, f6, f7⟩⟩ := I
  refine ⟨fun v ↦ r _ _ (by omega) (by have := v.isLt; omega) (d v),
    fun k h ↦ r _ _ (by omega) (by omega) (rd k h), c91.of_same s1 (by omega) le_rfl (by omega),
    c92.of_same s1 (by omega) (by omega) (by omega), c96.of_same s2 (by omega) le_rfl (by omega),
    r _ _ (by omega) (by omega) len, fun k h ↦ r _ _ (by omega) (by omega) (list k h),
    fun t ↦ r _ _ (by omega) (by have := t.isLt; omega) (st t), lenLe,
    ⟨tr f1 le_rfl, tr f2 (by omega), tr f3 (by omega), tr f4 (by omega), tr f5 (by omega),
      tr f6 (by omega), tr f7 (by omega)⟩⟩

end env

@[expose] public def bc74Base : Stmt :=
  .seq (copyWordCell 193 40)
  (.seq (addConstCell 41 228 16)
  (.seq (bumpCell 42 41 40 1)
  (.seq (addConstCell 42 42 1)
  (.seq (bumpCell 43 42 40 1)
  (.seq (addConstCell 43 43 1) (derefWordCell 43 10 44))))))

theorem bc74Base_spec {w n R4 sB dB P F : ℕ} {m : Mem w}
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (fit : P + 11 < 2 ^ w) (low : 256 ≤ R4)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F) :
    MemSpec bc74Base m fun k m' ↦ Holds m' 40 n ∧ Holds m' 41 sB ∧ Holds m' 42 dB ∧
      Holds m' 43 P ∧ Holds m' 44 F ∧ Keeps 0 40 45 m m' ∧ k = 45 := by
  subst hs hd hp
  unfold bc74Base
  mstep copyWordCell_spec (v := BitVec.ofNat w n) h193
  mstep addConstCell_spec (a := R4) (k := 16) (dst := 41) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 42) (a := R4 + 16) (b := n) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (a := R4 + 16 + n) (k := 1) (dst := 42) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 43) (a := R4 + 16 + n + 1) (b := n) (by cell_read)
    (by cell_read)
  mstep addConstCell_spec (a := R4 + 16 + n + 1 + n) (k := 1) (dst := 43) (by cell_read)
  mlast derefWordCell_spec (p := R4 + 16 + n + 1 + n + 1) (off := 10) (dst := 44)
    (v := BitVec.ofNat w F) (by cell_read) (by cell_read)
  exact ⟨by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by pj_keeps, rfl⟩

theorem bc74_iteWord {w slot k : ℕ} {x y : Stmt} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (cell : Holds m slot k) (kLt : k < 2 ^ w) (fits : slot < 2 ^ w)
    (hx : k = 0 → MemSpec x m (fun c m' ↦ Q (c + 4) m'))
    (hy : k ≠ 0 → MemSpec y m (fun c m' ↦ Q (c + 3) m')) : MemSpec (iteCell slot x y) m Q := by
  by_cases h : k = 0
  · subst h
    exact MemSpec.iteCell_zero cell (hx rfl) fits
  · exact MemSpec.iteCell_nonzero cell (ofNat_word_ne_zero (Nat.pos_of_ne_zero h) kLt) (hy h) fits

@[expose] public def bc74Append : Stmt :=
  .seq (storeWordDeref 96 50 0)
  (.seq (derefWordCell 44 3 53)
  (.seq (derefWordCell 44 2 54)
  (.seq (bumpCell 54 54 53 1)
  (.seq (storeWordDeref 93 54 0)
  (.seq (addConstCell 53 53 1) (storeWordDeref 53 44 3))))))

@[expose] public def bc74MarkNZ : Stmt :=
  .seq bc74Base
  (.seq (derefWordCell 43 6 50)
  (.seq (bumpCell 50 50 93 1)
  (.seq (derefWordCell 50 0 51)
  (.seq (bq74EqCells 52 51 96)
    (iteCell 52 bc74Append (storeConstCell 0 21))))))

@[expose] public def bc74Mark : Stmt := iteCell 4 (storeConstCell 0 21) bc74MarkNZ

theorem bc74Mark_spec {w n R4 sB dB P F S nb len t lv st k : ℕ} {m : Mem w}
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (low : 256 ≤ R4) (pS : P + 11 ≤ S) (hSt : S + t < nb + len) (hlF : nb + len < F)
    (fit : F + 4 < 2 ^ w) (stLt : st < 2 ^ w) (lvLt : lv < 2 ^ w) (kLt : k < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (hS : Holds m (P + 6) S) (c4 : Holds m 4 k) (c93 : Holds m 93 t) (c96 : Holds m 96 lv)
    (cst : Holds m (S + t) st) (cnb : Holds m (F + 2) nb) (clen : Holds m (F + 3) len) :
    MemSpec bc74Mark m fun c m' ↦
      ((k ≠ 0 ∧ st ≠ lv) →
        Holds m' (S + t) lv ∧ Holds m' (nb + len) t ∧ Holds m' (F + 3) (len + 1)) ∧
      (¬(k ≠ 0 ∧ st ≠ lv) → Same 128 (2 ^ w) m m') ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → a ≠ S + t → a ≠ nb + len → a ≠ F + 3 →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 91 97 m m' ∧ c ≤ 130 := by
  unfold bc74Mark
  refine bc74_iteWord c4 kLt (by omega) (fun hk ↦ ?_) (fun hk ↦ ?_)
  · mlast storeConstCell_spec (k := 0) (dst := 21)
    exact ⟨fun h ↦ absurd hk h.1, fun _ ↦ by pj_same, fun a fa la _ _ _ ↦ by cell_read,
      by pj_same, by omega⟩
  · unfold bc74MarkNZ
    refine MemSpec.bind (bc74Base_spec (F := F) hs hd hp (by omega) low h193 h228 hF) ?_
    rintro k1 m1 ⟨b40, b41, b42, b43, b44, bk, rfl⟩
    have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
    have s91 : Same 91 97 m m1 := bk.same (by omega) (Or.inr (by omega))
    have rd : ∀ a, a < 2 ^ w → 128 ≤ a → m1 (BitVec.ofNat w a) = m (BitVec.ofNat w a) :=
      fun a fa la ↦ s128.read fa la fa
    mstep derefWordCell_spec (p := P) (off := 6) (dst := 50) (v := BitVec.ofNat w S) b43
      (by rw [rd _ (by omega) (by omega)]; exact hS)
    mstep bumpCell_spec (mult := 1) (dst := 50) (a := S) (b := t) (by cell_read)
      (by cell_read [s91.read])
    mstep derefWordCell_spec (p := S + t) (off := 0) (dst := 51) (v := BitVec.ofNat w st)
      (by cell_read) (by cell_read [rd])
    mstep bq74EqCells_spec (dst := 52) (a := st) (b := lv) (by hold_read)
      (by hold_read [s91.read]) stLt lvLt
    refine bq74_iteCmp (P := st = lv) (by cell_read) (by omega) (by omega) ?_ ?_
    · intro ne
      unfold bc74Append
      mstep storeWordDeref_spec (src := 96) (ptrSlot := 50) (off := 0) (p := S + t)
        (v := BitVec.ofNat w lv) (by cell_read [s91.read]) (by cell_read)
      mstep derefWordCell_spec (p := F) (off := 3) (dst := 53) (v := BitVec.ofNat w len)
        (by cell_read) (by cell_read [rd])
      mstep derefWordCell_spec (p := F) (off := 2) (dst := 54) (v := BitVec.ofNat w nb)
        (by cell_read) (by cell_read [rd])
      mstep bumpCell_spec (mult := 1) (dst := 54) (a := nb) (b := len) (by cell_read)
        (by cell_read)
      mstep storeWordDeref_spec (src := 93) (ptrSlot := 54) (off := 0) (p := nb + len)
        (v := BitVec.ofNat w t) (by cell_read [s91.read]) (by cell_read)
      mstep addConstCell_spec (dst := 53) (a := len) (k := 1) (by cell_read)
      mlast storeWordDeref_spec (src := 53) (ptrSlot := 44) (off := 3) (p := F)
        (v := BitVec.ofNat w (len + 1)) (by cell_read) (by cell_read)
      refine ⟨fun _ ↦ ⟨by hold_read, by hold_read, by hold_read⟩, fun h ↦ absurd ⟨hk, ne⟩ h,
        fun a fa la n1 n2 n3 ↦ by cell_read [rd], by pj_same, by omega⟩
    · intro eq
      mlast storeConstCell_spec (k := 0) (dst := 21)
      refine ⟨fun h ↦ absurd eq h.2, fun _ ↦ by pj_same, fun a fa la _ _ _ ↦ by cell_read [rd],
        by pj_same, by omega⟩

theorem bc74_header {n : ℕ} {m : Mem (wordWidth 96 n)} {D : CellDict74 n} (h : BfsDictAt m D) :
    Holds m (bfsPrivate74 n + 2) (bfsPrivate74 n + bp74Start n) ∧
    Holds m (bfsPrivate74 n + 3) (bfsPrivate74 n + bp74Size n) ∧
    Holds m (bfsPrivate74 n + 4) (bfsPrivate74 n + bp74Vert n) ∧
    Holds m (bfsPrivate74 n + 5) (bfsPrivate74 n + bp74Nbr n) ∧
    Holds m (bfsPrivate74 n + 6) (bfsPrivate74 n + bp74Stamp n) ∧
    Holds m (bfsPrivate74 n + 9) (bfsPrivate74 n + bp74Spare n) ∧
    Holds m (bfsPrivate74 n + 10) (bfsPrivate74 n + bp74Frame n) := by
  have g : ∀ k : Fin 15, Holds m (bfsPrivate74 n + ((k : ℕ) + 1)) (bfsPrivate74 n + bp74Sub n k) := by
    intro k
    have := h.header k
    rwa [show bfsPrivate74 n + bp74Hdr + 1 + (k : ℕ) = bfsPrivate74 n + ((k : ℕ) + 1) by
      unfold bp74Hdr; omega] at this
  exact ⟨g 1, g 2, g 3, g 4, g 5, g 8, g 9⟩

section inv
variable {n Δ : ℕ} {X : Bc74 n} {m0 m : Mem (wordWidth 96 n)}

theorem Bc74Inv.relabel {Td Ts Ts' : List (Fin X.D.C)} (I : Bc74Inv X m0 Td Ts m)
    (h : X.ex Ts' = X.ex Ts) : Bc74Inv X m0 Td Ts' m := by
  obtain ⟨d, rd, c91, c92, c96, len, list, st, lenLe, fr⟩ := I
  have hs : ∀ t, X.stK Ts' t = X.stK Ts t := fun t ↦ by unfold Bc74.stK; rw [h]
  refine ⟨d, rd, c91, c92, c96, by rw [h]; exact len, by rw [h]; exact list,
    fun t ↦ by rw [hs]; exact st t, by rw [h]; exact lenLe, by rw [h]; exact fr⟩

theorem bc74Mark_inv (S : Bc74Start X Δ m0) {T : List (Fin X.D.C)} {t : Fin X.D.C} {k : ℕ}
    (I : Bc74Inv X m0 (T ++ [t]) T m) (Tnd : (T ++ [t]).Nodup) (c4 : Holds m 4 k) (kLe : k ≤ n)
    (hk : k ≠ 0 ↔ ∃ v, X.D.cellOf v = t ∧ X.new v) (c93 : Holds m 93 t) :
    MemSpec bc74Mark m fun c m' ↦ Bc74Inv X m0 (T ++ [t]) (T ++ [t]) m' ∧ c ≤ 130 := by
  obtain ⟨dir, -, dict, -, -, -, fnb⟩ := S.env I.frames
  obtain ⟨-, -, -, -, hS6, -, hF10⟩ := bc74_header dict
  obtain ⟨_, _, _, _, hSt, hLA, hSp, hFr, hLe, _, hCe, hSeed, hDi, hP, _, hB, lo, fit⟩ := bc74_lay n
  obtain ⟨rl, cl, -, -⟩ := S.bounds
  have nbL := S.nbLow
  have nbH := S.nbHigh
  have hi := S.hi
  have tT : t ∉ T := fun h ↦ (List.nodup_append.mp Tnd).2.2 t h t (List.mem_singleton_self t) rfl
  have tC := t.isLt
  have stLe := S.stampLe t
  have lenLe := I.lenLe
  have h228 : Holds m 228 (regionBase n .bfsWork) := dir.2.2.2.2 .bfsWork
  refine MemSpec.mono (bc74Mark_spec (R4 := regionBase n .bfsWork) (sB := bfsSeed74 n)
    (dB := bfsDist74 n) (P := bfsPrivate74 n) (F := bfsPrivate74 n + bp74Frame n)
    (S := bfsPrivate74 n + bp74Stamp n) (nb := X.nb) (len := (X.L ++ X.ex T).length) (t := t)
    (lv := X.i + 1) (st := X.stamp t) (k := k) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) dir.1 h228 hF10 hS6 c4 c93
    I.c96 (by rw [← Bc74.stK_of_not_mem tT]; exact I.stamps t) fnb I.len) ?_
  rintro c m' ⟨app, noapp, frame, s91, cost⟩
  have keep : ∀ a val, 128 ≤ a → a < 2 ^ wordWidth 96 n → a ≠ bfsPrivate74 n + bp74Stamp n + t →
      a ≠ X.nb + (X.L ++ X.ex T).length → a ≠ bfsPrivate74 n + bp74Frame n + 3 → Holds m a val →
      Holds m' a val := fun a val l f n1 n2 n3 h ↦ (frame a f l n1 n2 n3).trans h
  have ftr : ∀ lo hi, Same lo hi m0 m → 128 ≤ lo →
      (∀ a, lo ≤ a → a < hi → a ≠ bfsPrivate74 n + bp74Stamp n + t ∧
        a ≠ X.nb + (X.L ++ X.ex T).length ∧ a ≠ bfsPrivate74 n + bp74Frame n + 3) →
      Same lo hi m0 m' := fun lo hi s l h a fa la ua ↦ by
    obtain ⟨n1, n2, n3⟩ := h a la ua
    exact (frame a fa (by omega) n1 n2 n3).trans (s a fa la ua)
  by_cases hp : X.stamp t ≠ X.i + 1 ∧ ∃ v, X.D.cellOf v = t ∧ X.new v
  · obtain ⟨wS, wL, wF⟩ := app ⟨hk.mpr hp.2, hp.1⟩
    have exE : X.ex (T ++ [t]) = X.ex T ++ [t] := by rw [Bc74.ex_append, if_pos hp]
    have lE : X.L ++ X.ex (T ++ [t]) = (X.L ++ X.ex T) ++ [t] := by
      rw [exE, List.append_assoc]
    have hl' : (X.L ++ X.ex (T ++ [t])).length = (X.L ++ X.ex T).length + 1 := by
      rw [lE, List.length_append, List.length_singleton]
    have lenLe' := Bc74.list_length_le Tnd S.listNodup S.stamped S.valid
    have lL : X.L.length ≤ (X.L ++ X.ex T).length := by simp
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := I.frames
    refine ⟨⟨fun v ↦ ?_, fun k h ↦ ?_, I.c91.of_same s91 (by omega) le_rfl (by omega),
      I.c92.of_same s91 (by omega) (by omega) (by omega),
      I.c96.of_same s91 (by omega) (by omega) (by omega), by rw [hl']; exact wF,
      fun k h ↦ ?_, fun t' ↦ ?_, lenLe', ⟨ftr _ _ f1 le_rfl fun a la ua ↦ ⟨by omega, by omega,
        by omega⟩, ftr _ _ f2 (by omega) fun a la ua ↦ ⟨by omega, by omega, by omega⟩,
      ftr _ _ f3 (by omega) fun a la ua ↦ ⟨by omega, by omega, by omega⟩,
      ftr _ _ (f4.mono (by omega) le_rfl) (by omega)
        fun a la ua ↦ ⟨by omega, by omega, by omega⟩,
      ftr _ _ f5 (by omega) fun a la ua ↦ ⟨by omega, by omega, by omega⟩,
      ftr _ _ f6 (by omega) fun a la ua ↦ ⟨by omega, by omega, by omega⟩,
      ftr _ _ f7 (by omega) fun a la ua ↦ ⟨by omega, by omega, by omega⟩⟩⟩, by omega⟩
    · have := v.isLt
      exact keep _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (I.dists v)
    · exact keep _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (I.reds k h)
    · have hk' : k < (X.L ++ X.ex T).length + 1 := by rw [← hl']; exact h
      simp only [lE]
      by_cases lt : k < (X.L ++ X.ex T).length
      · rw [List.getElem_append_left lt]
        exact keep _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (I.list k lt)
      · have e : k = (X.L ++ X.ex T).length := by omega
        rw [List.getElem_concat_length e]
        subst e
        exact wL
    · by_cases et : t' = t
      · subst et
        have : X.stK (T ++ [t']) t' = X.i + 1 := by
          unfold Bc74.stK
          rw [if_pos (by rw [exE]; exact List.mem_append_right _ (List.mem_singleton_self t'))]
        rw [this]
        exact wS
      · have ne : (t' : ℕ) ≠ t := fun e ↦ et (Fin.ext e)
        have : X.stK (T ++ [t]) t' = X.stK T t' := by
          unfold Bc74.stK
          have mm : t' ∈ X.ex (T ++ [t]) ↔ t' ∈ X.ex T := by
            rw [exE, List.mem_append, List.mem_singleton]
            exact ⟨fun h ↦ h.resolve_right et, Or.inl⟩
          simp only [mm]
        rw [this]
        have := t'.isLt
        exact keep _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (I.stamps t')
  · have exE : X.ex (T ++ [t]) = X.ex T := by rw [Bc74.ex_append, if_neg hp, List.append_nil]
    have s128 := noapp fun h ↦ hp ⟨h.2, hk.mp h.1⟩
    exact ⟨(I.relabel exE).of_low S (s91.mono le_rfl (by omega)) (s91.mono (by omega) le_rfl)
      s128, by omega⟩

end inv

@[expose] public def bc74Fill : Stmt := .seq (storeWordDeref 96 15 0) (addConstCell 4 4 1)

@[expose] public def bc74Red : Stmt :=
  .seq (bumpCell 18 92 91 1) (.seq (storeWordDeref 10 18 0) (addConstCell 91 91 1))

@[expose] public def bc74NotRed : Stmt :=
  .seq (bq74EqCells 19 16 40) (iteCell 19 (storeConstCell 0 21) bc74Fill)

@[expose] public def bc74Live : Stmt :=
  .seq (bumpCell 15 42 10 1) (.seq (derefWordCell 15 0 16)
  (.seq (bq74EqCells 17 16 46) (iteCell 17 bc74NotRed bc74Red)))

@[expose] public def bc74ScanBody : Stmt :=
  .seq (derefWordCell 6 0 10)
  (.seq (bumpCell 11 41 10 1)
  (.seq (derefWordCell 11 0 12)
  (.seq (storeConstCell 2 13)
  (.seq (bq74EqCells 14 12 13)
  (.seq (iteCell 14 bc74Live (storeConstCell 0 21))
  (.seq (addConstCell 6 6 1) (subConstCell 5 5 1)))))))

theorem bc74Live_spec {w n dB rb u d ii lv rc fc : ℕ} {m : Mem w}
    (low : 128 ≤ dB) (hdr : dB + n < rb) (hu : u < n) (hrc : rc < n) (fits : rb + n < 2 ^ w)
    (dLe : d ≤ n) (iiLt : ii < n)
    (c10 : Holds m 10 u) (c40 : Holds m 40 n) (c42 : Holds m 42 dB) (c46 : Holds m 46 ii)
    (c91 : Holds m 91 rc) (c92 : Holds m 92 rb) (c96 : Holds m 96 lv) (c4 : Holds m 4 fc)
    (dC : Holds m (dB + u) d) :
    MemSpec bc74Live m fun k m' ↦
      Holds m' 91 (rc + if d = ii then 1 else 0) ∧ (d = ii → Holds m' (rb + rc) u) ∧
      Holds m' 4 (fc + if d = n then 1 else 0) ∧ (d = n → Holds m' (dB + u) lv) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (d = ii → a ≠ rb + rc) → (d = n → a ≠ dB + u) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 22 91 m m' ∧ Same 92 128 m m' ∧ Same 5 15 m m' ∧ k ≤ 60 := by
  unfold bc74Live
  mstep bumpCell_spec (mult := 1) (dst := 15) (a := dB) (b := u) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := dB + u) (off := 0) (dst := 16) (v := BitVec.ofNat w d)
    (by cell_read) (by cell_read)
  mstep bq74EqCells_spec (dst := 17) (a := d) (b := ii) (by hold_read) (by hold_read) (by omega)
    (by omega)
  refine bq74_iteCmp (P := d = ii) (by cell_read) (by omega) (by omega) ?_ ?_
  · intro ne
    unfold bc74NotRed
    mstep bq74EqCells_spec (dst := 19) (a := d) (b := n) (by hold_read) (by hold_read) (by omega)
      (by omega)
    refine bq74_iteCmp (P := d = n) (by cell_read) (by omega) (by omega) ?_ ?_
    · intro ne2
      mlast storeConstCell_spec (k := 0) (dst := 21)
      refine ⟨by rw [if_neg ne]; hold_read, fun h ↦ absurd h ne, by rw [if_neg ne2]; hold_read,
        fun h ↦ absurd h ne2, fun a fa la _ _ ↦ by cell_read, by pj_same, by pj_same, by pj_same, by omega⟩
    · intro eq2
      unfold bc74Fill
      mstep storeWordDeref_spec (src := 96) (ptrSlot := 15) (off := 0) (p := dB + u)
        (v := BitVec.ofNat w lv) (by cell_read) (by cell_read)
      mlast addConstCell_spec (dst := 4) (a := fc) (k := 1) (by cell_read)
      refine ⟨by rw [if_neg ne]; hold_read, fun h ↦ absurd h ne, by rw [if_pos eq2]; hold_read,
        fun _ ↦ by hold_read, fun a fa la _ h2 ↦ by have := h2 eq2; cell_read, by pj_same,
        by pj_same, by pj_same, by omega⟩
  · intro eq
    have nen : d ≠ n := by omega
    unfold bc74Red
    mstep bumpCell_spec (mult := 1) (dst := 18) (a := rb) (b := rc) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (src := 10) (ptrSlot := 18) (off := 0) (p := rb + rc)
      (v := BitVec.ofNat w u) (by cell_read) (by cell_read)
    mlast addConstCell_spec (dst := 91) (a := rc) (k := 1) (by cell_read)
    refine ⟨by rw [if_pos eq]; hold_read, fun _ ↦ by hold_read, by rw [if_neg nen]; hold_read,
      fun h ↦ absurd h nen, fun a fa la h1 _ ↦ by have := h1 eq; cell_read, by pj_same,
      by pj_same, by pj_same, by omega⟩

theorem bc74_ite_and {p q : Prop} [Decidable p] [Decidable q] (hp : p) (x : ℕ) :
    (x + if (p ∧ q) then 1 else 0) = (x + if q then 1 else 0) := by
  by_cases hq : q <;> simp [hp, hq]

theorem bc74_ite_and_neg {p q : Prop} [Decidable p] [Decidable q] (hp : ¬p) (x : ℕ) :
    (x + if (p ∧ q) then 1 else 0) = x := by
  simp [hp]

theorem bc74ScanBody_spec {w n sB dB rb a u mk d ii lv rc fc r : ℕ} {m : Mem w}
    (lowS : 128 ≤ sB) (sD : sB + n < dB) (hdr : dB + n < rb) (hu : u < n) (hrc : rc < n)
    (fits : rb + n < 2 ^ w) (aLow : 22 ≤ a) (aFit : a < 2 ^ w) (mkLe : mk ≤ 2) (dLe : d ≤ n)
    (iiLt : ii < n)
    (c5 : Holds m 5 (r + 1)) (c6 : Holds m 6 a) (ca : Holds m a u) (c40 : Holds m 40 n)
    (c41 : Holds m 41 sB) (c42 : Holds m 42 dB) (c46 : Holds m 46 ii) (c91 : Holds m 91 rc)
    (c92 : Holds m 92 rb) (c96 : Holds m 96 lv) (c4 : Holds m 4 fc)
    (mC : Holds m (sB + u) mk) (dC : Holds m (dB + u) d) :
    MemSpec bc74ScanBody m fun k m' ↦
      Holds m' 5 r ∧ Holds m' 6 (a + 1) ∧
      Holds m' 91 (rc + if (mk ≠ 2 ∧ d = ii) then 1 else 0) ∧
      ((mk ≠ 2 ∧ d = ii) → Holds m' (rb + rc) u) ∧
      Holds m' 4 (fc + if (mk ≠ 2 ∧ d = n) then 1 else 0) ∧
      ((mk ≠ 2 ∧ d = n) → Holds m' (dB + u) lv) ∧
      (∀ x, x < 2 ^ w → 128 ≤ x → ((mk ≠ 2 ∧ d = ii) → x ≠ rb + rc) →
        ((mk ≠ 2 ∧ d = n) → x ≠ dB + u) → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧
      Same 22 91 m m' ∧ Same 92 128 m m' ∧ k ≤ 120 := by
  unfold bc74ScanBody
  mstep derefWordCell_spec (p := a) (off := 0) (dst := 10) (v := BitVec.ofNat w u) c6
    (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 11) (a := sB) (b := u) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := sB + u) (off := 0) (dst := 12) (v := BitVec.ofNat w mk)
    (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 2) (dst := 13)
  mstep bq74EqCells_spec (dst := 14) (a := mk) (b := 2) (by hold_read) (by hold_read) (by omega)
    (by omega)
  refine MemSpec.bq74_with (fun m1 ↦ Same 22 91 m m1 ∧ Same 92 128 m m1 ∧
    Same 128 (2 ^ w) m m1 ∧ Holds m1 10 u ∧ Holds m1 5 (r + 1) ∧ Holds m1 6 a ∧ Holds m1 4 fc ∧
    Holds m1 91 rc) ⟨by pj_same, by pj_same, by pj_same, by hold_read, by hold_read, by hold_read,
      by hold_read, by hold_read⟩ ?_
  rintro ⟨s1, s2, s3, h10, h5, h6, h4, h91⟩
  refine MemSpec.bind (Q₁ := fun k m' ↦
      Holds m' 91 (rc + if (mk ≠ 2 ∧ d = ii) then 1 else 0) ∧
      ((mk ≠ 2 ∧ d = ii) → Holds m' (rb + rc) u) ∧
      Holds m' 4 (fc + if (mk ≠ 2 ∧ d = n) then 1 else 0) ∧
      ((mk ≠ 2 ∧ d = n) → Holds m' (dB + u) lv) ∧
      (∀ x, x < 2 ^ w → 128 ≤ x → ((mk ≠ 2 ∧ d = ii) → x ≠ rb + rc) →
        ((mk ≠ 2 ∧ d = n) → x ≠ dB + u) → m' (BitVec.ofNat w x) = m (BitVec.ofNat w x)) ∧
      Same 22 91 m m' ∧ Same 92 128 m m' ∧ Holds m' 5 (r + 1) ∧ Holds m' 6 a ∧ k ≤ 70) ?_ ?_
  · refine bq74_iteCmp (P := mk = 2) (by cell_read) (by omega) (by omega) ?_ ?_
    · intro live
      refine MemSpec.mono (bc74Live_spec (dB := dB) (rb := rb) (u := u) (d := d) (ii := ii)
        (lv := lv) (rc := rc) (fc := fc) (by omega) hdr hu hrc fits dLe iiLt h10
        (by hold_read) (by hold_read) (by hold_read) h91
        (by hold_read) (by hold_read) h4 (by hold_read)) ?_
      rintro k m' ⟨l91, lred, l4, lfill, lframe, ls1, ls2, ls3, lk⟩
      refine ⟨by rw [bc74_ite_and live]; exact l91, fun h ↦ lred h.2,
        by rw [bc74_ite_and live]; exact l4, fun h ↦ lfill h.2,
        fun x fx lx n1 n2 ↦ (lframe x fx lx (fun h ↦ n1 ⟨live, h⟩) (fun h ↦ n2 ⟨live, h⟩)).trans
          (s3.read fx lx fx), s1.trans ls1, s2.trans ls2, h5.of_same ls3 (by omega) (by omega) (by omega),
        h6.of_same ls3 (by omega) (by omega) (by omega), by omega⟩
    · intro del
      mlast storeConstCell_spec (k := 0) (dst := 21)
      refine ⟨by rw [bc74_ite_and_neg (not_not.mpr del)]; hold_read,
        fun h ↦ absurd del h.1, by rw [bc74_ite_and_neg (not_not.mpr del)]; hold_read,
        fun h ↦ absurd del h.1, fun x fx lx _ _ ↦ by cell_read [s3.read], by pj_same, by pj_same,
        by hold_read, by hold_read, by omega⟩
  · rintro k1 m6 ⟨q91, qred, q4, qfill, qframe, qs1, qs2, q5, q6, qk⟩
    mstep addConstCell_spec (dst := 6) (a := a) (k := 1) (by cell_read)
    mlast subConstCell_spec (dst := 5) (a := r + 1) (k := 1) (by cell_read)
    refine ⟨by hold_read [Nat.add_sub_cancel], by hold_read, by hold_read, fun h ↦ ?_, by hold_read,
      fun h ↦ ?_, fun x fx lx n1 n2 ↦ ?_, by pj_same, by pj_same, by omega⟩
    · have := qred h
      hold_read
    · have := qfill h
      hold_read
    · rw [← qframe x fx lx n1 n2]
      cell_read

theorem bc74_take_filter {α : Type*} (l : List α) (f : α → Bool) {d : ℕ} (hd : d < l.length) :
    (l.take (d + 1)).filter f = (l.take d).filter f ++ (if f l[d] then [l[d]] else []) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hd]
  simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil]

theorem bc74Scan_spec {w n sB dB rb vb ii lv : ℕ} {mask dist : Fin n → ℕ} {blue : List (Fin n)}
    {m : Mem w} (nodup : blue.Nodup) (lenLe : blue.length ≤ n)
    (lowS : 128 ≤ sB) (sD : sB + n < dB) (dV : dB + n ≤ vb) (vR : vb + blue.length ≤ rb)
    (fits : rb + n < 2 ^ w) (iiLt : ii < n)
    (marks : ∀ u : Fin n, Holds m (sB + u) (mask u)) (markLe : ∀ u, mask u ≤ 2)
    (dists : ∀ u : Fin n, Holds m (dB + u) (dist u)) (distLe : ∀ u, dist u ≤ n)
    (verts : ∀ k (h : k < blue.length), Holds m (vb + k) blue[k])
    (c4 : Holds m 4 0) (c5 : Holds m 5 blue.length) (c6 : Holds m 6 vb) (c40 : Holds m 40 n)
    (c41 : Holds m 41 sB) (c42 : Holds m 42 dB) (c46 : Holds m 46 ii) (c91 : Holds m 91 0)
    (c92 : Holds m 92 rb) (c96 : Holds m 96 lv) :
    MemSpec (whileCell 5 bc74ScanBody) m fun k m' ↦
      Holds m' 91 (blue.filter fun v ↦ decide (mask v ≠ 2 ∧ dist v = ii)).length ∧
      (∀ k (h : k < (blue.filter fun v ↦ decide (mask v ≠ 2 ∧ dist v = ii)).length),
        Holds m' (rb + k) (blue.filter fun v ↦ decide (mask v ≠ 2 ∧ dist v = ii))[k]) ∧
      Holds m' 4 (Finset.univ.filter fun v ↦ v ∈ blue ∧ (mask v ≠ 2 ∧ dist v = n)).card ∧
      (∀ v : Fin n, Holds m' (dB + v)
        (if v ∈ blue ∧ (mask v ≠ 2 ∧ dist v = n) then lv else dist v)) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (a < dB ∨ dB + n ≤ a) → (a < rb ∨ rb + n ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 22 91 m m' ∧ Same 92 128 m m' ∧ k ≤ 124 * blue.length + 3 := by
  set red : Fin n → Bool := fun v ↦ decide (mask v ≠ 2 ∧ dist v = ii) with hred
  refine MemSpec.mono (MemSpec.countdown_const (c := 120)
    (fun r m' ↦ r ≤ blue.length ∧ Holds m' 5 r ∧ Holds m' 6 (vb + (blue.length - r)) ∧
      Holds m' 91 ((blue.take (blue.length - r)).filter red).length ∧
      (∀ k (h : k < ((blue.take (blue.length - r)).filter red).length),
        Holds m' (rb + k) ((blue.take (blue.length - r)).filter red)[k]) ∧
      Holds m' 4 (Finset.univ.filter fun v ↦ v ∈ blue.take (blue.length - r) ∧
        (mask v ≠ 2 ∧ dist v = n)).card ∧
      (∀ v : Fin n, Holds m' (dB + v)
        (if v ∈ blue.take (blue.length - r) ∧ (mask v ≠ 2 ∧ dist v = n) then lv else dist v)) ∧
      (∀ a, a < 2 ^ w → 128 ≤ a → (a < dB ∨ dB + n ≤ a) → (a < rb ∨ rb + n ≤ a) →
        m' (BitVec.ofNat w a) = m (BitVec.ofNat w a)) ∧
      Same 22 91 m m' ∧ Same 92 128 m m')
    (by omega) ?_ ?_ (N := blue.length) ?_) ?_
  · rintro r m' ⟨hr, h5, -⟩
    exact ⟨by omega, h5⟩
  · rintro r m₁ ⟨hr, h5, h6, h91, hreds, h4, hdist, frame, s1, s2⟩
    generalize hd : blue.length - (r + 1) = d at h6 h91 hreds h4 hdist
    have hdT : d < blue.length := by omega
    have uLt := (blue[d]).isLt
    have uNot := bq74_not_mem_take nodup hdT
    have ts : blue.take (d + 1) = blue.take d ++ [blue[d]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hdT]
      rfl
    have flt := bc74_take_filter blue red hdT
    have rcLe : ((blue.take d).filter red).length ≤ d :=
      (List.length_filter_le _ _).trans (by rw [List.length_take]; omega)
    have rd : ∀ a x, a < 2 ^ w → 128 ≤ a → (a < dB ∨ dB + n ≤ a) → (a < rb ∨ rb + n ≤ a) →
        m (BitVec.ofNat w a) = x → m₁ (BitVec.ofNat w a) = x :=
      fun a x fa la wa wb h ↦ (frame a fa la wa wb).trans h
    have dU : Holds m₁ (dB + blue[d]) (dist blue[d]) := by
      have := hdist blue[d]
      rwa [if_neg (fun h ↦ uNot h.1)] at this
    refine MemSpec.mono (bc74ScanBody_spec (sB := sB) (dB := dB) (rb := rb) (a := vb + d)
      (u := blue[d]) (mk := mask blue[d]) (d := dist blue[d]) (ii := ii) (lv := lv)
      (rc := ((blue.take d).filter red).length) (r := r) lowS sD (by omega) uLt (by omega)
      fits (by omega) (by omega) (markLe _) (distLe _) iiLt h5 h6
      (rd _ _ (by omega) (by omega) (by omega) (by omega) (verts d hdT))
      (c40.of_same s1 (by omega) (by omega) (by omega)) (c41.of_same s1 (by omega) (by omega) (by omega))
      (c42.of_same s1 (by omega) (by omega) (by omega)) (c46.of_same s1 (by omega) (by omega) (by omega))
      h91 (c92.of_same s2 (by omega) (by omega) (by omega))
      (c96.of_same s2 (by omega) (by omega) (by omega)) h4
      (rd _ _ (by omega) (by omega) (by omega) (by omega) (marks _)) dU) ?_
    rintro k m₂ ⟨b5, b6, b91, bred, b4, bfill, bframe, bs1, bs2, bk⟩
    have Tr : blue.length - r = d + 1 := by omega
    have redE : red blue[d] = true ↔ (mask blue[d] ≠ 2 ∧ dist blue[d] = ii) := by
      rw [hred]; exact decide_eq_true_iff
    refine ⟨⟨by omega, b5, by rw [Tr, ← Nat.add_assoc]; exact b6, ?_, ?_, ?_, ?_, ?_,
      s1.trans bs1, s2.trans bs2⟩, bk⟩
    · rw [Tr, flt]
      by_cases hr : red blue[d] = true
      · rw [if_pos hr, List.length_append, List.length_singleton]
        rw [if_pos (redE.mp hr)] at b91
        exact b91
      · rw [if_neg hr, List.append_nil]
        rw [if_neg (fun h ↦ hr (redE.mpr h)), Nat.add_zero] at b91
        exact b91
    · intro k hk
      simp only [Tr, flt] at hk ⊢
      by_cases hr : red blue[d] = true
      · simp only [hr, if_true] at hk ⊢
        rw [List.length_append, List.length_singleton] at hk
        by_cases lt : k < ((blue.take d).filter red).length
        · rw [List.getElem_append_left lt]
          exact (bframe _ (by omega) (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)).trans
            (hreds k lt)
        · have e : k = ((blue.take d).filter red).length := by omega
          rw [List.getElem_concat_length e]
          subst e
          exact bred (redE.mp hr)
      · simp only [hr, Bool.false_eq_true, if_false, List.append_nil] at hk ⊢
        exact (bframe _ (by omega) (by omega) (fun h ↦ absurd (redE.mpr h) hr)
          (fun _ ↦ by omega)).trans (hreds k hk)
    · rw [Tr, bq74_card_step blue nodup hdT]
      exact b4
    · intro v
      rw [Tr, ts]
      by_cases hvu : v = blue[d]
      · subst hvu
        by_cases hq : mask blue[d] ≠ 2 ∧ dist blue[d] = n
        · rw [if_pos ⟨List.mem_append_right _ (List.mem_singleton_self _), hq⟩]
          exact bfill hq
        · rw [if_neg (fun h ↦ hq h.2)]
          exact (bframe _ (by omega) (by omega) (fun _ ↦ by omega) (fun h ↦ absurd h hq)).trans dU
      · have ne : (v : ℕ) ≠ (blue[d] : ℕ) := fun e ↦ hvu (Fin.ext e)
        have mm : v ∈ blue.take d ++ [blue[d]] ↔ v ∈ blue.take d := by
          rw [List.mem_append, List.mem_singleton]
          exact ⟨fun h ↦ h.resolve_right hvu, Or.inl⟩
        simp only [mm]
        have vl := v.isLt
        exact (bframe _ (by omega) (by omega) (fun _ ↦ by omega) (fun _ ↦ by omega)).trans
          (hdist v)
    · intro a fa la wa wb
      rw [bframe a fa la (fun _ ↦ by omega) (fun _ ↦ by omega)]
      exact frame a fa la wa wb
  · refine ⟨le_rfl, c5, by simpa using c6, by simpa using c91, fun k hk ↦ by simp at hk,
      by simpa using c4, fun v ↦ by simpa using dists v, fun a _ _ _ _ ↦ rfl, Same.refl _ _ _,
      Same.refl _ _ _⟩
  · rintro k m' ⟨⟨-, -, -, h91, hreds, h4, hdist, frame, s1, s2⟩, cost⟩
    rw [Nat.sub_zero, List.take_length] at h91 hreds h4 hdist
    exact ⟨h91, hreds, h4, hdist, frame, s1, s2, by omega⟩

@[expose] public def bc74Front : Stmt :=
  .seq bc74Base
  (.seq (derefWordCell 44 0 45)
  (.seq (copyWordCell 45 93)
  (.seq (derefWordCell 44 1 46)
  (.seq (addConstCell 96 46 1)
  (.seq (derefWordCell 43 9 92)
  (.seq (storeConstCell 0 91)
  (.seq (storeConstCell 0 4)
  (.seq (derefWordCell 43 2 47)
  (.seq (bumpCell 47 47 45 1)
  (.seq (derefWordCell 47 0 48)
  (.seq (derefWordCell 43 3 47)
  (.seq (bumpCell 47 47 45 1)
  (.seq (derefWordCell 47 0 5)
  (.seq (derefWordCell 43 4 47) (bumpCell 6 47 48 1)))))))))))))))

theorem bc74Front_spec {w n R4 sB dB P F c ii rb stB szB vtB cs csz : ℕ} {m : Mem w}
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (low : 256 ≤ R4) (PF : P + 11 ≤ F) (fit : F + 4 < 2 ^ w)
    (lowS : 128 ≤ stB) (lowZ : 128 ≤ szB) (stFit : stB + c < 2 ^ w) (szFit : szB + c < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (hc : Holds m F c) (hi : Holds m (F + 1) ii) (hrb : Holds m (P + 9) rb)
    (hst : Holds m (P + 2) stB) (hsz : Holds m (P + 3) szB) (hvt : Holds m (P + 4) vtB)
    (hcs : Holds m (stB + c) cs) (hcsz : Holds m (szB + c) csz) :
    MemSpec bc74Front m fun k m' ↦ Holds m' 4 0 ∧ Holds m' 5 csz ∧ Holds m' 6 (vtB + cs) ∧
      Holds m' 40 n ∧ Holds m' 41 sB ∧ Holds m' 42 dB ∧ Holds m' 46 ii ∧ Holds m' 91 0 ∧
      Holds m' 92 rb ∧ Holds m' 93 c ∧ Holds m' 96 (ii + 1) ∧ Same 128 (2 ^ w) m m' ∧
      k = 141 := by
  unfold bc74Front
  refine MemSpec.bind (bc74Base_spec (F := F) hs hd hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have rd : ∀ a v, 128 ≤ a → a < 2 ^ w → Holds m a v → Holds m1 a v :=
    fun a v la fa h ↦ h.of_same s128 fa la fa
  have hc1 := rd _ _ (by omega) (by omega) hc
  have hi1 := rd _ _ (by omega) (by omega) hi
  have hrb1 := rd _ _ (by omega) (by omega) hrb
  have hst1 := rd _ _ (by omega) (by omega) hst
  have hsz1 := rd _ _ (by omega) (by omega) hsz
  have hvt1 := rd _ _ (by omega) (by omega) hvt
  have hcs1 := rd _ _ (by omega) (by omega) hcs
  have hcsz1 := rd _ _ (by omega) (by omega) hcsz
  mstep derefWordCell_spec (p := F) (off := 0) (dst := 45) (v := BitVec.ofNat w c) b44
    (by cell_read)
  mstep copyWordCell_spec (src := 45) (dst := 93) (v := BitVec.ofNat w c) (by cell_read)
  mstep derefWordCell_spec (p := F) (off := 1) (dst := 46) (v := BitVec.ofNat w ii)
    (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 96) (a := ii) (k := 1) (by cell_read)
  mstep derefWordCell_spec (p := P) (off := 9) (dst := 92) (v := BitVec.ofNat w rb)
    (by cell_read) (by cell_read)
  mstep storeConstCell_spec (k := 0) (dst := 91)
  mstep storeConstCell_spec (k := 0) (dst := 4)
  mstep derefWordCell_spec (p := P) (off := 2) (dst := 47) (v := BitVec.ofNat w stB)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 47) (a := stB) (b := c) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := stB + c) (off := 0) (dst := 48) (v := BitVec.ofNat w cs)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P) (off := 3) (dst := 47) (v := BitVec.ofNat w szB)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (dst := 47) (a := szB) (b := c) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := szB + c) (off := 0) (dst := 5) (v := BitVec.ofNat w csz)
    (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := P) (off := 4) (dst := 47) (v := BitVec.ofNat w vtB)
    (by cell_read) (by cell_read)
  mlast bumpCell_spec (mult := 1) (dst := 6) (a := vtB) (b := cs) (by cell_read) (by cell_read)
  exact ⟨by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by hold_read,
    by hold_read, by hold_read, by hold_read, by hold_read, by hold_read, by pj_same, rfl⟩

section head
variable {n Δ : ℕ} {X : Bc74 n} {m0 : Mem (wordWidth 96 n)}

theorem bc74Head_inv (S : Bc74Start X Δ m0) :
    MemSpec (.seq bc74Front (.seq (whileCell 5 bc74ScanBody) bc74Mark)) m0 fun k m' ↦
      Bc74Inv X m0 [X.c] [X.c] m' ∧ k ≤ 124 * X.D.cellSize X.c + 274 := by
  obtain ⟨hS1, hS2, hS3, hS4, hSt, hLA, hSp, hFr, hLe, _, hCe, hSeed, hDi, hP, hIn, hB, lo, fit⟩ :=
    bc74_lay n
  obtain ⟨rl, cl, szl, csl⟩ := S.bounds
  have nbL := S.nbLow
  have nbH := S.nbHigh
  have hi := S.hi
  have cC := X.c.isLt
  obtain ⟨h2, h3, h4, -, -, h9, h10⟩ := bc74_header S.dict
  have h228 : Holds m0 228 (regionBase n .bfsWork) := S.dir.2.2.2.2 .bfsWork
  have hcs : Holds m0 (bfsPrivate74 n + bp74Start n + X.c) (X.D.cellStart X.c) := S.dict.start X.c
  have hcsz : Holds m0 (bfsPrivate74 n + bp74Size n + X.c) (X.D.cellSize X.c) := S.dict.size X.c
  refine MemSpec.bind (bc74Front_spec (R4 := regionBase n .bfsWork) (sB := bfsSeed74 n)
    (dB := bfsDist74 n) (P := bfsPrivate74 n) (F := bfsPrivate74 n + bp74Frame n) (c := X.c)
    (ii := X.i) (rb := bfsPrivate74 n + bp74Spare n) (stB := bfsPrivate74 n + bp74Start n)
    (szB := bfsPrivate74 n + bp74Size n) (vtB := bfsPrivate74 n + bp74Vert n)
    (cs := X.D.cellStart X.c) (csz := X.D.cellSize X.c) rfl (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) S.dir.1 h228 h10 S.fc S.fi
    h9 h2 h3 h4 hcs hcsz) ?_
  rintro k1 m1 ⟨a4, a5, a6, a40, a41, a42, a46, a91, a92, a93, a96, as, rfl⟩
  have rd1 : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n → Holds m0 a v → Holds m1 a v :=
    fun a v la fa h ↦ h.of_same as fa la fa
  have blen := bq74Blue_length X.D X.c
  refine MemSpec.bind (bc74Scan_spec (sB := bfsSeed74 n) (dB := bfsDist74 n)
    (rb := bfsPrivate74 n + bp74Spare n) (vb := bfsPrivate74 n + bp74Vert n + X.D.cellStart X.c)
    (ii := X.i) (lv := X.i + 1) (mask := X.mask) (dist := X.dist) (blue := bq74Blue X.D X.c)
    (bq74Blue_nodup X.D X.c) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hi (fun u ↦ rd1 _ _ (by omega) (by have := u.isLt; omega) (S.marks u)) S.markLe
    (fun u ↦ rd1 _ _ (by omega) (by have := u.isLt; omega) (S.dists u)) S.distLe
    (fun k h ↦ ?_) a4 (by rw [blen]; exact a5) a6 a40 a41 a42 a46 a91 a92 a96) ?_
  · have hk := bq74Blue_length X.D X.c
    have := S.dict.vert ⟨X.D.cellStart X.c + k, by omega⟩
    rw [show bfsPrivate74 n + bp74Vert n + ((⟨X.D.cellStart X.c + k, by omega⟩ : Fin n) : ℕ) =
      bfsPrivate74 n + bp74Vert n + X.D.cellStart X.c + k by simp only; omega] at this
    rw [bq74Blue_getElem X.D X.c k h]
    exact rd1 _ _ (by omega) (by omega) this
  rintro k2 m2 ⟨s91, sreds, s4, sdist, sframe, ss1, ss2, sk⟩
  have keep : ∀ lo hi, 128 ≤ lo → (hi ≤ bfsDist74 n ∨ bfsDist74 n + n ≤ lo) →
      (hi ≤ bfsPrivate74 n + bp74Spare n ∨ bfsPrivate74 n + bp74Spare n + n ≤ lo) →
      Same lo hi m0 m2 := fun lo hi l w1 w2 a fa la ua ↦
    (sframe a fa (by omega) (by omega) (by omega)).trans (as.read fa (by omega) fa)
  have tr : ∀ a v, 128 ≤ a → a < 2 ^ wordWidth 96 n → (a < bfsDist74 n ∨ bfsDist74 n + n ≤ a) →
      (a < bfsPrivate74 n + bp74Spare n ∨ bfsPrivate74 n + bp74Spare n + n ≤ a) →
      Holds m0 a v → Holds m2 a v := fun a v la fa w1 w2 h ↦
    (sframe a fa la w1 w2).trans ((as.read fa la fa).trans h)
  have exNil : X.ex [] = [] := rfl
  have lenLe0 := Bc74.list_length_le (T := []) List.nodup_nil S.listNodup S.stamped S.valid
  rw [exNil, List.append_nil] at lenLe0
  have I0 : Bc74Inv X m0 [X.c] [] m2 := by
    refine ⟨fun v ↦ ?_, fun k h ↦ sreds k h, s91, a92.of_same ss2 (by omega) (by omega) (by omega),
      a96.of_same ss2 (by omega) (by omega) (by omega), ?_, ?_, fun t ↦ ?_, ?_, ⟨keep _ _ le_rfl
        (Or.inl le_rfl) (Or.inl (by omega)), keep _ _ (by omega) (Or.inr le_rfl) (Or.inl (by omega)),
        keep _ _ (by omega) (Or.inr (by omega)) (Or.inl (by omega)),
        keep _ _ (by omega) (Or.inr (by omega)) (Or.inl le_rfl),
        keep _ _ (by omega) (Or.inr (by omega)) (Or.inr le_rfl),
        keep _ _ (by omega) (Or.inr (by omega)) (Or.inr (by omega)),
        keep _ _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))⟩⟩
    · have e : (if v ∈ bq74Blue X.D X.c ∧ (X.mask v ≠ 2 ∧ X.dist v = n) then X.i + 1 else X.dist v)
          = X.dK [X.c] v := by
        by_cases hv : X.D.cellOf v = X.c
        · rw [Bc74.dK_of_mem (by rw [hv]; exact List.mem_singleton_self _)]
          have := cellNew74_same (point := X.point) (mask := X.mask) (dist := X.dist) (i := X.i) hv
          have hb := (bq74Blue_mem S.valid X.c v).mpr hv
          by_cases hq : X.mask v ≠ 2 ∧ X.dist v = n
          · rw [if_pos ⟨hb, hq⟩, if_pos (show X.new v from this.mpr hq)]
          · rw [if_neg (fun h ↦ hq h.2), if_neg (show ¬X.new v from fun h ↦ hq (this.mp h))]
        · rw [Bc74.dK_of_not_mem (by rw [List.mem_singleton]; exact hv),
            if_neg (fun h ↦ hv ((bq74Blue_mem S.valid X.c v).mp h.1))]
      rw [← e]
      exact sdist v
    · rw [exNil, List.append_nil]
      exact tr _ _ (by omega) (by omega) (by omega) (by omega) S.flen
    · intro k h
      simp only [exNil, List.append_nil] at h ⊢
      exact tr _ _ (by omega) (by omega) (by omega) (by omega) (S.list k h)
    · have : X.stK [] t = X.stamp t := Bc74.stK_of_not_mem (List.not_mem_nil)
      rw [this]
      have := t.isLt
      exact tr _ _ (by omega) (by omega) (by omega) (by omega) (S.stamps t)
    · rw [exNil, List.append_nil]
      exact lenLe0
  have cardLe : (Finset.univ.filter fun v ↦ v ∈ bq74Blue X.D X.c ∧
      (X.mask v ≠ 2 ∧ X.dist v = n)).card ≤ n :=
    (Finset.card_le_univ _).trans (by simp)
  have hk : (Finset.univ.filter fun v ↦ v ∈ bq74Blue X.D X.c ∧
      (X.mask v ≠ 2 ∧ X.dist v = n)).card ≠ 0 ↔ ∃ v, X.D.cellOf v = X.c ∧ X.new v := by
    rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
    constructor
    · rintro ⟨v, hv⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bq74Blue_mem S.valid] at hv
      exact ⟨v, hv.1, (cellNew74_same hv.1).mpr hv.2⟩
    · rintro ⟨v, hv, hn⟩
      refine ⟨v, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bq74Blue_mem S.valid]
      exact ⟨hv, (cellNew74_same hv).mp hn⟩
  refine MemSpec.mono (bc74Mark_inv (T := []) (t := X.c) S I0 (List.nodup_singleton _) s4 cardLe hk
    (a93.of_same ss2 (by omega) (by omega) (by omega))) ?_
  rintro k3 m3 ⟨I1, k3le⟩
  exact ⟨I1, by rw [blen] at sk; omega⟩

end head

@[expose] public def bc74OffPre (o : ℕ) : Stmt :=
  .seq bc74Base
  (.seq (derefWordCell 44 0 45)
  (.seq (derefWordCell 43 5 47)
  (.seq (bumpCell 47 47 45 25) (derefWordCell 47 o 48))))

@[expose] public def bc74OffHit (o : ℕ) : Stmt :=
  .seq (subConstCell 93 48 1)
  (.seq (proj74RealConst 94 (((2 : ℤ) - ((o / 5 : ℕ) : ℤ) : ℤ) : ℚ))
  (.seq (proj74RealConst 95 (((2 : ℤ) - ((o % 5 : ℕ) : ℤ) : ℤ) : ℚ))
  (.seq bfsBatch74 bc74Mark)))

@[expose] public def bc74Off (o : ℕ) : Stmt :=
  .seq (bc74OffPre o) (iteCell 48 (storeConstCell 0 21) (bc74OffHit o))

@[expose] public def bc74Loop : List ℕ → Stmt
  | [] => storeConstCell 0 21
  | o :: os => .seq (bc74Off o) (bc74Loop os)

theorem bc74OffPre_spec {w n R4 sB dB P F c nbB o v : ℕ} {m : Mem w}
    (hs : R4 + 16 = sB) (hd : sB + n + 1 = dB) (hp : dB + n + 1 = P)
    (low : 256 ≤ R4) (PF : P + 11 ≤ F) (fit : F + 4 < 2 ^ w) (nbLow : 128 ≤ nbB)
    (nfit : nbB + 25 * c + o < 2 ^ w)
    (h193 : Holds m 193 n) (h228 : Holds m 228 R4) (hF : Holds m (P + 10) F)
    (hc : Holds m F c) (hn : Holds m (P + 5) nbB) (hv : Holds m (nbB + 25 * c + o) v) :
    MemSpec (bc74OffPre o) m fun k m' ↦ Holds m' 48 v ∧ Same 91 97 m m' ∧
      Same 128 (2 ^ w) m m' ∧ k = 98 := by
  unfold bc74OffPre
  refine MemSpec.bind (bc74Base_spec (F := F) hs hd hp (by omega) low h193 h228 hF) ?_
  rintro k1 m1 ⟨b40, b41, b42, b43, b44, bk, rfl⟩
  have s128 : Same 128 (2 ^ w) m m1 := bk.same (by omega) (Or.inr (by omega))
  have s91 : Same 91 97 m m1 := bk.same (by omega) (Or.inr (by omega))
  have hc1 := hc.of_same s128 (by omega) (by omega) (by omega)
  have hn1 := hn.of_same s128 (by omega) (by omega) (by omega)
  have hv1 := hv.of_same s128 (by omega) (by omega) (by omega)
  mstep derefWordCell_spec (p := F) (off := 0) (dst := 45) (v := BitVec.ofNat w c) b44
    (by cell_read)
  mstep derefWordCell_spec (p := P) (off := 5) (dst := 47) (v := BitVec.ofNat w nbB)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 25) (dst := 47) (a := nbB) (b := c) (by cell_read) (by cell_read)
  mlast derefWordCell_spec (p := nbB + 25 * c) (off := o) (dst := 48) (v := BitVec.ofNat w v)
    (by cell_read) (by cell_read)
  exact ⟨by hold_read, by pj_same, by pj_same, rfl⟩

section offsets

theorem bc74_card_iff {α : Type*} [Fintype α] {P Q : α → Prop} {inst : DecidablePred P}
    (h : ∀ v, P v ↔ Q v) : (@Finset.filter α P inst Finset.univ).card ≠ 0 ↔ ∃ v, Q v := by
  rw [Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (h v).mp (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, (h v).mpr hv⟩⟩

theorem bc74_card_le {n : ℕ} (s : Finset (Fin n)) : s.card ≤ n :=
  (Finset.card_le_univ _).trans (by simp)

variable {n Δ : ℕ} {X : Bc74 n} {m0 : Mem (wordWidth 96 n)}

theorem bc74_cellSize_eq (valid : X.D.Valid X.point) {t : Fin X.D.C} {o : ℕ}
    (cellT : X.D.cellAt t = gridOffsetCell (X.D.cellAt X.c) o) :
    X.D.cellSize t = (Finset.univ.filter fun v ↦
      halfUnitCell (X.point v) = gridOffsetCell (X.D.cellAt X.c) o).card := by
  unfold CellDict74.cellSize
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← cellT, ← valid.cellAt_cellOf v]
  exact ⟨fun h ↦ by rw [h], fun h ↦ valid.cellAt_inj h⟩

theorem bc74Off_inv (S : Bc74Start X Δ m0) {T : List (Fin X.D.C)} {o : ℕ} {m : Mem (wordWidth 96 n)}
    (ho : o ∈ cl74Offs) (I : Bc74Inv X m0 T T m) (Tnd : (T ++ tgt74 X.D X.c o).Nodup) :
    MemSpec (bc74Off o) m fun k m' ↦
      Bc74Inv X m0 (T ++ tgt74 X.D X.c o) (T ++ tgt74 X.D X.c o) m' ∧
      k ≤ 250 + bfsBatchCost74 400 150 X.reds.length (Finset.univ.filter fun v ↦
        halfUnitCell (X.point v) = gridOffsetCell (X.D.cellAt X.c) o).card X.reds.length := by
  obtain ⟨o25, o12⟩ := cl74Offs_mem.mp ho
  obtain ⟨dir, -, dict, -, fc, -, -⟩ := S.env I.frames
  obtain ⟨-, -, -, h5, -, -, h10⟩ := bc74_header dict
  obtain ⟨hS1, hS2, hS3, hS4, hSt, hLA, hSp, hFr, hLe, _, hCe, hSeed, hDi, hP, hIn, hB, lo, fit⟩ :=
    bc74_lay n
  obtain ⟨rl, cl, szl, csl⟩ := S.bounds
  have nbL := S.nbLow
  have nbH := S.nbHigh
  have hi := S.hi
  have cC := X.c.isLt
  have h228 : Holds m 228 (regionBase n .bfsWork) := dir.2.2.2.2 .bfsWork
  have hnb : Holds m (bfsPrivate74 n + bp74Nbr n + 25 * X.c + o) (X.D.nbr X.c o) :=
    dict.nbr X.c ⟨o, o25⟩
  have nbrLe := X.D.nbr_le X.c o
  unfold bc74Off
  refine MemSpec.bind (bc74OffPre_spec (R4 := regionBase n .bfsWork) (sB := bfsSeed74 n)
    (dB := bfsDist74 n) (P := bfsPrivate74 n) (F := bfsPrivate74 n + bp74Frame n)
    (nbB := bfsPrivate74 n + bp74Nbr n) rfl (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) dir.1 h228 h10 fc h5 hnb) ?_
  rintro k1 m1 ⟨p48, ps91, ps128, rfl⟩
  have I1 : Bc74Inv X m0 T T m1 :=
    I.of_low S (ps91.mono le_rfl (by omega)) (ps91.mono (by omega) le_rfl) ps128
  by_cases h0 : X.D.nbr X.c o = 0
  · rw [tgt74_eq_nil h0, List.append_nil]
    rw [h0] at p48
    refine MemSpec.iteCell_zero p48 ?_ (by omega)
    mlast storeConstCell_spec (k := 0) (dst := 21)
    exact ⟨I1.of_low S (by pj_same) (by pj_same) (by pj_same), by omega⟩
  obtain ⟨t, ht, htgt⟩ := tgt74_eq_of_ne h0
  have cellT : X.D.cellAt t = gridOffsetCell (X.D.cellAt X.c) o :=
    (tgt74_mem S.valid).mp (by rw [htgt]; exact List.mem_singleton_self t)
  rw [htgt] at Tnd ⊢
  have tT : t ∉ T := fun h ↦ (List.nodup_append.mp Tnd).2.2 t h t (List.mem_singleton_self t) rfl
  have tc : t ≠ X.c := fun e ↦ gridOffsetCell_ne_self o12 (by rw [← cellT, e])
  have tC := t.isLt
  refine MemSpec.iteCell_nonzero p48 (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
  unfold bc74OffHit
  mstep subConstCell_spec (dst := 93) (a := X.D.nbr X.c o) (k := 1) (by cell_read)
  mstep proj74RealConst_spec (dst := 94) (q := (((2 : ℤ) - ((o / 5 : ℕ) : ℤ) : ℤ) : ℚ))
  mstep proj74RealConst_spec (dst := 95) (q := (((2 : ℤ) - ((o % 5 : ℕ) : ℤ) : ℤ) : ℚ))
  refine MemSpec.bq74_with (fun m2 ↦ Bc74Inv X m0 T T m2)
    (I1.of_low S (by pj_same) (by pj_same) (by pj_same)) ?_
  intro I2
  obtain ⟨dir2, input2, dict2, marks2, -, -, -⟩ := S.env I2.frames
  have tE : X.D.nbr X.c o - 1 = t := by omega
  refine MemSpec.bind (bfsBatch74_spec (Δ := Δ) (rb := bfsPrivate74 n + bp74Spare n)
    (lv := X.i + 1) (point := X.point) (D := X.D) (t := t) (i := 2 - ((o / 5 : ℕ) : ℤ))
    (j := 2 - ((o % 5 : ℕ) : ℤ)) (mask := X.mask) (dist := X.dK T) (reds := X.reds)
    (by omega) S.valid dict2 dir2 input2 marks2 S.markLe I2.dists
    (Bc74.dK_le T S.hi S.distLe) rl I2.reds (by omega) (by omega) ?_ ?_ I2.c91 I2.c92
    (by hold_read [tE]) (by cell_read [Rat.cast_intCast]) (by cell_read [Rat.cast_intCast])
    I2.c96) ?_
  · intro r hr
    obtain ⟨hrc, -, -⟩ := (mem_cellReds74 S.valid).mp hr
    rw [← S.valid.cellAt_cellOf r, hrc, cellT]
    unfold gridOffsetCell
    exact Prod.ext (by simp only; ring) (by simp only; ring)
  · intro r hr
    exact ((mem_cellReds74 S.valid).mp hr).2.1
  rintro k2 m3 ⟨bhit, bmiss, b4, bs91, bs128, bsdn, bstop, bcost⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := I2.frames
  have lenLe := I2.lenLe
  have lL : X.L.length ≤ (X.L ++ X.ex T).length := by simp
  have I3 : Bc74Inv X m0 (T ++ [t]) T m3 := by
    refine ⟨fun v ↦ ?_, fun k h ↦ (I2.reds k h).of_same bsdn (by omega) (by omega) (by omega),
      I2.c91.of_same bs91 (by omega) le_rfl (by omega),
      I2.c92.of_same bs91 (by omega) (by omega) (by omega),
      I2.c96.of_same bs91 (by omega) (by omega) (by omega),
      I2.len.of_same bsdn (by omega) (by omega) (by omega),
      fun k h ↦ (I2.list k h).of_same bsdn (by omega) (by omega) (by omega),
      fun t' ↦ (I2.stamps t').of_same bsdn (by have := t'.isLt; omega) (by omega)
        (by have := t'.isLt; omega), lenLe,
      ⟨f1.trans bs128, f2.trans (bsdn.mono le_rfl (by omega)),
        f3.trans (bsdn.mono (by omega) (by omega)), f4.trans (bsdn.mono (by omega) (by omega)),
        f5.trans (bsdn.mono (by omega) (by omega)), f6.trans (bsdn.mono (by omega) le_rfl),
        f7.trans (bstop.mono (by omega) le_rfl)⟩⟩
    rw [← Bc74.dK_step S.valid tT tc v]
    by_cases hc : X.D.cellOf v = t ∧ X.dK T v = n ∧ ∃ r ∈ X.reds, X.adj r v
    · rw [if_pos hc]
      exact bhit v hc.1 hc.2.1 hc.2.2
    · rw [if_neg hc]
      exact bmiss v hc
  refine MemSpec.mono (bc74Mark_inv S I3 Tnd b4 (bc74_card_le _)
    (bc74_card_iff fun v ↦ Bc74.hit_iff S.valid tT tc v)
    (by hold_read [bs91.read, tE])) ?_
  rintro k3 m4 ⟨I4, k3le⟩
  refine ⟨I4, ?_⟩
  rw [← bc74_cellSize_eq S.valid cellT]
  omega

theorem bc74Loop_inv (S : Bc74Start X Δ m0) : ∀ (os : List ℕ) (T : List (Fin X.D.C))
    (m : Mem (wordWidth 96 n)), (∀ o ∈ os, o ∈ cl74Offs) → Bc74Inv X m0 T T m →
    (T ++ os.flatMap (tgt74 X.D X.c)).Nodup →
    MemSpec (bc74Loop os) m fun k m' ↦
      Bc74Inv X m0 (T ++ os.flatMap (tgt74 X.D X.c)) (T ++ os.flatMap (tgt74 X.D X.c)) m' ∧
      k ≤ (os.map fun o ↦ 250 + bfsBatchCost74 400 150 X.reds.length (Finset.univ.filter fun v ↦
        halfUnitCell (X.point v) = gridOffsetCell (X.D.cellAt X.c) o).card X.reds.length).sum + 3
  | [], T, m, _, I, _ => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hP, -, hB, lo, fit⟩ := bc74_lay n
    simp only [bc74Loop, List.flatMap_nil, List.append_nil, List.map_nil, List.sum_nil]
    mlast storeConstCell_spec (k := 0) (dst := 21)
    exact ⟨I.of_low S (by pj_same) (by pj_same) (by pj_same), by omega⟩
  | o :: os, T, m, hos, I, nd => by
    simp only [bc74Loop]
    have e : T ++ (o :: os).flatMap (tgt74 X.D X.c) =
        (T ++ tgt74 X.D X.c o) ++ os.flatMap (tgt74 X.D X.c) := by
      rw [List.flatMap_cons, List.append_assoc]
    rw [e] at nd ⊢
    refine MemSpec.bind (bc74Off_inv S (hos o List.mem_cons_self) I
      (nd.sublist (List.sublist_append_left _ _))) ?_
    rintro k1 m1 ⟨I1, c1⟩
    refine MemSpec.mono (bc74Loop_inv S os (T ++ tgt74 X.D X.c o) m1
      (fun o' h ↦ hos o' (List.mem_cons_of_mem _ h)) I1 nd) ?_
    rintro k2 m2 ⟨I2, c2⟩
    refine ⟨I2, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

end offsets

@[expose] public def bfsCell74 : Stmt :=
  .seq (.seq bc74Front (.seq (whileCell 5 bc74ScanBody) bc74Mark)) (bc74Loop cl74Offs)

theorem bc74_cost_sum (b : ℕ → ℕ) :
    (cl74Offs.map fun o ↦ 250 + b o).sum = 6000 + (cl74Offs.map b).sum := by
  simp only [cl74Offs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem bc74_batch_sum {n : ℕ} (point : Fin n → ℝ × ℝ) (x : ℤ × ℤ) (i M : ℕ) :
    (cl74Offs.map fun o ↦ bfsBatchCost74 400 150 M (Finset.univ.filter fun v ↦
      halfUnitCell (point v) = gridOffsetCell x o).card M).sum =
    ((cellOffs74.map fun d ↦ ((x, i), d)).map fun b ↦ bfsBatchCost74 400 150 M
      (Finset.univ.filter fun v ↦ halfUnitCell (point v) = b.1.1 + b.2).card M).sum := by
  unfold cellOffs74
  rw [List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro o _
  simp only [Function.comp, gridOffsetCell_eq_add]

open Classical in

public theorem bfsCell74_spec {n Δ nb i : ℕ} {point : Fin n → ℝ × ℝ} {D : CellDict74 n}
    {c : Fin D.C} {mask dist : Fin n → ℕ} {stamp : Fin D.C → ℕ} {L : List (Fin D.C)}
    {m : Mem (wordWidth 96 n)}
    (valid : D.Valid point) (dict : BfsDictAt m D) (dir : Dir74 m n Δ)
    (input : InputAt m (regionBase n .input) point)
    (marks : ∀ v : Fin n, Holds m (bfsSeed74 n + v) (mask v)) (markLe : ∀ v, mask v ≤ 2)
    (dists : ∀ v : Fin n, Holds m (bfsDist74 n + v) (dist v)) (distLe : ∀ v, dist v ≤ n)
    (hi : i < n)
    (stamps : ∀ t : Fin D.C, Holds m (bfsPrivate74 n + bp74Stamp n + t) (stamp t))
    (stampLe : ∀ t, stamp t ≤ n)
    (nbLow : bfsPrivate74 n + bp74ListA n ≤ nb)
    (nbHigh : nb + (n + 1) ≤ bfsPrivate74 n + bp74Spare n)
    (listNodup : L.Nodup) (stamped : ∀ t ∈ L, stamp t = i + 1)
    (list : ∀ k (h : k < L.length), Holds m (nb + k) L[k])
    (fc : Holds m (bfsPrivate74 n + bp74Frame n) c)
    (fi : Holds m (bfsPrivate74 n + bp74Frame n + 1) i)
    (fnb : Holds m (bfsPrivate74 n + bp74Frame n + 2) nb)
    (flen : Holds m (bfsPrivate74 n + bp74Frame n + 3) L.length) :
    MemSpec bfsCell74 m fun k m' ↦
      (∀ v : Fin n, Holds m' (bfsDist74 n + v)
        (if cellNew74 point D mask dist c i v then i + 1 else dist v)) ∧
      Holds m' (bfsPrivate74 n + bp74Frame n + 3)
        (L ++ cellExtra74 point D mask dist stamp c i).length ∧
      (∀ k (h : k < (L ++ cellExtra74 point D mask dist stamp c i).length),
        Holds m' (nb + k) (L ++ cellExtra74 point D mask dist stamp c i)[k]) ∧
      (∀ t : Fin D.C, Holds m' (bfsPrivate74 n + bp74Stamp n + t)
        (if t ∈ cellExtra74 point D mask dist stamp c i then i + 1 else stamp t)) ∧
      Same 128 (bfsDist74 n) m m' ∧
      Same (bfsDist74 n + n) (bfsPrivate74 n + bp74Stamp n) m m' ∧
      Same (bfsPrivate74 n + bp74Stamp n + D.C) (nb + L.length) m m' ∧
      Same (nb + (L ++ cellExtra74 point D mask dist stamp c i).length)
        (bfsPrivate74 n + bp74Spare n) m m' ∧
      Same (bfsPrivate74 n + bp74Spare n + n) (bfsPrivate74 n + bp74Frame n + 3) m m' ∧
      Same (bfsPrivate74 n + bp74Frame n + 4) (bfsPrivate74 n + bp74Lens n) m m' ∧
      Same (bfsPrivate74 n + bp74Cells n) (2 ^ wordWidth 96 n) m m' ∧
      k ≤ bfsPairCost74 8000 400 150 (D.cellSize c) (cellReds74 D mask dist c i).length
        (cellOffs74.map fun d ↦ ((D.cellAt c, i), d))
        (fun b ↦ (Finset.univ.filter fun v ↦ halfUnitCell (point v) = b.1.1 + b.2).card)
        (fun _ ↦ (cellReds74 D mask dist c i).length) := by
  let X : Bc74 n := ⟨point, D, mask, dist, stamp, c, i, nb, L⟩
  have S : Bc74Start X Δ m := ⟨valid, dict, dir, input, marks, markLe, dists, distLe, hi, stamps,
    stampLe, nbLow, nbHigh, listNodup, stamped, list, fc, fi, fnb, flen⟩
  unfold bfsCell74
  refine MemSpec.bind (bc74Head_inv S) ?_
  rintro k1 m1 ⟨I1, c1⟩
  have nd : ([X.c] ++ cl74Offs.flatMap (tgt74 X.D X.c)).Nodup := cellTouched74_nodup valid c
  refine MemSpec.mono (bc74Loop_inv S cl74Offs [X.c] m1 (fun o h ↦ h) I1 nd) ?_
  rintro k2 m2 ⟨I2, c2⟩
  have hT : [X.c] ++ cl74Offs.flatMap (tgt74 X.D X.c) = cellTouched74 D c := rfl
  rw [hT] at I2
  obtain ⟨d, -, -, -, -, len, lst, st, -, ⟨f1, f2, f3, f4, f5, f6, f7⟩⟩ := I2
  refine ⟨fun v ↦ ?_, len, lst, st, f1, f2, f3, f4, f5, f6, f7, ?_⟩
  · have e : X.dK (cellTouched74 D c) v =
        if cellNew74 point D mask dist c i v then i + 1 else dist v := by
      by_cases hn : cellNew74 point D mask dist c i v
      · rw [Bc74.dK_of_mem (cellNew74_mem_touched valid hn), if_pos (show X.new v from hn),
          if_pos hn]
      · rw [if_neg hn]
        by_cases hm : X.D.cellOf v ∈ cellTouched74 D c
        · rw [Bc74.dK_of_mem hm, if_neg (show ¬X.new v from hn)]
        · rw [Bc74.dK_of_not_mem hm]
    rw [← e]
    exact d v
  · show k1 + k2 ≤ bfsPairCost74 8000 400 150 (X.D.cellSize X.c) X.reds.length
      (cellOffs74.map fun d ↦ ((X.D.cellAt X.c, X.i), d))
      (fun b ↦ (Finset.univ.filter fun v ↦ halfUnitCell (X.point v) = b.1.1 + b.2).card)
      (fun _ ↦ X.reds.length)
    have s1 := bc74_cost_sum (fun o ↦ bfsBatchCost74 400 150 X.reds.length
      (Finset.univ.filter fun v ↦ halfUnitCell (X.point v) = gridOffsetCell (X.D.cellAt X.c) o).card
      X.reds.length)
    have s2 := bc74_batch_sum X.point (X.D.cellAt X.c) X.i X.reds.length
    simp only [bfsPairCost74]
    omega

#print axioms cl74Offs_mem
#print axioms cl74Offs_nodup
#print axioms cellOffs74_nodup
#print axioms cellOffs74_near
#print axioms gridOffsetCell_eq_add
#print axioms gridOffsetCell_offset_inj
#print axioms gridOffsetCell_ne_self
#print axioms nbr_cellAt
#print axioms tgt74_mem
#print axioms tgt74_eq_of_ne
#print axioms tgt74_eq_nil
#print axioms cellTouched74_nodup
#print axioms mem_cellReds74
#print axioms cellReds74_nodup
#print axioms cellReds74_length_le
#print axioms cellReds74_length
#print axioms cellNew74_same
#print axioms cellNew74_other
#print axioms cellNew74_mem_touched
#print axioms cellExtra74_nodup
#print axioms mem_cellExtra74
#print axioms cellExtra74_append_nodup
#print axioms cellNew74_iff_gridOffset
#print axioms bc74_lay
#print axioms Bc74.dK_step
#print axioms Bc74.hit_iff
#print axioms Bc74Start.env
#print axioms Bc74Inv.of_low
#print axioms bc74Base_spec
#print axioms bc74Mark_spec
#print axioms bc74_header
#print axioms bc74Mark_inv
#print axioms bc74Live_spec
#print axioms bc74ScanBody_spec
#print axioms bc74Scan_spec
#print axioms bc74Front_spec
#print axioms bc74Head_inv
#print axioms bc74OffPre_spec
#print axioms bc74Off_inv
#print axioms bc74Loop_inv
#print axioms bc74_cost_sum
#print axioms bc74_batch_sum
#print axioms bfsCell74_spec

end BaselineAudit
