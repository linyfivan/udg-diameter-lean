module

public import Static74Audit
public import Cache74OwnAudit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace BaselineAudit
open UDG.Ram

@[expose] public def maskedGraph {V : Type*} (G : SimpleGraph V) (mask : V → ℕ) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∧ mask u ≠ 2 ∧ mask v ≠ 2
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by
    constructor
    intro u h
    exact h.1.ne rfl

@[expose] public def maskSeeds {V : Type*} (mask : V → ℕ) : Set V := {v | mask v = 1}

public theorem maskedGraph_adj {V : Type*} {G : SimpleGraph V} {mask : V → ℕ} {u v : V} :
    (maskedGraph G mask).Adj u v ↔ G.Adj u v ∧ mask u ≠ 2 ∧ mask v ≠ 2 :=
  Iff.rfl

public theorem maskedGraph_le {V : Type*} (G : SimpleGraph V) (mask : V → ℕ) :
    maskedGraph G mask ≤ G :=
  fun _ _ h ↦ h.1

public theorem maskedGraph_eq_of_ne_two {V : Type*} (G : SimpleGraph V) {mask : V → ℕ}
    (h : ∀ v, mask v ≠ 2) : maskedGraph G mask = G := by
  ext u v
  exact ⟨fun a ↦ a.1, fun a ↦ ⟨a, h u, h v⟩⟩

public theorem maskedGraph_not_adj_of_deleted {V : Type*} (G : SimpleGraph V) {mask : V → ℕ}
    {u : V} (hu : mask u = 2) (v : V) : ¬ (maskedGraph G mask).Adj u v :=
  fun h ↦ h.2.1 hu

public theorem maskSeeds_indicator {V : Type*} (seeds : Finset V) [DecidableEq V] :
    maskSeeds (fun v ↦ if v ∈ seeds then 1 else 0) = (seeds : Set V) := by
  ext v
  by_cases h : v ∈ seeds <;> simp [maskSeeds, h]

public theorem seedDist_maskedGraph_deleted {n : ℕ} (G : SimpleGraph (Fin n)) {mask : Fin n → ℕ}
    (k : ℕ) {v : Fin n} (hv : mask v = 2) :
    seedDist (maskedGraph G mask) (maskSeeds mask) k v = n := by
  unfold seedDist
  split_ifs with h
  · exfalso
    obtain ⟨i, -, ⟨s, hs, reach⟩, -⟩ := h
    have hs' : mask s = 1 := hs
    have ne : (maskedGraph G mask).edist s v ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top i) reach
    obtain ⟨p⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp ne).symm
    cases p with
    | nil => omega
    | cons hadj _ => exact hadj.2.1 hv
  · rfl

public structure CellDict74 (n : ℕ) where
  C : ℕ
  cellOf : Fin n → Fin C
  cellAt : Fin C → ℤ × ℤ

  vert : Fin n ≃ Fin n

namespace CellDict74

variable {n : ℕ} (D : CellDict74 n)

@[expose] public def cellStart (c : Fin D.C) : ℕ :=
  (Finset.univ.filter fun v ↦ D.cellOf v < c).card

@[expose] public def cellSize (c : Fin D.C) : ℕ :=
  (Finset.univ.filter fun v ↦ D.cellOf v = c).card

@[expose] public noncomputable def nbr (c : Fin D.C) (o : ℕ) : ℕ :=
  open Classical in
  if h : ∃ c' : Fin D.C, D.cellAt c' = gridOffsetCell (D.cellAt c) o
  then ((Classical.choose h : Fin D.C) : ℕ) + 1 else 0

public structure Valid (point : Fin n → ℝ × ℝ) : Prop where
  cellAt_cellOf : ∀ v, D.cellAt (D.cellOf v) = halfUnitCell (point v)
  cellAt_inj : Function.Injective D.cellAt
  cellOf_surj : Function.Surjective D.cellOf
  vert_sorted : Monotone (D.cellOf ∘ D.vert)

variable {D}

public theorem Valid.range_cellAt {point : Fin n → ℝ × ℝ} (h : D.Valid point) :
    Set.range D.cellAt = Set.range (fun v ↦ halfUnitCell (point v)) := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨v, rfl⟩ := h.cellOf_surj c
    exact ⟨v, (h.cellAt_cellOf v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨D.cellOf v, h.cellAt_cellOf v⟩

public theorem Valid.cellOf_eq_iff {point : Fin n → ℝ × ℝ} (h : D.Valid point) (u v : Fin n) :
    D.cellOf u = D.cellOf v ↔ halfUnitCell (point u) = halfUnitCell (point v) := by
  constructor
  · intro e
    rw [← h.cellAt_cellOf u, ← h.cellAt_cellOf v, e]
  · intro e
    exact h.cellAt_inj (by rw [h.cellAt_cellOf, h.cellAt_cellOf, e])

public theorem Valid.C_le {point : Fin n → ℝ × ℝ} (h : D.Valid point) : D.C ≤ n := by
  simpa using Fintype.card_le_of_surjective D.cellOf h.cellOf_surj

public theorem nbr_le (c : Fin D.C) (o : ℕ) : D.nbr c o ≤ D.C := by
  unfold nbr
  split
  next hh => exact (Classical.choose hh).isLt
  next => exact Nat.zero_le _

public theorem Valid.nbr_eq {point : Fin n → ℝ × ℝ} (h : D.Valid point) {c c' : Fin D.C}
    {o : ℕ} (e : D.cellAt c' = gridOffsetCell (D.cellAt c) o) : D.nbr c o = (c' : ℕ) + 1 := by
  unfold nbr
  split
  next hh => rw [h.cellAt_inj ((Classical.choose_spec hh).trans e.symm)]
  next hh => exact absurd ⟨c', e⟩ hh

public theorem Valid.nbr_eq_cellOf {point : Fin n → ℝ × ℝ} (h : D.Valid point) {c : Fin D.C}
    {o : ℕ} {v : Fin n} (hv : halfUnitCell (point v) = gridOffsetCell (D.cellAt c) o) :
    D.nbr c o = (D.cellOf v : ℕ) + 1 :=
  h.nbr_eq ((h.cellAt_cellOf v).trans hv)

public theorem Valid.nbr_eq_zero_iff {point : Fin n → ℝ × ℝ} (h : D.Valid point) (c : Fin D.C)
    (o : ℕ) : D.nbr c o = 0 ↔ ∀ v, halfUnitCell (point v) ≠ gridOffsetCell (D.cellAt c) o := by
  constructor
  · intro z v hv
    rw [h.nbr_eq_cellOf hv] at z
    omega
  · intro none
    unfold nbr
    split
    next hh =>
      exfalso
      obtain ⟨c', e⟩ := hh
      obtain ⟨v, rfl⟩ := h.cellOf_surj c'
      exact none v ((h.cellAt_cellOf v).symm.trans e)
    next => rfl

private theorem card_filter_vert (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j ↦ P (D.vert j)).card = (Finset.univ.filter P).card := by
  refine Finset.card_bij (fun j _ ↦ D.vert j) ?_ ?_ ?_
  · intro j hj
    simpa using hj
  · intro a _ b _ e
    exact D.vert.injective e
  · intro v hv
    exact ⟨D.vert.symm v, by simpa using hv, by simp⟩

private theorem downset_iff_lt_card {P : Fin n → Prop} [DecidablePred P]
    (down : ∀ i j : Fin n, i ≤ j → P j → P i) (i : Fin n) :
    P i ↔ (i : ℕ) < (Finset.univ.filter P).card := by
  constructor
  · intro h
    have sub : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact down j i hj h
    have := Finset.card_le_card sub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have sub : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      exact hn (down i j (not_lt.mp hji) hj)
    have := Finset.card_le_card sub
    rw [Fin.card_Iio] at this
    omega

private theorem card_cellOf_le (c : Fin D.C) :
    (Finset.univ.filter fun v ↦ D.cellOf v ≤ c).card = D.cellStart c + D.cellSize c := by
  unfold cellStart cellSize
  have split : (Finset.univ.filter fun v ↦ D.cellOf v ≤ c) =
      (Finset.univ.filter fun v ↦ D.cellOf v < c) ∪ (Finset.univ.filter fun v ↦ D.cellOf v = c) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact le_iff_lt_or_eq
  have disj : (Finset.univ.filter fun v ↦ D.cellOf v < c) ∩
      (Finset.univ.filter fun v ↦ D.cellOf v = c) = ∅ := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro h1 h2
    rw [h2] at h1
    exact lt_irrefl _ h1
  have u := Finset.card_union_add_card_inter (Finset.univ.filter fun v ↦ D.cellOf v < c)
    (Finset.univ.filter fun v ↦ D.cellOf v = c)
  rw [disj, Finset.card_empty, Nat.add_zero] at u
  rw [split, u]

variable (D) in

public theorem cellStart_add_cellSize_le (c : Fin D.C) : D.cellStart c + D.cellSize c ≤ n := by
  rw [← D.card_cellOf_le c]
  exact (Finset.card_le_univ _).trans (by simp)

public theorem Valid.vert_cellOf_eq_iff {point : Fin n → ℝ × ℝ} (h : D.Valid point)
    (c : Fin D.C) (i : Fin n) :
    D.cellOf (D.vert i) = c ↔ D.cellStart c ≤ i ∧ (i : ℕ) < D.cellStart c + D.cellSize c := by
  have lt := downset_iff_lt_card (P := fun j ↦ D.cellOf (D.vert j) < c)
    (fun a b hab hb ↦ lt_of_le_of_lt (h.vert_sorted hab) hb) i
  have le := downset_iff_lt_card (P := fun j ↦ D.cellOf (D.vert j) ≤ c)
    (fun a b hab hb ↦ le_trans (h.vert_sorted hab) hb) i
  rw [D.card_filter_vert (fun v ↦ D.cellOf v < c)] at lt
  rw [D.card_filter_vert (fun v ↦ D.cellOf v ≤ c), D.card_cellOf_le c] at le
  change _ ↔ (i : ℕ) < D.cellStart c at lt
  constructor
  · intro e
    exact ⟨not_lt.mp fun x ↦ (lt_irrefl c) (e ▸ lt.mpr x), le.mp e.le⟩
  · rintro ⟨a, b⟩
    exact le_antisymm (le.mpr b) (not_lt.mp fun x ↦ (not_lt.mpr a) (lt.mp x))

public theorem Valid.cellSize_pos {point : Fin n → ℝ × ℝ} (h : D.Valid point) (c : Fin D.C) :
    0 < D.cellSize c := by
  obtain ⟨v, hv⟩ := h.cellOf_surj c
  exact Finset.card_pos.mpr ⟨v, by simp [hv]⟩

end CellDict74

@[expose] public def bp74Hdr : ℕ := 0

@[expose] public def bp74CellOf (_n : ℕ) : ℕ := 32

@[expose] public def bp74Start (n : ℕ) : ℕ := bp74CellOf n + (n + 1)

@[expose] public def bp74Size (n : ℕ) : ℕ := bp74Start n + (n + 1)

@[expose] public def bp74Vert (n : ℕ) : ℕ := bp74Size n + (n + 1)

@[expose] public def bp74Nbr (n : ℕ) : ℕ := bp74Vert n + (n + 1)

@[expose] public def bp74Static (n : ℕ) : ℕ := bp74Nbr n + 25 * (n + 1)

@[expose] public def bp74Stamp (n : ℕ) : ℕ := bp74Static n

@[expose] public def bp74ListA (n : ℕ) : ℕ := bp74Stamp n + (n + 1)

@[expose] public def bp74ListB (n : ℕ) : ℕ := bp74ListA n + (n + 1)

@[expose] public def bp74Spare (n : ℕ) : ℕ := bp74ListB n + (n + 1)

@[expose] public def bp74Frame (n : ℕ) : ℕ := bp74Spare n + 4 * (n + 1)

@[expose] public def bp74Lens (n : ℕ) : ℕ := bp74Frame n + 128

@[expose] public def bp74OwnBase (n : ℕ) : ℕ :=
  bp74Lens n + (Nat.clog 2 (n + 2) + 1) * (2 * n + 1)

@[expose] public def bp74Src (n : ℕ) : ℕ :=
  bp74OwnBase n + (9 * Nat.clog 2 (n + 2) + 3) * (2 * n + 1)

@[expose] public def bp74Desc (n : ℕ) : ℕ := bp74Src n + 2 * (n + 1)

@[expose] public def bp74Pieces (n : ℕ) : ℕ := bp74Desc n + 4

@[expose] public def bp74Cells (n : ℕ) : ℕ := bp74Pieces n + 3 * (n + 1)

@[expose] public def bp74Sub (n : ℕ) : Fin 15 → ℕ :=
  ![bp74CellOf n, bp74Start n, bp74Size n, bp74Vert n, bp74Nbr n, bp74Stamp n, bp74ListA n,
    bp74ListB n, bp74Spare n, bp74Frame n, bp74Lens n, bp74OwnBase n, bp74Src n, bp74Desc n,
    bp74Pieces n]

public theorem clog_two_le_succ (n : ℕ) : Nat.clog 2 (n + 2) ≤ n + 1 :=
  Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := n + 1); omega)

public theorem bp74_layout (n : ℕ) :
    bp74Hdr + 32 = bp74CellOf n ∧ bp74CellOf n + (n + 1) = bp74Start n ∧
      bp74Start n + (n + 1) = bp74Size n ∧ bp74Size n + (n + 1) = bp74Vert n ∧
      bp74Vert n + (n + 1) = bp74Nbr n ∧ bp74Nbr n + 25 * (n + 1) = bp74Static n ∧
      bp74Static n = bp74Stamp n ∧ bp74Stamp n + (n + 1) = bp74ListA n ∧
      bp74ListA n + (n + 1) = bp74ListB n ∧ bp74ListB n + (n + 1) = bp74Spare n ∧
      bp74Spare n + 4 * (n + 1) = bp74Frame n ∧ bp74Frame n + 128 = bp74Lens n ∧
      bp74Lens n + (Nat.clog 2 (n + 2) + 1) * (2 * n + 1) = bp74OwnBase n ∧
      bp74OwnBase n + (9 * Nat.clog 2 (n + 2) + 3) * (2 * n + 1) = bp74Src n ∧
      bp74Src n + 2 * (n + 1) = bp74Desc n ∧ bp74Desc n + 4 = bp74Pieces n ∧
      bp74Pieces n + 3 * (n + 1) = bp74Cells n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem bp74Static_eq (n : ℕ) : bp74Static n = 32 + 29 * (n + 1) := by
  unfold bp74Static bp74Nbr bp74Vert bp74Size bp74Start bp74CellOf
  ring

public theorem bp74Cells_eq (n : ℕ) :
    bp74Cells n = 164 + 41 * (n + 1) + (10 * Nat.clog 2 (n + 2) + 4) * (2 * n + 1) := by
  unfold bp74Cells bp74Pieces bp74Desc bp74Src bp74OwnBase bp74Lens bp74Frame bp74Spare
    bp74ListB bp74ListA bp74Stamp
  rw [bp74Static_eq]
  ring

public theorem bp74Cells_le (n : ℕ) : 16 + 2 * (n + 1) + bp74Cells n ≤ 512 * (n + 2) ^ 2 := by
  rw [bp74Cells_eq]
  have hl := clog_two_le_succ n
  have : (10 * Nat.clog 2 (n + 2) + 4) * (2 * n + 1) ≤ (10 * (n + 1) + 4) * (2 * n + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

public theorem bfs74_private_fits (n : ℕ) :
    bfsPrivate74 n + bp74Cells n ≤ regionBase n .bfsWork + seg n := by
  have c := bp74Cells_le n
  have q := quadratic_le_seg n
  unfold bfsPrivate74
  omega

public theorem bfs74_private_lt {n a : ℕ} (ha : a < bp74Cells n) :
    bfsPrivate74 n + a < 2 ^ wordWidth 96 n := by
  have f := bfs74_private_fits n
  have g := static74_fits n
  omega

public theorem bp74Static_le_cells (n : ℕ) : bp74Static n ≤ bp74Cells n := by
  rw [bp74Cells_eq, bp74Static_eq]
  nlinarith

public theorem bp74_own_fits {n M : ℕ} (hM : M ≤ n) :
    106 + 22 ≤ bfsPrivate74 n + bp74Lens n ∧
      bfsPrivate74 n + bp74Lens n + (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M ≤
        bfsPrivate74 n + bp74OwnBase n ∧
      bfsPrivate74 n + bp74OwnBase n + Nat.clog 2 M * (9 * 2 ^ Nat.clog 2 M) +
          3 * 2 ^ Nat.clog 2 M ≤ bfsPrivate74 n + bp74Src n ∧
      bfsPrivate74 n + bp74Src n + 2 * M ≤ bfsPrivate74 n + bp74Desc n ∧
      bfsPrivate74 n + bp74Desc n + 3 ≤ bfsPrivate74 n + bp74Pieces n ∧
      bfsPrivate74 n + bp74Pieces n + 3 * M ≤ bfsPrivate74 n + bp74Cells n ∧
      bfsPrivate74 n + bp74Cells n ≤ 2 ^ wordWidth 96 n := by
  have hD : Nat.clog 2 M ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
  have hN : 2 ^ Nat.clog 2 M ≤ 2 * n + 1 := (two_pow_clog_le_succ M).trans (by omega)
  have lens : (Nat.clog 2 M + 1) * 2 ^ Nat.clog 2 M ≤ (Nat.clog 2 (n + 2) + 1) * (2 * n + 1) :=
    Nat.mul_le_mul (by omega) hN
  have own : Nat.clog 2 M * (9 * 2 ^ Nat.clog 2 M) + 3 * 2 ^ Nat.clog 2 M ≤
      (9 * Nat.clog 2 (n + 2) + 3) * (2 * n + 1) := by
    have e1 : Nat.clog 2 M * (9 * 2 ^ Nat.clog 2 M) + 3 * 2 ^ Nat.clog 2 M =
        (9 * Nat.clog 2 M + 3) * 2 ^ Nat.clog 2 M := by ring
    rw [e1]
    exact Nat.mul_le_mul (by omega) hN
  have base : 128 ≤ bfsPrivate74 n := by
    have := low_le_seg n
    obtain ⟨-, -, -, b, -⟩ := static74_bases n
    unfold bfsPrivate74
    omega
  have fit : bfsPrivate74 n + bp74Cells n ≤ 2 ^ wordWidth 96 n := by
    have f := bfs74_private_fits n
    have g := static74_fits n
    omega
  refine ⟨by unfold bp74Lens; omega, ?_, ?_, ?_, ?_, ?_, fit⟩
  · unfold bp74OwnBase; omega
  · unfold bp74Src; omega
  · unfold bp74Desc; omega
  · unfold bp74Pieces; omega
  · unfold bp74Cells; omega

public structure BfsDictAt {n : ℕ} (m : Mem (wordWidth 96 n)) (D : CellDict74 n) : Prop where
  count : Holds m (bfsPrivate74 n + bp74Hdr) D.C
  header : ∀ k : Fin 15, Holds m (bfsPrivate74 n + bp74Hdr + 1 + k) (bfsPrivate74 n + bp74Sub n k)
  cellOf : ∀ v : Fin n, Holds m (bfsPrivate74 n + bp74CellOf n + v) (D.cellOf v)
  start : ∀ c : Fin D.C, Holds m (bfsPrivate74 n + bp74Start n + c) (D.cellStart c)
  size : ∀ c : Fin D.C, Holds m (bfsPrivate74 n + bp74Size n + c) (D.cellSize c)
  vert : ∀ i : Fin n, Holds m (bfsPrivate74 n + bp74Vert n + i) (D.vert i)
  nbr : ∀ (c : Fin D.C) (o : Fin 25),
    Holds m (bfsPrivate74 n + bp74Nbr n + 25 * (c : ℕ) + o) (D.nbr c o)

@[expose] public def BfsReady74 {n : ℕ} (point : Fin n → ℝ × ℝ) (m : Mem (wordWidth 96 n)) :
    Prop :=
  ∃ D : CellDict74 n, D.Valid point ∧ BfsDictAt m D

public theorem BfsReady74.of_same {n : ℕ} {point : Fin n → ℝ × ℝ} {m m' : Mem (wordWidth 96 n)}
    (h : BfsReady74 point m) (s : Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m') :
    BfsReady74 point m' := by
  obtain ⟨D, valid, at_⟩ := h
  have cN := valid.C_le
  have st := bp74Static_eq n
  have sc := bp74Static_le_cells n
  have tr : ∀ a v, a < bp74Static n → Holds m (bfsPrivate74 n + a) v →
      Holds m' (bfsPrivate74 n + a) v := fun a v ha hv ↦
    hv.of_same s (bfs74_private_lt (by omega)) (by omega) (by omega)
  refine ⟨D, valid, ⟨tr _ _ (by unfold bp74Hdr; omega) at_.count, fun k ↦ ?_, fun v ↦ ?_,
    fun c ↦ ?_, fun c ↦ ?_, fun i ↦ ?_, fun c o ↦ ?_⟩⟩
  · have := k.isLt
    have e : bfsPrivate74 n + bp74Hdr + 1 + k = bfsPrivate74 n + (1 + k) := by
      unfold bp74Hdr; omega
    have h := at_.header k
    rw [e] at h ⊢
    exact tr _ _ (by omega) h
  · have := v.isLt
    have h := at_.cellOf v
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74CellOf; omega) h
  · have := c.isLt
    have h := at_.start c
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74Start bp74CellOf; omega) h
  · have := c.isLt
    have h := at_.size c
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74Size bp74Start bp74CellOf; omega) h
  · have := i.isLt
    have h := at_.vert i
    rw [Nat.add_assoc] at h ⊢
    exact tr _ _ (by unfold bp74Vert bp74Size bp74Start bp74CellOf; omega) h
  · have := c.isLt
    have := o.isLt
    have h := at_.nbr c o
    have e : bfsPrivate74 n + bp74Nbr n + 25 * (c : ℕ) + o =
        bfsPrivate74 n + (bp74Nbr n + 25 * (c : ℕ) + o) := by omega
    rw [e] at h ⊢
    exact tr _ _ (by unfold bp74Nbr bp74Vert bp74Size bp74Start bp74CellOf; omega) h

public theorem BfsReady74.of_keeps {n c lo hi : ℕ} {point : Fin n → ℝ × ℝ}
    {m m' : Mem (wordWidth 96 n)} (h : BfsReady74 point m) (k : Keeps c lo hi m m')
    (hc : c ≤ bfsPrivate74 n) (off : bfsPrivate74 n + bp74Static n ≤ lo ∨ hi ≤ bfsPrivate74 n) :
    BfsReady74 point m' :=
  h.of_same (k.same hc off)

public theorem BfsReady74.ready_frame {n : ℕ} (ctx : Section74Context n)
    (m m' : Mem (wordWidth 96 n)) (h : BfsReady74 ctx.point m)
    (_dir : Same low74Dir cstackBase m m')
    (_inp : Same (regionBase n .input) (regionBase n .table) m m')
    (_st : Same (regionBase n .staticData) (regionBase n .bfsWork) m m')
    (priv : Same (bfsPrivate74 n) (regionBase n .bfsWork + seg n) m m') :
    BfsReady74 ctx.point m' := by
  have f := bfs74_private_fits n
  have sc := bp74Static_le_cells n
  exact h.of_same (priv.mono le_rfl (by omega))

public structure BfsCore74 (bfs : Stmt) (T : ℕ → ℕ) : Prop where
  spec : ∀ {n : ℕ} (ctx : Section74Context n) (m : Mem (wordWidth 96 n)) (mask : Fin n → ℕ)
      (k : ℕ), k < 2 ^ wordWidth 96 n → (∀ v, mask v ≤ 2) →
    Dir74 m n ctx.Δ → InputAt m (regionBase n .input) ctx.point → BfsReady74 ctx.point m →
    Holds m (bfsDepth74 n) k →
    (∀ v : Fin n, Holds m (bfsSeed74 n + v) (mask v)) →
    MemSpec bfs m fun c m' ↦
      (∀ v : Fin n, Holds m' (bfsDist74 n + v)
        (seedDist (maskedGraph ctx.graph mask) (maskSeeds mask) k v)) ∧
      Same (bfsPrivate74 n) (bfsPrivate74 n + bp74Static n) m m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ T n

public theorem BfsCore74.toBfsSeeds74 {bfs : Stmt} {T : ℕ → ℕ} (h : BfsCore74 bfs T) :
    BfsSeeds74 (fun _ ctx m ↦ BfsReady74 ctx.point m) bfs T where
  ready_frame := fun ctx m m' r dir inp st priv ↦
    BfsReady74.ready_frame ctx m m' r dir inp st priv
  spec := by
    intro n ctx m seeds k hk dir inp ready depth marks
    classical
    have bound : ∀ v : Fin n, (if v ∈ seeds then 1 else 0) ≤ 2 := fun v ↦ by split <;> omega
    refine MemSpec.mono (h.spec ctx m (fun v ↦ if v ∈ seeds then 1 else 0) k hk bound dir inp
      ready depth marks) ?_
    rintro c m' ⟨dist, stat, low, mid, high, cost⟩
    have g : maskedGraph ctx.graph (fun v ↦ if v ∈ seeds then 1 else 0) = ctx.graph :=
      maskedGraph_eq_of_ne_two _ fun v ↦ by split <;> omega
    rw [g, maskSeeds_indicator] at dist
    exact ⟨dist, ready.of_same stat, low, mid, high, cost⟩

@[expose] public def bfsSteps74 (cB n : ℕ) : ℕ := cB * (n + 1) * (Nat.clog 2 (n + 2) + 1)

private theorem clog_le_two_log (x : ℕ) (hx : 1 ≤ x) :
    (Nat.clog 2 x : ℝ) ≤ 2 * Real.log x + 1 := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  have lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  have logx := Real.log_nonneg hx'
  rw [← Real.natCeil_logb_natCast]
  have ceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx')).le
  norm_num only [Nat.cast_ofNat] at *
  apply ceil.trans
  rw [Real.logb]
  have divle : Real.log (x : ℝ) / Real.log 2 ≤ 2 * Real.log (x : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).2
    nlinarith [mul_nonneg logx (sub_nonneg.mpr lower)]
  linarith

private theorem clog_succ_le_rpow {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    (Nat.clog 2 (n + 2) : ℝ) + 1 ≤ (4 + 2 / ε) * ((n : ℝ) + 1) ^ ε := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have x1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have c := clog_le_two_log (n + 2) (by omega)
  have cast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
  rw [cast] at c
  have mono : Real.log ((n : ℝ) + 2) ≤ Real.log (2 * ((n : ℝ) + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) x0.ne'] at mono
  have two : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have lr := Real.log_le_rpow_div x0.le hε
  have one : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ ε := Real.one_le_rpow x1 hε.le
  have e : (4 + 2 / ε) * ((n : ℝ) + 1) ^ ε =
      4 * ((n : ℝ) + 1) ^ ε + 2 * (((n : ℝ) + 1) ^ ε / ε) := by ring
  rw [e]
  linarith

public theorem bfsSteps74_asymptotic (cB : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, (bfsSteps74 cB n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (1 + ε) := by
  refine ⟨cB * (4 + 2 / ε), fun n ↦ ?_⟩
  have key := clog_succ_le_rpow hε n
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  unfold bfsSteps74
  push_cast
  rw [Real.rpow_add x0, Real.rpow_one]
  calc (cB : ℝ) * ((n : ℝ) + 1) * ((Nat.clog 2 (n + 2) : ℝ) + 1)
      ≤ (cB : ℝ) * ((n : ℝ) + 1) * ((4 + 2 / ε) * ((n : ℝ) + 1) ^ ε) := by gcongr
    _ = (cB : ℝ) * (4 + 2 / ε) * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ ε) := by ring

#print axioms maskedGraph_adj
#print axioms maskedGraph_le
#print axioms maskedGraph_eq_of_ne_two
#print axioms maskedGraph_not_adj_of_deleted
#print axioms maskSeeds_indicator
#print axioms seedDist_maskedGraph_deleted
#print axioms CellDict74.Valid.range_cellAt
#print axioms CellDict74.Valid.cellOf_eq_iff
#print axioms CellDict74.Valid.C_le
#print axioms CellDict74.nbr_le
#print axioms CellDict74.Valid.nbr_eq
#print axioms CellDict74.Valid.nbr_eq_cellOf
#print axioms CellDict74.Valid.nbr_eq_zero_iff
#print axioms CellDict74.cellStart_add_cellSize_le
#print axioms CellDict74.Valid.vert_cellOf_eq_iff
#print axioms CellDict74.Valid.cellSize_pos
#print axioms clog_two_le_succ
#print axioms bp74_layout
#print axioms bp74Static_eq
#print axioms bp74Cells_eq
#print axioms bp74Cells_le
#print axioms bfs74_private_fits
#print axioms bfs74_private_lt
#print axioms bp74Static_le_cells
#print axioms bp74_own_fits
#print axioms BfsReady74.of_same
#print axioms BfsReady74.of_keeps
#print axioms BfsReady74.ready_frame
#print axioms BfsCore74.toBfsSeeds74
#print axioms bfsSteps74_asymptotic

end BaselineAudit
