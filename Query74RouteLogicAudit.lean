module

public import Static74Audit
public import TypeIndexAudit
public import Query74RecordsAudit
public import Boundary74LogicAudit
import all GeometryAudit

namespace BaselineAudit

private theorem sqSep_comm (p q : ℝ × ℝ) : squaredSeparation p q = squaredSeparation q p := by
  unfold squaredSeparation
  ring

private theorem sqSep_self (p : ℝ × ℝ) : squaredSeparation p p = 0 := by
  unfold squaredSeparation
  ring

public theorem closedNbr_iff_squaredSeparation {V : Type*} (point : V → ℝ × ℝ) (s w : V) :
    (w = s ∨ (thresholdGraph point 1).Adj s w) ↔ squaredSeparation (point w) (point s) ≤ 1 := by
  constructor
  · rintro (rfl | adj)
    · rw [sqSep_self]
      norm_num
    · rw [sqSep_comm]
      exact adj.2
  · intro h
    by_cases e : w = s
    · exact Or.inl e
    · exact Or.inr ⟨fun h' ↦ e h'.symm, by rw [sqSep_comm]; exact h⟩

@[expose] public def offsetType74 (cell : ℤ × ℤ) (o : ℕ) : ℕ :=
  typeIndex (halfUnitCellType (gridOffsetCell cell o)) + 1

@[expose] public def typeOffset74 (cell kind : ℤ × ℤ) : ℕ :=
  5 * (cellTypeDisplacement cell.1 kind.1 + 2).toNat +
    (cellTypeDisplacement cell.2 kind.2 + 2).toNat

public theorem gridOffsetCell_near (cell : ℤ × ℤ) {o : ℕ} (ho : o < 25) :
    (gridOffsetCell cell o).1 ≤ cell.1 + 2 ∧ cell.1 ≤ (gridOffsetCell cell o).1 + 2 ∧
      (gridOffsetCell cell o).2 ≤ cell.2 + 2 ∧ cell.2 ≤ (gridOffsetCell cell o).2 + 2 := by
  simp only [gridOffsetCell]
  omega

public theorem gridOffsetCell_twelve (cell : ℤ × ℤ) : gridOffsetCell cell 12 = cell := by
  unfold gridOffsetCell
  rw [show (12 / 5 : ℕ) = 2 from rfl, show (12 % 5 : ℕ) = 2 from rfl]
  exact Prod.ext (by simp) (by simp)

public theorem typeOfIndex_valid (k : Fin 36) :
    (0 ≤ (typeOfIndex k).1 ∧ (typeOfIndex k).1 < 6) ∧
      (0 ≤ (typeOfIndex k).2 ∧ (typeOfIndex k).2 < 6) := by
  have := k.isLt
  dsimp only [typeOfIndex]
  omega

public theorem typeOffset74_spec {cell kind c : ℤ × ℤ}
    (valid : (0 ≤ kind.1 ∧ kind.1 < 6) ∧ (0 ≤ kind.2 ∧ kind.2 < 6))
    (sel : halfUnitCellForType cell kind = some c) :
    typeOffset74 cell kind < 25 ∧ gridOffsetCell cell (typeOffset74 cell kind) = c ∧
      halfUnitCellType c = kind := by
  have ex := (halfUnitCellForType_exact cell kind c valid).mp sel
  unfold halfUnitCellForType at sel
  dsimp only at sel
  split at sel
  next hin =>
    have pc := Option.some.inj sel
    have lo1 : -2 ≤ cellTypeDisplacement cell.1 kind.1 := by
      unfold cellTypeDisplacement
      omega
    have lo2 : -2 ≤ cellTypeDisplacement cell.2 kind.2 := by
      unfold cellTypeDisplacement
      omega
    have a1 := Int.toNat_of_nonneg (show 0 ≤ cellTypeDisplacement cell.1 kind.1 + 2 by omega)
    have a2 := Int.toNat_of_nonneg (show 0 ≤ cellTypeDisplacement cell.2 kind.2 + 2 by omega)
    refine ⟨?_, ?_, ex.2.2⟩
    · unfold typeOffset74
      omega
    · unfold typeOffset74 gridOffsetCell
      rw [← pc]
      exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  next => cases sel

public theorem offsetType74_typeOffset {cell c : ℤ × ℤ} {k : Fin 36}
    (sel : halfUnitCellForType cell (typeOfIndex k) = some c) :
    offsetType74 cell (typeOffset74 cell (typeOfIndex k)) = k + 1 := by
  obtain ⟨-, hc, ht⟩ := typeOffset74_spec (typeOfIndex_valid k) sel
  unfold offsetType74
  rw [hc, ht, typeIndex_typeOfIndex]

public theorem offsetType74_ne_of_none {cell : ℤ × ℤ} {k : Fin 36}
    (sel : halfUnitCellForType cell (typeOfIndex k) = none) :
    ∀ o < 25, offsetType74 cell o ≠ k + 1 := by
  intro o ho e
  unfold offsetType74 at e
  have ti : typeIndex (halfUnitCellType (gridOffsetCell cell o)) = typeIndex (typeOfIndex k) := by
    rw [typeIndex_typeOfIndex]
    omega
  have ty := (typeIndex_eq_iff_of_mem (halfUnitCellType_mem _) (typeOfIndex_mem k)).mp ti
  have near := gridOffsetCell_near cell ho
  have some := (halfUnitCellForType_exact cell (typeOfIndex k) (gridOffsetCell cell o)
    (typeOfIndex_valid k)).mpr ⟨⟨near.1, near.2.1⟩, ⟨near.2.2.1, near.2.2.2⟩, ty⟩
  rw [sel] at some
  cases some

private theorem cell_eq_of_type {V : Type*} {point : V → ℝ × ℝ} {s w : V} {o : ℕ} (ho : o < 25)
    (close : squaredSeparation (point w) (point s) ≤ 1)
    (hk : pointKind point w + 1 = offsetType74 (halfUnitCell (point s)) o) :
    halfUnitCell (point w) = gridOffsetCell (halfUnitCell (point s)) o := by
  unfold offsetType74 at hk
  have ti : typeIndex (halfUnitCellType (halfUnitCell (point w))) =
      typeIndex (halfUnitCellType (gridOffsetCell (halfUnitCell (point s)) o)) := by
    change typeIndex (halfUnitCellType (halfUnitCell (point w))) + 1 = _ at hk
    omega
  have ty := (typeIndex_eq_iff_of_mem (halfUnitCellType_mem _) (halfUnitCellType_mem _)).mp ti
  have near := gridOffsetCell_near (halfUnitCell (point s)) ho
  exact halfUnitCellType_stencil_unique (halfUnitCell_stencil close)
    ⟨near.1, near.2.1, near.2.2.1, near.2.2.2⟩ ty

public theorem pieceTyped_off_stencil {V : Type*} (point : V → ℝ × ℝ) (prev : V → Set V)
    {s : V} {t : ℕ} (none : ∀ o < 25, offsetType74 (halfUnitCell (point s)) o ≠ t) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev t s = ∅ := by
  unfold pieceTyped
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop] at hx
  obtain ⟨w, ⟨hk, hn⟩, -⟩ := hx
  have close := (closedNbr_iff_squaredSeparation point s w).mp hn
  have mem := halfUnitCell_mem_candidateTargets (p := point s) (q := point w)
    (by rw [sqSep_comm]; exact close)
  obtain ⟨o, ho, hc⟩ := exists_gridOffsetCell mem
  refine none o ho ?_
  rw [← hk]
  unfold offsetType74
  rw [hc]
  rfl

public theorem pieceTyped_kind_none {V : Type*} (point : V → ℝ × ℝ) (prev : V → Set V)
    {s : V} {k : Fin 36} (sel : halfUnitCellForType (halfUnitCell (point s)) (typeOfIndex k) = none) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev (k + 1) s = ∅ :=
  pieceTyped_off_stencil point prev (offsetType74_ne_of_none sel)

namespace StaticData74

variable {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}

private theorem downset_iff_lt_card' {m : ℕ} {P : Fin m → Prop} [DecidablePred P]
    (down : ∀ i j : Fin m, i ≤ j → P j → P i) (i : Fin m) :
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

private theorem Valid.groupPiece (h : L.Valid point Δ) :
    ∃ pg : Fin L.G → Fin L.count, (∀ g v, L.grpOf v = g → L.pieceOf v = pg g) ∧
      (∀ g, ∃ v, L.grpOf v = g) ∧ Monotone pg := by
  refine ⟨fun g ↦ L.pieceOf (Classical.choose (h.grp_surj g)), ?_, h.grp_surj, ?_⟩
  · intro g v hv
    have hc := Classical.choose_spec (h.grp_surj g)
    exact ((h.grp_spec v _).mp (hv.trans hc.symm)).1
  · intro a b hab
    have ha := Classical.choose_spec (h.grp_surj a)
    have hb := Classical.choose_spec (h.grp_surj b)
    exact h.grp_piece _ _ (by rw [ha, hb]; exact hab)

public theorem Valid.group_piece_iff (h : L.Valid point Δ) (p : Fin L.count) (g : Fin L.G) :
    (∃ v, L.grpOf v = g ∧ L.pieceOf v = p) ↔
      L.pieceGrpStart p ≤ g ∧ (g : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p := by
  classical
  obtain ⟨pg, spec, surj, mono⟩ := h.groupPiece
  have ex_iff : ∀ (R : Fin L.count → Prop) (g : Fin L.G),
      (∃ v, L.grpOf v = g ∧ R (L.pieceOf v)) ↔ R (pg g) := by
    intro R g
    constructor
    · rintro ⟨v, hv, hr⟩
      rwa [← spec g v hv]
    · intro hr
      obtain ⟨v, hv⟩ := surj g
      exact ⟨v, hv, by rwa [spec g v hv]⟩
  have start : L.pieceGrpStart p = (Finset.univ.filter fun g ↦ pg g < p).card := by
    unfold pieceGrpStart
    congr 1
    exact Finset.filter_congr fun g _ ↦ ex_iff (· < p) g
  have count : L.pieceGrpCount p = (Finset.univ.filter fun g ↦ pg g = p).card := by
    unfold pieceGrpCount
    congr 1
    exact Finset.filter_congr fun g _ ↦ ex_iff (· = p) g
  have cardLe : (Finset.univ.filter fun g ↦ pg g ≤ p).card =
      L.pieceGrpStart p + L.pieceGrpCount p := by
    rw [start, count]
    have split : (Finset.univ.filter fun g ↦ pg g ≤ p) =
        (Finset.univ.filter fun g ↦ pg g < p) ∪ (Finset.univ.filter fun g ↦ pg g = p) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact le_iff_lt_or_eq
    have disj : (Finset.univ.filter fun g ↦ pg g < p) ∩
        (Finset.univ.filter fun g ↦ pg g = p) = ∅ := by
      ext g
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h1 h2
      rw [h2] at h1
      exact lt_irrefl _ h1
    have u := Finset.card_union_add_card_inter (Finset.univ.filter fun g ↦ pg g < p)
      (Finset.univ.filter fun g ↦ pg g = p)
    rw [disj, Finset.card_empty, Nat.add_zero] at u
    rw [split, u]
  have lt := downset_iff_lt_card' (P := fun g ↦ pg g < p)
    (fun a b hab hb ↦ lt_of_le_of_lt (mono hab) hb) g
  have le := downset_iff_lt_card' (P := fun g ↦ pg g ≤ p)
    (fun a b hab hb ↦ le_trans (mono hab) hb) g
  rw [← start] at lt
  rw [cardLe] at le
  rw [ex_iff (· = p) g]
  constructor
  · intro e
    exact ⟨not_lt.mp fun c ↦ (lt_irrefl p) (e ▸ lt.mpr c), le.mp e.le⟩
  · rintro ⟨a, b⟩
    exact le_antisymm (le.mpr b) (not_lt.mp fun c ↦ (not_lt.mpr a) (lt.mp c))

public theorem Valid.group_piece_forall_iff (h : L.Valid point Δ) (p : Fin L.count)
    (g : Fin L.G) :
    (∀ v, L.grpOf v = g → L.pieceOf v = p) ↔
      L.pieceGrpStart p ≤ g ∧ (g : ℕ) < L.pieceGrpStart p + L.pieceGrpCount p := by
  rw [← h.group_piece_iff p g]
  constructor
  · intro all
    obtain ⟨v, hv⟩ := h.grp_surj g
    exact ⟨v, hv, all v hv⟩
  · rintro ⟨v, hv, hp⟩ u hu
    rw [← hp]
    exact ((h.grp_spec u v).mp (hu.trans hv.symm)).1

public theorem Valid.pieceGrp_le (h : L.Valid point Δ) (p : Fin L.count) :
    L.pieceGrpStart p + L.pieceGrpCount p ≤ L.G := by
  classical
  obtain ⟨pg, spec, surj, -⟩ := h.groupPiece
  have sub : (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v < p) ∪
      (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p) ⊆
      Finset.univ := Finset.subset_univ _
  have disj : (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v < p) ∩
      (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p) = ∅ := by
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    rintro ⟨v, hv, hlt⟩ ⟨u, hu, heq⟩
    rw [spec g v hv] at hlt
    rw [spec g u hu] at heq
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  have u := Finset.card_union_add_card_inter
    (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v < p)
    (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p)
  rw [disj, Finset.card_empty, Nat.add_zero] at u
  have c := Finset.card_le_card sub
  rw [Finset.card_univ, Fintype.card_fin] at c
  unfold pieceGrpStart pieceGrpCount
  omega

variable (L) in

public theorem groupNeighbour_le (point : Fin n → ℝ × ℝ) (g : Fin L.G) (o : ℕ) :
    L.groupNeighbour point g o ≤ L.G := by
  unfold groupNeighbour
  split
  · exact Nat.succ_le_of_lt (Fin.isLt _)
  · exact Nat.zero_le _

public theorem Valid.mem_groupNeighbour_iff (h : L.Valid point Δ) {s : Fin n} {o : ℕ}
    {g' : Fin L.G} (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1) (v : Fin n) :
    L.grpOf v = g' ↔ L.pieceOf v = L.pieceOf s ∧
      halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point s)) o := by
  unfold groupNeighbour at hg
  split at hg
  next hh =>
    obtain ⟨u, hu, hp, hc⟩ := Classical.choose_spec hh
    have e : L.grpOf (Classical.choose hh) = g' := Fin.ext (by omega)
    obtain ⟨pu, cu⟩ := (h.grp_spec u s).mp hu
    rw [← e, h.grp_spec v, hp, hc, pu, cu]
  next => omega

public theorem Valid.not_mem_of_groupNeighbour_zero (h : L.Valid point Δ) {s : Fin n} {o : ℕ}
    (hg : L.groupNeighbour point (L.grpOf s) o = 0) (v : Fin n)
    (hp : L.pieceOf v = L.pieceOf s) :
    halfUnitCell (point v) ≠ gridOffsetCell (halfUnitCell (point s)) o := by
  intro hc
  rw [h.groupNeighbour_eq rfl hp hc] at hg
  omega

public theorem Valid.groupNeighbour_same (h : L.Valid point Δ) (s : Fin n) :
    L.groupNeighbour point (L.grpOf s) 12 = (L.grpOf s : ℕ) + 1 :=
  h.groupNeighbour_eq rfl rfl (gridOffsetCell_twelve _).symm

public theorem Valid.typed_closedNbr_iff (h : L.Valid point Δ) {s : Fin n} (hs : s ∉ L.bd)
    {o : ℕ} (ho : o < 25) (w : Fin n) :
    (pointKind point w + 1 = offsetType74 (halfUnitCell (point s)) o ∧
        (w = s ∨ (thresholdGraph point 1).Adj s w)) ↔
      (L.pieceOf w = L.pieceOf s ∧
        halfUnitCell (point w) = gridOffsetCell (halfUnitCell (point s)) o) ∧
        squaredSeparation (point w) (point s) ≤ 1 := by
  constructor
  · rintro ⟨hk, hn⟩
    have close := (closedNbr_iff_squaredSeparation point s w).mp hn
    have piece : L.pieceOf w = L.pieceOf s := by
      rcases hn with rfl | adj
      · rfl
      · exact h.closed s hs w adj
    exact ⟨⟨piece, cell_eq_of_type ho close hk⟩, close⟩
  · rintro ⟨⟨-, hc⟩, close⟩
    refine ⟨?_, (closedNbr_iff_squaredSeparation point s w).mpr close⟩
    unfold offsetType74
    rw [← hc]
    rfl

public theorem Valid.pieceTyped_offset (h : L.Valid point Δ) (prev : Fin n → Set (Fin n))
    {s : Fin n} (hs : s ∉ L.bd) {o : ℕ} (ho : o < 25) {g' : Fin L.G}
    (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev
        (offsetType74 (halfUnitCell (point s)) o) s =
      ⋃ v ∈ {v | L.grpOf v = g' ∧ squaredSeparation (point v) (point s) ≤ 1}, prev v := by
  unfold pieceTyped
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, ⟨hk, hn⟩, hx⟩
    obtain ⟨⟨hp, hc⟩, hsep⟩ := (h.typed_closedNbr_iff hs ho w).mp ⟨hk, hn⟩
    exact ⟨w, ⟨(h.mem_groupNeighbour_iff hg w).mpr ⟨hp, hc⟩, hsep⟩, hx⟩
  · rintro ⟨w, ⟨hgw, hsep⟩, hx⟩
    exact ⟨w, (h.typed_closedNbr_iff hs ho w).mpr ⟨(h.mem_groupNeighbour_iff hg w).mp hgw, hsep⟩,
      hx⟩

public theorem Valid.pieceTyped_offset_zero (h : L.Valid point Δ) (prev : Fin n → Set (Fin n))
    {s : Fin n} (hs : s ∉ L.bd) {o : ℕ} (ho : o < 25)
    (hg : L.groupNeighbour point (L.grpOf s) o = 0) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev
        (offsetType74 (halfUnitCell (point s)) o) s = ∅ := by
  unfold pieceTyped
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop] at hx
  obtain ⟨w, ⟨hk, hn⟩, -⟩ := hx
  obtain ⟨⟨hp, hc⟩, -⟩ := (h.typed_closedNbr_iff hs ho w).mp ⟨hk, hn⟩
  exact h.not_mem_of_groupNeighbour_zero hg w hp hc

public theorem Valid.pieceTyped_sameCell (h : L.Valid point Δ) (prev : Fin n → Set (Fin n))
    {s : Fin n} (hs : s ∉ L.bd) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev (pointKind point s + 1) s =
      ⋃ v ∈ {v | L.grpOf v = L.grpOf s}, prev v := by
  have e : pointKind point s + 1 = offsetType74 (halfUnitCell (point s)) 12 := by
    unfold offsetType74
    rw [gridOffsetCell_twelve]
    rfl
  rw [e, h.pieceTyped_offset prev hs (by norm_num) (h.groupNeighbour_same s)]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨v, ⟨hv, -⟩, hx⟩
    exact ⟨v, hv, hx⟩
  · rintro ⟨v, hv, hx⟩
    refine ⟨v, ⟨hv, ?_⟩, hx⟩
    exact (squaredSeparation_lt_one_of_halfUnitCell_eq ((h.grp_spec v s).mp hv).2).le

public theorem Valid.pieceTyped_kind_some (h : L.Valid point Δ) (prev : Fin n → Set (Fin n))
    {s : Fin n} (hs : s ∉ L.bd) {k : Fin 36} {c : ℤ × ℤ}
    (sel : halfUnitCellForType (halfUnitCell (point s)) (typeOfIndex k) = some c) :
    let o := typeOffset74 (halfUnitCell (point s)) (typeOfIndex k)
    o < 25 ∧ gridOffsetCell (halfUnitCell (point s)) o = c ∧
      (∀ g' : Fin L.G, L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1 →
        pieceTyped (thresholdGraph point 1) (pointKind point) prev (k + 1) s =
          ⋃ v ∈ {v | L.grpOf v = g' ∧ squaredSeparation (point v) (point s) ≤ 1}, prev v) ∧
      (L.groupNeighbour point (L.grpOf s) o = 0 →
        pieceTyped (thresholdGraph point 1) (pointKind point) prev (k + 1) s = ∅) := by
  intro o
  obtain ⟨ho, hc, -⟩ := typeOffset74_spec (typeOfIndex_valid k) sel
  have lab : offsetType74 (halfUnitCell (point s)) o = k + 1 := offsetType74_typeOffset sel
  refine ⟨ho, hc, fun g' hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [← lab]
    exact h.pieceTyped_offset prev hs ho hg
  · rw [← lab]
    exact h.pieceTyped_offset_zero prev hs ho hg

public theorem Valid.pieceTyped_typeSelected (h : L.Valid point Δ) (prev : Fin n → Set (Fin n))
    {s : Fin n} (hs : s ∉ L.bd) (k : Fin 36) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev (k + 1) s =
      ⋃ v ∈ {v | v ∈ typeSelectedRecords (L.piece (L.pieceOf s)) point (point s) (typeOfIndex k) ∧
        squaredSeparation (point v) (point s) ≤ 1}, prev v := by
  unfold pieceTyped
  ext x
  have hit := typeSelectedRecords_hit_iff (L.piece (L.pieceOf s)) point (point s) (typeOfIndex k)
    (fun v ↦ x ∈ prev v) (typeOfIndex_valid k)
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, ⟨hk, hn⟩, hx⟩
    have close := (closedNbr_iff_squaredSeparation point s w).mp hn
    have piece : L.pieceOf w = L.pieceOf s := by
      rcases hn with rfl | adj
      · rfl
      · exact h.closed s hs w adj
    have ty : halfUnitPointType (point w) = typeOfIndex k :=
      (pointKind_eq_iff_type point w k).mp (by omega)
    obtain ⟨r, hr, hx', hsep⟩ := hit.mpr ⟨w, (L.mem_piece).mpr piece, hx, ty, close⟩
    exact ⟨r, ⟨hr, hsep⟩, hx'⟩
  · rintro ⟨w, ⟨hw, hsep⟩, hx⟩
    obtain ⟨r, hr, hx', ty, close⟩ := hit.mp ⟨w, hw, hx, hsep⟩
    refine ⟨r, ⟨?_, (closedNbr_iff_squaredSeparation point s r).mpr close⟩, hx'⟩
    rw [(pointKind_eq_iff_type point r k).mpr ty]

public theorem Valid.typeSelectedRecords_piece_eq (h : L.Valid point Δ) {s : Fin n}
    {k : Fin 36} {c : ℤ × ℤ}
    (sel : halfUnitCellForType (halfUnitCell (point s)) (typeOfIndex k) = some c) {g' : Fin L.G}
    (hg : L.groupNeighbour point (L.grpOf s)
      (typeOffset74 (halfUnitCell (point s)) (typeOfIndex k)) = (g' : ℕ) + 1) :
    typeSelectedRecords (L.piece (L.pieceOf s)) point (point s) (typeOfIndex k) =
      Finset.univ.filter fun v ↦ L.grpOf v = g' := by
  obtain ⟨-, hc, -⟩ := typeOffset74_spec (typeOfIndex_valid k) sel
  unfold typeSelectedRecords
  simp only [sel]
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, L.mem_piece]
  rw [h.mem_groupNeighbour_iff hg v, hc]

public theorem Valid.typeSelectedRecords_piece_eq_zero (h : L.Valid point Δ) {s : Fin n}
    {k : Fin 36} {c : ℤ × ℤ}
    (sel : halfUnitCellForType (halfUnitCell (point s)) (typeOfIndex k) = some c)
    (hg : L.groupNeighbour point (L.grpOf s)
      (typeOffset74 (halfUnitCell (point s)) (typeOfIndex k)) = 0) :
    typeSelectedRecords (L.piece (L.pieceOf s)) point (point s) (typeOfIndex k) = ∅ := by
  obtain ⟨-, hc, -⟩ := typeOffset74_spec (typeOfIndex_valid k) sel
  unfold typeSelectedRecords
  simp only [sel]
  ext v
  simp only [Finset.mem_filter, L.mem_piece, Finset.notMem_empty, iff_false, not_and]
  intro hp hv
  exact h.not_mem_of_groupNeighbour_zero hg v hp (hv.trans hc.symm)

public theorem Valid.pieceTyped_offset_records (h : L.Valid point Δ) {prev : Fin n → Set (Fin n)}
    {row : Fin n → List (ℕ × ℕ)} {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {s : Fin n}
    (hs : s ∉ L.bd) {o : ℕ} (ho : o < 25) {g' : Fin L.G}
    (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1)
    (rows : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v)) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev
        (offsetType74 (halfUnitCell (point s)) o) s =
      (ground : Set (Fin n)) ∩ localRank order ground ⁻¹'
        {k | ∃ r ∈ L.groupRecords74 g' row, (recStart74 r ≤ k ∧ k < recStop74 r) ∧
          squaredSeparation (recCenter74 point r) (point s) ≤ 1} := by
  rw [h.pieceTyped_offset prev hs ho hg]
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    exists_prop]
  constructor
  · rintro ⟨v, ⟨hv, hsep⟩, hx⟩
    have e : prev v = _ := rows v hv
    rw [e] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage, runSet, Set.mem_ofPred_eq] at hx
    obtain ⟨hxg, r, hr, a, b⟩ := hx
    exact ⟨hxg, (r, v), (h.mem_groupRecords74 g' row (r, v)).mpr ⟨hv, hr⟩, ⟨a, b⟩, hsep⟩
  · rintro ⟨hxg, r, hr, ⟨a, b⟩, hsep⟩
    obtain ⟨hv, hr'⟩ := (h.mem_groupRecords74 g' row r).mp hr
    refine ⟨r.2, ⟨hv, hsep⟩, ?_⟩
    have e : prev r.2 = _ := rows r.2 hv
    rw [e]
    simp only [Set.mem_inter_iff, Set.mem_preimage, runSet, Set.mem_ofPred_eq]
    exact ⟨hxg, r.1, hr', a, b⟩

public theorem Valid.pieceTyped_offset_localRuns (h : L.Valid point Δ)
    {prev : Fin n → Set (Fin n)} {row : Fin n → List (ℕ × ℕ)} {order : Fin n ≃ Fin n}
    {ground : Finset (Fin n)} {s : Fin n} (hs : s ∉ L.bd) {o : ℕ} (ho : o < 25) {g' : Fin L.G}
    (hg : L.groupNeighbour point (L.grpOf s) o = (g' : ℕ) + 1)
    (rows : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v))
    {runs : List (ℕ × ℕ)} {hi : ℕ} (big : ground.card ≤ hi)
    (report : ∀ k, (∃ r ∈ runs, r.1 ≤ k ∧ k < r.2) ↔ 0 ≤ k ∧ k < hi ∧
      ∃ r ∈ L.groupRecords74 g' row, (recStart74 r ≤ k ∧ k < recStop74 r) ∧
        squaredSeparation (recCenter74 point r) (point s) ≤ 1) :
    LocalRuns order ground
      (pieceTyped (thresholdGraph point 1) (pointKind point) prev
        (offsetType74 (halfUnitCell (point s)) o) s) runs := by
  unfold LocalRuns
  rw [h.pieceTyped_offset_records hs ho hg rows]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, runSet, Set.mem_ofPred_eq, Finset.mem_coe]
  constructor
  · rintro ⟨hxg, hx⟩
    refine ⟨hxg, (report _).mpr ⟨Nat.zero_le _, ?_, hx⟩⟩
    exact lt_of_lt_of_le (localRank_lt_card order ground hxg) big
  · rintro ⟨hxg, hx⟩
    exact ⟨hxg, ((report _).mp hx).2.2⟩

public theorem Valid.pieceTyped_sameCell_records (h : L.Valid point Δ)
    {prev : Fin n → Set (Fin n)} {row : Fin n → List (ℕ × ℕ)} {order : Fin n ≃ Fin n}
    {ground : Finset (Fin n)} {s : Fin n} (hs : s ∉ L.bd)
    (rows : ∀ v, L.grpOf v = L.grpOf s → LocalRuns order ground (prev v) (row v)) :
    pieceTyped (thresholdGraph point 1) (pointKind point) prev (pointKind point s + 1) s =
      (ground : Set (Fin n)) ∩ localRank order ground ⁻¹'
        runSet ((L.groupRecords74 (L.grpOf s) row).map Prod.fst) := by
  rw [h.pieceTyped_sameCell prev hs]
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
    exists_prop, runSet, List.mem_map]
  constructor
  · rintro ⟨v, hv, hx⟩
    have e : prev v = _ := rows v hv
    rw [e] at hx
    simp only [Set.mem_inter_iff, Set.mem_preimage, runSet, Set.mem_ofPred_eq] at hx
    obtain ⟨hxg, r, hr, a, b⟩ := hx
    exact ⟨hxg, r, ⟨(r, v), (h.mem_groupRecords74 _ row (r, v)).mpr ⟨hv, hr⟩, rfl⟩, a, b⟩
  · rintro ⟨hxg, r, ⟨y, hy, rfl⟩, a, b⟩
    obtain ⟨hv, hr'⟩ := (h.mem_groupRecords74 _ row y).mp hy
    refine ⟨y.2, hv, ?_⟩
    have e : prev y.2 = _ := rows y.2 hv
    rw [e]
    simp only [Set.mem_inter_iff, Set.mem_preimage, runSet, Set.mem_ofPred_eq]
    exact ⟨hxg, y.1, hr', a, b⟩

end StaticData74

namespace Static74

variable {w : ℕ} {m : Mem w} {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem pieceTyped_offset_records (h : Static74 m ctx L) {prev : Fin n → Set (Fin n)}
    {row : Fin n → List (ℕ × ℕ)} {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {s : Fin n}
    (hs : s ∉ L.bd) {o : ℕ} (ho : o < 25) {g' : Fin L.G}
    (hg : L.groupNeighbour ctx.point (L.grpOf s) o = (g' : ℕ) + 1)
    (rows : ∀ v, L.grpOf v = g' → LocalRuns order ground (prev v) (row v)) :
    pieceTyped ctx.graph ctx.kind prev (offsetType74 (halfUnitCell (ctx.point s)) o) s =
      (ground : Set (Fin n)) ∩ localRank order ground ⁻¹'
        {k | ∃ r ∈ L.groupRecords74 g' row, (recStart74 r ≤ k ∧ k < recStop74 r) ∧
          squaredSeparation (recCenter74 ctx.point r) (ctx.point s) ≤ 1} := by
  rw [h.kind_eq]
  exact h.valid.pieceTyped_offset_records hs ho hg rows

public theorem pieceTyped_offset_zero (h : Static74 m ctx L) (prev : Fin n → Set (Fin n))
    {s : Fin n} (hs : s ∉ L.bd) {o : ℕ} (ho : o < 25)
    (hg : L.groupNeighbour ctx.point (L.grpOf s) o = 0) :
    pieceTyped ctx.graph ctx.kind prev (offsetType74 (halfUnitCell (ctx.point s)) o) s = ∅ := by
  rw [h.kind_eq]
  exact h.valid.pieceTyped_offset_zero prev hs ho hg

public theorem pieceTyped_sameCell_records (h : Static74 m ctx L) {prev : Fin n → Set (Fin n)}
    {row : Fin n → List (ℕ × ℕ)} {order : Fin n ≃ Fin n} {ground : Finset (Fin n)} {s : Fin n}
    (hs : s ∉ L.bd)
    (rows : ∀ v, L.grpOf v = L.grpOf s → LocalRuns order ground (prev v) (row v)) :
    pieceTyped ctx.graph ctx.kind prev (ctx.kind s + 1) s =
      (ground : Set (Fin n)) ∩ localRank order ground ⁻¹'
        runSet ((L.groupRecords74 (L.grpOf s) row).map Prod.fst) := by
  rw [h.kind_eq]
  exact h.valid.pieceTyped_sameCell_records hs rows

public theorem pieceTyped_off_stencil (h : Static74 m ctx L) (prev : Fin n → Set (Fin n))
    {s : Fin n} {t : ℕ} (none : ∀ o < 25, offsetType74 (halfUnitCell (ctx.point s)) o ≠ t) :
    pieceTyped ctx.graph ctx.kind prev t s = ∅ := by
  rw [h.kind_eq]
  exact BaselineAudit.pieceTyped_off_stencil ctx.point prev none

end Static74

#print axioms closedNbr_iff_squaredSeparation
#print axioms gridOffsetCell_near
#print axioms gridOffsetCell_twelve
#print axioms typeOfIndex_valid
#print axioms typeOffset74_spec
#print axioms offsetType74_typeOffset
#print axioms offsetType74_ne_of_none
#print axioms pieceTyped_off_stencil
#print axioms pieceTyped_kind_none
#print axioms StaticData74.Valid.group_piece_iff
#print axioms StaticData74.Valid.group_piece_forall_iff
#print axioms StaticData74.Valid.pieceGrp_le
#print axioms StaticData74.groupNeighbour_le
#print axioms StaticData74.Valid.mem_groupNeighbour_iff
#print axioms StaticData74.Valid.not_mem_of_groupNeighbour_zero
#print axioms StaticData74.Valid.groupNeighbour_same
#print axioms StaticData74.Valid.typed_closedNbr_iff
#print axioms StaticData74.Valid.pieceTyped_offset
#print axioms StaticData74.Valid.pieceTyped_offset_zero
#print axioms StaticData74.Valid.pieceTyped_sameCell
#print axioms StaticData74.Valid.pieceTyped_kind_some
#print axioms StaticData74.Valid.pieceTyped_typeSelected
#print axioms StaticData74.Valid.typeSelectedRecords_piece_eq
#print axioms StaticData74.Valid.typeSelectedRecords_piece_eq_zero
#print axioms StaticData74.Valid.pieceTyped_offset_records
#print axioms StaticData74.Valid.pieceTyped_offset_localRuns
#print axioms StaticData74.Valid.pieceTyped_sameCell_records
#print axioms Static74.pieceTyped_offset_records
#print axioms Static74.pieceTyped_offset_zero
#print axioms Static74.pieceTyped_sameCell_records
#print axioms Static74.pieceTyped_off_stencil

end BaselineAudit
