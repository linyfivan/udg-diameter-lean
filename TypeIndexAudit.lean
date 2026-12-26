module

public import GridTypeAudit
public import Section74GrowRestrictAudit

namespace BaselineAudit

@[expose] public def typeResidues : Set (ℤ × ℤ) :=
  {t | 0 ≤ t.1 ∧ t.1 < 6 ∧ 0 ≤ t.2 ∧ t.2 < 6}

@[expose] public def typeIndex (t : ℤ × ℤ) : ℕ :=
  6 * (t.1 % 6).toNat + (t.2 % 6).toNat

@[expose] public def typeOfIndex (k : Fin 36) : ℤ × ℤ :=
  (((k.val / 6 : ℕ) : ℤ), ((k.val % 6 : ℕ) : ℤ))

public theorem typeIndex_lt (t : ℤ × ℤ) : typeIndex t < 36 := by
  unfold typeIndex
  omega

public theorem halfUnitCellType_mem (cell : ℤ × ℤ) : halfUnitCellType cell ∈ typeResidues := by
  simp only [typeResidues, halfUnitCellType, Set.mem_ofPred_eq]
  omega

public theorem typeOfIndex_mem (k : Fin 36) : typeOfIndex k ∈ typeResidues := by
  have := k.isLt
  simp only [typeResidues, typeOfIndex, Set.mem_ofPred_eq]
  omega

public theorem typeIndex_typeOfIndex (k : Fin 36) : typeIndex (typeOfIndex k) = k.val := by
  have := k.isLt
  simp only [typeIndex, typeOfIndex]
  omega

public theorem typeOfIndex_typeIndex {t : ℤ × ℤ} (valid : t ∈ typeResidues) :
    typeOfIndex ⟨typeIndex t, typeIndex_lt t⟩ = t := by
  simp only [typeResidues, Set.mem_ofPred_eq] at valid
  simp only [typeOfIndex, typeIndex]
  ext <;> simp only <;> omega

public theorem typeIndex_eq_iff (a b : ℤ × ℤ) :
    typeIndex a = typeIndex b ↔ halfUnitCellType a = halfUnitCellType b := by
  simp only [typeIndex, halfUnitCellType, Prod.ext_iff]
  omega

public theorem typeIndex_eq_iff_of_mem {a b : ℤ × ℤ} (ha : a ∈ typeResidues)
    (hb : b ∈ typeResidues) : typeIndex a = typeIndex b ↔ a = b := by
  simp only [typeResidues, Set.mem_ofPred_eq] at ha hb
  simp only [typeIndex, Prod.ext_iff]
  omega

@[expose] public def typeIndexEquiv : typeResidues ≃ Fin 36 where
  toFun t := ⟨typeIndex t.1, typeIndex_lt t.1⟩
  invFun k := ⟨typeOfIndex k, typeOfIndex_mem k⟩
  left_inv t := Subtype.ext (typeOfIndex_typeIndex t.2)
  right_inv k := Fin.ext (typeIndex_typeOfIndex k)

public theorem range_halfUnitCellType : Set.range halfUnitCellType = typeResidues := by
  ext t
  constructor
  · rintro ⟨cell, rfl⟩
    exact halfUnitCellType_mem cell
  · intro valid
    simp only [typeResidues, Set.mem_ofPred_eq] at valid
    refine ⟨t, ?_⟩
    simp only [halfUnitCellType, Prod.ext_iff]
    omega

public theorem card_cellTypes : Nat.card (Set.range halfUnitCellType) = 36 := by
  rw [range_halfUnitCellType, Nat.card_congr typeIndexEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fin]

#print axioms typeIndex_lt
#print axioms halfUnitCellType_mem
#print axioms typeOfIndex_mem
#print axioms typeIndex_typeOfIndex
#print axioms typeOfIndex_typeIndex
#print axioms typeIndex_eq_iff
#print axioms typeIndex_eq_iff_of_mem
#print axioms range_halfUnitCellType
#print axioms card_cellTypes

@[expose] public noncomputable def pointKind {V : Type*} (point : V → ℝ × ℝ) (v : V) : ℕ :=
  typeIndex (halfUnitPointType (point v))

public theorem pointKind_lt {V : Type*} (point : V → ℝ × ℝ) (v : V) : pointKind point v < 36 :=
  typeIndex_lt _

public theorem halfUnitPointType_mem (p : ℝ × ℝ) : halfUnitPointType p ∈ typeResidues :=
  halfUnitCellType_mem _

public theorem pointKind_eq_iff {V : Type*} (point : V → ℝ × ℝ) (u v : V) :
    pointKind point u = pointKind point v ↔
      halfUnitPointType (point u) = halfUnitPointType (point v) :=
  typeIndex_eq_iff_of_mem (halfUnitPointType_mem _) (halfUnitPointType_mem _)

public theorem pointKind_eq_iff_type {V : Type*} (point : V → ℝ × ℝ) (v : V) (k : Fin 36) :
    pointKind point v = k.val ↔ halfUnitPointType (point v) = typeOfIndex k := by
  rw [← typeIndex_typeOfIndex k]
  exact typeIndex_eq_iff_of_mem (halfUnitPointType_mem _) (typeOfIndex_mem k)

public theorem pointKind_typedClass {V : Type*} (point : V → ℝ × ℝ) (k : Fin 36) :
    {v | pointKind point v + 1 = k.val + 1} = {v | halfUnitPointType (point v) = typeOfIndex k} := by
  ext v
  simp only [Set.mem_ofPred_eq, Nat.add_right_cancel_iff]
  exact pointKind_eq_iff_type point v k

public theorem pointKind_typedClass_out {V : Type*} (point : V → ℝ × ℝ) {t : ℕ}
    (out : t = 0 ∨ 36 < t) : {v | pointKind point v + 1 = t} = ∅ := by
  ext v
  have := pointKind_lt point v
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  omega

public theorem pointKind_cumulativeClass {V : Type*} (point : V → ℝ × ℝ) (t : ℕ) :
    {v | pointKind point v < t} =
      {v | ∃ k : Fin 36, k.val < t ∧ halfUnitPointType (point v) = typeOfIndex k} := by
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro lt
    let k : Fin 36 := ⟨pointKind point v, pointKind_lt point v⟩
    exact ⟨k, lt, (pointKind_eq_iff_type point v k).mp rfl⟩
  · rintro ⟨k, lt, type⟩
    rw [(pointKind_eq_iff_type point v k).mpr type]
    exact lt

#print axioms pointKind_lt
#print axioms halfUnitPointType_mem
#print axioms pointKind_eq_iff
#print axioms pointKind_eq_iff_type
#print axioms pointKind_typedClass
#print axioms pointKind_typedClass_out
#print axioms pointKind_cumulativeClass

@[expose] public noncomputable def relabeledKind {V : Type*} (π : Equiv.Perm (Fin 36))
    (point : V → ℝ × ℝ) (v : V) : ℕ :=
  (π ⟨pointKind point v, pointKind_lt point v⟩).val

public theorem relabeledKind_lt {V : Type*} (π : Equiv.Perm (Fin 36)) (point : V → ℝ × ℝ)
    (v : V) : relabeledKind π point v < 36 :=
  (π _).isLt

public theorem relabeledKind_typedClass {V : Type*} (π : Equiv.Perm (Fin 36))
    (point : V → ℝ × ℝ) (k : Fin 36) :
    {v | relabeledKind π point v + 1 = k.val + 1} =
      {v | halfUnitPointType (point v) = typeOfIndex (π.symm k)} := by
  ext v
  simp only [Set.mem_ofPred_eq, Nat.add_right_cancel_iff, relabeledKind]
  rw [← pointKind_eq_iff_type point v (π.symm k), Fin.val_eq_val, ← Equiv.eq_symm_apply,
    ← Fin.val_eq_val]

public theorem roundBallRow_allTypes_independent {V : Type*} (G : SimpleGraph V)
    (kind kind' : V → ℕ) {σ σ' : ℕ} (cover : ∀ v, kind v < σ) (cover' : ∀ v, kind' v < σ')
    {r : ℤ} (positive : 0 < r) (s : V) :
    roundBallRow G kind r (.cumulative σ) s = roundBallRow G kind' r (.cumulative σ') s := by
  rw [roundBallRow_allTypes G kind cover positive, roundBallRow_allTypes G kind' cover' positive]

public theorem pieceRows_independent {V : Type*} (G : SimpleGraph V)
    (kind kind' : V → ℕ) {σ σ' : ℕ} (cover : ∀ v, kind v < σ) (cover' : ∀ v, kind' v < σ')
    (P region bd : Set V) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {r0 : ℤ} (start : 0 ≤ r0) {init : V → Set V}
    (initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ region) (j : ℕ) :
    ∀ s ∈ P, pieceRows G kind σ region bd r0 init j s =
      pieceRows G kind' σ' region bd r0 init j s := by
  intro s hs
  rw [(pieceRows_eq G kind cover P region bd closed start initial j).1 s hs,
    (pieceRows_eq G kind' cover' P region bd closed start initial j).1 s hs]

public theorem pointKind_pieceRows_eq {V : Type*} (G : SimpleGraph V) (point : V → ℝ × ℝ)
    (P region bd : Set V) (closed : ∀ s ∈ P, s ∉ bd → ∀ w, G.Adj s w → w ∈ P)
    {r0 : ℤ} (start : 0 ≤ r0) {init : V → Set V}
    (initial : ∀ s ∈ P, init s = signedBall G r0 s ∩ region) (j : ℕ) :
    (∀ s ∈ P, pieceRows G (pointKind point) 36 region bd r0 init j s =
        signedBall G (r0 + j) s ∩ region) ∧
      (∀ s ∈ P, s ∉ bd → ∀ k : Fin 36,
        pieceTyped G (pointKind point) (pieceRows G (pointKind point) 36 region bd r0 init j)
            (k.val + 1) s =
          ⋃ w ∈ {v | halfUnitPointType (point v) = typeOfIndex k} ∩ {w | w = s ∨ G.Adj s w},
            pieceRows G (pointKind point) 36 region bd r0 init j w) ∧
      (∀ s ∈ P, pieceRows G (pointKind point) 36 region bd r0 init (j + 1) s =
        signedBall G (r0 + j + 1) s ∩ region) := by
  have rows := pieceRows_eq G (pointKind point) (pointKind_lt point) P region bd closed start
    initial
  refine ⟨(rows j).1, fun s _ _ k ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [pieceTyped, pointKind_typedClass]
  · have := (rows (j + 1)).1 s hs
    rw [this]
    push_cast
    ring_nf

#print axioms relabeledKind_lt
#print axioms relabeledKind_typedClass
#print axioms roundBallRow_allTypes_independent
#print axioms pieceRows_independent
#print axioms pointKind_pieceRows_eq

end BaselineAudit
