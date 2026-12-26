module

public import BaseNPTarget15
public import BeyondBaseNPMergeSafeAudit
public import Bfs74CellAudit
public import Grow74QueryLoopAudit
import all Bfs74CellAudit
import all GridSeedBfsAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace UDG.Ram.BaseNPGeomClass

open UDG.Ram BaselineAudit Set BaseNPLift BaseNPEnvelope BaseNPMergeSafe BaseNPTarget

@[expose] public noncomputable def leaves {n : ℕ} (point : UDG.Spec.Input n) : Set ℝ :=
  realLeaves constants15_8 (wordWidth 96 n) point

@[expose] public noncomputable def projClass {n : ℕ} (point : UDG.Spec.Input n) (i j : ℤ) :
    Set (ℝ × ℝ) :=
  Set.range fun v ↦ (cellTransverse i j (halfCoordinates (point v)),
    cellForward i j (halfCoordinates (point v)))

@[expose] public def radiusSq (i j : ℤ) : ℝ := (i : ℝ) ^ 2 + (j : ℝ) ^ 2

@[expose] public noncomputable def inputSlab {n : ℕ} (point : UDG.Spec.Input n) (i j : ℤ)
    (q : Fin n) : ℝ × ℝ :=
  cellTransverseSlab i j (halfUnitCell (halfCoordinates (point q)))

@[expose] public noncomputable def slabEnds {n : ℕ} (point : UDG.Spec.Input n) (i j : ℤ)
    (q : Fin n) : Set ℝ :=
  {(inputSlab point i j q).1, (inputSlab point i j q).2}

@[expose] public def GeomPremises (L : Set ℝ) (d e : ℕ) (S : Set (ℝ × ℝ)) (E : Set ℝ)
    (R lo : ℝ) : Prop :=
  (∀ p ∈ S, p.1 ∈ Adm L d ∧ p.2 ∈ Adm L d) ∧ R ∈ Adm L d ∧ E ⊆ Adm L e ∧
    (2 : ℝ) ∈ Adm L d ∧ (4 : ℝ) ∈ Adm L d ∧ lo ∈ Adm L e

public theorem mergeDepth_3_8 : mergeDepth 3 8 = 19 := rfl

section Adm

variable {n : ℕ} {point : UDG.Spec.Input n}

private theorem up {L : Set ℝ} {d e : ℕ} {x : ℝ} (hx : x ∈ Adm L d) (h : d ≤ e) : x ∈ Adm L e :=
  Adm.mono L h hx

private theorem leaf {L : Set ℝ} {x : ℝ} (h : x ∈ L) (d : ℕ) : x ∈ Adm L d :=
  Adm.mono L (Nat.zero_le d) h

public theorem rat_mem_leaves {q : ℚ} (hq : q ∈ constants15_8) : (q : ℝ) ∈ leaves point :=
  .inl (.inr ⟨q, hq, rfl⟩)

public theorem int_mem_constants {k : ℤ} (lo : -2 ≤ k) (hi : k ≤ 3) :
    ((k : ℚ)) ∈ constants15_8 := by
  unfold constants15_8
  interval_cases k <;> norm_num

public theorem int_mem_leaves {k : ℤ} (lo : -2 ≤ k) (hi : k ≤ 3) : (k : ℝ) ∈ leaves point := by
  have := rat_mem_leaves (point := point) (int_mem_constants lo hi)
  simpa using this

public theorem two_mem_leaves : (2 : ℝ) ∈ leaves point := by
  simpa using int_mem_leaves (point := point) (k := 2) (by norm_num) (by norm_num)

public theorem four_mem_leaves : (4 : ℝ) ∈ leaves point := by
  have := rat_mem_leaves (point := point) (q := 4) (by unfold constants15_8; norm_num)
  simpa using this

public theorem quarter_mem_leaves : (1 / 4 : ℝ) ∈ leaves point := by
  have := rat_mem_leaves (point := point) (q := 1 / 4) (by unfold constants15_8; norm_num)
  simpa using this

public theorem coord_mem_leaves (v : Fin n) :
    (point v).1 ∈ leaves point ∧ (point v).2 ∈ leaves point :=
  ⟨.inl (.inl ⟨v, .inl rfl⟩), .inl (.inl ⟨v, .inr rfl⟩)⟩

public theorem half_adm (v : Fin n) :
    (halfCoordinates (point v)).1 ∈ Adm (leaves point) 1 ∧
      (halfCoordinates (point v)).2 ∈ Adm (leaves point) 1 :=
  ⟨Adm.div_mem (leaf (coord_mem_leaves v).1 0) (leaf two_mem_leaves 0),
    Adm.div_mem (leaf (coord_mem_leaves v).2 0) (leaf two_mem_leaves 0)⟩

private theorem proj_adm {L : Set ℝ} {m : ℕ} {i j : ℤ} {p : ℝ × ℝ}
    (hi : (i : ℝ) ∈ L) (hj : (j : ℝ) ∈ L) (hnj : -(j : ℝ) ∈ L)
    (h1 : p.1 ∈ Adm L m) (h2 : p.2 ∈ Adm L m) :
    cellTransverse i j p ∈ Adm L (m + 2) ∧ cellForward i j p ∈ Adm L (m + 2) := by
  unfold cellTransverse cellForward
  exact ⟨Adm.add_mem (Adm.mul_mem (leaf hnj m) h1) (Adm.mul_mem (leaf hi m) h2),
    Adm.add_mem (Adm.mul_mem (leaf hi m) h1) (Adm.mul_mem (leaf hj m) h2)⟩

private theorem coeff_leaves {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) :
    (i : ℝ) ∈ leaves point ∧ (j : ℝ) ∈ leaves point ∧ -(j : ℝ) ∈ leaves point := by
  refine ⟨int_mem_leaves (by omega) (by omega), int_mem_leaves (by omega) (by omega), ?_⟩
  have := int_mem_leaves (point := point) (k := -j) (by omega) (by omega)
  simpa using this

public theorem projClass_adm {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) :
    ∀ p ∈ projClass point i j, p.1 ∈ Adm (leaves point) 3 ∧ p.2 ∈ Adm (leaves point) 3 := by
  rintro _ ⟨v, rfl⟩
  obtain ⟨li, lj, lnj⟩ := coeff_leaves (point := point) hi hj
  exact proj_adm li lj lnj (half_adm v).1 (half_adm v).2

public theorem radiusSq_adm {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) :
    radiusSq i j ∈ Adm (leaves point) 3 := by
  obtain ⟨li, lj, -⟩ := coeff_leaves (point := point) hi hj
  unfold radiusSq
  rw [pow_two, pow_two]
  exact up (Adm.add_mem (Adm.mul_mem (leaf li 0) (leaf li 0))
    (Adm.mul_mem (leaf lj 0) (leaf lj 0))) (by norm_num)

public theorem inputSlab_adm {i j : ℤ} (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) (q : Fin n) :
    (inputSlab point i j q).1 ∈ Adm (leaves point) 8 ∧
      (inputSlab point i j q).2 ∈ Adm (leaves point) 8 := by
  obtain ⟨li, lj, lnj⟩ := coeff_leaves (point := point) hi hj
  have two := two_mem_leaves (point := point)
  obtain ⟨h1, h2⟩ := half_adm (point := point) q

  have c1 : ((halfUnitCell (halfCoordinates (point q))).1 : ℝ) ∈ Adm (leaves point) 3 := by
    unfold halfUnitCell
    exact Adm.floor_mem (Adm.mul_mem (leaf two 1) h1)
  have c2 : ((halfUnitCell (halfCoordinates (point q))).2 : ℝ) ∈ Adm (leaves point) 3 := by
    unfold halfUnitCell
    exact Adm.floor_mem (Adm.mul_mem (leaf two 1) h2)

  have m1 : (halfUnitCellCenter (halfUnitCell (halfCoordinates (point q)))).1 ∈
      Adm (leaves point) 5 :=
    Adm.add_mem (Adm.div_mem c1 (leaf two 3)) (leaf quarter_mem_leaves 4)
  have m2 : (halfUnitCellCenter (halfUnitCell (halfCoordinates (point q)))).2 ∈
      Adm (leaves point) 5 :=
    Adm.add_mem (Adm.div_mem c2 (leaf two 3)) (leaf quarter_mem_leaves 4)

  have mid := (proj_adm li lj lnj m1 m2).1

  have ai : |(i : ℝ)| ∈ leaves point := by
    have := int_mem_leaves (point := point) (k := |i|) (by have := abs_nonneg i; omega)
      (by rcases abs_cases i with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)
    simpa using this
  have aj : |(j : ℝ)| ∈ leaves point := by
    have := int_mem_leaves (point := point) (k := |j|) (by have := abs_nonneg j; omega)
      (by rcases abs_cases j with ⟨h, -⟩ | ⟨h, -⟩ <;> omega)
    simpa using this
  have width : cellTransverseHalfWidth i j ∈ Adm (leaves point) 2 :=
    Adm.div_mem (Adm.add_mem (leaf ai 0) (leaf aj 0)) (leaf four_mem_leaves 1)
  exact ⟨Adm.sub_mem mid (up width (by norm_num)), Adm.add_mem mid (up width (by norm_num))⟩

public theorem geomPremises_uniform (point : UDG.Spec.Input n) {i j : ℤ}
    (hi : -2 ≤ i ∧ i ≤ 2) (hj : -2 ≤ j ∧ j ≤ 2) (q : Fin n) :
    GeomPremises (leaves point) 3 8 (projClass point i j) (slabEnds point i j q) (radiusSq i j)
      (inputSlab point i j q).1 ∧
    (inputSlab point i j q).1 ∈ slabEnds point i j q ∧
    (inputSlab point i j q).2 ∈ slabEnds point i j q := by
  obtain ⟨e1, e2⟩ := inputSlab_adm (point := point) hi hj q
  refine ⟨⟨projClass_adm hi hj, radiusSq_adm hi hj, ?_, leaf two_mem_leaves 3,
    leaf four_mem_leaves 3, e1⟩, .inl rfl, .inr rfl⟩
  rintro x (rfl | rfl)
  · exact e1
  · exact e2

end Adm

public theorem cbPairMerge_gen_of_geom {w : ℕ} {L : Set ℝ} {d e : ℕ} {S : Set (ℝ × ℝ)}
    {E : Set ℝ} {H W aE aC bE bC se sc scrCap : ℕ} {wantMin : Bool}
    {R lo hi : ℝ} {f g : ℝ → ℝ} {A B : List (ℝ × (ℝ × ℝ))} {σ : Store w}
    (order : H + 18 ≤ W)
    (aEAbove : W + 17 ≤ aE) (aCAbove : W + 17 ≤ aC) (bEAbove : W + 17 ≤ bE) (bCAbove : W + 17 ≤ bC)
    (aEBelow : aE + A.length ≤ se) (aCBelow : aC + 2 * A.length ≤ se)
    (bEBelow : bE + B.length ≤ se) (bCBelow : bC + 2 * B.length ≤ se)
    (scrOrdered : se + scrCap ≤ sc) (fits : sc + 2 * scrCap < 2 ^ w)
    (room : 2 * (A.length + B.length) ≤ scrCap)
    (aValid : arcEndListValid (representsLowerHeight R f) lo hi A)
    (bValid : arcEndListValid (representsLowerHeight R g) lo hi B)
    (loCell : σ.memory (BitVec.ofNat w H) = some (.real lo))
    (radiusCell : σ.memory (BitVec.ofNat w (H + 1)) = some (.real R))
    (aCount : σ.memory (BitVec.ofNat w (H + 2)) = some (.word (BitVec.ofNat w A.length)))
    (aEnds : σ.memory (BitVec.ofNat w (H + 3)) = some (.word (BitVec.ofNat w aE)))
    (aCenters : σ.memory (BitVec.ofNat w (H + 4)) = some (.word (BitVec.ofNat w aC)))
    (bCount : σ.memory (BitVec.ofNat w (H + 5)) = some (.word (BitVec.ofNat w B.length)))
    (bEnds : σ.memory (BitVec.ofNat w (H + 6)) = some (.word (BitVec.ofNat w bE)))
    (bCenters : σ.memory (BitVec.ofNat w (H + 7)) = some (.word (BitVec.ofNat w bC)))
    (seCell : σ.memory (BitVec.ofNat w (H + 8)) = some (.word (BitVec.ofNat w se)))
    (scCell : σ.memory (BitVec.ofNat w (H + 9)) = some (.word (BitVec.ofNat w sc)))
    (aWords : ArcRecordWords σ.memory aE aC A) (bWords : ArcRecordWords σ.memory bE bC B)
    (geom : GeomPremises L d e S E R lo)
    (goodA : GoodPieces S E R A) (goodB : GoodPieces S E R B) :
    GeneratesAt (Adm L (mergeDepth d e)) (cbPairMerge wantMin H W) σ :=
  cbPairMerge_gen order aEAbove aCAbove bEAbove bCAbove aEBelow aCBelow bEBelow bCBelow
    scrOrdered fits room aValid bValid loCell radiusCell aCount aEnds aCenters bCount bEnds
    bCenters seCell scCell aWords bWords geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2.1
    geom.2.2.2.2.2 goodA goodB

@[expose] public def bfsI (o : ℕ) : ℤ := 2 - ((o / 5 : ℕ) : ℤ)

@[expose] public def bfsJ (o : ℕ) : ℤ := 2 - ((o % 5 : ℕ) : ℤ)

public theorem bfs_coeff_bounds {o : ℕ} (ho : o ∈ cl74Offs) :
    (-2 ≤ bfsI o ∧ bfsI o ≤ 2) ∧ (-2 ≤ bfsJ o ∧ bfsJ o ≤ 2) ∧ (bfsI o ≠ 0 ∨ bfsJ o ≠ 0) := by
  obtain ⟨o25, o12⟩ := cl74Offs_mem.mp ho
  unfold bfsI bfsJ
  omega

public theorem bfs_coeff_consts {o : ℕ} (ho : o ∈ cl74Offs) :
    (((bfsI o : ℤ) : ℚ)) ∈ constants15_8 ∧ (((bfsJ o : ℤ) : ℚ)) ∈ constants15_8 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, -⟩ := bfs_coeff_bounds ho
  exact ⟨int_mem_constants (by omega) (by omega), int_mem_constants (by omega) (by omega)⟩

public theorem inputAt_unique {w n base : ℕ} {m : Mem w} {p p' : Fin n → ℝ × ℝ}
    (h : InputAt m base p) (h' : InputAt m base p') : p = p' := by
  funext v
  obtain ⟨a, b⟩ := bq74_coords h v
  obtain ⟨a', b'⟩ := bq74_coords h' v
  rw [a] at a'
  rw [b] at b'
  simp only [Option.some.injEq, Value.real.injEq] at a' b'
  exact Prod.ext a' b'

public theorem bfsOffset_geom {n : ℕ} (point : UDG.Spec.Input n) {D : CellDict74 n}
    (valid : D.Valid fun v ↦ halfCoordinates (point v)) (c : Fin D.C) {o : ℕ}
    (ho : o ∈ cl74Offs) (hnz : D.nbr c o ≠ 0) (mask dist : Fin n → ℕ) (lay : ℕ) :
    ∃ t : Fin D.C, D.nbr c o = (t : ℕ) + 1 ∧ tgt74 D c o = [t] ∧
      D.cellAt t = gridOffsetCell (D.cellAt c) o ∧
      ∃ q : Fin n, halfUnitCell (halfCoordinates (point q)) = D.cellAt t ∧
        (-2 ≤ bfsI o ∧ bfsI o ≤ 2) ∧ (-2 ≤ bfsJ o ∧ bfsJ o ≤ 2) ∧
        (bfsI o ≠ 0 ∨ bfsJ o ≠ 0) ∧
        (∀ x ∈ (cellReds74 D mask dist c lay).map (fun r ↦
            (cellTransverse (bfsI o) (bfsJ o) (halfCoordinates (point r)),
              cellForward (bfsI o) (bfsJ o) (halfCoordinates (point r)))),
          x ∈ projClass point (bfsI o) (bfsJ o)) ∧
        (bfsI o : ℝ) ^ 2 + (bfsJ o : ℝ) ^ 2 = radiusSq (bfsI o) (bfsJ o) ∧
        cellTransverseSlab (bfsI o) (bfsJ o) (D.cellAt t) = inputSlab point (bfsI o) (bfsJ o) q ∧
        GeomPremises (leaves point) 3 8 (projClass point (bfsI o) (bfsJ o))
          (slabEnds point (bfsI o) (bfsJ o) q) (radiusSq (bfsI o) (bfsJ o))
          (cellTransverseSlab (bfsI o) (bfsJ o) (D.cellAt t)).1 ∧
        (cellTransverseSlab (bfsI o) (bfsJ o) (D.cellAt t)).2 ∈
          slabEnds point (bfsI o) (bfsJ o) q := by
  obtain ⟨hi, hj, dis⟩ := bfs_coeff_bounds ho
  obtain ⟨t, ht, htgt⟩ := tgt74_eq_of_ne hnz
  have cellT : D.cellAt t = gridOffsetCell (D.cellAt c) o :=
    (tgt74_mem valid).mp (by rw [htgt]; exact List.mem_singleton_self t)
  obtain ⟨q, hq⟩ := valid.cellOf_surj t
  have qcell : halfUnitCell (halfCoordinates (point q)) = D.cellAt t := by
    rw [← valid.cellAt_cellOf q, hq]
  have slab : cellTransverseSlab (bfsI o) (bfsJ o) (D.cellAt t) =
      inputSlab point (bfsI o) (bfsJ o) q := by
    rw [← qcell]; rfl
  obtain ⟨g, -, e2⟩ := geomPremises_uniform point hi hj q
  refine ⟨t, ht, htgt, cellT, q, qcell, hi, hj, dis, ?_, rfl, slab, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨r, rfl⟩
  · rw [slab]; exact g
  · rw [slab]; exact e2

theorem bc74Off_geom {n Δ : ℕ} (point : UDG.Spec.Input n) {X : Bc74 n}
    {m0 : Mem (wordWidth 96 n)} (S : Bc74Start X Δ m0)
    (hIn : InputAt m0 (regionBase n .input) fun v ↦ halfCoordinates (point v))
    {o : ℕ} (ho : o ∈ cl74Offs) (hnz : X.D.nbr X.c o ≠ 0) :
    X.point = (fun v ↦ halfCoordinates (point v)) ∧
    ∃ t : Fin X.D.C, X.D.nbr X.c o = (t : ℕ) + 1 ∧ tgt74 X.D X.c o = [t] ∧
      ∃ q : Fin n, halfUnitCell (X.point q) = X.D.cellAt t ∧
        (-2 ≤ bfsI o ∧ bfsI o ≤ 2) ∧ (-2 ≤ bfsJ o ∧ bfsJ o ≤ 2) ∧
        (∀ x ∈ X.reds.map (fun r ↦
            (cellTransverse (bfsI o) (bfsJ o) (X.point r), cellForward (bfsI o) (bfsJ o) (X.point r))),
          x ∈ projClass point (bfsI o) (bfsJ o)) ∧
        GeomPremises (leaves point) 3 8 (projClass point (bfsI o) (bfsJ o))
          (slabEnds point (bfsI o) (bfsJ o) q) (radiusSq (bfsI o) (bfsJ o))
          (cellTransverseSlab (bfsI o) (bfsJ o) (X.D.cellAt t)).1 ∧
        (cellTransverseSlab (bfsI o) (bfsJ o) (X.D.cellAt t)).2 ∈
          slabEnds point (bfsI o) (bfsJ o) q := by
  have hpt : X.point = fun v ↦ halfCoordinates (point v) := inputAt_unique S.input hIn
  have valid := S.valid
  rw [hpt] at valid
  obtain ⟨t, ht, htgt, -, q, qcell, hi, hj, -, reds, -, -, g, e2⟩ :=
    bfsOffset_geom point valid X.c ho hnz X.mask X.dist X.i
  refine ⟨hpt, t, ht, htgt, q, by rw [hpt]; exact qcell, hi, hj, ?_, g, e2⟩
  rw [hpt]
  exact reds

@[expose] public def q5CoeffSet : Set ℚ := {-2, -1, 0, 1, 2, 3}

public theorem q5CoeffSet_subset : q5CoeffSet ⊆ constants15_8 := by
  intro x hx
  simp only [q5CoeffSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  unfold constants15_8
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

public theorem q5_active_bounds {r : ℕ} (pos : 0 < r) (le : r ≤ 25) :
    (-2 ≤ offsetI74 (25 - r) ∧ offsetI74 (25 - r) ≤ 2) ∧
      (-2 ≤ offsetJ74 (25 - r) ∧ offsetJ74 (25 - r) ≤ 2) := by
  unfold offsetI74 offsetJ74
  omega

public theorem q5_head_bounds {r : ℕ} (le : r ≤ 25) :
    (-2 ≤ offsetI74 (25 - r) ∧ offsetI74 (25 - r) ≤ 3) ∧
      (-2 ≤ offsetJ74 (25 - r) ∧ offsetJ74 (25 - r) ≤ 2) := by
  unfold offsetI74 offsetJ74
  omega

public theorem q5_terminal : offsetI74 (25 - 0) = 3 ∧ offsetJ74 (25 - 0) = -2 ∧
    ¬ (offsetI74 (25 - 0) ≤ 2) := by
  unfold offsetI74 offsetJ74
  omega

public theorem q5GroupInv_coeffs {n : ℕ} {C C1 ε : ℝ} {m0 : Mem (wordWidth 96 n)}
    {ctx : Section74Context n} {L : StaticData74 n} {g : Fin L.G} {row : Fin n → List (ℕ × ℕ)}
    {D bT kT : ℕ} {prev : Fin n → Set (Fin n)} {order : Fin n ≃ Fin n} {ground : Finset (Fin n)}
    {rows0 : List (List (ℕ × ℕ))} {a0 r : ℕ} {m : Mem (wordWidth 96 n)} {a : ℕ}
    (inv : Q5GroupInv C C1 ε m0 ctx L g row D bT kT prev order ground rows0 a0 r m a)
    (point : UDG.Spec.Input n) :
    ∃ i j : ℤ, m (BitVec.ofNat (wordWidth 96 n) 161) = some (.real (i : ℝ)) ∧
      m (BitVec.ofNat (wordWidth 96 n) 162) = some (.real (j : ℝ)) ∧
      i = offsetI74 (25 - r) ∧ j = offsetJ74 (25 - r) ∧
      (i : ℚ) ∈ q5CoeffSet ∧ (j : ℚ) ∈ q5CoeffSet ∧
      (i : ℝ) ∈ leaves point ∧ (j : ℝ) ∈ leaves point ∧
      (0 < r → (-2 ≤ i ∧ i ≤ 2) ∧ (-2 ≤ j ∧ j ≤ 2)) := by
  obtain ⟨le, -, c161, c162, -⟩ := inv
  obtain ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩ := q5_head_bounds le
  have mem : ∀ k : ℤ, -2 ≤ k → k ≤ 3 → (k : ℚ) ∈ q5CoeffSet := fun k h1 h2 ↦ by
    simp only [q5CoeffSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    interval_cases k <;> norm_num
  exact ⟨_, _, c161, c162, rfl, rfl, mem _ i1 i2, mem _ j1 (by omega),
    int_mem_leaves i1 i2, int_mem_leaves j1 (by omega), fun pos ↦ q5_active_bounds pos le⟩

public theorem offset_zero_regression :
    (bfsI 0, bfsJ 0) = (2, 2) ∧ (offsetI74 0, offsetJ74 0) = (-2, -2) := by
  unfold bfsI bfsJ offsetI74 offsetJ74
  decide

public theorem bfs_eq_neg_q5 (o : ℕ) : bfsI o = -offsetI74 o ∧ bfsJ o = -offsetJ74 o := by
  unfold bfsI bfsJ offsetI74 offsetJ74
  omega

public theorem bfs_q5_conventions_differ :
    ¬ ∀ o ∈ cl74Offs, (bfsI o, bfsJ o) = (offsetI74 o, offsetJ74 o) := by
  intro h
  have := h 0 (cl74Offs_mem.mpr ⟨by norm_num, by norm_num⟩)
  rw [offset_zero_regression.1, offset_zero_regression.2] at this
  simp at this

public theorem adm_finite' {L : Set ℝ} (fin : L.Finite) (D : ℕ) : (Adm L D).Finite :=
  adm_finite fin D

public theorem exists_int_not_mem_adm {L : Set ℝ} (fin : L.Finite) (D : ℕ) :
    ∃ i : ℤ, (i : ℝ) ∉ Adm L D := by
  by_contra h
  simp only [not_exists, not_not] at h
  have inf : (Set.range fun i : ℤ ↦ (i : ℝ)).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  exact inf ((adm_finite fin D).subset (by rintro _ ⟨i, rfl⟩; exact h i))

public theorem exists_int_not_mem_adm_leaves {n : ℕ} (point : UDG.Spec.Input n) (D : ℕ) :
    ∃ i : ℤ, (i : ℝ) ∉ Adm (leaves point) D := by
  refine exists_int_not_mem_adm (realLeaves_finite ?_ _ point) D
  unfold constants15_8
  exact Set.toFinite _

#print axioms geomPremises_uniform
#print axioms cbPairMerge_gen_of_geom
#print axioms bfsOffset_geom
#print axioms bc74Off_geom
#print axioms q5GroupInv_coeffs
#print axioms q5_active_bounds
#print axioms q5_head_bounds
#print axioms q5_terminal
#print axioms offset_zero_regression
#print axioms bfs_q5_conventions_differ
#print axioms exists_int_not_mem_adm
#print axioms exists_int_not_mem_adm_leaves

end UDG.Ram.BaseNPGeomClass
