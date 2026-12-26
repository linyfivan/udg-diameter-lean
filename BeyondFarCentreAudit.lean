module

public import Imp21MixedVCAudit
public import TypedVCAudit
import all TypedWalkAudit
import all GeometryAudit

namespace BeyondAudit

open BaselineAudit
open scoped ENat

variable {V : Type*} {point : V → ℝ × ℝ}

local notation "𝔾" => thresholdGraph point 1

public theorem typed_crossing {ML MR : Set V} {a c c' d : V} {k : ℕ}
    (P : LastTickTrajectory 𝔾 ML c a k) (Q : LastTickTrajectory 𝔾 MR c' d k)
    (contact : (P.geometricTrace ∩ Q.geometricTrace).Nonempty) :
    HasTypedLastTick 𝔾 MR c d k ∨ HasTypedLastTick 𝔾 ML c' a k ∨
      (∃ p ∈ ML, (𝔾).edist c p ≤ k ∧ (𝔾).edist p a ≤ 1 ∧ (𝔾).edist p d ≤ 1) ∨
      (∃ q ∈ MR, (𝔾).edist c' q ≤ k ∧ (𝔾).edist q d ≤ 1 ∧ (𝔾).edist q a ≤ 1) := by
  let P' : LastTickTrajectory 𝔾 {P.vertex k, Q.vertex k} c a k :=
    ⟨P.vertex, P.start, Or.inl rfl, P.finish, P.step⟩
  let Q' : LastTickTrajectory 𝔾 {P.vertex k, Q.vertex k} c' d k :=
    ⟨Q.vertex, Q.start, Or.inr rfl, Q.finish, Q.step⟩
  have hit : (P'.geometricTrace ∩ Q'.geometricTrace).Nonempty := contact
  have pM : P.vertex k ∈ ML := P.typed
  have qM : Q.vertex k ∈ MR := Q.typed
  have pa : (𝔾).edist (P.vertex k) a ≤ 1 := by simpa only [P.finish] using P.step k le_rfl
  have qd : (𝔾).edist (Q.vertex k) d ≤ 1 := by simpa only [Q.finish] using Q.step k le_rfl
  have cp : (𝔾).edist c (P.vertex k) ≤ k := by
    simpa only [Nat.zero_add, P.start] using P.edist_le 0 k (by omega)
  have cq : (𝔾).edist c' (Q.vertex k) ≤ k := by
    simpa only [Nat.zero_add, Q.start] using Q.edist_le 0 k (by omega)
  rcases P'.crossed_of_trace_contact Q' hit with ⟨w, hw, walk, fin⟩ | ⟨w, hw, walk, fin⟩
  · rcases hw with h | h <;> subst h
    · exact Or.inr (Or.inr (Or.inl ⟨_, pM, walkWithStays_iff_edist_le.mp walk, pa,
        SimpleGraph.edist_le_one_iff_adj_or_eq.mpr fin.symm⟩))
    · exact Or.inl ⟨_, qM, walk, fin⟩
  · rcases hw with h | h <;> subst h
    · exact Or.inr (Or.inl ⟨_, pM, walk, fin⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨_, qM, walkWithStays_iff_edist_le.mp walk, qd,
        SimpleGraph.edist_le_one_iff_adj_or_eq.mpr fin.symm⟩))

@[expose] public def UnionRow (G : SimpleGraph V) (M : Bool → Set V) (k : ℕ) (ρ : V × Bool)
    (x : V) : Prop :=
  HasTypedLastTick G (M ρ.2) x ρ.1 k

@[expose] public noncomputable def unionBit (G : SimpleGraph V) (M : Bool → Set V) (k : ℕ)
    (ρ : V × Bool) (x : V) : Bool := by
  classical
  exact decide (UnionRow G M k ρ x)

public theorem unionBit_iff {G : SimpleGraph V} {M : Bool → Set V} {k : ℕ} {ρ : V × Bool}
    {x : V} : unionBit G M k ρ x = true ↔ UnionRow G M k ρ x := by
  classical
  simp only [unionBit, decide_eq_true_eq]

@[expose] public def IsPort (G : SimpleGraph V) (M : Bool → Set V) (ρ : V × Bool) (w : V) :
    Prop :=
  w ∈ M ρ.2 ∧ G.edist w ρ.1 ≤ 1

@[expose] public def NonConflict (G : SimpleGraph V) (M : Bool → Set V) (ρ σ : V × Bool) :
    Prop :=
  (∀ w, IsPort G M ρ w → ¬G.edist w σ.1 ≤ 1) ∧ (∀ w, IsPort G M σ w → ¬G.edist w ρ.1 ≤ 1)

public theorem NonConflict.symm {G : SimpleGraph V} {M : Bool → Set V} {ρ σ : V × Bool}
    (h : NonConflict G M ρ σ) : NonConflict G M σ ρ :=
  ⟨h.2, h.1⟩

public theorem not_nonConflict_of_same_center {G : SimpleGraph V} {M : Bool → Set V}
    {ρ σ : V × Bool} (same : ρ.1 = σ.1) {w : V} (hw : IsPort G M ρ w) :
    ¬NonConflict G M ρ σ :=
  fun h ↦ h.1 w hw (same ▸ hw.2)

public theorem unionRow_port {G : SimpleGraph V} {M : Bool → Set V} {k : ℕ} {ρ : V × Bool}
    {x : V} (hx : UnionRow G M k ρ x) : ∃ w, IsPort G M ρ w := by
  obtain ⟨w, hw, -, fin⟩ := hx
  exact ⟨w, hw, SimpleGraph.edist_le_one_iff_adj_or_eq.mpr fin.symm⟩

public theorem farCentre_not_pairRealized (point : V → ℝ × ℝ) (M : Bool → Set V) (k : ℕ)
    (row : Fin 5 → V × Bool)
    (nonConflict : ∀ i j, (row i).2 ≠ (row j).2 → NonConflict (thresholdGraph point 1) M
      (row i) (row j))
    (column : Fin 5 → Fin 5 → V)
    (realized : ∀ i j, i < j → ∀ l,
      UnionRow (thresholdGraph point 1) M k (row l) (column i j) ↔ l = i ∨ l = j) :
    False := by
  let G := thresholdGraph point 1
  have paths (i j : Fin 5) (h : i < j) :
      Nonempty (LastTickTrajectory G (M (row i).2) (column i j) (row i).1 k ×
        LastTickTrajectory G (M (row j).2) (column i j) (row j).1 k) := by
    obtain ⟨left⟩ := ((realized i j h i).mpr (Or.inl rfl)).exists_trajectory
    obtain ⟨right⟩ := ((realized i j h j).mpr (Or.inr rfl)).exists_trajectory
    exact ⟨(left, right)⟩
  let w (i j : Fin 5) (h : i < j) := (paths i j h).some
  have routes (i j : Fin 5) (h : i < j) := exists_pair_route_mixed (w i j h).1 (w i j h).2
  choose route covered using routes
  obtain ⟨i, j, u, v, ij, uv, hiu, hiv, hju, hjv, z, hz₁, hz₂⟩ :=
    k5PolygonalContact (fun i ↦ euclideanCoordinates (point (row i).1))
      (fun i j h ↦ route i j h)

  have cross {p q f g u v : Fin 5} (fg : f < g) (uv : u < v)
      (qf : q ≠ f) (qg : q ≠ g) (pu : p ≠ u) (pv : p ≠ v)
      (P : LastTickTrajectory G (M (row p).2) (column f g) (row p).1 k)
      (Q : LastTickTrajectory G (M (row q).2) (column u v) (row q).1 k)
      (hit : (P.geometricTrace ∩ Q.geometricTrace).Nonempty) : False := by
    have outQ (h : UnionRow G M k (row q) (column f g)) : False :=
      ((realized f g fg q).mp h).elim qf qg
    have outP (h : UnionRow G M k (row p) (column u v)) : False :=
      ((realized u v uv p).mp h).elim pu pv
    rcases typed_crossing P Q hit with h | h | ⟨p', hp, cp, pa, pd⟩ | ⟨q', hq, cq, qd, qa⟩
    · exact outQ h
    · exact outP h
    · by_cases same : (row p).2 = (row q).2
      · exact outQ (hasTypedLastTick_of_pred (same ▸ hp) cp pd)
      · exact (nonConflict p q same).1 p' ⟨hp, pa⟩ pd
    · by_cases same : (row p).2 = (row q).2
      · exact outP (hasTypedLastTick_of_pred (same ▸ hq) cq qa)
      · exact (nonConflict p q same).2 q' ⟨hq, qd⟩ qa
  rcases covered i j ij hz₁ with zl | zl <;> rcases covered u v uv hz₂ with zr | zr
  · exact cross ij uv hiu.symm hju.symm hiu hiv (w i j ij).1 (w u v uv).1 ⟨z, zl, zr⟩
  · exact cross ij uv hiv.symm hjv.symm hiu hiv (w i j ij).1 (w u v uv).2 ⟨z, zl, zr⟩
  · exact cross ij uv hiu.symm hju.symm hju hjv (w i j ij).2 (w u v uv).1 ⟨z, zl, zr⟩
  · exact cross ij uv hiv.symm hjv.symm hju hjv (w i j ij).2 (w u v uv).2 ⟨z, zl, zr⟩

public theorem farCentre_shattered_card_le {I : Type*} [DecidableEq I] (point : V → ℝ × ℝ)
    (M : Bool → Set V) (k : ℕ) (row : I → V × Bool) (columns : Finset V) (rows : Finset I)
    (nonConflict : ∀ i ∈ rows, ∀ j ∈ rows, (row i).2 ≠ (row j).2 →
      NonConflict (thresholdGraph point 1) M (row i) (row j))
    (shatters : (dualTraces columns rows
      (fun i x ↦ unionBit (thresholdGraph point 1) M k (row i) x)).Shatters rows) :
    rows.card ≤ 4 := by
  classical
  by_contra! large
  have enough : 5 ≤ Fintype.card rows := by rw [Fintype.card_coe]; omega
  let embed : Fin 5 ↪ rows :=
    (Fin.castLEEmb enough).trans (Fintype.equivFin rows).symm.toEmbedding
  let sample (i : Fin 5) : I := (embed i).val
  have distinct : Function.Injective sample := fun _ _ h ↦ embed.injective (Subtype.ext h)
  have inRows (i : Fin 5) : sample i ∈ rows := (embed i).property
  have witness (i j : Fin 5) : ∃ x : V, ∀ l : Fin 5,
      UnionRow (thresholdGraph point 1) M k (row (sample l)) x ↔ l = i ∨ l = j := by
    obtain ⟨x, -, hx⟩ := exists_column_of_shatters shatters (t := {sample i, sample j}) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact inRows i
      · exact inRows j)
    refine ⟨x, fun l ↦ ?_⟩
    rw [← unionBit_iff, hx _ (inRows l)]
    simp only [Finset.mem_insert, Finset.mem_singleton, distinct.eq_iff]
  choose column realized using witness
  exact farCentre_not_pairRealized point M k (fun i ↦ row (sample i))
    (fun i j h ↦ nonConflict _ (inRows i) _ (inRows j) h) column
    (fun i j _ l ↦ realized i j l)

public theorem farCentre_dualTraceBound {I : Type*} [DecidableEq I] (point : V → ℝ × ℝ)
    (M : Bool → Set V) (k : ℕ) (row : I → V × Bool) (columns : Finset V)
    (nonConflict : ∀ i j, (row i).2 ≠ (row j).2 →
      NonConflict (thresholdGraph point 1) M (row i) (row j)) :
    DualTraceBound columns (fun i x ↦ unionBit (thresholdGraph point 1) M k (row i) x) 5 4 :=
  dualTraceBound_of_shattered_card columns _ 4 fun rows h ↦
    farCentre_shattered_card_le point M k row columns rows
      (fun i _ j _ hij ↦ nonConflict i j hij) h

public theorem farCentre_set_dualTraceBound [DecidableEq V] (point : V → ℝ × ℝ)
    (M : Bool → Set V) (k : ℕ) (R : Set (V × Bool)) (columns : Finset V)
    (nonConflict : ∀ ρ ∈ R, ∀ σ ∈ R, ρ.2 ≠ σ.2 → NonConflict (thresholdGraph point 1) M ρ σ) :
    DualTraceBound columns
      (fun (ρ : R) x ↦ unionBit (thresholdGraph point 1) M k ρ.val x) 5 4 :=
  farCentre_dualTraceBound point M k Subtype.val columns
    fun ρ σ h ↦ nonConflict ρ.val ρ.property σ.val σ.property h

public theorem nonConflict_of_far (M : Bool → Set V) {ρ σ : V × Bool}
    (far : 2 < dist (euclideanCoordinates (point ρ.1)) (euclideanCoordinates (point σ.1))) :
    NonConflict (thresholdGraph point 1) M ρ σ := by
  have near {w : V} (h₁ : (𝔾).edist w ρ.1 ≤ 1) (h₂ : (𝔾).edist w σ.1 ≤ 1) : False := by
    have d₁ := (thresholdGraph_edist_le_one_iff point w ρ.1).mp h₁
    have d₂ := (thresholdGraph_edist_le_one_iff point w σ.1).mp h₂
    have t := dist_triangle (euclideanCoordinates (point ρ.1)) (euclideanCoordinates (point w))
      (euclideanCoordinates (point σ.1))
    have c := dist_comm (euclideanCoordinates (point ρ.1)) (euclideanCoordinates (point w))
    linarith
  exact ⟨fun w hw h ↦ near hw.2 h, fun w hw h ↦ near h hw.2⟩

public theorem farCentre_set_dualTraceBound_of_far [DecidableEq V] (point : V → ℝ × ℝ)
    (M : Bool → Set V) (k : ℕ) (R : Set (V × Bool)) (columns : Finset V)
    (far : ∀ ρ ∈ R, ∀ σ ∈ R, ρ.2 ≠ σ.2 →
      2 < dist (euclideanCoordinates (point ρ.1)) (euclideanCoordinates (point σ.1))) :
    DualTraceBound columns
      (fun (ρ : R) x ↦ unionBit (thresholdGraph point 1) M k ρ.val x) 5 4 :=
  farCentre_set_dualTraceBound point M k R columns
    fun ρ hρ σ hσ h ↦ nonConflict_of_far M (far ρ hρ σ hσ h)

public theorem unitDisk_farCentre_dualTraceBound {n : ℕ} (point : UDG.Spec.Input n)
    (M : Bool → Set (Fin n)) (k : ℕ) (R : Set (Fin n × Bool)) (columns : Finset (Fin n))
    (nonConflict : ∀ ρ ∈ R, ∀ σ ∈ R, ρ.2 ≠ σ.2 →
      NonConflict (UDG.Spec.unitDiskGraph point) M ρ σ) :
    DualTraceBound columns
      (fun (ρ : R) x ↦ unionBit (UDG.Spec.unitDiskGraph point) M k ρ.val x) 5 4 := by
  rw [unitDiskGraph_eq_threshold] at nonConflict ⊢
  exact farCentre_set_dualTraceBound _ M k R columns nonConflict

public theorem unitDisk_nonConflict_of_far {n : ℕ} (point : UDG.Spec.Input n)
    (M : Bool → Set (Fin n)) {ρ σ : Fin n × Bool}
    (far : 4 < dist (euclideanCoordinates (point ρ.1)) (euclideanCoordinates (point σ.1))) :
    NonConflict (UDG.Spec.unitDiskGraph point) M ρ σ := by
  rw [unitDiskGraph_eq_threshold]
  apply nonConflict_of_far
  have half := euclideanCoordinates_dist_sq (halfCoordinates (point ρ.1))
    (halfCoordinates (point σ.1))
  rw [squaredSeparation_half, ← euclideanCoordinates_dist_sq] at half
  have nonneg := dist_nonneg (x := euclideanCoordinates (halfCoordinates (point ρ.1)))
    (y := euclideanCoordinates (halfCoordinates (point σ.1)))
  nlinarith

public theorem unitDisk_farCentre_dualTraceBound_of_far {n : ℕ} (point : UDG.Spec.Input n)
    (M : Bool → Set (Fin n)) (k : ℕ) (R : Set (Fin n × Bool)) (columns : Finset (Fin n))
    (far : ∀ ρ ∈ R, ∀ σ ∈ R, ρ.2 ≠ σ.2 →
      4 < dist (euclideanCoordinates (point ρ.1)) (euclideanCoordinates (point σ.1))) :
    DualTraceBound columns
      (fun (ρ : R) x ↦ unionBit (UDG.Spec.unitDiskGraph point) M k ρ.val x) 5 4 :=
  unitDisk_farCentre_dualTraceBound point M k R columns
    fun ρ hρ σ hσ h ↦ unitDisk_nonConflict_of_far point M (far ρ hρ σ hσ h)

end BeyondAudit

#print axioms BeyondAudit.typed_crossing
#print axioms BeyondAudit.farCentre_not_pairRealized
#print axioms BeyondAudit.farCentre_shattered_card_le
#print axioms BeyondAudit.farCentre_dualTraceBound
#print axioms BeyondAudit.farCentre_set_dualTraceBound
#print axioms BeyondAudit.nonConflict_of_far
#print axioms BeyondAudit.farCentre_set_dualTraceBound_of_far
#print axioms BeyondAudit.unitDisk_farCentre_dualTraceBound
#print axioms BeyondAudit.unitDisk_nonConflict_of_far
#print axioms BeyondAudit.unitDisk_farCentre_dualTraceBound_of_far
