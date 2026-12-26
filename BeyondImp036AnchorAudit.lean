module

public import BeyondFarCentreAudit
public import GridSeedBfsAudit
public import Imp10SampleAudit
import all GridSeedBfsAudit

set_option autoImplicit false

namespace BeyondImp036Anchor

open Finset BaselineAudit BeyondAudit

section Geometry

@[expose] public def CellNear4 (p q : ℝ × ℝ) : Prop :=
  |(halfUnitCell p).1 - (halfUnitCell q).1| ≤ 4 ∧ |(halfUnitCell p).2 - (halfUnitCell q).2| ≤ 4

public theorem cellNear4_refl (p : ℝ × ℝ) : CellNear4 p p := by
  simp [CellNear4]

public theorem CellNear4.symm {p q : ℝ × ℝ} (h : CellNear4 p q) : CellNear4 q p := by
  unfold CellNear4 at *
  rwa [abs_sub_comm, abs_sub_comm (halfUnitCell q).2]

theorem sq_gt_four_of_floor_gap (x y : ℝ) (gap : 5 ≤ |⌊2 * x⌋ - ⌊2 * y⌋|) :
    4 < (x - y) ^ 2 := by
  have hx := Int.floor_le (2 * x)
  have hx' := Int.lt_floor_add_one (2 * x)
  have hy := Int.floor_le (2 * y)
  have hy' := Int.lt_floor_add_one (2 * y)
  rcases le_abs'.mp gap with h | h
  · have h' : ((⌊2 * x⌋ : ℤ) : ℝ) - ⌊2 * y⌋ ≤ -5 := by exact_mod_cast h
    have : 2 < y - x := by linarith
    nlinarith
  · have h' : (5 : ℝ) ≤ ((⌊2 * x⌋ : ℤ) : ℝ) - ⌊2 * y⌋ := by exact_mod_cast h
    have : 2 < x - y := by linarith
    nlinarith

public theorem two_lt_dist_of_not_cellNear4 {p q : ℝ × ℝ} (h : ¬CellNear4 p q) :
    2 < dist (euclideanCoordinates p) (euclideanCoordinates q) := by
  have key : 4 < squaredSeparation p q := by
    unfold CellNear4 halfUnitCell at h
    simp only [not_and_or, not_le] at h
    unfold squaredSeparation
    rcases h with h | h
    · have := sq_gt_four_of_floor_gap p.1 q.1 (by omega)
      nlinarith [sq_nonneg (p.2 - q.2)]
    · have := sq_gt_four_of_floor_gap p.2 q.2 (by omega)
      nlinarith [sq_nonneg (p.1 - q.1)]
  rw [← euclideanCoordinates_dist_sq] at key
  nlinarith [dist_nonneg (x := euclideanCoordinates p) (y := euclideanCoordinates q)]

end Geometry

section Masked

variable {V : Type*}

@[expose] public noncomputable def maskedBit (point : V → ℝ × ℝ) (M : Bool → Set V) (r : ℕ)
    (eligible : V → Prop) {K : ℕ} (u : Fin K → V) (z : Fin K × Bool) (x : V) : Bool := by
  classical
  exact if eligible (u z.1) then unionBit (thresholdGraph point 1) M r (u z.1, z.2) x else false

public theorem maskedBit_of_eligible {point : V → ℝ × ℝ} {M : Bool → Set V} {r : ℕ}
    {eligible : V → Prop} {K : ℕ} {u : Fin K → V} {z : Fin K × Bool} (h : eligible (u z.1))
    (x : V) :
    maskedBit point M r eligible u z x = unionBit (thresholdGraph point 1) M r (u z.1, z.2) x := by
  classical
  simp [maskedBit, h]

public theorem eligible_of_maskedBit {point : V → ℝ × ℝ} {M : Bool → Set V} {r : ℕ}
    {eligible : V → Prop} {K : ℕ} {u : Fin K → V} {z : Fin K × Bool} {x : V}
    (h : maskedBit point M r eligible u z x = true) : eligible (u z.1) := by
  classical
  by_contra hne
  simp [maskedBit, hne] at h

public theorem dualTraces_congr_rows {I X : Type*} [DecidableEq I] {columns : Finset X}
    {rows : Finset I} {m₁ m₂ : I → X → Bool} (h : ∀ i ∈ rows, ∀ x ∈ columns, m₁ i x = m₂ i x) :
    dualTraces columns rows m₁ = dualTraces columns rows m₂ := by
  unfold dualTraces
  refine Finset.image_congr fun x hx ↦ ?_
  exact Finset.filter_congr fun i hi ↦ by rw [h i hi x hx]

public theorem dualTraces_shatters_mono {I X : Type*} [DecidableEq I] {columns : Finset X}
    {rows sub : Finset I} {mem : I → X → Bool} (h : (dualTraces columns rows mem).Shatters rows)
    (hsub : sub ⊆ rows) : (dualTraces columns sub mem).Shatters sub := by
  apply Finset.shatters_of_forall_subset
  intro t ht
  obtain ⟨x, hx, hiff⟩ := exists_column_of_shatters h (ht.trans hsub)
  refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, bit⟩
    exact (hiff i (hsub hi)).mp bit
  · intro hi
    exact ⟨ht hi, (hiff i (hsub (ht hi))).mpr hi⟩

public theorem eligible_of_shatters {point : V → ℝ × ℝ} {M : Bool → Set V} {r : ℕ}
    {eligible : V → Prop} {K : ℕ} {u : Fin K → V} {columns : Finset V}
    {T : Finset (Fin K × Bool)}
    (hT : (dualTraces columns T (maskedBit point M r eligible u)).Shatters T)
    {z : Fin K × Bool} (hz : z ∈ T) : eligible (u z.1) := by
  obtain ⟨x, -, hiff⟩ := exists_column_of_shatters hT (t := {z}) (by simpa using hz)
  exact eligible_of_maskedBit ((hiff z hz).mpr (Finset.mem_singleton_self z))

public theorem shatters_unionBit_of_eligible {point : V → ℝ × ℝ} {M : Bool → Set V} {r : ℕ}
    {eligible : V → Prop} {K : ℕ} {u : Fin K → V} {columns : Finset V}
    {S : Finset (Fin K × Bool)}
    (hS : (dualTraces columns S (maskedBit point M r eligible u)).Shatters S)
    (elig : ∀ z ∈ S, eligible (u z.1)) :
    (dualTraces columns S (fun z x ↦ unionBit (thresholdGraph point 1) M r
      ((fun z : Fin K × Bool ↦ (u z.1, z.2)) z) x)).Shatters S := by
  rwa [dualTraces_congr_rows (m₂ := fun z x ↦ unionBit (thresholdGraph point 1) M r (u z.1, z.2) x)
    (fun z hz x _ ↦ maskedBit_of_eligible (elig z hz) x)] at hS

public theorem shattered_card_le_eight (point : V → ℝ × ℝ) (M : Bool → Set V) (r : ℕ)
    (eligible : V → Prop) {K : ℕ} (u : Fin K → V) (columns : Finset V)
    (T : Finset (Fin K × Bool))
    (hT : (dualTraces columns T (maskedBit point M r eligible u)).Shatters T) :
    T.card ≤ 8 := by
  have part (b : Bool) : (T.filter fun z ↦ z.2 = b).card ≤ 4 := by
    have hsub : T.filter (fun z ↦ z.2 = b) ⊆ T := Finset.filter_subset _ _
    have hS := dualTraces_shatters_mono hT hsub
    have hS' := shatters_unionBit_of_eligible hS
      (fun z hz ↦ eligible_of_shatters hT (hsub hz))
    have vac : ∀ i ∈ T.filter (fun z ↦ z.2 = b), ∀ j ∈ T.filter (fun z ↦ z.2 = b),
        ((fun z : Fin K × Bool ↦ (u z.1, z.2)) i).2 ≠ ((fun z : Fin K × Bool ↦ (u z.1, z.2)) j).2 →
        NonConflict (thresholdGraph point 1) M ((fun z : Fin K × Bool ↦ (u z.1, z.2)) i)
          ((fun z : Fin K × Bool ↦ (u z.1, z.2)) j) := by
      intro i hi j hj hne
      exact absurd (((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm) hne
    have key := farCentre_shattered_card_le point M r (fun z ↦ (u z.1, z.2)) columns
      (T.filter fun z ↦ z.2 = b) vac
    exact key hS'
  have split := Finset.card_filter_add_card_filter_not (s := T) (fun z ↦ z.2 = true)
  have h1 := part true
  have h2 : (T.filter fun z ↦ ¬z.2 = true).card ≤ 4 := by
    simpa only [Bool.not_eq_true] using part false
  omega

end Masked

section Anchors

variable {V : Type*}

@[expose] public def CellSeparated (point : V → ℝ × ℝ) {K : ℕ} (u : Fin K → V)
    (A : Finset (Fin K)) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ¬CellNear4 (point (u i)) (point (u j))

public theorem exists_maximal_cellSeparated (point : V → ℝ × ℝ) {K : ℕ} (u : Fin K → V)
    (B : Finset (Fin K)) :
    ∃ A ⊆ B, CellSeparated point u A ∧
      ∀ i ∈ B, ∃ a ∈ A, CellNear4 (point (u i)) (point (u a)) := by
  classical
  obtain ⟨A, hA, hmax⟩ := (B.powerset.filter (CellSeparated point u)).exists_max_image
    Finset.card ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset B, by
      simp [CellSeparated]⟩⟩
  obtain ⟨hAB', hsep⟩ := Finset.mem_filter.mp hA
  have hAB : A ⊆ B := Finset.mem_powerset.mp hAB'
  refine ⟨A, hAB, hsep, fun i hi ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hiA : i ∉ A := fun h ↦ hno i h (cellNear4_refl _)
  have sepIns : CellSeparated point u (insert i A) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with ex | xA <;> rcases Finset.mem_insert.mp hy with ey | yA
    · exact absurd (ex.trans ey.symm) hxy
    · subst ex
      exact fun h ↦ hno y yA h
    · subst ey
      exact fun h ↦ hno x xA h.symm
    · exact hsep x xA y yA hxy
  have mem : insert i A ∈ B.powerset.filter (CellSeparated point u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hAB), sepIns⟩
  have := hmax _ mem
  rw [Finset.card_insert_of_notMem hiA] at this
  omega

public theorem shattered_has_four_anchors (point : V → ℝ × ℝ) (M : Bool → Set V) (r : ℕ)
    (eligible : V → Prop) {K : ℕ} (u : Fin K → V) (columns : Finset V)
    (T : Finset (Fin K × Bool))
    (hT : (dualTraces columns T (maskedBit point M r eligible u)).Shatters T) :
    T.card ≤ 8 ∧ ∃ A : Finset (Fin K), A ⊆ T.image Prod.fst ∧ A.card ≤ 4 ∧
      (∀ i ∈ A, eligible (u i)) ∧
      ∀ z ∈ T, eligible (u z.1) ∧ ∃ a ∈ A, CellNear4 (point (u z.1)) (point (u a)) := by
  classical
  obtain ⟨A, hAB, hsep, hcov⟩ := exists_maximal_cellSeparated point u (T.image Prod.fst)
  have tagged : ∀ a ∈ A, ∃ b, (a, b) ∈ T := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hAB ha)
    exact ⟨z.2, hz⟩
  choose! tag htag using tagged
  set S : Finset (Fin K × Bool) := A.image fun a ↦ (a, tag a) with hSdef
  have hST : S ⊆ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact htag a ha
  have hScard : S.card = A.card :=
    Finset.card_image_of_injective _ fun a a' h ↦ (Prod.mk.inj h).1
  have hS := dualTraces_shatters_mono hT hST
  have hS' := shatters_unionBit_of_eligible hS (fun z hz ↦ eligible_of_shatters hT (hST hz))
  have far : ∀ i ∈ S, ∀ j ∈ S,
      ((fun z : Fin K × Bool ↦ (u z.1, z.2)) i).2 ≠ ((fun z : Fin K × Bool ↦ (u z.1, z.2)) j).2 →
      NonConflict (thresholdGraph point 1) M ((fun z : Fin K × Bool ↦ (u z.1, z.2)) i)
        ((fun z : Fin K × Bool ↦ (u z.1, z.2)) j) := by
    intro i hi j hj hne
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hj
    have hne' : a ≠ a' := by
      rintro rfl
      exact hne rfl
    exact nonConflict_of_far M (two_lt_dist_of_not_cellNear4 (hsep a ha a' ha' hne'))
  have key := farCentre_shattered_card_le point M r (fun z ↦ (u z.1, z.2)) columns S far
  refine ⟨shattered_card_le_eight point M r eligible u columns T hT, A, hAB,
    hScard ▸ key hS', fun a ha ↦ eligible_of_shatters hT (htag a ha), fun z hz ↦
    ⟨eligible_of_shatters hT hz, hcov z.1 (Finset.mem_image_of_mem _ hz)⟩⟩

end Anchors

section Counting

variable {R : Type*} [Fintype R] [DecidableEq R]

public theorem card_step [Nonempty R] {K : ℕ} (j : Fin K) (S : (Fin K → R) → Finset R)
    (P : (Fin K → R) → Prop) [DecidablePred P]
    (hS : ∀ u r, S (Function.update u j r) = S u)
    (hP : ∀ u r, P (Function.update u j r) ↔ P u)
    (m : ℕ) (hm : ∀ u, K * (S u).card ≤ m * Fintype.card R) :
    K * (univ.filter fun u ↦ u j ∈ S u ∧ P u).card ≤ m * (univ.filter P).card := by
  set X := univ.filter fun u : Fin K → R ↦ u j ∈ S u ∧ P u with hX
  have swap : (X ×ˢ (univ : Finset R)).card = ((univ.filter P).sigma fun u ↦ S u).card := by
    refine Finset.card_nbij' (fun p ↦ ⟨Function.update p.1 j p.2, p.1 j⟩)
      (fun q ↦ (Function.update q.1 j q.2, q.1 j)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [coe_product, Set.mem_prod, mem_coe, hX, mem_filter, mem_univ, true_and] at hp
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and, hS, hP]
      exact ⟨hp.1.2, hp.1.1⟩
    · intro q hq
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and] at hq
      simp only [coe_product, Set.mem_prod, mem_coe, hX, mem_filter, mem_univ, true_and, hS, hP,
        Function.update_self, and_true]
      exact ⟨hq.2, hq.1⟩
    · intro p _
      simp
    · intro q _
      simp
  have count : Fintype.card R * X.card = ∑ u ∈ univ.filter P, (S u).card := by
    rw [← Finset.card_sigma, ← swap, Finset.card_product, card_univ, mul_comm]
  have pos : 0 < Fintype.card R := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ pos
  calc Fintype.card R * (K * X.card) = ∑ u ∈ univ.filter P, K * (S u).card := by
        rw [← Finset.mul_sum, ← count]; ring
    _ ≤ ∑ _u ∈ univ.filter P, m * Fintype.card R := Finset.sum_le_sum fun u _ ↦ hm u
    _ = Fintype.card R * (m * (univ.filter P).card) := by
        rw [Finset.sum_const, smul_eq_mul]; ring

public theorem card_forall_mem_le [Nonempty R] {K : ℕ} (A : Finset (Fin K))
    (S : (Fin K → R) → Finset R) (hS : ∀ u v, (∀ a ∈ A, u a = v a) → S u = S v)
    (m : ℕ) (hm : ∀ u, K * (S u).card ≤ m * Fintype.card R) (J : Finset (Fin K))
    (disj : Disjoint J A) :
    K ^ J.card * (univ.filter fun u : Fin K → R ↦ ∀ j ∈ J, u j ∈ S u).card ≤
      m ^ J.card * Fintype.card R ^ K := by
  induction J using Finset.induction_on with
  | empty =>
    simp only [card_empty, pow_zero, one_mul]
    refine (Finset.card_le_univ _).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin]
  | insert j J hj ih =>
    rw [Finset.disjoint_insert_left] at disj
    have hjA := disj.1
    have hS' : ∀ u r, S (Function.update u j r) = S u := fun u r ↦
      hS _ _ fun a ha ↦ Function.update_of_ne (by rintro rfl; exact hjA ha) _ _
    have hP : ∀ u r, (∀ x ∈ J, Function.update u j r x ∈ S (Function.update u j r)) ↔
        ∀ x ∈ J, u x ∈ S u := by
      intro u r
      refine forall₂_congr fun x hx ↦ ?_
      rw [hS', Function.update_of_ne (by rintro rfl; exact hj hx)]
    have step := card_step j S (fun u ↦ ∀ x ∈ J, u x ∈ S u) hS' hP m hm
    have ih' := ih disj.2
    have eq : (univ.filter fun u : Fin K → R ↦ ∀ x ∈ insert j J, u x ∈ S u) =
        univ.filter fun u ↦ u j ∈ S u ∧ ∀ x ∈ J, u x ∈ S u := by
      ext u
      simp
    rw [eq, Finset.card_insert_of_notMem hj, pow_succ, pow_succ]
    calc K ^ J.card * K * (univ.filter fun u ↦ u j ∈ S u ∧ ∀ x ∈ J, u x ∈ S u).card
        = K ^ J.card * (K * (univ.filter fun u ↦ u j ∈ S u ∧ ∀ x ∈ J, u x ∈ S u).card) := by
          ring
      _ ≤ K ^ J.card * (m * (univ.filter fun u : Fin K → R ↦ ∀ x ∈ J, u x ∈ S u).card) :=
          Nat.mul_le_mul_left _ step
      _ = m * (K ^ J.card * (univ.filter fun u : Fin K → R ↦ ∀ x ∈ J, u x ∈ S u).card) := by
          ring
      _ ≤ m * (m ^ J.card * Fintype.card R ^ K) := Nat.mul_le_mul_left _ ih'
      _ = m ^ J.card * m * Fintype.card R ^ K := by ring

@[expose] public def AnchorSupported (E : R → Prop) (N : R → Finset R) {K : ℕ} (u : Fin K → R)
    (A : Finset (Fin K)) (T : Finset (Fin K × Bool)) : Prop :=
  ∀ z ∈ T, E (u z.1) ∧ ∃ a ∈ A, u z.1 ∈ N (u a)

public instance AnchorSupported.decidable (E : R → Prop) [DecidablePred E] (N : R → Finset R)
    {K : ℕ} (u : Fin K → R) (A : Finset (Fin K)) (T : Finset (Fin K × Bool)) :
    Decidable (AnchorSupported E N u A T) := by
  unfold AnchorSupported
  infer_instance

@[expose] public def supported (E : R → Prop) [DecidablePred E] (N : R → Finset R) {K : ℕ}
    (P : Finset (Fin K)) (u : Fin K → R) : Finset (Finset (Fin K × Bool)) :=
  (P ×ˢ (univ : Finset Bool)).powerset.filter fun T ↦ T.card ≤ 8 ∧
    ∃ A ∈ P.powerset, A.card ≤ 4 ∧ (∀ a ∈ A, E (u a)) ∧ AnchorSupported E N u A T

@[expose] public def anchorConst (c : ℕ) : ℕ := 5 * 2 ^ 24 * ∑ j ∈ range 9, (4 * c) ^ j

public theorem card_powerset_card_le_four {α : Type*} (P : Finset α) :
    (P.powerset.filter fun A ↦ A.card ≤ 4).card ≤ 5 * (P.card + 1) ^ 4 := by
  classical
  have sub : (P.powerset.filter fun A ↦ A.card ≤ 4) ⊆
      (range 5).biUnion fun i ↦ powersetCard i P := by
    intro A hA
    obtain ⟨hAP, hA4⟩ := mem_filter.mp hA
    exact mem_biUnion.mpr ⟨A.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hAP, rfl⟩⟩
  calc _ ≤ _ := card_le_card sub
    _ ≤ ∑ i ∈ range 5, (powersetCard i P).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range 5, (P.card + 1) ^ 4 := sum_le_sum fun i hi ↦ by
        rw [card_powersetCard]
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) (by have := mem_range.mp hi; omega)))
    _ = 5 * (P.card + 1) ^ 4 := by rw [sum_const, card_range, smul_eq_mul]

public theorem sum_card_anchorSupported_le [Nonempty R] (E : R → Prop) [DecidablePred E]
    (N : R → Finset R) {K : ℕ} (P A : Finset (Fin K)) (hA4 : A.card ≤ 4)
    (c : ℕ) (hN : ∀ s, K * ((N s).filter E).card ≤ c * Fintype.card R) :
    ∑ T ∈ (P ×ˢ (univ : Finset Bool)).powerset.filter (fun T ↦ T.card ≤ 8),
      (univ.filter fun u : Fin K → R ↦ AnchorSupported E N u A T).card ≤
      2 ^ 24 * (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K := by
  classical
  set 𝒯 := (P ×ˢ (univ : Finset Bool)).powerset.filter (fun T ↦ T.card ≤ 8) with h𝒯
  set SA : (Fin K → R) → Finset R := fun u ↦ A.biUnion fun a ↦ (N (u a)).filter E with hSAdef
  have hSA : ∀ u v, (∀ a ∈ A, u a = v a) → SA u = SA v := by
    intro u v h
    exact Finset.biUnion_congr rfl fun a ha ↦ by rw [h a ha]
  have hmSA : ∀ u, K * (SA u).card ≤ (4 * c) * Fintype.card R := by
    intro u
    calc K * (SA u).card ≤ K * ∑ a ∈ A, ((N (u a)).filter E).card :=
          Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ a ∈ A, K * ((N (u a)).filter E).card := mul_sum _ _ _
      _ ≤ ∑ _a ∈ A, c * Fintype.card R := sum_le_sum fun a _ ↦ hN _
      _ = A.card * (c * Fintype.card R) := by rw [sum_const, smul_eq_mul]
      _ ≤ 4 * (c * Fintype.card R) := Nat.mul_le_mul_right _ hA4
      _ = 4 * c * Fintype.card R := by ring
  set g : Finset (Fin K) → ℕ :=
    fun J ↦ (univ.filter fun u : Fin K → R ↦ ∀ j ∈ J, u j ∈ SA u).card with hg
  set Jf : Finset (Fin K × Bool) → Finset (Fin K) := fun T ↦ T.image Prod.fst \ A with hJf
  set 𝒬 := (P \ A).powerset.filter fun J ↦ J.card ≤ 8 with h𝒬
  have le_g : ∀ T, (univ.filter fun u ↦ AnchorSupported E N u A T).card ≤ g (Jf T) := by
    intro T
    apply card_le_card
    intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu ⊢
    intro j hj
    obtain ⟨hjT, -⟩ := mem_sdiff.mp hj
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hjT
    obtain ⟨hE, a, ha, hNa⟩ := hu z hz
    exact mem_biUnion.mpr ⟨a, ha, mem_filter.mpr ⟨hNa, hE⟩⟩
  have maps : ∀ T ∈ 𝒯, Jf T ∈ 𝒬 := by
    intro T hT
    obtain ⟨hTP', hT8⟩ := mem_filter.mp hT
    have hTP := mem_powerset.mp hTP'
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro j hj
      obtain ⟨hjT, hjA⟩ := mem_sdiff.mp hj
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hjT
      exact mem_sdiff.mpr ⟨(mem_product.mp (hTP hz)).1, hjA⟩
    · exact (card_le_card sdiff_subset).trans (card_image_le.trans hT8)
  have fibre : ∀ J ∈ 𝒬, (𝒯.filter fun T ↦ Jf T = J).card ≤ 2 ^ 24 := by
    intro J hJ
    have hJ8 := (mem_filter.mp hJ).2
    have sub : 𝒯.filter (fun T ↦ Jf T = J) ⊆ ((A ∪ J) ×ˢ (univ : Finset Bool)).powerset := by
      intro T hT
      obtain ⟨-, hTJ⟩ := mem_filter.mp hT
      refine mem_powerset.mpr fun z hz ↦ mem_product.mpr ⟨?_, mem_univ _⟩
      by_cases hzA : z.1 ∈ A
      · exact mem_union_left _ hzA
      · refine mem_union_right _ ?_
        rw [← hTJ]
        exact mem_sdiff.mpr ⟨mem_image_of_mem _ hz, hzA⟩
    calc _ ≤ _ := card_le_card sub
      _ = 2 ^ ((A ∪ J).card * 2) := by
          rw [card_powerset, card_product, card_univ, Fintype.card_bool]
      _ ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num)
          (by have := card_union_le A J; omega)
  have sumT : ∑ T ∈ 𝒯, (univ.filter fun u ↦ AnchorSupported E N u A T).card ≤
      2 ^ 24 * ∑ J ∈ 𝒬, g J := by
    calc _ ≤ ∑ T ∈ 𝒯, g (Jf T) := sum_le_sum fun T _ ↦ le_g T
      _ = ∑ J ∈ 𝒬, ∑ T ∈ 𝒯 with Jf T = J, g (Jf T) :=
          (sum_fiberwise_of_maps_to maps _).symm
      _ = ∑ J ∈ 𝒬, (𝒯.filter fun T ↦ Jf T = J).card * g J := by
          refine sum_congr rfl fun J _ ↦ ?_
          rw [sum_congr rfl (fun T hT ↦ by rw [(mem_filter.mp hT).2]), sum_const, smul_eq_mul]
      _ ≤ ∑ J ∈ 𝒬, 2 ^ 24 * g J := sum_le_sum fun J hJ ↦ Nat.mul_le_mul_right _ (fibre J hJ)
      _ = 2 ^ 24 * ∑ J ∈ 𝒬, g J := (mul_sum _ _ _).symm
  have sumJ : ∑ J ∈ 𝒬, g J ≤ (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K := by
    have maps' : ∀ J ∈ 𝒬, J.card ∈ range 9 := fun J hJ ↦
      mem_range.mpr (by have := (mem_filter.mp hJ).2; omega)
    rw [← sum_fiberwise_of_maps_to maps', sum_mul]
    refine sum_le_sum fun j _ ↦ ?_
    have each : ∀ J ∈ 𝒬.filter (fun J ↦ J.card = j),
        K ^ j * g J ≤ (4 * c) ^ j * Fintype.card R ^ K := by
      intro J hJ
      obtain ⟨hJQ, hJc⟩ := mem_filter.mp hJ
      have disj : Disjoint J A :=
        Finset.disjoint_of_subset_left (mem_powerset.mp (mem_filter.mp hJQ).1) sdiff_disjoint
      have := card_forall_mem_le A SA hSA (4 * c) hmSA J disj
      rwa [hJc] at this
    have cardF : (𝒬.filter fun J ↦ J.card = j).card ≤ K ^ j := by
      have sub : 𝒬.filter (fun J ↦ J.card = j) ⊆ powersetCard j (P \ A) := by
        intro J hJ
        obtain ⟨hJQ, hJc⟩ := mem_filter.mp hJ
        exact mem_powersetCard.mpr ⟨mem_powerset.mp (mem_filter.mp hJQ).1, hJc⟩
      calc _ ≤ _ := card_le_card sub
        _ = (P \ A).card.choose j := card_powersetCard _ _
        _ ≤ (P \ A).card ^ j := Nat.choose_le_pow _ _
        _ ≤ K ^ j := Nat.pow_le_pow_left ((card_le_univ _).trans (by simp)) _
    rcases Nat.eq_zero_or_pos (K ^ j) with hK | hK
    · have empty : 𝒬.filter (fun J ↦ J.card = j) = ∅ := card_eq_zero.mp (by omega)
      rw [empty, sum_empty]
      exact Nat.zero_le _
    · apply Nat.le_of_mul_le_mul_left _ hK
      calc K ^ j * ∑ J ∈ 𝒬 with J.card = j, g J = ∑ J ∈ 𝒬 with J.card = j, K ^ j * g J :=
            mul_sum _ _ _
        _ ≤ ∑ _J ∈ 𝒬.filter (fun J ↦ J.card = j), (4 * c) ^ j * Fintype.card R ^ K :=
            sum_le_sum each
        _ = (𝒬.filter fun J ↦ J.card = j).card * ((4 * c) ^ j * Fintype.card R ^ K) := by
            rw [sum_const, smul_eq_mul]
        _ ≤ K ^ j * ((4 * c) ^ j * Fintype.card R ^ K) := Nat.mul_le_mul_right _ cardF
  calc _ ≤ 2 ^ 24 * ∑ J ∈ 𝒬, g J := sumT
    _ ≤ 2 ^ 24 * ((∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K) :=
        Nat.mul_le_mul_left _ sumJ
    _ = 2 ^ 24 * (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K := by ring

public theorem sum_card_supported_le [Nonempty R] (E : R → Prop) [DecidablePred E]
    (N : R → Finset R) {K : ℕ} (P : Finset (Fin K)) (c : ℕ)
    (hN : ∀ s, K * ((N s).filter E).card ≤ c * Fintype.card R) :
    ∑ u : Fin K → R, (supported E N P u).card ≤
      anchorConst c * (P.card + 1) ^ 4 * Fintype.card R ^ K := by
  classical
  set 𝒜 := P.powerset.filter fun A : Finset (Fin K) ↦ A.card ≤ 4 with h𝒜
  set 𝒯 := (P ×ˢ (univ : Finset Bool)).powerset.filter (fun T ↦ T.card ≤ 8) with h𝒯
  have cover : ∀ u, (supported E N P u).card ≤
      ∑ A ∈ 𝒜, (𝒯.filter fun T ↦ AnchorSupported E N u A T).card := by
    intro u
    refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
    intro T hT
    simp only [supported, mem_filter] at hT
    obtain ⟨hTP, h8, A, hAP, hA4, -, hsup⟩ := hT
    exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hAP, hA4⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨hTP, h8⟩, hsup⟩⟩
  have swap : ∑ u : Fin K → R, ∑ A ∈ 𝒜, (𝒯.filter fun T ↦ AnchorSupported E N u A T).card =
      ∑ A ∈ 𝒜, ∑ T ∈ 𝒯, (univ.filter fun u : Fin K → R ↦ AnchorSupported E N u A T).card := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun A _ ↦ ?_
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have perA : ∀ A ∈ 𝒜,
      ∑ T ∈ 𝒯, (univ.filter fun u : Fin K → R ↦ AnchorSupported E N u A T).card ≤
        2 ^ 24 * (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K := by
    intro A hA
    obtain ⟨-, hA4⟩ := mem_filter.mp hA
    exact sum_card_anchorSupported_le E N P A hA4 c hN
  calc ∑ u : Fin K → R, (supported E N P u).card
      ≤ ∑ u : Fin K → R, ∑ A ∈ 𝒜, (𝒯.filter fun T ↦ AnchorSupported E N u A T).card :=
        sum_le_sum fun u _ ↦ cover u
    _ = _ := swap
    _ ≤ ∑ _A ∈ 𝒜, 2 ^ 24 * (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K := sum_le_sum perA
    _ = 𝒜.card * (2 ^ 24 * (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ 5 * (P.card + 1) ^ 4 * (2 ^ 24 * (∑ j ∈ range 9, (4 * c) ^ j) * Fintype.card R ^ K) :=
        Nat.mul_le_mul_right _ (card_powerset_card_le_four P)
    _ = anchorConst c * (P.card + 1) ^ 4 * Fintype.card R ^ K := by
        unfold anchorConst
        ring

public theorem uavg_card_supported_le [Nonempty R] (E : R → Prop) [DecidablePred E]
    (N : R → Finset R) {K : ℕ} (P : Finset (Fin K)) (c : ℕ)
    (hN : ∀ s, K * ((N s).filter E).card ≤ c * Fintype.card R) :
    ImproveAudit.uavg (fun u : Fin K → R ↦ ((supported E N P u).card : ℝ)) ≤
      anchorConst c * (P.card + 1) ^ 4 := by
  have h := sum_card_supported_le E N P c hN
  have h' : (∑ u : Fin K → R, ((supported E N P u).card : ℝ)) ≤
      (anchorConst c : ℝ) * (P.card + 1) ^ 4 * (Fintype.card R : ℝ) ^ K := by
    exact_mod_cast h
  have pos : (0 : ℝ) < (Fintype.card R : ℝ) ^ K := by
    have : 0 < Fintype.card R := Fintype.card_pos
    positivity
  unfold ImproveAudit.uavg
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_le_iff₀ pos]
  exact h'

end Counting

section D2

variable {V : Type*} [Fintype V] [DecidableEq V]

@[expose] public noncomputable def cellNbhd (point : V → ℝ × ℝ) (s : V) : Finset V := by
  classical
  exact univ.filter fun v ↦ CellNear4 (point v) (point s)

omit [DecidableEq V] in
public theorem mem_cellNbhd {point : V → ℝ × ℝ} {s v : V} :
    v ∈ cellNbhd point s ↔ CellNear4 (point v) (point s) := by
  classical
  simp [cellNbhd]

public theorem card_cellNbhd_eligible_le (point : V → ℝ × ℝ) (eligible : V → Prop)
    [DecidablePred eligible] {K : ℕ}
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ eligible v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V)
    (s : V) :
    K * ((cellNbhd point s).filter eligible).card ≤ 81 * Fintype.card V := by
  set box : Finset (ℤ × ℤ) := Icc ((halfUnitCell (point s)).1 - 4) ((halfUnitCell (point s)).1 + 4) ×ˢ
    Icc ((halfUnitCell (point s)).2 - 4) ((halfUnitCell (point s)).2 + 4) with hbox
  have sub : (cellNbhd point s).filter eligible ⊆
      box.biUnion fun c ↦ univ.filter fun v ↦ eligible v ∧ halfUnitCell (point v) = c := by
    intro v hv
    obtain ⟨hvN, hve⟩ := mem_filter.mp hv
    obtain ⟨h1, h2⟩ := mem_cellNbhd.mp hvN
    obtain ⟨a1, b1⟩ := abs_le.mp h1
    obtain ⟨a2, b2⟩ := abs_le.mp h2
    refine mem_biUnion.mpr ⟨halfUnitCell (point v), ?_, mem_filter.mpr ⟨mem_univ _, hve, rfl⟩⟩
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have cardBox : box.card = 81 := by
    rw [hbox, card_product, Int.card_Icc, Int.card_Icc]
    have e1 : (halfUnitCell (point s)).1 + 4 + 1 - ((halfUnitCell (point s)).1 - 4) = 9 := by ring
    have e2 : (halfUnitCell (point s)).2 + 4 + 1 - ((halfUnitCell (point s)).2 - 4) = 9 := by ring
    rw [e1, e2]
    rfl
  calc K * ((cellNbhd point s).filter eligible).card
      ≤ K * ∑ c ∈ box, (univ.filter fun v ↦ eligible v ∧ halfUnitCell (point v) = c).card :=
        Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ c ∈ box, K * (univ.filter fun v ↦ eligible v ∧ halfUnitCell (point v) = c).card :=
        mul_sum _ _ _
    _ ≤ ∑ _c ∈ box, Fintype.card V := sum_le_sum fun c _ ↦ occ c
    _ = 81 * Fintype.card V := by rw [sum_const, cardBox, smul_eq_mul]

public theorem shatters_own_of_shatters {I X : Type*} [DecidableEq I] {columns : Finset X}
    {rows T : Finset I} {mem : I → X → Bool} (h : (dualTraces columns rows mem).Shatters T)
    (hT : T ⊆ rows) : (dualTraces columns T mem).Shatters T := by
  apply Finset.shatters_of_forall_subset
  intro t ht
  obtain ⟨s, hs, hTs⟩ := h ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
  rw [← hTs]
  ext i
  simp only [Finset.mem_filter, Finset.mem_inter]
  constructor
  · rintro ⟨hi, bit⟩
    exact ⟨hi, hT hi, bit⟩
  · rintro ⟨hi, -, bit⟩
    exact ⟨hi, bit⟩

public theorem card_dualTraces_le_card_supported (point : V → ℝ × ℝ) (M : Bool → Set V)
    (r : ℕ) (eligible : V → Prop) [DecidablePred eligible] {K : ℕ} (u : Fin K → V)
    (columns : Finset V) (P : Finset (Fin K)) :
    (dualTraces columns (P ×ˢ (univ : Finset Bool)) (maskedBit point M r eligible u)).card ≤
      (supported eligible (cellNbhd point) P u).card := by
  refine (Finset.card_le_card_shatterer _).trans (Finset.card_le_card ?_)
  intro T hT
  have hsh := Finset.mem_shatterer.mp hT
  have hTP : T ⊆ P ×ˢ (univ : Finset Bool) := by
    obtain ⟨t, ht, hTt⟩ := hsh.exists_superset
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht
    exact hTt.trans (Finset.filter_subset _ _)
  have own := shatters_own_of_shatters hsh hTP
  obtain ⟨h8, A, hAT, hA4, hAe, hcov⟩ :=
    shattered_has_four_anchors point M r eligible u columns T own
  have hAP : A ⊆ P := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hAT ha)
    exact (Finset.mem_product.mp (hTP hz)).1
  unfold supported
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTP, h8, A,
    Finset.mem_powerset.mpr hAP, hA4, hAe, fun z hz ↦ ?_⟩
  obtain ⟨he, a, ha, hnear⟩ := hcov z hz
  exact ⟨he, a, ha, mem_cellNbhd.mpr hnear⟩

public theorem d2_uavg_card_dualTraces_le [Nonempty V] (point : V → ℝ × ℝ) (M : Bool → Set V)
    (r : ℕ) (eligible : V → Prop) [DecidablePred eligible] (columns : Finset V) {K : ℕ}
    (P : Finset (Fin K))
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ eligible v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V) :
    ImproveAudit.uavg (fun u : Fin K → V ↦
        ((dualTraces columns (P ×ˢ (univ : Finset Bool)) (maskedBit point M r eligible u)).card
          : ℝ)) ≤
      anchorConst 81 * (P.card + 1) ^ 4 :=
  (ImproveAudit.uavg_mono fun u ↦ by
      exact_mod_cast card_dualTraces_le_card_supported point M r eligible u columns P).trans
    (uavg_card_supported_le eligible (cellNbhd point) P 81
      (card_cellNbhd_eligible_le point eligible occ))

@[expose] public def prefixRows (K k : ℕ) : Finset (Fin K × Bool) :=
  (univ.filter fun i : Fin K ↦ i.val < k) ×ˢ (univ : Finset Bool)

public theorem d2_uavg_prefix_traces_le [Nonempty V] (point : V → ℝ × ℝ) (M : Bool → Set V)
    (r : ℕ) (eligible : V → Prop) [DecidablePred eligible] (columns : Finset V) {K k : ℕ}
    (hk : k ≤ K)
    (occ : ∀ c : ℤ × ℤ,
      K * (univ.filter fun v ↦ eligible v ∧ halfUnitCell (point v) = c).card ≤ Fintype.card V) :
    ImproveAudit.uavg (fun u : Fin K → V ↦
        ((dualTraces columns (prefixRows K k) (maskedBit point M r eligible u)).card : ℝ)) ≤
      anchorConst 81 * (k + 1) ^ 4 := by
  have h := d2_uavg_card_dualTraces_le point M r eligible columns
    (univ.filter fun i : Fin K ↦ i.val < k) occ
  have hcard : (univ.filter fun i : Fin K ↦ i.val < k).card = k := by
    rw [Fin.card_filter_val_lt]
    omega
  rw [hcard] at h
  exact h

end D2

end BeyondImp036Anchor

#print axioms BeyondImp036Anchor.CellNear4.symm
#print axioms BeyondImp036Anchor.cellNear4_refl
#print axioms BeyondImp036Anchor.two_lt_dist_of_not_cellNear4
#print axioms BeyondImp036Anchor.maskedBit_of_eligible
#print axioms BeyondImp036Anchor.eligible_of_maskedBit
#print axioms BeyondImp036Anchor.dualTraces_congr_rows
#print axioms BeyondImp036Anchor.dualTraces_shatters_mono
#print axioms BeyondImp036Anchor.eligible_of_shatters
#print axioms BeyondImp036Anchor.shatters_unionBit_of_eligible
#print axioms BeyondImp036Anchor.shattered_card_le_eight
#print axioms BeyondImp036Anchor.exists_maximal_cellSeparated
#print axioms BeyondImp036Anchor.shattered_has_four_anchors
#print axioms BeyondImp036Anchor.card_step
#print axioms BeyondImp036Anchor.card_forall_mem_le
#print axioms BeyondImp036Anchor.card_powerset_card_le_four
#print axioms BeyondImp036Anchor.sum_card_anchorSupported_le
#print axioms BeyondImp036Anchor.sum_card_supported_le
#print axioms BeyondImp036Anchor.uavg_card_supported_le
#print axioms BeyondImp036Anchor.mem_cellNbhd
#print axioms BeyondImp036Anchor.card_cellNbhd_eligible_le
#print axioms BeyondImp036Anchor.shatters_own_of_shatters
#print axioms BeyondImp036Anchor.card_dualTraces_le_card_supported
#print axioms BeyondImp036Anchor.d2_uavg_card_dualTraces_le
#print axioms BeyondImp036Anchor.d2_uavg_prefix_traces_le
