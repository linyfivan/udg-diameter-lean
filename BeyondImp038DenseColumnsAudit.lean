module

public import BeyondImp036DenseAudit
public import BeyondImp038VariableTickAudit
import all GeometryAudit

set_option autoImplicit false

namespace BeyondImp038DenseColumns

open Finset BaselineAudit BeyondAudit BeyondImp033D BeyondImp036Dense

variable {V : Type*}

@[expose] public noncomputable def pairColumn (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    (x s : V) : Bool × Bool :=
  open Classical in
  (decide (x ∈ signedTypedBall G M₁ r s), decide (x ∈ signedTypedBall G M₂ r s))

@[expose] public noncomputable def restrictedPairColumn (G : SimpleGraph V) (M₁ M₂ : Set V)
    (S : Finset V) (r : ℤ) (x : V) : V → Bool × Bool :=
  fun s ↦ open Classical in if s ∈ S then pairColumn G M₁ M₂ r x s else (false, false)

@[expose] public noncomputable def pairColumns (G : SimpleGraph V) (M₁ M₂ : Set V)
    (S : Finset V) (R : Finset ℤ) (C : Finset V) : Finset (V → Bool × Bool) :=
  open Classical in
  (R ×ˢ C).image fun z ↦ restrictedPairColumn G M₁ M₂ S z.1 z.2

@[expose] public def zeroColumn : V → Bool × Bool := fun _ ↦ (false, false)

@[expose] public noncomputable def liveColumn (G : SimpleGraph V) (M₁ M₂ : Set V)
    (S : Finset V) : V → Bool × Bool :=
  fun s ↦ open Classical in
    if s ∈ S then (decide (Live G M₁ s), decide (Live G M₂ s)) else (false, false)

public theorem restrictedPairColumn_eq_iff (G : SimpleGraph V) (M₁ M₂ : Set V) (S : Finset V)
    {r r' : ℤ} {x x' : V} :
    restrictedPairColumn G M₁ M₂ S r x = restrictedPairColumn G M₁ M₂ S r' x' ↔
      ∀ s ∈ S, pairColumn G M₁ M₂ r x s = pairColumn G M₁ M₂ r' x' s := by
  constructor
  · intro h s hs
    have := congrFun h s
    simpa [restrictedPairColumn, hs] using this
  · intro h
    funext s
    by_cases hs : s ∈ S
    · simp [restrictedPairColumn, hs, h s hs]
    · simp [restrictedPairColumn, hs]

public theorem mem_pairColumns {G : SimpleGraph V} {M₁ M₂ : Set V} {S : Finset V}
    {R : Finset ℤ} {C : Finset V} {f : V → Bool × Bool} :
    f ∈ pairColumns G M₁ M₂ S R C ↔
      ∃ r ∈ R, ∃ x ∈ C, restrictedPairColumn G M₁ M₂ S r x = f := by
  classical
  unfold pairColumns
  simp only [mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨r, x, ⟨hr, hx⟩, rfl⟩
    exact ⟨r, hr, x, hx, rfl⟩
  · rintro ⟨r, hr, x, hx, rfl⟩
    exact ⟨r, x, ⟨hr, hx⟩, rfl⟩

public theorem card_pairColumns_le_trace {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (S : Finset V) (R : Finset ℤ) (C : Finset V) :
    (pairColumns (thresholdGraph point 1) M₁ M₂ S R C).card ≤ 25 * (S.card + 1) ^ 8 := by
  classical
  let G := thresholdGraph point 1
  let bit (M : Set V) : V → V × ℤ → Bool := fun s z ↦ open Classical in
    decide (z.1 ∈ signedTypedBall G M z.2 s)
  let T (M : Set V) := dualTraces (C ×ˢ R) S (bit M)
  have h₁ : (T M₁).card ≤ 5 * (S.card + 1) ^ 4 :=
    BeyondImp038VariableTick.signedTypedTrace_variableRadius point M₁ (C ×ˢ R) S
  have h₂ : (T M₂).card ≤ 5 * (S.card + 1) ^ 4 :=
    BeyondImp038VariableTick.signedTypedTrace_variableRadius point M₂ (C ×ˢ R) S
  let φ : Finset V × Finset V → V → Bool × Bool := fun p s ↦ (decide (s ∈ p.1), decide (s ∈ p.2))
  have sub : pairColumns G M₁ M₂ S R C ⊆ (T M₁ ×ˢ T M₂).image φ := by
    intro f hf
    obtain ⟨r, hr, x, hx, rfl⟩ := mem_pairColumns.mp hf
    have hz : (x, r) ∈ C ×ˢ R := mem_product.mpr ⟨hx, hr⟩
    refine mem_image.mpr ⟨(S.filter fun s ↦ bit M₁ s (x, r) = true,
      S.filter fun s ↦ bit M₂ s (x, r) = true), mem_product.mpr
      ⟨mem_image.mpr ⟨(x, r), hz, rfl⟩, mem_image.mpr ⟨(x, r), hz, rfl⟩⟩, ?_⟩
    funext s
    by_cases hs : s ∈ S
    · simp only [φ, mem_filter, hs, true_and, restrictedPairColumn, ite_true, pairColumn, bit,
        decide_eq_true_eq]
    · simp [φ, hs, restrictedPairColumn]
  calc (pairColumns G M₁ M₂ S R C).card ≤ ((T M₁ ×ˢ T M₂).image φ).card := card_le_card sub
    _ ≤ (T M₁ ×ˢ T M₂).card := card_image_le
    _ = (T M₁).card * (T M₂).card := card_product _ _
    _ ≤ (5 * (S.card + 1) ^ 4) * (5 * (S.card + 1) ^ 4) := Nat.mul_le_mul h₁ h₂
    _ = 25 * (S.card + 1) ^ 8 := by ring

public theorem live_of_mem_signedTypedBall {G : SimpleGraph V} {M : Set V} {r : ℤ} {s x : V}
    (hx : x ∈ signedTypedBall G M r s) : Live G M s := by
  have hr : 0 < r := hx.1
  rw [signedTypedBall_eq_iUnion G M hr s] at hx
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop] at hx
  obtain ⟨w, ⟨hwM, hws⟩, -⟩ := hx
  exact ⟨w, hwM, hws⟩

public theorem restrictedPairColumn_of_not_active (G : SimpleGraph V) (M₁ M₂ : Set V)
    (S : Finset V) {a : V} (near : ∀ s ∈ S, G.edist a s ≤ 1) {r : ℤ} {x : V}
    (hx : x ∉ activeShell G a r) :
    restrictedPairColumn G M₁ M₂ S r x = zeroColumn ∨
      restrictedPairColumn G M₁ M₂ S r x = liveColumn G M₁ M₂ S := by
  classical
  rcases deep_or_far_of_not_active hx with deep | far
  · right
    have bitEq (M : Set V) (s : V) (hs : s ∈ S) :
        x ∈ signedTypedBall G M r s ↔ Live G M s :=
      ⟨live_of_mem_signedTypedBall, fun l ↦ mem_signedTypedBall_of_deep G M (near s hs) l deep⟩
    funext s
    by_cases hs : s ∈ S
    · simp only [restrictedPairColumn, liveColumn, hs, ite_true, pairColumn, Prod.mk.injEq]
      exact ⟨decide_eq_decide.mpr (bitEq M₁ s hs), decide_eq_decide.mpr (bitEq M₂ s hs)⟩
    · simp [restrictedPairColumn, liveColumn, hs]
  · left
    funext s
    by_cases hs : s ∈ S
    · simp [restrictedPairColumn, zeroColumn, hs, pairColumn,
        not_mem_signedTypedBall_of_far G M₁ (near s hs) far,
        not_mem_signedTypedBall_of_far G M₂ (near s hs) far]
    · simp [restrictedPairColumn, zeroColumn, hs]

open Classical in

public theorem card_pairColumns_le_active (G : SimpleGraph V) (M₁ M₂ : Set V) (S : Finset V)
    (R : Finset ℤ) (C : Finset V) {a : V} (near : ∀ s ∈ S, G.edist a s ≤ 1) :
    (pairColumns G M₁ M₂ S R C).card ≤ 4 * C.card + 2 := by
  let act : Finset (V → Bool × Bool) := R.biUnion fun r ↦
    (C.filter fun x ↦ x ∈ activeShell G a r).image (restrictedPairColumn G M₁ M₂ S r)
  have sub : pairColumns G M₁ M₂ S R C ⊆ act ∪ {zeroColumn, liveColumn G M₁ M₂ S} := by
    intro f hf
    obtain ⟨r, hr, x, hx, rfl⟩ := mem_pairColumns.mp hf
    by_cases ha : x ∈ activeShell G a r
    · exact mem_union_left _ (mem_biUnion.mpr ⟨r, hr, mem_image.mpr
        ⟨x, mem_filter.mpr ⟨hx, ha⟩, rfl⟩⟩)
    · refine mem_union_right _ ?_
      rcases restrictedPairColumn_of_not_active G M₁ M₂ S near ha with h | h <;> simp [h]
  have hact : act.card ≤ 4 * C.card :=
    calc act.card ≤ ∑ r ∈ R, ((C.filter fun x ↦ x ∈ activeShell G a r).image
          (restrictedPairColumn G M₁ M₂ S r)).card := card_biUnion_le
      _ ≤ ∑ r ∈ R, (C.filter fun x ↦ x ∈ activeShell G a r).card :=
          sum_le_sum fun _ _ ↦ card_image_le
      _ ≤ 4 * C.card := sum_card_activeShell_le G a R C
  calc (pairColumns G M₁ M₂ S R C).card ≤ (act ∪ {zeroColumn, liveColumn G M₁ M₂ S}).card :=
        card_le_card sub
    _ ≤ act.card + ({zeroColumn, liveColumn G M₁ M₂ S} : Finset (V → Bool × Bool)).card :=
        card_union_le _ _
    _ ≤ 4 * C.card + 2 := Nat.add_le_add hact card_le_two

public theorem card_pairColumns_le_min {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (S : Finset V) (R : Finset ℤ) (C : Finset V) {a : V}
    (near : ∀ s ∈ S, (thresholdGraph point 1).edist a s ≤ 1) :
    (pairColumns (thresholdGraph point 1) M₁ M₂ S R C).card ≤
      min (4 * C.card + 2) (25 * (S.card + 1) ^ 8) :=
  le_min (card_pairColumns_le_active _ M₁ M₂ S R C near)
    (card_pairColumns_le_trace point M₁ M₂ S R C)

public theorem card_pairColumns_le_min_cell {V : Type*} [DecidableEq V] (point : V → ℝ × ℝ)
    (M₁ M₂ : Set V) (S : Finset V) (R : Finset ℤ) (C : Finset V) {a : V}
    (cell : ∀ s ∈ S, halfUnitCell (point s) = halfUnitCell (point a)) :
    (pairColumns (thresholdGraph point 1) M₁ M₂ S R C).card ≤
      min (4 * C.card + 2) (25 * (S.card + 1) ^ 8) :=
  card_pairColumns_le_min point M₁ M₂ S R C fun s hs ↦
    edist_le_one_of_halfUnitCell_eq point (cell s hs).symm

private theorem linePoint_edist_zero_one :
    (thresholdGraph BeyondImp038VariableTick.linePoint 1).edist 0 1 ≤ 1 := by
  have adj : (thresholdGraph BeyondImp038VariableTick.linePoint 1).Adj 0 1 :=
    ⟨by decide, by norm_num [squaredSeparation, BeyondImp038VariableTick.linePoint]⟩
  rw [SimpleGraph.edist_eq_one_iff_adj.mpr adj]

public theorem pairColumns_example_two_le :
    (∀ s ∈ ({0, 1} : Finset (Fin 3)),
      (thresholdGraph BeyondImp038VariableTick.linePoint 1).edist 0 s ≤ 1) ∧
    restrictedPairColumn (thresholdGraph BeyondImp038VariableTick.linePoint 1) Set.univ ∅
      {0, 1} 3 0 0 = (true, false) ∧
    2 ≤ (pairColumns (thresholdGraph BeyondImp038VariableTick.linePoint 1) Set.univ ∅
      {0, 1} {0, 3} {0}).card := by
  classical
  let G := thresholdGraph BeyondImp038VariableTick.linePoint 1
  have near : ∀ s ∈ ({0, 1} : Finset (Fin 3)), G.edist 0 s ≤ 1 := by
    intro s hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp
    · exact linePoint_edist_zero_one
  have deep : DeepInside G 0 3 0 := ⟨0, by simp, by norm_num⟩
  have live : Live G Set.univ 0 := ⟨0, Set.mem_univ _, Or.inl rfl⟩
  have mem0 : (0 : Fin 3) ∈ signedTypedBall G Set.univ 3 0 :=
    mem_signedTypedBall_of_deep G Set.univ (by simp) live deep
  have notLive : ¬Live G (∅ : Set (Fin 3)) 0 := by
    rintro ⟨w, hw, -⟩
    exact hw
  have val : restrictedPairColumn G Set.univ ∅ {0, 1} 3 0 0 = (true, false) := by
    simp only [restrictedPairColumn, mem_insert, mem_singleton, true_or, ite_true, pairColumn,
      Prod.mk.injEq]
    exact ⟨decide_eq_true mem0,
      decide_eq_false fun h ↦ notLive (live_of_mem_signedTypedBall h)⟩
  have zero : restrictedPairColumn G Set.univ ∅ {0, 1} 0 0 = zeroColumn := by
    funext s
    simp [restrictedPairColumn, pairColumn, zeroColumn, signedTypedBall]
  refine ⟨near, val, ?_⟩
  have m₁ : zeroColumn ∈ pairColumns G Set.univ ∅ {0, 1} {0, 3} {0} :=
    mem_pairColumns.mpr ⟨0, by simp, 0, by simp, zero⟩
  have m₂ : restrictedPairColumn G Set.univ ∅ {0, 1} 3 0 ∈
      pairColumns G Set.univ ∅ {0, 1} {0, 3} {0} :=
    mem_pairColumns.mpr ⟨3, by simp, 0, by simp, rfl⟩
  have ne : (zeroColumn : Fin 3 → Bool × Bool) ≠ restrictedPairColumn G Set.univ ∅ {0, 1} 3 0 := by
    intro h
    have := congrFun h 0
    rw [val] at this
    simp [zeroColumn] at this
  calc 2 = ({zeroColumn, restrictedPairColumn G Set.univ ∅ {0, 1} 3 0} :
        Finset (Fin 3 → Bool × Bool)).card := (card_pair ne).symm
    _ ≤ _ := card_le_card (by
        intro f hf
        simp only [mem_insert, mem_singleton] at hf
        rcases hf with rfl | rfl
        · exact m₁
        · exact m₂)

end BeyondImp038DenseColumns

#print axioms BeyondImp038DenseColumns.restrictedPairColumn_eq_iff
#print axioms BeyondImp038DenseColumns.card_pairColumns_le_trace
#print axioms BeyondImp038DenseColumns.live_of_mem_signedTypedBall
#print axioms BeyondImp038DenseColumns.restrictedPairColumn_of_not_active
#print axioms BeyondImp038DenseColumns.card_pairColumns_le_active
#print axioms BeyondImp038DenseColumns.card_pairColumns_le_min
#print axioms BeyondImp038DenseColumns.card_pairColumns_le_min_cell
#print axioms BeyondImp038DenseColumns.pairColumns_example_two_le
