module

public import VcPatternAudit
public import BaselineSpec
import all TypedWalkAudit
import all GeometryAudit

namespace BeyondAudit

open BaselineAudit
open scoped ENat

variable {V : Type*} {point : V → ℝ × ℝ}

local notation "𝔾" => thresholdGraph point 1

private theorem near_of_dist {u v : V}
    (h : dist (euclideanCoordinates (point u)) (euclideanCoordinates (point v)) ≤ 1) :
    (thresholdGraph point 1).edist u v ≤ 1 :=
  (thresholdGraph_edist_le_one_iff point u v).mpr h

private theorem dist_of_near {u v : V} (h : (thresholdGraph point 1).edist u v ≤ 1) :
    dist (euclideanCoordinates (point u)) (euclideanCoordinates (point v)) ≤ 1 :=
  (thresholdGraph_edist_le_one_iff point u v).mp h

private theorem near_both_of_mem_segment' {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {y Y z : E} (hy : dist y Y ≤ 1) (hz : z ∈ segment ℝ y Y) :
    dist z y ≤ 1 ∧ dist z Y ≤ 1 := by
  have sy : dist y z + dist z Y = dist y Y := dist_add_dist_of_mem_segment hz
  rw [dist_comm z y]
  constructor <;> linarith [dist_nonneg (x := y) (y := z), dist_nonneg (x := z) (y := Y)]

private theorem edist_chain {G : SimpleGraph V} {s p q : V} {α β N : ℕ}
    (sp : G.edist s p ≤ α) (pq : G.edist p q ≤ β) (h : α + β ≤ N) : G.edist s q ≤ N :=
  (G.edist_triangle (v := p)).trans
    ((add_le_add sp pq).trans (by exact_mod_cast h))

public theorem hasTypedLastTick_of_pred {G : SimpleGraph V} {M : Set V} {s w t : V} {k : ℕ}
    (hw : w ∈ M) (sw : G.edist s w ≤ k) (wt : G.edist w t ≤ 1) :
    HasTypedLastTick G M s t k :=
  ⟨w, hw, walkWithStays_iff_edist_le.mpr sw,
    (SimpleGraph.edist_le_one_iff_adj_or_eq.mp wt).elim Or.inr Or.inl⟩

public theorem mixed_crossing {M : Set V} {a b c d : V} {k : ℕ} (aM : a ∈ M)
    (P : LastTickTrajectory 𝔾 {a} b a k) (Q : LastTickTrajectory 𝔾 M c d k)
    (contact : (P.geometricTrace ∩ Q.geometricTrace).Nonempty) :
    (thresholdGraph point 1).edist c a ≤ k ∨ HasTypedLastTick 𝔾 M b d k := by
  have settled : P.vertex k = a := P.typed

  have A (n : ℕ) (hn : n ≤ k + 1) : (𝔾).edist b (P.vertex n) ≤ n := by
    simpa only [Nat.zero_add, P.start] using P.edist_le 0 n (by omega)
  have B (n : ℕ) (hn : n ≤ k) : (𝔾).edist (P.vertex n) a ≤ ((k - n : ℕ) : ℕ∞) := by
    have h := P.edist_le n (k - n) (by omega)
    rwa [Nat.add_sub_cancel' hn, settled] at h
  have A' (n : ℕ) (hn : n ≤ k + 1) : (𝔾).edist c (Q.vertex n) ≤ n := by
    simpa only [Nat.zero_add, Q.start] using Q.edist_le 0 n (by omega)
  have Qk : (𝔾).edist (Q.vertex k) d ≤ 1 := by simpa only [Q.finish] using Q.step k le_rfl

  have T (u : V) (j p : ℕ) (hj : j ≤ k) (hu : (𝔾).edist u (Q.vertex j) ≤ p)
      (budget : p + (k - j) ≤ k) : HasTypedLastTick 𝔾 M u d k := by
    have walk : (𝔾).edist u (Q.vertex k) ≤ ((p + (k - j) : ℕ) : ℕ∞) := by
      have h := Q.edist_le j (k - j) (by omega)
      rw [Nat.add_sub_cancel' hj] at h
      exact edist_chain hu h le_rfl
    exact hasTypedLastTick_of_pred Q.typed (walk.trans (by exact_mod_cast budget)) Qk
  obtain ⟨z, zl, zr⟩ := contact
  obtain ⟨i, zi⟩ := Set.mem_iUnion.mp zl
  obtain ⟨j, zj⟩ := Set.mem_iUnion.mp zr
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  have stepQ := Q.step j.val hj
  rcases Nat.lt_or_ge i.val k with ik | ik
  · have stepP := P.step i.val hi
    set x := P.vertex i.val
    set X := P.vertex (i.val + 1)
    have Ax : (𝔾).edist b x ≤ i.val := A i.val (by omega)
    have AX : (𝔾).edist b X ≤ (i.val + 1 : ℕ) := A (i.val + 1) (by omega)
    have Bx : (𝔾).edist x a ≤ ((k - i.val : ℕ) : ℕ∞) := B i.val hi
    have BX : (𝔾).edist X a ≤ ((k - (i.val + 1) : ℕ) : ℕ∞) := B (i.val + 1) (by omega)
    rcases Nat.lt_or_ge j.val k with jk | jk
    ·
      set y := Q.vertex j.val
      set Y := Q.vertex (j.val + 1)
      have Ay : (𝔾).edist c y ≤ j.val := A' j.val (by omega)
      have AY : (𝔾).edist c Y ≤ (j.val + 1 : ℕ) := A' (j.val + 1) (by omega)
      rcases segmentContact_pivot (dist_of_near stepP) (dist_of_near stepQ) zi zj with
        ⟨xy, xY⟩ | ⟨Xy, XY⟩ | ⟨xy, Xy⟩ | ⟨xY, XY⟩
      · by_cases ij : i.val ≤ j.val
        · exact Or.inr (T b (j.val + 1) (i.val + 1) (by omega)
            (edist_chain Ax (near_of_dist xY) le_rfl) (by omega))
        · exact Or.inl (edist_chain (edist_chain Ay
            (near_of_dist (by rwa [dist_comm] at xy)) le_rfl) Bx (by omega))
      · by_cases ij : i.val + 1 ≤ j.val
        · exact Or.inr (T b (j.val + 1) (i.val + 2) (by omega)
            (edist_chain AX (near_of_dist XY) le_rfl) (by omega))
        · exact Or.inl (edist_chain (edist_chain Ay
            (near_of_dist (by rwa [dist_comm] at Xy)) le_rfl) BX (by omega))
      · by_cases ij : i.val + 1 ≤ j.val
        · exact Or.inr (T b j.val (i.val + 1) (by omega)
            (edist_chain Ax (near_of_dist xy) le_rfl) (by omega))
        · exact Or.inl (edist_chain (edist_chain Ay
            (near_of_dist (by rwa [dist_comm] at Xy)) le_rfl) BX (by omega))
      · by_cases ij : i.val ≤ j.val
        · exact Or.inr (T b (j.val + 1) (i.val + 1) (by omega)
            (edist_chain Ax (near_of_dist xY) le_rfl) (by omega))
        · exact Or.inl (edist_chain (edist_chain AY
            (near_of_dist (by rwa [dist_comm] at XY)) le_rfl) BX (by omega))
    ·
      have jeq : j.val = k := le_antisymm hj jk
      set y := Q.vertex k
      have yM : y ∈ M := Q.typed
      rw [jeq, Q.finish] at zj
      have yd : (𝔾).edist y d ≤ 1 := Qk

      have viaA (Xd : (𝔾).edist X d ≤ 1) (last : i.val + 1 = k) :
          HasTypedLastTick 𝔾 M b d k := by
        have Xa : X = a := by simp only [X, last, settled]
        rw [Xa] at Xd AX
        exact hasTypedLastTick_of_pred aM (AX.trans (by exact_mod_cast last.le)) Xd
      rcases segmentContact_pivot (dist_of_near stepP) (dist_of_near (by simpa [y] using Qk)) zi zj
        with ⟨xy, -⟩ | ⟨Xy, Xd⟩ | ⟨xy, -⟩ | ⟨xd, Xd⟩
      · exact Or.inr (hasTypedLastTick_of_pred yM
          (edist_chain Ax (near_of_dist xy) (by omega)) yd)
      · by_cases last : i.val + 1 = k
        · exact Or.inr (viaA (near_of_dist Xd) last)
        · exact Or.inr (hasTypedLastTick_of_pred yM
            (edist_chain AX (near_of_dist Xy) (by omega)) yd)
      · exact Or.inr (hasTypedLastTick_of_pred yM
          (edist_chain Ax (near_of_dist xy) (by omega)) yd)
      · by_cases last : i.val + 1 = k
        · exact Or.inr (viaA (near_of_dist Xd) last)
        · have dy : (𝔾).edist d y ≤ 1 := by rwa [SimpleGraph.edist_comm]
          exact Or.inr (hasTypedLastTick_of_pred yM
            (edist_chain (edist_chain Ax (near_of_dist xd) le_rfl) dy (by omega)) yd)
  ·
    have ieq : i.val = k := le_antisymm hi ik
    rw [ieq, settled, P.finish, segment_same, Set.mem_singleton_iff] at zi
    subst zi
    obtain ⟨ay, aY⟩ := near_both_of_mem_segment' (dist_of_near stepQ) zj
    rcases Nat.lt_or_ge j.val k with jk | jk
    · have ya : (𝔾).edist (Q.vertex j.val) a ≤ 1 := by
        rw [SimpleGraph.edist_comm]; exact near_of_dist ay
      exact Or.inl (edist_chain (A' j.val (by omega)) ya (by omega))
    · have jeq : j.val = k := le_antisymm hj jk
      rw [jeq, Q.finish] at aY
      have ba : (𝔾).edist b a ≤ k := by simpa only [settled] using A k (by omega)
      exact Or.inr (hasTypedLastTick_of_pred aM ba (near_of_dist aY))

public theorem hasTypedLastTick_singleton_iff {G : SimpleGraph V} {a c : V} {k : ℕ} :
    HasTypedLastTick G {a} c a k ↔ G.edist c a ≤ k := by
  constructor
  · rintro ⟨w, hw, walk, -⟩
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact walkWithStays_iff_edist_le.mp walk
  · intro h
    exact hasTypedLastTick_of_pred rfl h (by simp)

public theorem ordinary_crossing {a a' c c' : V} {k : ℕ} (hk : 0 < k)
    (P : LastTickTrajectory 𝔾 {a} c a k) (P' : LastTickTrajectory 𝔾 {a'} c' a' k)
    (contact : (P.geometricTrace ∩ P'.geometricTrace).Nonempty) :
    (thresholdGraph point 1).edist c a' ≤ k ∨ (thresholdGraph point 1).edist c' a ≤ k := by
  have settled : P.vertex k = a := P.typed
  have settled' : P'.vertex k = a' := P'.typed
  rcases P.sum_of_trace_contact P' settled settled' contact with sum | same
  · by_contra! both
    obtain ⟨h₁, h₂⟩ := both
    have h₁' : ((k + 1 : ℕ) : ℕ∞) ≤ (𝔾).edist c a' := Order.add_one_le_of_lt (by exact_mod_cast h₁)
    have h₂' : ((k + 1 : ℕ) : ℕ∞) ≤ (𝔾).edist c' a := Order.add_one_le_of_lt (by exact_mod_cast h₂)
    have := (add_le_add h₁' h₂').trans sum
    have : (k + 1 + (k + 1) : ℕ) ≤ k + k + 1 := by exact_mod_cast this
    omega
  ·
    left
    have prefixBound : (𝔾).edist c (P.vertex (k - 1)) ≤ ((k - 1 : ℕ) : ℕ∞) := by
      simpa only [Nat.zero_add, P.start] using P.edist_le 0 (k - 1) (by omega)
    have last := P.step (k - 1) (by omega)
    rw [Nat.sub_add_cancel hk, settled] at last
    have toA' : (𝔾).edist (P.vertex (k - 1)) a' ≤ 1 := by
      apply near_of_dist
      rw [← same]
      exact dist_of_near last
    exact edist_chain prefixBound toA' (by omega)

@[expose] public def rowSet (M : Set V) : V ⊕ V → Set V
  | .inl a => {a}
  | .inr _ => M

@[expose] public def rowCenter : V ⊕ V → V
  | .inl a => a
  | .inr s => s

@[expose] public def RowOk (M : Set V) : V ⊕ V → Prop
  | .inl a => a ∈ M
  | .inr _ => True

@[expose] public def RowMem (G : SimpleGraph V) (M : Set V) (k : ℕ) (ρ : V ⊕ V) (x : V) : Prop :=
  RowOk M ρ ∧ HasTypedLastTick G (rowSet M ρ) x (rowCenter ρ) k

@[expose] public noncomputable def mixedBit (G : SimpleGraph V) (M : Set V) (k : ℕ)
    (ρ : V ⊕ V) (x : V) : Bool := by
  classical
  exact decide (RowMem G M k ρ x)

public theorem rowMem_inl {G : SimpleGraph V} {M : Set V} {k : ℕ} {a x : V} :
    RowMem G M k (.inl a) x ↔ a ∈ M ∧ G.edist x a ≤ k := by
  simp only [RowMem, RowOk, rowSet, rowCenter, hasTypedLastTick_singleton_iff]

public theorem rowMem_inr {G : SimpleGraph V} {M : Set V} {k : ℕ} {s x : V} :
    RowMem G M k (.inr s) x ↔ HasTypedLastTick G M x s k := by
  simp only [RowMem, RowOk, rowSet, rowCenter, true_and]

public theorem exists_pair_route_mixed {M N : Set V} {s a b : V} {k l : ℕ}
    (left : LastTickTrajectory 𝔾 M s a k) (right : LastTickTrajectory 𝔾 N s b l) :
    ∃ route : PolygonalRoute (euclideanCoordinates (point a)) (euclideanCoordinates (point b)),
      route.trace ⊆ left.geometricTrace ∪ right.geometricTrace := by
  let vertex (i : ℕ) := if i ≤ k + 1 then left.vertex (k + 1 - i) else right.vertex (i - (k + 1))
  have onLeft (i : ℕ) (hi : i ≤ k + 1) : vertex i = left.vertex (k + 1 - i) := ite_eq_left hi
  have onRight (i : ℕ) (hi : k + 1 ≤ i) : vertex i = right.vertex (i - (k + 1)) := by
    by_cases mid : i ≤ k + 1
    · have eq : i = k + 1 := by omega
      subst i
      simp [vertex, left.start, right.start]
    · exact ite_eq_right mid
  let route : PolygonalRoute (euclideanCoordinates (point a)) (euclideanCoordinates (point b)) :=
    ⟨k + 1 + (l + 1), by omega, fun i ↦ euclideanCoordinates (point (vertex i)),
      by simp [vertex, left.finish],
      by rw [onRight _ (by omega), Nat.add_sub_cancel_left, right.finish]⟩
  refine ⟨route, ?_⟩
  intro z hz
  obtain ⟨i, hz⟩ := Set.mem_iUnion.mp hz
  have within : i.val < k + 1 + (l + 1) := i.isLt
  by_cases first : i.val < k + 1
  · apply Or.inl
    let j : Fin (k + 1) := ⟨k + 1 - (i.val + 1), by omega⟩
    apply Set.mem_iUnion.mpr ⟨j, ?_⟩
    change z ∈ segment ℝ (euclideanCoordinates (point (vertex i.val)))
      (euclideanCoordinates (point (vertex (i.val + 1)))) at hz
    rw [onLeft _ (by omega), onLeft _ (by omega), segment_symm] at hz
    have index : j.val + 1 = k + 1 - i.val := by dsimp [j]; omega
    simpa only [index] using hz
  · apply Or.inr
    let j : Fin (l + 1) := ⟨i.val - (k + 1), by omega⟩
    apply Set.mem_iUnion.mpr ⟨j, ?_⟩
    change z ∈ segment ℝ (euclideanCoordinates (point (vertex i.val)))
      (euclideanCoordinates (point (vertex (i.val + 1)))) at hz
    rw [onRight _ (by omega), onRight _ (by omega)] at hz
    have index : j.val + 1 = i.val + 1 - (k + 1) := by dsimp [j]; omega
    simpa only [index] using hz

public theorem row_crossing {M : Set V} {k : ℕ} {ρ σ : V ⊕ V} {c c' : V}
    (okρ : RowOk M ρ) (okσ : RowOk M σ) (ordinary : ρ.isLeft → σ.isLeft → 0 < k)
    (P : LastTickTrajectory 𝔾 (rowSet M ρ) c (rowCenter ρ) k)
    (Q : LastTickTrajectory 𝔾 (rowSet M σ) c' (rowCenter σ) k)
    (contact : (P.geometricTrace ∩ Q.geometricTrace).Nonempty) :
    RowMem 𝔾 M k σ c ∨ RowMem 𝔾 M k ρ c' := by
  cases ρ with
  | inl a =>
    cases σ with
    | inl a' =>
      rcases ordinary_crossing (ordinary rfl rfl) P Q contact with h | h
      · exact Or.inl (rowMem_inl.mpr ⟨okσ, h⟩)
      · exact Or.inr (rowMem_inl.mpr ⟨okρ, h⟩)
    | inr s =>
      rcases mixed_crossing okρ P Q contact with h | h
      · exact Or.inr (rowMem_inl.mpr ⟨okρ, h⟩)
      · exact Or.inl (rowMem_inr.mpr h)
  | inr s =>
    cases σ with
    | inl a' =>
      have contact' : (Q.geometricTrace ∩ P.geometricTrace).Nonempty := by
        rwa [Set.inter_comm]
      rcases mixed_crossing okσ Q P contact' with h | h
      · exact Or.inl (rowMem_inl.mpr ⟨okσ, h⟩)
      · exact Or.inr (rowMem_inr.mpr h)
    | inr s' =>
      rcases P.crossed_of_trace_contact Q contact with h | h
      · exact Or.inl (rowMem_inr.mpr h)
      · exact Or.inr (rowMem_inr.mpr h)

public theorem exists_column_of_shatters {I X : Type*} [DecidableEq I] {columns : Finset X}
    {rows : Finset I} {mem : I → X → Bool} (h : (dualTraces columns rows mem).Shatters rows)
    {t : Finset I} (ht : t ⊆ rows) : ∃ x ∈ columns, ∀ i ∈ rows, mem i x = true ↔ i ∈ t := by
  obtain ⟨u, hu, hut⟩ := h ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨x, hx, fun i hi ↦ ?_⟩
  have := Finset.ext_iff.mp hut i
  simpa [hi] using this

public theorem mixedBit_iff {G : SimpleGraph V} {M : Set V} {k : ℕ} {ρ : V ⊕ V} {x : V} :
    mixedBit G M k ρ x = true ↔ RowMem G M k ρ x := by
  classical
  simp only [mixedBit, decide_eq_true_eq]

public theorem mixed_zero_no_ordinary [DecidableEq V] {G : SimpleGraph V} {M : Set V}
    {columns : Finset V} {rows : Finset (V ⊕ V)}
    (shatters : (dualTraces columns rows (mixedBit G M 0)).Shatters rows)
    (two : 1 < rows.card) {a : V} (ha : Sum.inl a ∈ rows) : False := by
  obtain ⟨σ, hσ, ne⟩ := Finset.exists_mem_ne two (Sum.inl a)
  have at_a {x : V} (hx : RowMem G M 0 (.inl a) x) : x = a := by
    obtain ⟨-, h⟩ := rowMem_inl.mp hx
    exact SimpleGraph.edist_eq_zero_iff.mp (nonpos_iff_eq_zero.mp (by exact_mod_cast h))
  obtain ⟨x₁, -, h₁⟩ := exists_column_of_shatters shatters
    (t := {Sum.inl a}) (by simpa using ha)
  obtain ⟨x₂, -, h₂⟩ := exists_column_of_shatters shatters
    (t := {Sum.inl a, σ}) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact ha
      · exact hσ)
  have e₁ : x₁ = a := at_a (mixedBit_iff.mp ((h₁ _ ha).mpr (by simp)))
  have e₂ : x₂ = a := at_a (mixedBit_iff.mp ((h₂ _ ha).mpr (by simp)))
  have inσ : mixedBit G M 0 σ x₂ = true := (h₂ _ hσ).mpr (by simp)
  rw [e₂, ← e₁] at inσ
  have := (h₁ _ hσ).mp inσ
  exact ne (Finset.mem_singleton.mp this)

public theorem mixed_shattered_card_le [DecidableEq V] (point : V → ℝ × ℝ) (M : Set V) (k : ℕ)
    (columns : Finset V) (rows : Finset (V ⊕ V))
    (shatters : (dualTraces columns rows (mixedBit (thresholdGraph point 1) M k)).Shatters rows) :
    rows.card ≤ 4 := by
  classical
  by_contra! large
  let G := thresholdGraph point 1
  have enough : 5 ≤ Fintype.card rows := by rw [Fintype.card_coe]; omega
  let embed : Fin 5 ↪ rows := (Fin.castLEEmb enough).trans (Fintype.equivFin rows).symm.toEmbedding
  let sample (i : Fin 5) : V ⊕ V := (embed i).val
  have distinct : Function.Injective sample := fun _ _ h ↦ embed.injective (Subtype.ext h)
  have inRows (i : Fin 5) : sample i ∈ rows := (embed i).property

  have ok (ρ : V ⊕ V) (hρ : ρ ∈ rows) : RowOk M ρ := by
    obtain ⟨x, -, hx⟩ := exists_column_of_shatters shatters (t := {ρ}) (by simpa using hρ)
    exact (mixedBit_iff.mp ((hx ρ hρ).mpr (by simp))).1

  have ordinary (ρ σ : V ⊕ V) (hρ : ρ ∈ rows) (lρ : ρ.isLeft) (_ : σ.isLeft) : 0 < k := by
    rcases Nat.eq_zero_or_pos k with zero | pos
    · subst zero
      obtain ⟨a, rfl⟩ : ∃ a, ρ = Sum.inl a := by
        cases ρ with
        | inl a => exact ⟨a, rfl⟩
        | inr _ => simp at lρ
      exact (mixed_zero_no_ordinary shatters (by omega) hρ).elim
    · exact pos
  have witness (i j : Fin 5) :
      ∃ center : V, ∀ ρ ∈ rows, RowMem G M k ρ center ↔ ρ = sample i ∨ ρ = sample j := by
    obtain ⟨x, -, hx⟩ := exists_column_of_shatters shatters (t := {sample i, sample j}) (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact inRows i
      · exact inRows j)
    refine ⟨x, fun ρ hρ ↦ ?_⟩
    rw [← mixedBit_iff, hx ρ hρ]
    simp
  choose center membership using witness
  have paths (i j : Fin 5) :
      Nonempty (LastTickTrajectory G (rowSet M (sample i)) (center i j) (rowCenter (sample i)) k ×
        LastTickTrajectory G (rowSet M (sample j)) (center i j) (rowCenter (sample j)) k) := by
    obtain ⟨left⟩ := ((membership i j (sample i) (inRows i)).mpr (Or.inl rfl)).2.exists_trajectory
    obtain ⟨right⟩ := ((membership i j (sample j) (inRows j)).mpr (Or.inr rfl)).2.exists_trajectory
    exact ⟨(left, right)⟩
  let w (i j : Fin 5) := (paths i j).some
  have routes (i j : Fin 5) := exists_pair_route_mixed (w i j).1 (w i j).2
  choose route covered using routes
  obtain ⟨i, j, u, v, _, _, hiu, hiv, hju, hjv, z, hz₁, hz₂⟩ :=
    k5PolygonalContact (fun i ↦ euclideanCoordinates (point (rowCenter (sample i))))
      (fun i j _ ↦ route i j)
  have excluded {h f g : Fin 5} (hf : h ≠ f) (hg : h ≠ g) :
      ¬RowMem G M k (sample h) (center f g) := by
    intro hmem
    rcases (membership f g (sample h) (inRows h)).mp hmem with same | same
    · exact hf (distinct same)
    · exact hg (distinct same)
  have cross {p q : Fin 5} {c c' : V}
      (P : LastTickTrajectory G (rowSet M (sample p)) c (rowCenter (sample p)) k)
      (Q : LastTickTrajectory G (rowSet M (sample q)) c' (rowCenter (sample q)) k)
      (hit : (P.geometricTrace ∩ Q.geometricTrace).Nonempty) :
      RowMem G M k (sample q) c ∨ RowMem G M k (sample p) c' :=
    row_crossing (ok _ (inRows p)) (ok _ (inRows q))
      (ordinary _ (sample q) (inRows p)) P Q hit
  rcases covered i j hz₁ with zl | zl <;> rcases covered u v hz₂ with zr | zr
  · exact (cross (w i j).1 (w u v).1 ⟨z, zl, zr⟩).elim
      (excluded hiu.symm hju.symm) (excluded hiu hiv)
  · exact (cross (w i j).1 (w u v).2 ⟨z, zl, zr⟩).elim
      (excluded hiv.symm hjv.symm) (excluded hiu hiv)
  · exact (cross (w i j).2 (w u v).1 ⟨z, zl, zr⟩).elim
      (excluded hiu.symm hju.symm) (excluded hju hjv)
  · exact (cross (w i j).2 (w u v).2 ⟨z, zl, zr⟩).elim
      (excluded hiv.symm hjv.symm) (excluded hju hjv)

public theorem mixed_dualTraceBound [DecidableEq V] (point : V → ℝ × ℝ) (M : Set V) (k : ℕ)
    (columns : Finset V) :
    DualTraceBound columns (mixedBit (thresholdGraph point 1) M k) 5 4 :=
  dualTraceBound_of_shattered_card columns _ 4
    (fun rows h ↦ mixed_shattered_card_le point M k columns rows h)

public theorem signedTypedBall_eq_iUnion (G : SimpleGraph V) (M : Set V) {r : ℤ} (hr : 0 < r)
    (s : V) :
    signedTypedBall G M r s = ⋃ w ∈ M ∩ {w | w = s ∨ G.Adj s w}, signedBall G (r - 1) w := by
  simpa only [Set.inter_univ] using signedTypedBall_clipped_growth G M Set.univ hr s

public theorem mixedBit_inl_iff (G : SimpleGraph V) (M : Set V) {r : ℤ} (hr : 0 < r) (a x : V) :
    mixedBit G M (r - 1).toNat (.inl a) x = true ↔ a ∈ M ∧ x ∈ signedBall G (r - 1) a := by
  rw [mixedBit_iff, rowMem_inl]
  simp only [signedBall, Set.mem_ofPred_eq, SimpleGraph.edist_comm (u := x)]
  constructor
  · rintro ⟨h, d⟩; exact ⟨h, by omega, d⟩
  · rintro ⟨h, -, d⟩; exact ⟨h, d⟩

public theorem mixedBit_inr_iff (G : SimpleGraph V) (M : Set V) {r : ℤ} (hr : 0 < r) (s x : V) :
    mixedBit G M (r - 1).toNat (.inr s) x = true ↔ x ∈ signedTypedBall G M r s := by
  rw [mixedBit_iff, rowMem_inr]
  simp only [signedTypedBall, Set.mem_ofPred_eq, hr, true_and]
  exact hasTypedFirstTick_iff_hasTypedLastTick_reverse.symm

public theorem unitDiskGraph_eq_threshold {n : ℕ} (point : UDG.Spec.Input n) :
    UDG.Spec.unitDiskGraph point = thresholdGraph (fun v ↦ halfCoordinates (point v)) 1 := by
  rw [thresholdGraph_half]
  ext u v
  exact Iff.rfl

public theorem unitDisk_mixed_dualTraceBound {n : ℕ} (point : UDG.Spec.Input n)
    (M : Set (Fin n)) (k : ℕ) (columns : Finset (Fin n)) :
    DualTraceBound columns (mixedBit (UDG.Spec.unitDiskGraph point) M k) 5 4 := by
  rw [unitDiskGraph_eq_threshold]
  exact mixed_dualTraceBound _ M k columns

end BeyondAudit

#print axioms BeyondAudit.mixed_crossing
#print axioms BeyondAudit.row_crossing
#print axioms BeyondAudit.mixed_shattered_card_le
#print axioms BeyondAudit.mixed_dualTraceBound
#print axioms BeyondAudit.unitDisk_mixed_dualTraceBound
