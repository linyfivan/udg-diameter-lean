module

public import TypedWalkAudit
public import Section74ScheduleAudit

namespace BaselineAudit

open scoped BigOperators ENat

@[expose] public def signedBall {V : Type*} (G : SimpleGraph V) (r : ℤ) (s : V) : Set V :=
  {t | 0 ≤ r ∧ G.edist s t ≤ (r.toNat : ℕ∞)}

@[simp] public theorem signedBall_neg {V : Type*} (G : SimpleGraph V) (s : V) {r : ℤ}
    (negative : r < 0) : signedBall G r s = ∅ := by
  ext t
  simp [signedBall, not_le_of_gt negative]

@[simp] public theorem signedBall_zero {V : Type*} (G : SimpleGraph V) (s : V) :
    signedBall G 0 s = {s} := by
  ext t
  simp [signedBall, SimpleGraph.edist_eq_zero_iff]

@[expose] public def signedTypedBall {V : Type*} (G : SimpleGraph V) (types : Set V)
    (r : ℤ) (s : V) : Set V :=
  {t | 0 < r ∧ HasTypedFirstTick G types s t (r - 1).toNat}

public theorem signedTypedBall_clipped_growth {V : Type*} (G : SimpleGraph V)
    (types region : Set V) {r : ℤ} (positive : 0 < r) (s : V) :
    signedTypedBall G types r s ∩ region =
      ⋃ w ∈ types ∩ {w | w = s ∨ G.Adj s w}, (signedBall G (r - 1) w ∩ region) := by
  ext t
  simp only [signedTypedBall, signedBall, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
    positive, true_and, hasTypedFirstTick_iff_seed_distance]
  have earlier : 0 ≤ r - 1 := by omega
  constructor
  · rintro ⟨⟨w, hw, step, tail⟩, inRegion⟩
    exact ⟨w, ⟨hw, step⟩, ⟨earlier, tail⟩, inRegion⟩
  · rintro ⟨w, ⟨hw, step⟩, ⟨_, tail⟩, inRegion⟩
    exact ⟨⟨w, hw, step, tail⟩, inRegion⟩

@[expose] public def roundBallRow {V : Type*} (G : SimpleGraph V) (kind : V → ℕ)
    (r : ℤ) (tag : RoundRowFamily) (s : V) : Set V :=
  match tag with
  | .previousFull => signedBall G (r - 1) s
  | .typed t => signedTypedBall G {v | kind v + 1 = t} r s
  | .cumulative t => signedTypedBall G {v | kind v < t} r s

@[simp] public theorem roundBallRow_cumulative_zero {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (r : ℤ) (s : V) : roundBallRow G kind r (.cumulative 0) s = ∅ := by
  ext t
  simp [roundBallRow, signedTypedBall, hasTypedFirstTick_iff_seed_distance]

public theorem roundBallRow_cumulative_succ {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (r : ℤ) (k : ℕ) (s : V) :
    roundBallRow G kind r (.cumulative (k + 1)) s =
      roundBallRow G kind r (.cumulative k) s ∪ roundBallRow G kind r (.typed (k + 1)) s := by
  ext t
  simp only [roundBallRow, signedTypedBall, hasTypedFirstTick_iff_seed_distance,
    Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨radius, w, level, tick, rest⟩
    by_cases lower : kind w < k
    · exact Or.inl ⟨radius, w, lower, tick, rest⟩
    · exact Or.inr ⟨radius, w, by omega, tick, rest⟩
  · rintro (⟨radius, w, level, tick, rest⟩ | ⟨radius, w, level, tick, rest⟩)
    all_goals exact ⟨radius, w, by omega, tick, rest⟩

public theorem roundBallRow_cumulative_clipped {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) (r : ℤ) (k : ℕ) (s : V) (region : Set V) :
    roundBallRow G kind r (.cumulative (k + 1)) s ∩ region =
      (roundBallRow G kind r (.cumulative k) s ∩ region) ∪
        (roundBallRow G kind r (.typed (k + 1)) s ∩ region) := by
  rw [roundBallRow_cumulative_succ, Set.union_inter_distrib_right]

public theorem roundBallRow_allTypes {V : Type*} (G : SimpleGraph V)
    (kind : V → ℕ) {σ : ℕ} (cover : ∀ v, kind v < σ) {r : ℤ} (positive : 0 < r) (s : V) :
    roundBallRow G kind r (.cumulative σ) s = signedBall G r s := by
  have types : {v | kind v < σ} = (Set.univ : Set V) := by
    ext v
    simp [cover v]
  have pred : (r - 1).toNat + 1 = r.toNat := by omega
  ext t
  simp only [roundBallRow, signedTypedBall, signedBall, types, Set.mem_ofPred_eq, positive, positive.le,
    true_and, hasTypedFirstTick_univ_iff_edist_le, pred]

@[expose] public def signedDistanceLayer {V : Type*} (G : SimpleGraph V) (r : ℤ) (s : V) : Set V :=
  {t | 0 ≤ r ∧ G.edist s t = (r.toNat : ℕ∞)}

public theorem signedBall_diff_prev_eq_layer {V : Type*} (G : SimpleGraph V) (r : ℤ) (s : V) :
    signedBall G r s \ signedBall G (r - 1) s = signedDistanceLayer G r s := by
  ext t
  simp only [signedBall, signedDistanceLayer, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨nonneg, le⟩, old⟩
    refine ⟨nonneg, ?_⟩
    have finite := ne_of_lt (le.trans_lt (ENat.natCast_lt_top r.toNat))
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp finite
    rw [← hd] at le old ⊢
    have upper : d ≤ r.toNat := by exact_mod_cast le
    have equal : d = r.toNat := by
      by_contra! diff
      have inside : d ≤ (r - 1).toNat := by omega
      exact old ⟨by omega, by exact_mod_cast inside⟩
    simp [equal]
  · rintro ⟨nonneg, equal⟩
    refine ⟨⟨nonneg, equal.le⟩, ?_⟩
    rintro ⟨prev, earlier⟩
    rw [equal] at earlier
    have h : r.toNat ≤ (r - 1).toNat := by exact_mod_cast earlier
    omega

public theorem signedBall_boundary_insert {V : Type*} (G : SimpleGraph V)
    (r : ℤ) (s : V) (region : Set V) :
    (signedBall G (r - 1) s ∩ region) ∪ (signedDistanceLayer G r s ∩ region) =
      signedBall G r s ∩ region := by
  rw [← Set.union_inter_distrib_right, ← signedBall_diff_prev_eq_layer]
  have nested : signedBall G (r - 1) s ⊆ signedBall G r s := by
    rintro t ⟨prev, dist⟩
    have h : (r - 1).toNat ≤ r.toNat := by omega
    exact ⟨by omega, dist.trans (by exact_mod_cast h)⟩
  exact congrArg (fun b : Set V ↦ b ∩ region)
    (Set.union_sdiff_cancel nested)

#print axioms signedBall_zero
#print axioms signedTypedBall_clipped_growth
#print axioms roundBallRow_cumulative_clipped
#print axioms roundBallRow_allTypes
#print axioms signedBall_diff_prev_eq_layer
#print axioms signedBall_boundary_insert

@[expose] public noncomputable def boundaryInsertions {V : Type*} (G : SimpleGraph V)
    (r : ℤ) (s : V) (region : Finset V) : Finset V := by
  classical
  exact region.filter (· ∈ signedDistanceLayer G r s)

public theorem boundaryInsertions_disjoint {V : Type*} (G : SimpleGraph V) (s : V)
    (region : Finset V) {r t : ℤ} (different : r ≠ t) :
    Disjoint (boundaryInsertions G r s region) (boundaryInsertions G t s region) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v vr vt
  have hr := (Finset.mem_filter.mp vr).2
  have ht := (Finset.mem_filter.mp vt).2
  change 0 ≤ r ∧ G.edist s v = (r.toNat : ℕ∞) at hr
  change 0 ≤ t ∧ G.edist s v = (t.toNat : ℕ∞) at ht
  have eq : r.toNat = t.toNat := by exact_mod_cast hr.2.symm.trans ht.2
  exact different (by omega)

public theorem boundaryInsertionCount_le {V : Type*} (G : SimpleGraph V) (s : V)
    (region : Finset V) (radii : Finset ℤ) :
    (∑ r ∈ radii, (boundaryInsertions G r s region).card) ≤ region.card := by
  classical
  have h : Set.PairwiseDisjoint (↑radii : Set ℤ) (fun r ↦ boundaryInsertions G r s region) :=
    fun _ _ _ _ hne ↦ boundaryInsertions_disjoint G s region hne
  rw [← Finset.card_biUnion h]
  apply Finset.card_le_card
  intro v mem
  obtain ⟨r, _, hv⟩ := Finset.mem_biUnion.mp mem
  exact (Finset.mem_filter.mp hv).1

public theorem boundaryInsertionCount_all_le {V : Type*} (G : SimpleGraph V)
    (boundary region : Finset V) (radii : Finset ℤ) :
    (∑ s ∈ boundary, ∑ r ∈ radii, (boundaryInsertions G r s region).card) ≤
      boundary.card * region.card := by
  calc
    _ ≤ ∑ _s ∈ boundary, region.card :=
      Finset.sum_le_sum fun s _ ↦ boundaryInsertionCount_le G s region radii
    _ = _ := by simp

#print axioms boundaryInsertions_disjoint
#print axioms boundaryInsertionCount_all_le

end BaselineAudit
