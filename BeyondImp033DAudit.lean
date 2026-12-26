module

public import BeyondJointBoundAudit
public import VcPatternAudit
public import Section74ContextAudit

namespace BeyondImp033D

open BaselineAudit BeyondAudit Finset
open scoped ENat

variable {V : Type*}

@[expose] public def Live (G : SimpleGraph V) (M : Set V) (s : V) : Prop :=
  ∃ w ∈ M, w = s ∨ G.Adj s w

@[expose] public def shell (G : SimpleGraph V) (r : ℤ) (x : V) : Set V :=
  {s | x ∈ signedBall G r s ∧ x ∉ signedBall G (r - 2) s}

private theorem edist_le_one_of_closedNbhd (G : SimpleGraph V) {s w : V}
    (h : w = s ∨ G.Adj s w) : G.edist w s ≤ 1 := by
  rcases h with rfl | adj
  · simp
  · rw [SimpleGraph.edist_comm, SimpleGraph.edist_eq_one_iff_adj.2 adj]

public theorem signedBall_sub_two_subset_signedTypedBall (G : SimpleGraph V) (M : Set V)
    (r : ℤ) (s : V) (live : Live G M s) :
    signedBall G (r - 2) s ⊆ signedTypedBall G M r s := by
  intro x hx
  obtain ⟨hr, hd⟩ := hx
  have hr' : 0 < r := by omega
  obtain ⟨w, hwM, hws⟩ := live
  rw [signedTypedBall_eq_iUnion G M hr' s]
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
  refine ⟨w, ⟨hwM, hws⟩, by omega, ?_⟩
  have e : ((r - 1).toNat : ℕ∞) = ((r - 2).toNat : ℕ∞) + 1 := by
    have : (r - 1).toNat = (r - 2).toNat + 1 := by omega
    rw [this]
    push_cast
    rfl
  calc G.edist w x ≤ G.edist w s + G.edist s x := SimpleGraph.edist_triangle
    _ ≤ 1 + ((r - 2).toNat : ℕ∞) := add_le_add (edist_le_one_of_closedNbhd G hws) hd
    _ = ((r - 1).toNat : ℕ∞) := by rw [e, add_comm]

public theorem signedTypedBall_subset_signedBall (G : SimpleGraph V) (M : Set V) (r : ℤ)
    (s : V) : signedTypedBall G M r s ⊆ signedBall G r s := by
  intro x hx
  have hr : 0 < r := hx.1
  rw [signedTypedBall_eq_iUnion G M hr s] at hx
  simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop] at hx
  obtain ⟨w, ⟨_, hws⟩, -, hd⟩ := hx
  refine ⟨hr.le, ?_⟩
  have e : (r.toNat : ℕ∞) = 1 + ((r - 1).toNat : ℕ∞) := by
    have : r.toNat = (r - 1).toNat + 1 := by omega
    rw [this, add_comm]
    push_cast
    rfl
  have hsw : G.edist s w ≤ 1 := by
    rw [SimpleGraph.edist_comm]; exact edist_le_one_of_closedNbhd G hws
  calc G.edist s x ≤ G.edist s w + G.edist w x := SimpleGraph.edist_triangle
    _ ≤ 1 + ((r - 1).toNat : ℕ∞) := add_le_add hsw hd
    _ = (r.toNat : ℕ∞) := e.symm

public theorem symmDiff_signedTypedBall_subset (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    (s : V) (live₁ : Live G M₁ s) (live₂ : Live G M₂ s) :
    symmDiff (signedTypedBall G M₁ r s) (signedTypedBall G M₂ r s) ⊆
      signedBall G r s \ signedBall G (r - 2) s := by
  intro x hx
  rcases hx with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · exact ⟨signedTypedBall_subset_signedBall G M₁ r s h1,
      fun hb => h2 (signedBall_sub_two_subset_signedTypedBall G M₂ r s live₂ hb)⟩
  · exact ⟨signedTypedBall_subset_signedBall G M₂ r s h2,
      fun hb => h1 (signedBall_sub_two_subset_signedTypedBall G M₁ r s live₁ hb)⟩

public theorem mem_shell_of_disagree (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (s x : V)
    (live₁ : Live G M₁ s) (live₂ : Live G M₂ s)
    (disagree : x ∈ signedTypedBall G M₁ r s ↔ x ∉ signedTypedBall G M₂ r s) :
    s ∈ shell G r x := by
  have hx : x ∈ symmDiff (signedTypedBall G M₁ r s) (signedTypedBall G M₂ r s) := by
    by_cases h : x ∈ signedTypedBall G M₁ r s
    · exact Or.inl ⟨h, disagree.1 h⟩
    · exact Or.inr ⟨by by_contra h'; exact h (disagree.2 h'), h⟩
  exact symmDiff_signedTypedBall_subset G M₁ M₂ r s live₁ live₂ hx

public theorem shell_radius (G : SimpleGraph V) {r : ℤ} {s x : V} (h : s ∈ shell G r x) :
    ∃ n : ℕ, G.edist s x = n ∧ (r = n ∨ r = n + 1) := by
  obtain ⟨⟨hr, hd⟩, hn⟩ := h
  have fin : G.edist s x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd
  obtain ⟨n, hn'⟩ := ENat.ne_top_iff_exists.1 fin
  refine ⟨n, hn'.symm, ?_⟩
  rw [← hn'] at hd
  have h1 : n ≤ r.toNat := by exact_mod_cast hd
  have h2 : ¬ (0 ≤ r - 2 ∧ n ≤ (r - 2).toNat) := by
    rintro ⟨a, b⟩
    exact hn ⟨a, by rw [← hn']; exact_mod_cast b⟩
  omega

open Classical in

public theorem card_radii_shell_le_two (G : SimpleGraph V) (s x : V) (R : Finset ℤ) :
    (R.filter fun r => s ∈ shell G r x).card ≤ 2 := by
  by_cases fin : G.edist s x = ⊤
  · have : R.filter (fun r => s ∈ shell G r x) = ∅ := by
      refine filter_eq_empty_iff.2 fun r _ h => ?_
      obtain ⟨n, hn, -⟩ := shell_radius G h
      rw [hn] at fin
      exact ENat.natCast_ne_top n fin
    simp [this]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 fin
    have sub : R.filter (fun r => s ∈ shell G r x) ⊆ {(n : ℤ), (n : ℤ) + 1} := by
      intro r hr
      obtain ⟨m, hm, hrm⟩ := shell_radius G (mem_filter.1 hr).2
      rw [← hn] at hm
      have : n = m := by exact_mod_cast hm
      subst this
      rcases hrm with rfl | rfl <;> simp
    exact (card_le_card sub).trans (card_insert_le _ _)

open Classical in

@[expose] public noncomputable def shellSample (G : SimpleGraph V) {k : ℕ} (c : Fin k → V)
    (r : ℤ) (x : V) : Finset (Fin k) :=
  univ.filter fun i => c i ∈ shell G r x

public theorem sum_card_shellSample_le (G : SimpleGraph V) {k m : ℕ} (c : Fin k → V)
    (ρ : Fin m → ℤ) (hρ : Function.Injective ρ) (x : V) :
    ∑ j, (shellSample G c (ρ j) x).card ≤ 2 * k := by
  classical
  have swap : ∑ j, (shellSample G c (ρ j) x).card =
      ∑ i : Fin k, (univ.filter fun j : Fin m => c i ∈ shell G (ρ j) x).card := by
    simp only [shellSample, card_filter]
    exact sum_comm
  rw [swap]
  calc ∑ i : Fin k, (univ.filter fun j : Fin m => c i ∈ shell G (ρ j) x).card
      ≤ ∑ _i : Fin k, 2 := by
        refine sum_le_sum fun i _ => ?_
        rw [← card_image_of_injective _ hρ]
        refine le_trans (card_le_card ?_) (card_radii_shell_le_two G (c i) x (univ.image ρ))
        intro r hr
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
        exact mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.1 hj).2⟩
    _ = 2 * k := by simp [mul_comm]

public theorem sum_card_shellSample_radius_le {n : ℕ} (ctx : Section74Context n) {k : ℕ}
    (c : Fin k → Fin n) (m : ℕ) (x : Fin n) :
    ∑ j : Fin m, (shellSample ctx.graph c (ctx.radius j) x).card ≤ 2 * k := by
  refine sum_card_shellSample_le ctx.graph c (fun j : Fin m => ctx.radius j) ?_ x
  intro i j h
  simp only [Section74Context.radius] at h
  exact Fin.ext (by omega)

public theorem generalizedBallMem_zero_iff (G : SimpleGraph V) (x v : V) (r : ℤ) :
    GeneralizedBallMem G x 0 v r ↔ x ∈ signedBall G r v := by
  simp only [GeneralizedBallMem, add_zero, signedBall, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn, hle⟩
    refine ⟨by omega, ?_⟩
    rw [SimpleGraph.edist_comm, hn]
    exact_mod_cast (show n ≤ r.toNat by omega)
  · rintro ⟨hr, hd⟩
    rw [SimpleGraph.edist_comm] at hd
    have fin : G.edist x v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hd
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 fin
    refine ⟨n, hn.symm, ?_⟩
    rw [← hn] at hd
    have : n ≤ r.toNat := by exact_mod_cast hd
    omega

public theorem shellSample_traces_card_le [DecidableEq V] (point : V → ℝ × ℝ) {k : ℕ}
    (c : Fin k → V) (r : ℤ) (columns : Finset V) (J : Finset (Fin k)) :
    ((columns.image fun x => shellSample (thresholdGraph point 1) c r x).image (· ∩ J)).card ≤
      5 * (2 * J.card + 1) ^ 4 := by
  classical
  set G := thresholdGraph point 1
  let mem : Fin k → V → Bool := fun i x => decide (c i ∈ shell G r x)
  let base : Finset (V × ℤ) := J.image (fun i => (c i, r)) ∪ J.image (fun i => (c i, r - 2))
  let baseMem : V × ℤ → V → Bool := fun e x => generalizedBallBit G e (x, 0)
  let decode : Fin k → Finset (V × ℤ) → Bool :=
    fun i T => decide ((c i, r) ∈ T ∧ (c i, r - 2) ∉ T)
  have hfam : (columns.image fun x => shellSample G c r x).image (· ∩ J) =
      dualTraces columns J mem := by
    rw [image_image]
    unfold dualTraces
    refine image_congr fun x _ => ?_
    ext i
    simp [shellSample, mem, and_comm]
  have hbit : ∀ e x, baseMem e x = true ↔ x ∈ signedBall G e.2 e.1 := by
    intro e x
    simp [baseMem, generalizedBallBit, generalizedBallMem_zero_iff]
  have determined : ∀ i ∈ J, ∀ x ∈ columns,
      mem i x = decode i (base.filter fun e => baseMem e x = true) := by
    intro i hi x _
    have m1 : (c i, r) ∈ base := mem_union_left _ (mem_image_of_mem _ hi)
    have m2 : (c i, r - 2) ∈ base := mem_union_right _ (mem_image_of_mem _ hi)
    simp only [mem, decode, mem_filter, m1, m2, true_and, hbit, shell, Set.mem_ofPred_eq]
    exact decide_eq_decide.2 Iff.rfl
  have step := dualTraces_card_le_of_decode columns J mem base baseMem decode determined
  have hbase : dualTraces columns base baseMem =
      dualTraces (columns.image fun x => (x, (0 : ℤ))) base (generalizedBallBit G) := by
    unfold dualTraces
    rw [image_image]
    rfl
  have bound := unitThreshold_generalizedBall_dualTraceBound point
    (columns.image fun x => (x, (0 : ℤ))) base
  have hcard : base.card ≤ 2 * J.card := by
    calc base.card ≤ (J.image fun i => (c i, r)).card + (J.image fun i => (c i, r - 2)).card :=
          card_union_le _ _
      _ ≤ J.card + J.card := add_le_add card_image_le card_image_le
      _ = 2 * J.card := by ring
  rw [hfam]
  calc (dualTraces columns J mem).card ≤ (dualTraces columns base baseMem).card := step
    _ ≤ 5 * (base.card + 1) ^ 4 := by rw [hbase]; exact bound
    _ ≤ 5 * (2 * J.card + 1) ^ 4 := by gcongr

end BeyondImp033D

#print axioms BeyondImp033D.signedBall_sub_two_subset_signedTypedBall
#print axioms BeyondImp033D.signedTypedBall_subset_signedBall
#print axioms BeyondImp033D.symmDiff_signedTypedBall_subset
#print axioms BeyondImp033D.mem_shell_of_disagree
#print axioms BeyondImp033D.card_radii_shell_le_two
#print axioms BeyondImp033D.sum_card_shellSample_le
#print axioms BeyondImp033D.sum_card_shellSample_radius_le
#print axioms BeyondImp033D.shellSample_traces_card_le
