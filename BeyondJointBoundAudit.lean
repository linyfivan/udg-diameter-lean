module

public import Imp21MixedVCAudit
public import TypedVCAudit

namespace BeyondAudit

open BaselineAudit

public theorem dualTraces_card_le_of_decode {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (columns : Finset X) (rows : Finset I) (mem : I → X → Bool)
    (base : Finset J) (baseMem : J → X → Bool) (decode : I → Finset J → Bool)
    (determined : ∀ i ∈ rows, ∀ x ∈ columns,
      mem i x = decode i (base.filter fun j ↦ baseMem j x = true)) :
    (dualTraces columns rows mem).card ≤ (dualTraces columns base baseMem).card := by
  let f (T : Finset J) : Finset I := rows.filter fun i ↦ decode i T = true
  have included : dualTraces columns rows mem ⊆ (dualTraces columns base baseMem).image f := by
    intro trace h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    refine Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    ext i
    simp only [f, Finset.mem_filter]
    constructor
    · rintro ⟨hi, b⟩
      exact ⟨hi, (determined i hi x hx).trans b⟩
    · rintro ⟨hi, b⟩
      exact ⟨hi, (determined i hi x hx).symm.trans b⟩
  exact (Finset.card_le_card included).trans Finset.card_image_le

public theorem dualTraces_card_le_of_determined {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (columns : Finset X) (rows : Finset I) (mem : I → X → Bool)
    (base : Finset J) (baseMem : J → X → Bool)
    (determined : ∀ x ∈ columns, ∀ y ∈ columns, (∀ j ∈ base, baseMem j x = baseMem j y) →
      ∀ i ∈ rows, mem i x = mem i y) :
    (dualTraces columns rows mem).card ≤ (dualTraces columns base baseMem).card := by
  classical
  let trace (x : X) : Finset J := base.filter fun j ↦ baseMem j x = true
  let decode (i : I) (T : Finset J) : Bool :=
    if h : ∃ x ∈ columns, trace x = T then mem i h.choose else false
  refine dualTraces_card_le_of_decode columns rows mem base baseMem decode ?_
  intro i hi x hx
  have h : ∃ y ∈ columns, trace y = trace x := ⟨x, hx, rfl⟩
  have unfold : decode i (trace x) = mem i h.choose := dite_eq_left h
  change mem i x = decode i (trace x)
  rw [unfold]
  obtain ⟨hy, same⟩ := h.choose_spec
  apply determined x hx _ hy _ i hi
  intro j hj
  have e := Finset.ext_iff.mp same j
  simp only [trace, Finset.mem_filter, hj, true_and] at e
  exact Bool.eq_iff_iff.mpr e.symm

public theorem dualTraces_card_le_of_union {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (columns : Finset X) (rows : Finset I) (mem : I → X → Bool)
    (base : Finset J) (baseMem : J → X → Bool) (support : I → J → Prop)
    (union : ∀ i ∈ rows, ∀ x ∈ columns,
      mem i x = true ↔ ∃ j ∈ base, support i j ∧ baseMem j x = true) :
    (dualTraces columns rows mem).card ≤ (dualTraces columns base baseMem).card := by
  classical
  refine dualTraces_card_le_of_decode columns rows mem base baseMem
    (fun i T ↦ decide (∃ j ∈ T, support i j)) ?_
  intro i hi x hx
  apply Bool.eq_iff_iff.mpr
  rw [union i hi x hx, decide_eq_true_eq]
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨j, hj, s, b⟩
    exact ⟨j, ⟨hj, b⟩, s⟩
  · rintro ⟨j, ⟨hj, b⟩, s⟩
    exact ⟨j, hj, s, b⟩

public theorem dualTraces_card_le_reindex {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (columns : Finset X) (rows : Finset I) (mem : I → X → Bool)
    (project : I → J) (target : J → X → Bool)
    (same : ∀ i ∈ rows, ∀ x ∈ columns, mem i x = target (project i) x) :
    (dualTraces columns rows mem).card ≤
      (dualTraces columns (rows.image project) target).card := by
  refine dualTraces_card_le_of_decode columns rows mem (rows.image project) target
    (fun i T ↦ decide (project i ∈ T)) ?_
  intro i hi x hx
  rw [same i hi x hx]
  have present : project i ∈ rows.image project := Finset.mem_image_of_mem _ hi
  cases h : target (project i) x <;> simp [present, h]

public theorem dualTraces_card_le_reindex_bound {I J X : Type*} [DecidableEq I] [DecidableEq J]
    (columns : Finset X) (rows : Finset I) (mem : I → X → Bool)
    (project : I → J) (target : J → X → Bool) {a d : ℕ}
    (same : ∀ i ∈ rows, ∀ x ∈ columns, mem i x = target (project i) x)
    (bound : DualTraceBound columns target a d) :
    (dualTraces columns rows mem).card ≤ a * (rows.card + 1) ^ d :=
  (dualTraces_card_le_reindex columns rows mem project target same).trans
    ((bound _).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.succ_le_succ Finset.card_image_le) _)))

public theorem dualTraces_card_le_one_of_false {I X : Type*} [DecidableEq I]
    (columns : Finset X) (rows : Finset I) (mem : I → X → Bool)
    (empty : ∀ i ∈ rows, ∀ x ∈ columns, mem i x = false) :
    (dualTraces columns rows mem).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro A hA B hB
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, b⟩
    rw [empty i hi x hx] at b
    exact absurd b (by decide)
  · rintro ⟨hi, b⟩
    rw [empty i hi y hy] at b
    exact absurd b (by decide)

variable {V : Type*}

public theorem mem_signedTypedBall_iff_exists (G : SimpleGraph V) (M : Set V) (r : ℤ) (s x : V)
    (N : Finset V) (hN : ∀ w, (w = s ∨ G.Adj s w) → w ∈ N) :
    x ∈ signedTypedBall G M r s ↔
      ∃ w ∈ N, (0 < r ∧ w ∈ M ∧ (w = s ∨ G.Adj s w)) ∧ x ∈ signedBall G (r - 1) w := by
  by_cases hr : 0 < r
  · rw [signedTypedBall_eq_iUnion G M hr s]
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨w, ⟨hw, adj⟩, hx⟩
      exact ⟨w, hN w adj, ⟨hr, hw, adj⟩, hx⟩
    · rintro ⟨w, -, ⟨-, hw, adj⟩, hx⟩
      exact ⟨w, ⟨hw, adj⟩, hx⟩
  · constructor
    · intro h
      exact (hr h.1).elim
    · rintro ⟨w, -, ⟨h, -⟩, -⟩
      exact (hr h).elim

@[expose] public def jointRow {ι : Type*} (G : SimpleGraph V) (M : ι → Set V) (r : ℤ) :
    V ⊕ (ι × V) → Set V
  | .inl v => signedBall G (r - 1) v
  | .inr p => signedTypedBall G (M p.1) r p.2

@[expose] public noncomputable def jointBit {ι : Type*} (G : SimpleGraph V) (M : ι → Set V)
    (r : ℤ) (ρ : V ⊕ (ι × V)) (x : V) : Bool := by
  classical
  exact decide (x ∈ jointRow G M r ρ)

@[expose] public noncomputable def ordinaryBit (G : SimpleGraph V) (r : ℤ) (v x : V) : Bool := by
  classical
  exact decide (x ∈ signedBall G (r - 1) v)

public theorem jointBit_iff {ι : Type*} {G : SimpleGraph V} {M : ι → Set V} {r : ℤ}
    {ρ : V ⊕ (ι × V)} {x : V} : jointBit G M r ρ x = true ↔ x ∈ jointRow G M r ρ := by
  classical
  unfold jointBit
  exact ⟨of_decide_eq_true, decide_eq_true⟩

public theorem ordinaryBit_iff {G : SimpleGraph V} {r : ℤ} {v x : V} :
    ordinaryBit G r v x = true ↔ x ∈ signedBall G (r - 1) v := by
  classical
  unfold ordinaryBit
  exact ⟨of_decide_eq_true, decide_eq_true⟩

public theorem roundBallBit_iff {G : SimpleGraph V} {kind : V → ℕ} {r : ℤ}
    {tag : RoundRowFamily} {s x : V} :
    roundBallBit G kind r tag s x = true ↔ x ∈ roundBallRow G kind r tag s := by
  classical
  unfold roundBallBit
  exact ⟨of_decide_eq_true, decide_eq_true⟩

@[expose] public def JointCentred {ι : Type*} (S N : Finset V) : V ⊕ (ι × V) → Prop
  | .inl v => v ∈ N
  | .inr p => p.2 ∈ S

@[expose] public noncomputable def closedNbhd [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun w ↦ ∃ s ∈ S, w = s ∨ G.Adj s w

public theorem closedNbhd_covers [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∀ s ∈ S, ∀ w, (w = s ∨ G.Adj s w) → w ∈ closedNbhd G S := by
  classical
  intro s hs w hw
  simp only [closedNbhd, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨s, hs, hw⟩

public theorem ordinaryBit_eq_roundBallBit (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ) :
    ordinaryBit G r = roundBallBit G kind r .previousFull := by
  classical
  funext v x
  apply Bool.eq_iff_iff.mpr
  rw [ordinaryBit_iff, roundBallBit_iff]
  rfl

public theorem jointBit_dualTraces_le_ordinary {ι : Type*} [DecidableEq V] [DecidableEq ι]
    (G : SimpleGraph V) (M : ι → Set V) (r : ℤ) (S N : Finset V)
    (hN : ∀ s ∈ S, ∀ w, (w = s ∨ G.Adj s w) → w ∈ N)
    (columns : Finset V) (rows : Finset (V ⊕ (ι × V)))
    (centred : ∀ ρ ∈ rows, JointCentred S N ρ) :
    (dualTraces columns rows (jointBit G M r)).card ≤
      (dualTraces columns N (ordinaryBit G r)).card := by
  classical
  let support : V ⊕ (ι × V) → V → Prop
    | .inl v, w => w = v
    | .inr p, w => 0 < r ∧ w ∈ M p.1 ∧ (w = p.2 ∨ G.Adj p.2 w)
  refine dualTraces_card_le_of_union columns rows (jointBit G M r) N (ordinaryBit G r) support ?_
  intro ρ hρ x _
  have hc := centred ρ hρ
  cases ρ with
  | inl v =>
    simp only [jointBit_iff, jointRow, ordinaryBit_iff, support]
    constructor
    · intro h
      exact ⟨v, hc, rfl, h⟩
    · rintro ⟨w, -, rfl, h⟩
      exact h
  | inr p =>
    simp only [jointBit_iff, jointRow, ordinaryBit_iff, support]
    exact mem_signedTypedBall_iff_exists G (M p.1) r p.2 x N (hN p.2 hc)

public theorem unitThreshold_jointBit_dualTraces_le {ι : Type*} [DecidableEq V] [DecidableEq ι]
    (point : V → ℝ × ℝ) (M : ι → Set V) (r : ℤ) (S N : Finset V)
    (hN : ∀ s ∈ S, ∀ w, (w = s ∨ (thresholdGraph point 1).Adj s w) → w ∈ N)
    (columns : Finset V) (rows : Finset (V ⊕ (ι × V)))
    (centred : ∀ ρ ∈ rows, JointCentred S N ρ) :
    (dualTraces columns rows (jointBit (thresholdGraph point 1) M r)).card ≤
      5 * (N.card + 1) ^ 4 := by
  refine (jointBit_dualTraces_le_ordinary _ M r S N hN columns rows centred).trans ?_
  rw [ordinaryBit_eq_roundBallBit _ (fun _ ↦ 0)]
  exact unitThreshold_roundBallBit_dualTraceBound point (fun _ ↦ 0) r columns .previousFull N

public theorem unitThreshold_jointBit_closedNbhd_le {ι : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq ι] (point : V → ℝ × ℝ) (M : ι → Set V) (r : ℤ) (S : Finset V)
    (columns : Finset V) (rows : Finset (V ⊕ (ι × V)))
    (centred : ∀ ρ ∈ rows, JointCentred S (closedNbhd (thresholdGraph point 1) S) ρ) :
    (dualTraces columns rows (jointBit (thresholdGraph point 1) M r)).card ≤
      5 * ((closedNbhd (thresholdGraph point 1) S).card + 1) ^ 4 :=
  unitThreshold_jointBit_dualTraces_le point M r S _ (closedNbhd_covers _ S) columns rows centred

public theorem unitDisk_jointBit_closedNbhd_le {ι : Type*} [DecidableEq ι] {n : ℕ}
    (point : UDG.Spec.Input n) (M : ι → Set (Fin n)) (r : ℤ) (S : Finset (Fin n))
    (columns : Finset (Fin n)) (rows : Finset (Fin n ⊕ (ι × Fin n)))
    (centred : ∀ ρ ∈ rows, JointCentred S (closedNbhd (UDG.Spec.unitDiskGraph point) S) ρ) :
    (dualTraces columns rows (jointBit (UDG.Spec.unitDiskGraph point) M r)).card ≤
      5 * ((closedNbhd (UDG.Spec.unitDiskGraph point) S).card + 1) ^ 4 := by
  rw [unitDiskGraph_eq_threshold] at centred ⊢
  exact unitThreshold_jointBit_closedNbhd_le _ M r S columns rows centred

@[expose] public def roundTypeSet (kind : V → ℕ) : RoundRowFamily → Set V
  | .previousFull => ∅
  | .typed t => {v | kind v + 1 = t}
  | .cumulative t => {v | kind v < t}

public theorem unitThreshold_roundRows_dualTraces_le_nbhd {I : Type*} [DecidableEq V]
    [DecidableEq I] (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ) (columns : Finset V)
    (tag : I → RoundRowFamily) (center : I → V) (sample : Finset I) (S N : Finset V)
    (hN : ∀ s ∈ S, ∀ w, (w = s ∨ (thresholdGraph point 1).Adj s w) → w ∈ N)
    (centred : ∀ i ∈ sample,
      (tag i = .previousFull → center i ∈ N) ∧ (tag i ≠ .previousFull → center i ∈ S)) :
    (dualTraces columns sample
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)).card ≤
        5 * (N.card + 1) ^ 4 := by
  classical
  let G := thresholdGraph point 1
  let project (i : I) : V ⊕ (RoundRowFamily × V) :=
    if tag i = .previousFull then .inl (center i) else .inr (tag i, center i)
  refine (dualTraces_card_le_reindex columns sample _ project
    (jointBit G (roundTypeSet kind) r) ?_).trans ?_
  · intro i _ x _
    apply Bool.eq_iff_iff.mpr
    by_cases prev : tag i = .previousFull
    · rw [show project i = .inl (center i) from ite_eq_left prev, jointBit_iff, roundBallBit_iff,
        prev]
      rfl
    · rw [show project i = .inr (tag i, center i) from ite_eq_right prev, jointBit_iff,
        roundBallBit_iff]
      simp only [jointRow]
      cases h : tag i with
      | previousFull => exact (prev h).elim
      | typed t => exact Iff.rfl
      | cumulative t => exact Iff.rfl
  · apply unitThreshold_jointBit_dualTraces_le point _ r S N hN columns
    intro ρ hρ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hρ
    by_cases prev : tag i = .previousFull
    · rw [show project i = .inl (center i) from ite_eq_left prev]
      exact (centred i hi).1 prev
    · rw [show project i = .inr (tag i, center i) from ite_eq_right prev]
      exact (centred i hi).2 prev

public theorem roundBallBit_of_nonpos (G : SimpleGraph V) (kind : V → ℕ) {r : ℤ} (hr : r ≤ 0)
    (tag : RoundRowFamily) (s x : V) : roundBallBit G kind r tag s x = false := by
  classical
  have off : x ∉ roundBallRow G kind r tag s := by
    cases tag with
    | previousFull =>
      intro h
      have : 0 ≤ r - 1 := h.1
      omega
    | typed t =>
      intro h
      have : 0 < r := h.1
      omega
    | cumulative t =>
      intro h
      have : 0 < r := h.1
      omega
  cases h : roundBallBit G kind r tag s x
  · rfl
  · exact (off (roundBallBit_iff.mp h)).elim

public theorem unitThreshold_restrictedSearch_dualTraces_le {I : Type*} [DecidableEq V]
    [DecidableEq I] (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ) (t : ℕ) (columns : Finset V)
    (tag : I → RoundRowFamily) (center : I → V) (sample : Finset I)
    (valid : ∀ i ∈ sample, tag i ∈ (RoundPathView.search t).families)
    (restricted : ∀ i ∈ sample, tag i = .previousFull → kind (center i) + 1 = t) :
    (dualTraces columns sample
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)).card ≤
        5 * (sample.card + 1) ^ 4 := by
  classical
  let G := thresholdGraph point 1
  let M : Set V := {v | kind v + 1 = t}
  by_cases hr : 0 < r
  · let project (i : I) : V ⊕ V :=
      if tag i = .previousFull then .inl (center i) else .inr (center i)
    apply dualTraces_card_le_reindex_bound columns sample _ project
      (mixedBit G M (r - 1).toNat) ?_ (mixed_dualTraceBound point M (r - 1).toNat columns)
    intro i hi x _
    apply Bool.eq_iff_iff.mpr
    by_cases prev : tag i = .previousFull
    · rw [show project i = .inl (center i) from ite_eq_left prev, mixedBit_inl_iff G M hr]
      have inM : center i ∈ M := restricted i hi prev
      rw [roundBallBit_iff, prev]
      exact ⟨fun h ↦ ⟨inM, h⟩, fun h ↦ h.2⟩
    · rw [show project i = .inr (center i) from ite_eq_right prev, mixedBit_inr_iff G M hr]
      have typed : tag i = .typed t := by
        have := valid i hi
        simp only [RoundPathView.families, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left prev
      rw [roundBallBit_iff, typed]
      rfl
  · refine (dualTraces_card_le_one_of_false columns sample _ fun i _ x _ ↦
      roundBallBit_of_nonpos _ kind (not_lt.mp hr) (tag i) (center i) x).trans ?_
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

public theorem unitThreshold_restrictedSearchSample_dualTraces_le [DecidableEq V] {m : ℕ}
    (point : V → ℝ × ℝ) (kind : V → ℕ) (r : ℤ) (t : ℕ) (columns : Finset V)
    (tag : Fin m → RoundRowFamily) (center : Fin m → V) (draw : Fin m → Bool) :
    let sample := Finset.univ.filter (fun i ↦ viewSample tag draw (.search t) i = true ∧
      (tag i = .previousFull → kind (center i) + 1 = t))
    (dualTraces columns sample
      (fun i x ↦ roundBallBit (thresholdGraph point 1) kind r (tag i) (center i) x)).card ≤
        5 * (sample.card + 1) ^ 4 := by
  intro sample
  apply unitThreshold_restrictedSearch_dualTraces_le point kind r t columns tag center sample
  · intro i hi
    have picked := (Finset.mem_filter.mp hi).2.1
    have both : tag i ∈ (RoundPathView.search t).families ∧ draw i = true := by
      simpa [viewSample, viewRows] using picked
    exact both.1
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2

public theorem unitDisk_restrictedSearch_dualTraces_le {I : Type*} [DecidableEq I] {n : ℕ}
    (point : UDG.Spec.Input n) (kind : Fin n → ℕ) (r : ℤ) (t : ℕ)
    (columns : Finset (Fin n)) (tag : I → RoundRowFamily) (center : I → Fin n)
    (sample : Finset I) (valid : ∀ i ∈ sample, tag i ∈ (RoundPathView.search t).families)
    (restricted : ∀ i ∈ sample, tag i = .previousFull → kind (center i) + 1 = t) :
    (dualTraces columns sample
      (fun i x ↦ roundBallBit (UDG.Spec.unitDiskGraph point) kind r (tag i) (center i) x)).card ≤
        5 * (sample.card + 1) ^ 4 := by
  rw [unitDiskGraph_eq_threshold]
  exact unitThreshold_restrictedSearch_dualTraces_le _ kind r t columns tag center sample
    valid restricted

end BeyondAudit

#print axioms BeyondAudit.dualTraces_card_le_of_decode
#print axioms BeyondAudit.dualTraces_card_le_of_determined
#print axioms BeyondAudit.dualTraces_card_le_of_union
#print axioms BeyondAudit.dualTraces_card_le_reindex
#print axioms BeyondAudit.jointBit_dualTraces_le_ordinary
#print axioms BeyondAudit.unitThreshold_jointBit_dualTraces_le
#print axioms BeyondAudit.unitThreshold_jointBit_closedNbhd_le
#print axioms BeyondAudit.unitDisk_jointBit_closedNbhd_le
#print axioms BeyondAudit.unitThreshold_roundRows_dualTraces_le_nbhd
#print axioms BeyondAudit.unitThreshold_restrictedSearch_dualTraces_le
#print axioms BeyondAudit.unitThreshold_restrictedSearchSample_dualTraces_le
#print axioms BeyondAudit.unitDisk_restrictedSearch_dualTraces_le
