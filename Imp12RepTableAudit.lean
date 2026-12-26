module

public import Section74ShatterAudit
public import Section74ContextAudit
public import Bfs74LayerLogicAudit

namespace ImproveAudit

open BaselineAudit

open scoped ENat

variable {V : Type*}

@[expose] public def closedNbhdSet (G : SimpleGraph V) (M : Set V) : Set V :=
  {s | ∃ v ∈ M, v = s ∨ G.Adj s v}

@[expose] public def repMarks (G : SimpleGraph V) (types : Set V) (r : ℤ) (a : V) : Set V :=
  {v | v ∈ types ∧ 0 < r ∧ G.edist a v ≤ ((r - 1).toNat : ℕ∞)}

@[expose] public def typedTypes (kind : V → ℕ) (t : ℕ) : Set V := {v | kind v + 1 = t}

@[expose] public def cumulativeTypes (kind : V → ℕ) (t : ℕ) : Set V := {v | kind v < t}

@[expose] public def repTableClosedForm (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    (f : RoundRowFamily) (a : V) : Set V :=
  match f with
  | .previousFull => signedBall G (r - 1) a
  | .typed t => closedNbhdSet G (repMarks G (typedTypes kind t) r a)
  | .cumulative t => closedNbhdSet G (repMarks G (cumulativeTypes kind t) r a)

@[expose] public noncomputable def repTableBit (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    (f : RoundRowFamily) (a s : V) : Bool := by
  classical
  exact decide (s ∈ repTableClosedForm G kind r f a)

public theorem mem_signedBall_iff {G : SimpleGraph V} {ρ : ℤ} {s a : V} :
    a ∈ signedBall G ρ s ↔ 0 ≤ ρ ∧ G.edist s a ≤ (ρ.toNat : ℕ∞) := Iff.rfl

public theorem mem_signedBall_comm {G : SimpleGraph V} {ρ : ℤ} {s a : V} :
    a ∈ signedBall G ρ s ↔ s ∈ signedBall G ρ a := by
  simp only [mem_signedBall_iff, G.edist_comm]

public theorem mem_signedTypedBall_iff {G : SimpleGraph V} {types : Set V} {r : ℤ} {s a : V} :
    a ∈ signedTypedBall G types r s ↔
      0 < r ∧ ∃ v, v ∈ types ∧ (v = s ∨ G.Adj s v) ∧ G.edist v a ≤ ((r - 1).toNat : ℕ∞) := by
  change (0 < r ∧ HasTypedFirstTick G types s a (r - 1).toNat) ↔ _
  rw [hasTypedFirstTick_iff_seed_distance]

public theorem mem_signedTypedBall_iff' {G : SimpleGraph V} {types : Set V} {r : ℤ} {s a : V} :
    a ∈ signedTypedBall G types r s ↔
      0 < r ∧ ∃ v, v ∈ types ∧ (v = s ∨ G.Adj s v) ∧ G.edist a v ≤ ((r - 1).toNat : ℕ∞) := by
  rw [mem_signedTypedBall_iff]
  simp only [G.edist_comm]

public theorem mem_signedTypedBall_iff_mem_closedNbhd {G : SimpleGraph V} {types : Set V}
    {r : ℤ} {s a : V} :
    a ∈ signedTypedBall G types r s ↔ s ∈ closedNbhdSet G (repMarks G types r a) := by
  rw [mem_signedTypedBall_iff']
  simp only [closedNbhdSet, repMarks, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, v, hv, near, d⟩
    exact ⟨v, ⟨hv, hr, d⟩, near⟩
  · rintro ⟨v, ⟨hv, hr, d⟩, near⟩
    exact ⟨hr, v, hv, near, d⟩

public theorem repMarks_of_pos (G : SimpleGraph V) (types : Set V) {r : ℤ} (pos : 0 < r)
    (a : V) : repMarks G types r a = {v | v ∈ types ∧ G.edist a v ≤ ((r - 1).toNat : ℕ∞)} := by
  ext v
  simp [repMarks, pos]

public theorem repMarks_eq_inter_signedBall (G : SimpleGraph V) (types : Set V) (r : ℤ)
    (a : V) : repMarks G types r a = types ∩ signedBall G (r - 1) a := by
  ext v
  simp only [repMarks, signedBall, Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hv, hr, d⟩
    exact ⟨hv, by omega, d⟩
  · rintro ⟨hv, hr, d⟩
    exact ⟨hv, by omega, d⟩

public theorem mem_roundBallRow_previousFull_iff {G : SimpleGraph V} {kind : V → ℕ} {r : ℤ}
    {s a : V} :
    a ∈ roundBallRow G kind r .previousFull s ↔
      0 ≤ r - 1 ∧ G.edist a s ≤ ((r - 1).toNat : ℕ∞) := by
  change a ∈ signedBall G (r - 1) s ↔ _
  rw [mem_signedBall_comm]
  rfl

public theorem mem_roundBallRow_iff_mem_closedForm {G : SimpleGraph V} {kind : V → ℕ} {r : ℤ}
    (f : RoundRowFamily) {s a : V} :
    a ∈ roundBallRow G kind r f s ↔ s ∈ repTableClosedForm G kind r f a := by
  cases f with
  | previousFull => exact mem_signedBall_comm
  | typed t => exact mem_signedTypedBall_iff_mem_closedNbhd
  | cumulative t => exact mem_signedTypedBall_iff_mem_closedNbhd

public theorem roundBallBit_eq_true_iff {G : SimpleGraph V} {kind : V → ℕ} {r : ℤ}
    {f : RoundRowFamily} {s a : V} :
    roundBallBit G kind r f s a = true ↔ a ∈ roundBallRow G kind r f s := by
  simp [roundBallBit]

public theorem repTable_eq (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ) (f : RoundRowFamily)
    (a : V) : (fun s ↦ roundBallBit G kind r f s a) = repTableBit G kind r f a := by
  funext s
  apply Bool.eq_iff_iff.mpr
  rw [roundBallBit_eq_true_iff, mem_roundBallRow_iff_mem_closedForm]
  simp [repTableBit]

public theorem ctx_repTable_eq {n : ℕ} (ctx : Section74Context n) (j : ℕ)
    (i : Fin ((2 * ctx.σ + 1) * n)) (a : Fin n) :
    ctx.rowMatrix j i a =
      repTableBit (thresholdGraph ctx.point 1) ctx.kind (ctx.radius j) (ctx.tag i) a
        (ctx.center i) :=
  congrFun (repTable_eq ctx.graph ctx.kind (ctx.radius j) (ctx.tag i) a) (ctx.center i)

public theorem ctx_repMarks {n : ℕ} (ctx : Section74Context n) (j : ℕ) (types : Set (Fin n))
    (a : Fin n) :
    repMarks ctx.graph types (ctx.radius j) a =
      {v | v ∈ types ∧ ctx.graph.edist a v ≤ (((ctx.r0 + j : ℤ)).toNat : ℕ∞)} := by
  obtain ⟨pos, -, pred, -⟩ := ctx.radius_spec
  rw [repMarks_of_pos _ _ (pos j), pred j]

@[simp] public theorem roundBallRow_typed_zero (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    (s : V) : roundBallRow G kind r (.typed 0) s = ∅ := by
  ext a
  change a ∈ signedTypedBall G {v | kind v + 1 = 0} r s ↔ a ∈ (∅ : Set V)
  rw [mem_signedTypedBall_iff]
  simp

public theorem cumulativeTypes_eq_iUnion (kind : V → ℕ) (t : ℕ) :
    cumulativeTypes kind t = ⋃ (t' : ℕ) (_ : t' ≤ t), typedTypes kind t' := by
  ext v
  simp only [cumulativeTypes, typedTypes, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro h
    exact ⟨kind v + 1, by omega, rfl⟩
  · rintro ⟨t', le, rfl⟩
    omega

public theorem roundBallRow_cumulative_eq_iUnion (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    (t : ℕ) (s : V) :
    roundBallRow G kind r (.cumulative t) s =
      ⋃ (t' : ℕ) (_ : t' ≤ t), roundBallRow G kind r (.typed t') s := by
  ext a
  simp only [Set.mem_iUnion, exists_prop]
  change a ∈ signedTypedBall G {v | kind v < t} r s ↔
    ∃ t', t' ≤ t ∧ a ∈ signedTypedBall G {v | kind v + 1 = t'} r s
  simp only [mem_signedTypedBall_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, v, hv, near, d⟩
    exact ⟨kind v + 1, by omega, hr, v, rfl, near, d⟩
  · rintro ⟨t', le, hr, v, hv, near, d⟩
    exact ⟨hr, v, by omega, near, d⟩

public theorem closedNbhdSet_iUnion {ι : Sort*} (G : SimpleGraph V) (M : ι → Set V) :
    closedNbhdSet G (⋃ i, M i) = ⋃ i, closedNbhdSet G (M i) := by
  ext s
  simp only [closedNbhdSet, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨v, ⟨i, hv⟩, near⟩
    exact ⟨i, v, hv, near⟩
  · rintro ⟨i, v, hv, near⟩
    exact ⟨v, ⟨i, hv⟩, near⟩

public theorem repMarks_iUnion {ι : Sort*} (G : SimpleGraph V) (types : ι → Set V) (r : ℤ)
    (a : V) : repMarks G (⋃ i, types i) r a = ⋃ i, repMarks G (types i) r a := by
  ext v
  simp only [repMarks, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨i, hv⟩, hr, d⟩
    exact ⟨i, hv, hr, d⟩
  · rintro ⟨i, hv, hr, d⟩
    exact ⟨⟨i, hv⟩, hr, d⟩

public theorem repMarks_cumulative_eq_iUnion (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    (t : ℕ) (a : V) :
    repMarks G (cumulativeTypes kind t) r a =
      ⋃ (t' : ℕ) (_ : t' ≤ t), repMarks G (typedTypes kind t') r a := by
  rw [cumulativeTypes_eq_iUnion, repMarks_iUnion]
  simp only [repMarks_iUnion]

public theorem repTableClosedForm_cumulative_succ (G : SimpleGraph V) (kind : V → ℕ) (r : ℤ)
    (k : ℕ) (a : V) :
    repTableClosedForm G kind r (.cumulative (k + 1)) a =
      repTableClosedForm G kind r (.cumulative k) a ∪
        repTableClosedForm G kind r (.typed (k + 1)) a := by
  ext s
  rw [Set.mem_union, ← mem_roundBallRow_iff_mem_closedForm, ← mem_roundBallRow_iff_mem_closedForm,
    ← mem_roundBallRow_iff_mem_closedForm, roundBallRow_cumulative_succ, Set.mem_union]

public theorem roundBallRow_of_nonpos (G : SimpleGraph V) (kind : V → ℕ) {r : ℤ} (h : r ≤ 0)
    (f : RoundRowFamily) (s : V) : roundBallRow G kind r f s = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  cases f with
  | previousFull =>
    change a ∉ signedBall G (r - 1) s
    rw [signedBall_neg G s (by omega)]
    exact Set.notMem_empty a
  | typed t =>
    change a ∉ signedTypedBall G _ r s
    rw [mem_signedTypedBall_iff]
    omega
  | cumulative t =>
    change a ∉ signedTypedBall G _ r s
    rw [mem_signedTypedBall_iff]
    omega

public theorem repMarks_of_nonpos (G : SimpleGraph V) (types : Set V) {r : ℤ} (h : r ≤ 0)
    (a : V) : repMarks G types r a = ∅ := by
  ext v
  simp only [repMarks, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  omega

public theorem repTableClosedForm_of_nonpos (G : SimpleGraph V) (kind : V → ℕ) {r : ℤ}
    (h : r ≤ 0) (f : RoundRowFamily) (a : V) : repTableClosedForm G kind r f a = ∅ := by
  ext s
  rw [← mem_roundBallRow_iff_mem_closedForm, roundBallRow_of_nonpos G kind h]
  rfl

public theorem repMarks_one (G : SimpleGraph V) (types : Set V) (a : V) :
    repMarks G types 1 a = {v | v ∈ types ∧ v = a} := by
  ext v
  simp only [repMarks, Set.mem_ofPred_eq, zero_lt_one, true_and, sub_self, Int.toNat_zero,
    Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff]
  exact and_congr_right fun _ ↦ eq_comm

public theorem mem_signedTypedBall_one_iff {G : SimpleGraph V} {types : Set V} {s a : V} :
    a ∈ signedTypedBall G types 1 s ↔ a ∈ types ∧ (a = s ∨ G.Adj s a) := by
  rw [mem_signedTypedBall_iff_mem_closedNbhd, repMarks_one]
  simp only [closedNbhdSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨hv, rfl⟩, near⟩
    exact ⟨hv, near⟩
  · rintro ⟨hv, near⟩
    exact ⟨a, ⟨hv, rfl⟩, near⟩

public theorem mem_roundBallRow_previousFull_one_iff {G : SimpleGraph V} {kind : V → ℕ}
    {s a : V} : a ∈ roundBallRow G kind 1 .previousFull s ↔ a = s := by
  change a ∈ signedBall G (1 - 1) s ↔ _
  rw [sub_self, signedBall_zero]
  rfl

public theorem repMarks_empty (G : SimpleGraph V) (r : ℤ) (a : V) :
    repMarks G ∅ r a = ∅ := by
  ext v
  simp [repMarks]

@[simp] public theorem closedNbhdSet_empty (G : SimpleGraph V) : closedNbhdSet G ∅ = ∅ := by
  ext s
  simp [closedNbhdSet]

public theorem signedTypedBall_empty (G : SimpleGraph V) (r : ℤ) (s : V) :
    signedTypedBall G ∅ r s = ∅ := by
  ext a
  rw [mem_signedTypedBall_iff_mem_closedNbhd, repMarks_empty, closedNbhdSet_empty]
  rfl

public theorem self_mem_roundBallRow_previousFull_iff {G : SimpleGraph V} {kind : V → ℕ}
    {r : ℤ} {a : V} : a ∈ roundBallRow G kind r .previousFull a ↔ 1 ≤ r := by
  change a ∈ signedBall G (r - 1) a ↔ _
  rw [mem_signedBall_iff, SimpleGraph.edist_self]
  simp only [zero_le, and_true]
  omega

public theorem self_mem_signedTypedBall_iff {G : SimpleGraph V} {types : Set V} {r : ℤ}
    {a : V} :
    a ∈ signedTypedBall G types r a ↔
      0 < r ∧ (a ∈ types ∨ (2 ≤ r ∧ ∃ v ∈ types, G.Adj a v)) := by
  rw [mem_signedTypedBall_iff]
  constructor
  · rintro ⟨hr, v, hv, rfl | adj, d⟩
    · exact ⟨hr, Or.inl hv⟩
    · refine ⟨hr, Or.inr ⟨?_, v, hv, adj⟩⟩
      by_contra small
      have zero : (r - 1).toNat = 0 := by omega
      rw [zero, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at d
      exact G.loopless.irrefl a (d ▸ adj)
  · rintro ⟨hr, ha | ⟨two, v, hv, adj⟩⟩
    · exact ⟨hr, a, ha, Or.inl rfl, by simp⟩
    · refine ⟨hr, v, hv, Or.inr adj, ?_⟩
      rw [G.edist_comm, SimpleGraph.edist_eq_one_iff_adj.mpr adj]
      exact_mod_cast (show 1 ≤ (r - 1).toNat by omega)

public theorem seedDist_lt_iff_exists_edist {n : ℕ} {G : SimpleGraph (Fin n)}
    {seeds : Set (Fin n)} {k : ℕ} {v : Fin n} :
    seedDist G seeds k v < n ↔ ∃ x ∈ seeds, G.edist x v ≤ (k : ℕ∞) := by
  rw [seedDist_lt_iff]
  constructor
  · rintro ⟨i, hi, ⟨x, hx, d⟩, -⟩
    exact ⟨x, hx, d.trans (by exact_mod_cast hi)⟩
  · intro reach
    have le : (⨅ s ∈ seeds, G.edist s v) ≤ (k : ℕ∞) := reachedBySeeds_iff_iInf_le.mp reach
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top (ENat.natCast_ne_top k) le)
    refine ⟨m, ?_, seedLayer_iff_iInf_eq.mpr hm.symm⟩
    rw [← hm] at le
    exact_mod_cast le

public theorem seedDist_singleton_lt_iff {n : ℕ} {G : SimpleGraph (Fin n)} {a v : Fin n}
    {k : ℕ} : seedDist G {a} k v < n ↔ G.edist a v ≤ (k : ℕ∞) := by
  rw [seedDist_lt_iff_exists_edist]
  simp

public theorem seedDist_one_lt_iff_mem_closedNbhd {n : ℕ} {G : SimpleGraph (Fin n)}
    {M : Set (Fin n)} {s : Fin n} : seedDist G M 1 s < n ↔ s ∈ closedNbhdSet G M := by
  rw [seedDist_lt_iff_exists_edist]
  simp only [closedNbhdSet, Set.mem_ofPred_eq, Nat.cast_one,
    SimpleGraph.edist_le_one_iff_adj_or_eq]
  constructor
  · rintro ⟨x, hx, adj | rfl⟩
    · exact ⟨x, hx, Or.inr adj.symm⟩
    · exact ⟨x, hx, Or.inl rfl⟩
  · rintro ⟨x, hx, rfl | adj⟩
    · exact ⟨x, hx, Or.inr rfl⟩
    · exact ⟨x, hx, Or.inl adj.symm⟩

public theorem repMarks_eq_seedDist {n : ℕ} (G : SimpleGraph (Fin n)) (types : Set (Fin n))
    {r : ℤ} (pos : 0 < r) (a : Fin n) :
    repMarks G types r a = {v | v ∈ types ∧ seedDist G {a} (r - 1).toNat v < n} := by
  rw [repMarks_of_pos _ _ pos]
  ext v
  simp only [Set.mem_ofPred_eq, seedDist_singleton_lt_iff]

public theorem mem_signedTypedBall_iff_seedDist {n : ℕ} {G : SimpleGraph (Fin n)}
    {types : Set (Fin n)} {r : ℤ} (pos : 0 < r) {s a : Fin n} :
    a ∈ signedTypedBall G types r s ↔
      seedDist G {v | v ∈ types ∧ seedDist G {a} (r - 1).toNat v < n} 1 s < n := by
  rw [mem_signedTypedBall_iff_mem_closedNbhd, seedDist_one_lt_iff_mem_closedNbhd,
    repMarks_eq_seedDist G types pos]

public theorem mem_roundBallRow_previousFull_iff_seedDist {n : ℕ} {G : SimpleGraph (Fin n)}
    {kind : Fin n → ℕ} {r : ℤ} {s a : Fin n} :
    a ∈ roundBallRow G kind r .previousFull s ↔
      1 ≤ r ∧ seedDist G {a} (r - 1).toNat s < n := by
  rw [mem_roundBallRow_previousFull_iff, seedDist_singleton_lt_iff]
  exact and_congr_left fun _ ↦ by omega

public theorem signedTypedBall_not_symm :
    (0 : Fin 2) ∈ signedTypedBall (⊤ : SimpleGraph (Fin 2)) {0} 1 1 ∧
      (1 : Fin 2) ∉ signedTypedBall (⊤ : SimpleGraph (Fin 2)) {0} 1 0 := by
  simp only [mem_signedTypedBall_one_iff, Set.mem_singleton_iff, SimpleGraph.top_adj]
  decide

end ImproveAudit

#print axioms ImproveAudit.mem_signedBall_comm
#print axioms ImproveAudit.mem_signedTypedBall_iff
#print axioms ImproveAudit.mem_signedTypedBall_iff'
#print axioms ImproveAudit.mem_signedTypedBall_iff_mem_closedNbhd
#print axioms ImproveAudit.repMarks_of_pos
#print axioms ImproveAudit.repMarks_eq_inter_signedBall
#print axioms ImproveAudit.mem_roundBallRow_previousFull_iff
#print axioms ImproveAudit.mem_roundBallRow_iff_mem_closedForm
#print axioms ImproveAudit.roundBallBit_eq_true_iff
#print axioms ImproveAudit.repTable_eq
#print axioms ImproveAudit.ctx_repTable_eq
#print axioms ImproveAudit.ctx_repMarks
#print axioms ImproveAudit.roundBallRow_typed_zero
#print axioms ImproveAudit.cumulativeTypes_eq_iUnion
#print axioms ImproveAudit.roundBallRow_cumulative_eq_iUnion
#print axioms ImproveAudit.closedNbhdSet_iUnion
#print axioms ImproveAudit.repMarks_iUnion
#print axioms ImproveAudit.repMarks_cumulative_eq_iUnion
#print axioms ImproveAudit.repTableClosedForm_cumulative_succ
#print axioms ImproveAudit.roundBallRow_of_nonpos
#print axioms ImproveAudit.repMarks_of_nonpos
#print axioms ImproveAudit.repTableClosedForm_of_nonpos
#print axioms ImproveAudit.repMarks_one
#print axioms ImproveAudit.mem_signedTypedBall_one_iff
#print axioms ImproveAudit.mem_roundBallRow_previousFull_one_iff
#print axioms ImproveAudit.repMarks_empty
#print axioms ImproveAudit.closedNbhdSet_empty
#print axioms ImproveAudit.signedTypedBall_empty
#print axioms ImproveAudit.self_mem_roundBallRow_previousFull_iff
#print axioms ImproveAudit.self_mem_signedTypedBall_iff
#print axioms ImproveAudit.signedTypedBall_not_symm
#print axioms ImproveAudit.seedDist_lt_iff_exists_edist
#print axioms ImproveAudit.seedDist_singleton_lt_iff
#print axioms ImproveAudit.seedDist_one_lt_iff_mem_closedNbhd
#print axioms ImproveAudit.repMarks_eq_seedDist
#print axioms ImproveAudit.mem_signedTypedBall_iff_seedDist
#print axioms ImproveAudit.mem_roundBallRow_previousFull_iff_seedDist
