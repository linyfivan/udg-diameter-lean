module

public import Mathlib

namespace BaselineAudit

public inductive WalkWithStays {V : Type*} (G : SimpleGraph V) : V → V → ℕ → Prop
  | nil (v) : WalkWithStays G v v 0
  | stay {u v r} : WalkWithStays G u v r → WalkWithStays G u v (r + 1)
  | step {u v w r} : G.Adj u v → WalkWithStays G v w r → WalkWithStays G u w (r + 1)

private theorem ordinaryWalk_withStays {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : WalkWithStays G u v p.length := by
  induction p with
  | nil => exact .nil _
  | cons h p ih => exact .step h ih

public theorem walkWithStays_iff_edist_le {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ} :
    WalkWithStays G u v r ↔ G.edist u v ≤ r := by
  constructor
  · intro h
    induction h with
    | nil => simp
    | stay h ih => exact ih.trans (by exact_mod_cast Nat.le_succ _)
    | @step a b c k hab _ ih =>
      have h := G.edist_triangle (u := a) (v := b) (w := c)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hab] at h
      simpa [Nat.cast_add, add_comm] using h.trans (add_le_add (le_refl 1) ih)
  · intro h
    have finite : G.edist u v ≠ ⊤ := ne_of_lt (h.trans_lt (ENat.natCast_lt_top r))
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top finite
    have bound : p.length ≤ r := by exact_mod_cast hp.le.trans h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le bound
    clear h bound hp finite
    induction k with
    | zero => simpa using ordinaryWalk_withStays p
    | succ k ih => exact .stay ih

public def HasTypedFirstTick {V : Type*} (G : SimpleGraph V) (M : Set V)
    (s t : V) (r : ℕ) : Prop :=
  ∃ w ∈ M, (w = s ∨ G.Adj s w) ∧ WalkWithStays G w t r

public theorem hasTypedFirstTick_iff_seed_distance {V : Type*} {G : SimpleGraph V}
    {M : Set V} {s t : V} {r : ℕ} :
    HasTypedFirstTick G M s t r ↔ ∃ w ∈ M, (w = s ∨ G.Adj s w) ∧ G.edist w t ≤ r := by
  simp only [HasTypedFirstTick, walkWithStays_iff_edist_le]

public def HasTypedLastTick {V : Type*} (G : SimpleGraph V) (M : Set V)
    (s t : V) (r : ℕ) : Prop :=
  ∃ w ∈ M, WalkWithStays G s w r ∧ (w = t ∨ G.Adj w t)

public theorem hasTypedFirstTick_iff_hasTypedLastTick_reverse {V : Type*} {G : SimpleGraph V}
    {M : Set V} {s t : V} {r : ℕ} :
    HasTypedFirstTick G M s t r ↔ HasTypedLastTick G M t s r := by
  simp only [HasTypedFirstTick, HasTypedLastTick, walkWithStays_iff_edist_le]
  constructor
  · rintro ⟨w, hw, hs, hd⟩
    rw [G.edist_comm] at hd
    exact ⟨w, hw, hd, hs.imp id (fun h ↦ h.symm)⟩
  · rintro ⟨w, hw, hd, hs⟩
    rw [G.edist_comm] at hd
    exact ⟨w, hw, hs.imp id (fun h ↦ h.symm), hd⟩

public theorem hasTypedFirstTick_univ_iff_edist_le {V : Type*} {G : SimpleGraph V}
    {s t : V} {r : ℕ} :
    HasTypedFirstTick G Set.univ s t r ↔ G.edist s t ≤ (↑(r + 1) : ℕ∞) := by
  rw [← walkWithStays_iff_edist_le]
  constructor
  · rintro ⟨w, _, h | h, ticks⟩
    · subst w
      exact .stay ticks
    · exact .step h ticks
  · intro ticks
    cases ticks with
    | stay h => exact ⟨s, Set.mem_univ _, Or.inl rfl, h⟩
    | step h tail => exact ⟨_, Set.mem_univ _, Or.inr h, tail⟩

open scoped ENat

public theorem lastTick_prepend {V : Type*} {G : SimpleGraph V} {M : Set V}
    {s u t : V} {p k : ℕ} (prefixBound : G.edist s u ≤ p)
    (tail : HasTypedLastTick G M u t k) :
    HasTypedLastTick G M s t (p + k) := by
  obtain ⟨w, hw, walk, final⟩ := tail
  refine ⟨w, hw, walkWithStays_iff_edist_le.mpr ?_, final⟩
  have tailBound := walkWithStays_iff_edist_le.mp walk
  simpa only [Nat.cast_add] using
    (G.edist_triangle (v := u)).trans (add_le_add prefixBound tailBound)

@[expose] public def TypedTickTail {V : Type*} (G : SimpleGraph V)
    (M : Set V) (x next t : V) : ℕ → Prop
  | 0 => x ∈ M ∧ next = t
  | k + 1 => HasTypedLastTick G M next t k

private theorem lastTick_of_tail_contact {V : Type*} {G : SimpleGraph V}
    {M : Set V} {x y next t : V} {k : ℕ}
    (tail : TypedTickTail G M y next t k) (near : G.edist x next ≤ 1)
    (typedAtEnd : k = 0 → x ∈ M) : HasTypedLastTick G M x t k := by
  cases k with
  | zero =>
    obtain ⟨_, rfl⟩ := tail
    have near' := SimpleGraph.edist_le_one_iff_adj_or_eq.mp near
    exact ⟨x, typedAtEnd rfl, .nil _, near'.elim Or.inr Or.inl⟩
  | succ k =>
    simpa only [Nat.one_add] using
      lastTick_prepend (p := 1) (k := k) near tail

private theorem lastTick_from_tail {V : Type*} {G : SimpleGraph V}
    {M : Set V} {x next t : V} {k : ℕ} (tail : TypedTickTail G M x next t k)
    (step : G.edist x next ≤ 1) : HasTypedLastTick G M x t k := by
  apply lastTick_of_tail_contact tail step
  rintro rfl
  exact tail.1

private theorem tail_one_typed {V : Type*} {G : SimpleGraph V}
    {M : Set V} {x next t : V} (tail : TypedTickTail G M x next t 1) : next ∈ M := by
  obtain ⟨w, hw, walk, _⟩ := (show HasTypedLastTick G M next t 0 from tail)
  cases walk
  exact hw

private theorem lastTick_splice_lt {V : Type*} {G : SimpleGraph V}
    {M : Set V} {x X y Y a d : V} {α β : ℕ}
    (left : TypedTickTail G M x X a α) (right : TypedTickTail G M y Y d β)
    (leftStep : G.edist x X ≤ 1) (rightStep : G.edist y Y ≤ 1)
    (parallel : G.edist x y ≤ 1 ∨ G.edist X Y ≤ 1)
    (diagonal : G.edist x Y ≤ 1 ∨ G.edist X y ≤ 1)
    (shorter : β < α) : HasTypedLastTick G M x d α := by
  have orig := lastTick_from_tail right rightStep
  by_cases close : α = β + 1
  · rcases parallel with near | near
    · simpa only [close, Nat.one_add] using lastTick_prepend (p := 1) near orig
    · have transfer : HasTypedLastTick G M X d β := by
        apply lastTick_of_tail_contact right near
        intro zero
        have one : α = 1 := by omega
        exact tail_one_typed (one ▸ left)
      simpa only [close, Nat.one_add] using lastTick_prepend (p := 1) leftStep transfer
  · have nearTwo : G.edist x y ≤ 2 := by
      have join {u v w : V} (uv : G.edist u v ≤ 1) (vw : G.edist v w ≤ 1) :
          G.edist u w ≤ 2 :=
        (G.edist_triangle (v := v)).trans (by simpa only [one_add_one_eq_two] using add_le_add uv vw)
      rcases diagonal with near | near
      · exact join near (by simpa only [G.edist_comm] using rightStep)
      · exact join leftStep near
    have wide : G.edist x y ≤ (α - β : ℕ) :=
      nearTwo.trans (by exact_mod_cast (show 2 ≤ α - β by omega))
    have fit : α - β + β = α := by omega
    simpa only [fit] using lastTick_prepend wide orig

public theorem lastTick_splice_at_contact {V : Type*} {G : SimpleGraph V}
    {M : Set V} {x X y Y a d : V} {α β : ℕ}
    (left : TypedTickTail G M x X a α) (right : TypedTickTail G M y Y d β)
    (leftStep : G.edist x X ≤ 1) (rightStep : G.edist y Y ≤ 1)
    (parallel : G.edist x y ≤ 1 ∨ G.edist X Y ≤ 1)
    (diagonal : G.edist x Y ≤ 1 ∨ G.edist X y ≤ 1) :
    HasTypedLastTick G M x d α ∨ HasTypedLastTick G M y a β := by
  rcases lt_trichotomy β α with lt | eq | gt
  · exact Or.inl (lastTick_splice_lt left right leftStep rightStep parallel diagonal lt)
  · subst β
    rcases diagonal with near | near
    · refine Or.inl (lastTick_of_tail_contact right near ?_)
      rintro rfl
      exact left.1
    · refine Or.inr (lastTick_of_tail_contact left (by simpa only [G.edist_comm] using near) ?_)
      rintro rfl
      exact right.1
  · have parallel' : G.edist y x ≤ 1 ∨ G.edist Y X ≤ 1 := by
      simpa only [G.edist_comm] using parallel
    have diagonal' : G.edist y X ≤ 1 ∨ G.edist Y x ≤ 1 := by
      simpa only [G.edist_comm] using diagonal.symm
    exact Or.inr (lastTick_splice_lt right left rightStep leftStep parallel' diagonal' gt)

public theorem lastTick_splice_from_sources {V : Type*} {G : SimpleGraph V}
    {M : Set V} {s t x X y Y a d : V} {p q α β : ℕ}
    (prefixLeft : G.edist s x ≤ p) (prefixRight : G.edist t y ≤ q)
    (left : TypedTickTail G M x X a α) (right : TypedTickTail G M y Y d β)
    (leftStep : G.edist x X ≤ 1) (rightStep : G.edist y Y ≤ 1)
    (parallel : G.edist x y ≤ 1 ∨ G.edist X Y ≤ 1)
    (diagonal : G.edist x Y ≤ 1 ∨ G.edist X y ≤ 1) :
    HasTypedLastTick G M s d (p + α) ∨ HasTypedLastTick G M t a (q + β) :=
  (lastTick_splice_at_contact left right leftStep rightStep parallel diagonal).imp
    (lastTick_prepend prefixLeft) (lastTick_prepend prefixRight)

public structure LastTickTrajectory {V : Type*} (G : SimpleGraph V) (M : Set V)
    (s t : V) (k : ℕ) where
  vertex : ℕ → V
  start : vertex 0 = s
  typed : vertex k ∈ M
  finish : vertex (k + 1) = t
  step (i : ℕ) (hi : i ≤ k) : G.edist (vertex i) (vertex (i + 1)) ≤ 1

public theorem HasTypedLastTick.exists_trajectory {V : Type*} {G : SimpleGraph V} {M : Set V}
    {s t : V} {k : ℕ} (typed : HasTypedLastTick G M s t k) :
    Nonempty (LastTickTrajectory G M s t k) := by
  obtain ⟨w, hw, path, final⟩ := typed
  have budget := walkWithStays_iff_edist_le.mp path
  have finite := ne_of_lt (budget.trans_lt (ENat.natCast_lt_top k))
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top finite
  have len : p.length ≤ k := by exact_mod_cast hp.le.trans budget
  let vertex (i : ℕ) := if i ≤ k then p.getVert i else t
  refine ⟨⟨vertex, ?_, ?_, ?_, ?_⟩⟩
  · simp [vertex]
  · simpa [vertex, p.getVert_of_length_le len] using hw
  · simp [vertex]
  · intro i hi
    have before : vertex i = p.getVert i := if_pos hi
    by_cases mid : i < k
    · have next : vertex (i + 1) = p.getVert (i + 1) := if_pos (by omega)
      rw [before, next, SimpleGraph.edist_le_one_iff_adj_or_eq]
      by_cases early : i < p.length
      · exact Or.inl (p.adj_getVert_succ early)
      · right
        rw [p.getVert_of_length_le (by omega), p.getVert_of_length_le (by omega)]
    · have last : i = k := by omega
      subst i
      rw [before, p.getVert_of_length_le len, show vertex (k + 1) = t from by simp [vertex],
        SimpleGraph.edist_le_one_iff_adj_or_eq]
      exact final.symm

public theorem LastTickTrajectory.edist_le {V : Type*} {G : SimpleGraph V} {M : Set V}
    {s t : V} {k : ℕ} (path : LastTickTrajectory G M s t k)
    (i j : ℕ) (within : i + j ≤ k + 1) :
    G.edist (path.vertex i) (path.vertex (i + j)) ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prefixBound := ih (by omega)
    have next := path.step (i + j) (by omega)
    simpa only [Nat.add_assoc, Nat.cast_add, Nat.cast_one] using
      (G.edist_triangle (v := path.vertex (i + j))).trans (add_le_add prefixBound next)

public theorem LastTickTrajectory.cut {V : Type*} {G : SimpleGraph V} {M : Set V}
    {s t : V} {k : ℕ} (path : LastTickTrajectory G M s t k)
    (i : ℕ) (hi : i ≤ k) :
    G.edist s (path.vertex i) ≤ i ∧
      TypedTickTail G M (path.vertex i) (path.vertex (i + 1)) t (k - i) := by
  refine ⟨?_, ?_⟩
  · simpa only [Nat.zero_add, path.start] using path.edist_le 0 i (by omega)
  · cases remaining : k - i with
    | zero =>
      have eq : i = k := by omega
      subst i
      exact ⟨path.typed, path.finish⟩
    | succ rest =>
      change HasTypedLastTick G M (path.vertex (i + 1)) t rest
      refine ⟨path.vertex k, path.typed, walkWithStays_iff_edist_le.mpr ?_, ?_⟩
      · have align : i + 1 + rest = k := by omega
        simpa only [align] using path.edist_le (i + 1) rest (by omega)
      · have final := SimpleGraph.edist_le_one_iff_adj_or_eq.mp (path.step k le_rfl)
        rw [path.finish] at final
        exact final.symm

#print axioms walkWithStays_iff_edist_le
#print axioms hasTypedFirstTick_iff_seed_distance
#print axioms hasTypedFirstTick_iff_hasTypedLastTick_reverse
#print axioms hasTypedFirstTick_univ_iff_edist_le
#print axioms lastTick_prepend
#print axioms lastTick_splice_at_contact
#print axioms lastTick_splice_from_sources
#print axioms HasTypedLastTick.exists_trajectory
#print axioms LastTickTrajectory.cut

end BaselineAudit
