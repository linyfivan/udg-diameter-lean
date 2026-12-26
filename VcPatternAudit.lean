module

public import TypedVCAudit

namespace BaselineAudit

open scoped ENat

@[expose] public def GeneralizedBallMem {V : Type*} (G : SimpleGraph V)
    (c : V) (K : ℤ) (v : V) (r : ℤ) : Prop :=
  ∃ n : ℕ, G.edist c v = n ∧ (n : ℤ) ≤ r + K

private theorem generalizedBallMem_of_edist_le {V : Type*} {G : SimpleGraph V}
    {c v : V} {K r : ℤ} {n : ℕ} (h : G.edist c v ≤ n) (hn : (n : ℤ) ≤ r + K) :
    GeneralizedBallMem G c K v r := by
  have finite : G.edist c v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp finite
  rw [← hm] at h
  have : m ≤ n := by exact_mod_cast h
  exact ⟨m, hm.symm, by omega⟩

public theorem segmentContact_pivot {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x X y Y z : E} (hx : dist x X ≤ 1) (hy : dist y Y ≤ 1)
    (left : z ∈ segment ℝ x X) (right : z ∈ segment ℝ y Y) :
    (dist x y ≤ 1 ∧ dist x Y ≤ 1) ∨ (dist X y ≤ 1 ∧ dist X Y ≤ 1) ∨
      (dist x y ≤ 1 ∧ dist X y ≤ 1) ∨ (dist x Y ≤ 1 ∧ dist X Y ≤ 1) := by
  have sx : dist x z + dist z X = dist x X := dist_add_dist_of_mem_segment left
  have sy : dist y z + dist z Y = dist y Y := dist_add_dist_of_mem_segment right
  have t1 : dist x y ≤ dist x z + dist y z := by
    rw [dist_comm y z]; exact dist_triangle _ _ _
  have t2 : dist x Y ≤ dist x z + dist z Y := dist_triangle _ _ _
  have t3 : dist X y ≤ dist z X + dist y z := by
    rw [dist_comm y z, dist_comm z X]; exact dist_triangle _ _ _
  have t4 : dist X Y ≤ dist z X + dist z Y := by
    rw [dist_comm z X]; exact dist_triangle _ _ _
  rcases le_total (dist x z) (dist y z) with h1 | h1 <;>
    rcases le_total (dist x z) (dist z Y) with h2 | h2 <;>
    rcases le_total (dist z X) (dist y z) with h3 | h3 <;>
    rcases le_total (dist z X) (dist z Y) with h4 | h4 <;>
    first
    | exact Or.inl ⟨by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))

private theorem near_both_of_mem_segment {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {y Y z : E} (hy : dist y Y ≤ 1) (hz : z ∈ segment ℝ y Y) :
    dist z y ≤ 1 ∧ dist z Y ≤ 1 := by
  have sy : dist y z + dist z Y = dist y Y := dist_add_dist_of_mem_segment hz
  rw [dist_comm z y]
  constructor <;> linarith [dist_nonneg (x := y) (y := z), dist_nonneg (x := z) (y := Y)]

private theorem edist_via {V : Type*} {G : SimpleGraph V} {s p q d : V} {α β : ℕ}
    (sp : G.edist s p ≤ α) (pq : G.edist p q ≤ 1) (qd : G.edist q d ≤ β) :
    G.edist s d ≤ ((α + 1 + β : ℕ) : ℕ∞) := by
  calc
    G.edist s d ≤ G.edist s p + G.edist p q + G.edist q d :=
      (G.edist_triangle (v := q)).trans (add_le_add_left (G.edist_triangle (v := p)) _)
    _ ≤ (α : ℕ∞) + 1 + β := add_le_add (add_le_add sp pq) qd
    _ = _ := by push_cast; rfl

private theorem enat_sum_le {x y : ℕ∞} {n₁ n₂ N : ℕ} (h₁ : x ≤ n₁) (h₂ : y ≤ n₂)
    (h : n₁ + n₂ ≤ N) : x + y ≤ (N : ℕ∞) :=
  (add_le_add h₁ h₂).trans (by exact_mod_cast h)

public theorem LastTickTrajectory.sum_of_trace_contact {V : Type*}
    {point : V → ℝ × ℝ} {M N : Set V} {s t a d : V} {k l : ℕ}
    (left : LastTickTrajectory (thresholdGraph point 1) M s a k)
    (right : LastTickTrajectory (thresholdGraph point 1) N t d l)
    (leftSettled : left.vertex k = a) (rightSettled : right.vertex l = d)
    (contact : (left.geometricTrace ∩ right.geometricTrace).Nonempty) :
    (thresholdGraph point 1).edist s d + (thresholdGraph point 1).edist t a ≤
        ((k + l + 1 : ℕ) : ℕ∞) ∨
      euclideanCoordinates (point a) = euclideanCoordinates (point d) := by
  have adj (u v : V) (h : dist (euclideanCoordinates (point u))
      (euclideanCoordinates (point v)) ≤ 1) : (thresholdGraph point 1).edist u v ≤ 1 :=
    (thresholdGraph_edist_le_one_iff point u v).mpr h
  have len (u v : V) (h : (thresholdGraph point 1).edist u v ≤ 1) :
      dist (euclideanCoordinates (point u)) (euclideanCoordinates (point v)) ≤ 1 :=
    (thresholdGraph_edist_le_one_iff point u v).mp h
  have A (n : ℕ) (hn : n ≤ k + 1) : (thresholdGraph point 1).edist s (left.vertex n) ≤ n := by
    simpa only [Nat.zero_add, left.start] using left.edist_le 0 n (by omega)
  have B (n : ℕ) (hn : n ≤ k) : (thresholdGraph point 1).edist (left.vertex n) a ≤ ((k - n : ℕ) : ℕ∞) := by
    have h := left.edist_le n (k - n) (by omega)
    rwa [Nat.add_sub_cancel' hn, leftSettled] at h
  have A' (n : ℕ) (hn : n ≤ l + 1) : (thresholdGraph point 1).edist t (right.vertex n) ≤ n := by
    simpa only [Nat.zero_add, right.start] using right.edist_le 0 n (by omega)
  have B' (n : ℕ) (hn : n ≤ l) : (thresholdGraph point 1).edist (right.vertex n) d ≤ ((l - n : ℕ) : ℕ∞) := by
    have h := right.edist_le n (l - n) (by omega)
    rwa [Nat.add_sub_cancel' hn, rightSettled] at h
  have zeroA : (thresholdGraph point 1).edist a a ≤ ((0 : ℕ) : ℕ∞) := by simp
  have zeroD : (thresholdGraph point 1).edist d d ≤ ((0 : ℕ) : ℕ∞) := by simp
  obtain ⟨z, zl, zr⟩ := contact
  obtain ⟨i, zi⟩ := Set.mem_iUnion.mp zl
  obtain ⟨j, zj⟩ := Set.mem_iUnion.mp zr
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ l := Nat.le_of_lt_succ j.isLt
  have stepL := left.step i.val hi
  have stepR := right.step j.val hj
  rcases Nat.lt_or_ge i.val k with ik | ik <;> rcases Nat.lt_or_ge j.val l with jl | jl
  ·
    have Ai := A i.val (by omega)
    have Ai1 := A (i.val + 1) (by omega)
    have Bi := B i.val hi
    have Bi1 := B (i.val + 1) (by omega)
    have Aj := A' j.val (by omega)
    have Aj1 := A' (j.val + 1) (by omega)
    have Bj := B' j.val hj
    have Bj1 := B' (j.val + 1) (by omega)
    rcases segmentContact_pivot (len _ _ stepL) (len _ _ stepR) zi zj with
      ⟨xy, xY⟩ | ⟨Xy, XY⟩ | ⟨xy, Xy⟩ | ⟨xY, XY⟩
    · exact Or.inl (enat_sum_le (edist_via Ai (adj _ _ xY) Bj1)
        (edist_via Aj (adj _ _ (by rwa [dist_comm])) Bi) (by omega))
    · exact Or.inl (enat_sum_le (edist_via Ai1 (adj _ _ XY) Bj1)
        (edist_via Aj (adj _ _ (by rwa [dist_comm])) Bi1) (by omega))
    · exact Or.inl (enat_sum_le (edist_via Ai (adj _ _ xy) Bj)
        (edist_via Aj (adj _ _ (by rwa [dist_comm])) Bi1) (by omega))
    · exact Or.inl (enat_sum_le (edist_via Ai (adj _ _ xY) Bj1)
        (edist_via Aj1 (adj _ _ (by rwa [dist_comm])) Bi1) (by omega))
  ·
    have eq : j.val = l := by omega
    rw [eq, rightSettled, right.finish, segment_same, Set.mem_singleton_iff] at zj
    subst zj
    obtain ⟨dx, dX⟩ := near_both_of_mem_segment (len _ _ stepL) zi
    have Ai := A i.val (by omega)
    have Bi1 := B (i.val + 1) (by omega)
    have Al := A' l (by omega)
    rw [rightSettled] at Al
    exact Or.inl (enat_sum_le (edist_via Ai (adj _ _ (by rwa [dist_comm])) zeroD)
      (edist_via Al (adj _ _ dX) Bi1) (by omega))
  ·
    have eq : i.val = k := by omega
    rw [eq, leftSettled, left.finish, segment_same, Set.mem_singleton_iff] at zi
    subst zi
    obtain ⟨ay, aY⟩ := near_both_of_mem_segment (len _ _ stepR) zj
    have Ak := A k (by omega)
    rw [leftSettled] at Ak
    have Aj := A' j.val (by omega)
    have Bj1 := B' (j.val + 1) (by omega)
    exact Or.inl (enat_sum_le (edist_via Ak (adj _ _ aY) Bj1)
      (edist_via Aj (adj _ _ (by rwa [dist_comm])) zeroA) (by omega))
  ·
    have eqi : i.val = k := by omega
    have eqj : j.val = l := by omega
    rw [eqi, leftSettled, left.finish, segment_same, Set.mem_singleton_iff] at zi
    rw [eqj, rightSettled, right.finish, segment_same, Set.mem_singleton_iff] at zj
    exact Or.inr (zi.symm.trans zj)

public theorem exists_settled_trajectory {V : Type*} {G : SimpleGraph V} {s t : V} {n : ℕ}
    (h : G.edist s t = n) :
    ∃ path : LastTickTrajectory G Set.univ s t n, path.vertex n = t := by
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top (by rw [h]; exact ENat.natCast_ne_top n)
  have length : p.length = n := by rw [h] at hp; exact_mod_cast hp
  refine ⟨⟨fun i ↦ p.getVert i, p.getVert_zero, Set.mem_univ _,
    p.getVert_of_length_le (by omega), ?_⟩, p.getVert_of_length_le (by omega)⟩
  intro i hi
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  by_cases early : i < p.length
  · exact Or.inl (p.adj_getVert_succ early)
  · right
    rw [p.getVert_of_length_le (by omega), p.getVert_of_length_le (by omega)]

private theorem unitThreshold_edist_map_le {V : Type*} (point : V → ℝ × ℝ) (f : V → V)
    (fpt : ∀ v, euclideanCoordinates (point (f v)) = euclideanCoordinates (point v))
    (v w : V) :
    (thresholdGraph point 1).edist (f v) (f w) ≤ (thresholdGraph point 1).edist v w := by
  set G := thresholdGraph point 1 with hG
  by_cases top : G.edist v w = ⊤
  · rw [top]; exact le_top
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top top
  rw [← hp]
  clear hp top
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
    have step : G.edist (f a) (f b) ≤ 1 := by
      apply (thresholdGraph_edist_le_one_iff point _ _).mpr
      rw [fpt, fpt]
      exact (thresholdGraph_edist_le_one_iff point _ _).mp
        (SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj))
    calc
      G.edist (f a) (f c) ≤ G.edist (f a) (f b) + G.edist (f b) (f c) := G.edist_triangle
      _ ≤ 1 + (p.length : ℕ∞) := add_le_add step ih
      _ = _ := by rw [SimpleGraph.Walk.length_cons]; push_cast; rw [add_comm]

private theorem fin5_two_others : ∀ a b : Fin 5, a ≠ b →
    ∃ x y : Fin 5, x ≠ y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by decide

private theorem twin_contradiction {V : Type*} (point : V → ℝ × ℝ)
    (u : Fin 5 → V) (r : Fin 5 → ℤ)
    (pairs : ∀ a b : Fin 5, a ≠ b → ∃ (c : V) (K : ℤ), ∀ l,
      GeneralizedBallMem (thresholdGraph point 1) c K (u l) (r l) ↔ l = a ∨ l = b)
    {a b : Fin 5} (hab : a ≠ b)
    (same : euclideanCoordinates (point (u a)) = euclideanCoordinates (point (u b)))
    (le : r a ≤ r b) : False := by
  classical
  set G := thresholdGraph point 1 with hG
  let f : V → V := fun v ↦ if v = u a then u b else v
  have fpt (v : V) : euclideanCoordinates (point (f v)) = euclideanCoordinates (point v) := by
    by_cases h : v = u a
    · simp only [f, h, ite_true, same]
    · simp only [f, h, ite_false]
  have forced (c : V) (K : ℤ) (ina : GeneralizedBallMem G c K (u a) (r a))
      (outb : ¬GeneralizedBallMem G c K (u b) (r b)) : c = u a ∧ K = -r a := by
    obtain ⟨n, hn, bound⟩ := ina
    have centered : c = u a := by
      by_contra hc
      apply outb
      have moved := unitThreshold_edist_map_le point f fpt c (u a)
      have fc : f c = c := by simp only [f, hc, ite_false]
      have fa : f (u a) = u b := by simp only [f, ite_true]
      rw [fc, fa, hn] at moved
      exact generalizedBallMem_of_edist_le moved (by omega)
    subst centered
    rw [SimpleGraph.edist_self] at hn
    have zero : n = 0 := by exact_mod_cast hn.symm
    subst zero
    have near : G.edist (u a) (u b) ≤ ((1 : ℕ) : ℕ∞) := by
      rw [Nat.cast_one]
      apply (thresholdGraph_edist_le_one_iff point _ _).mpr
      rw [same, dist_self]
      exact zero_le_one
    have small : r b + K < 1 := by
      by_contra big
      exact outb (generalizedBallMem_of_edist_le near (by omega))
    exact ⟨rfl, by push_cast at bound; omega⟩
  obtain ⟨x, y, xy, xa, xb, ya, yb⟩ := fin5_two_others a b hab
  obtain ⟨c₁, K₁, m₁⟩ := pairs a x xa.symm
  obtain ⟨c₂, K₂, m₂⟩ := pairs a y ya.symm
  obtain ⟨rfl, rfl⟩ := forced c₁ K₁ ((m₁ a).mpr (Or.inl rfl))
    (fun h ↦ ((m₁ b).mp h).elim (fun e ↦ hab e.symm) (fun e ↦ xb e.symm))
  obtain ⟨hc, hK⟩ := forced c₂ K₂ ((m₂ a).mpr (Or.inl rfl))
    (fun h ↦ ((m₂ b).mp h).elim (fun e ↦ hab e.symm) (fun e ↦ yb e.symm))
  subst hc hK
  have inx := (m₁ x).mpr (Or.inr rfl)
  rcases (m₂ x).mp inx with e | e
  · exact xa e
  · exact xy e

private theorem contact_contradiction {V : Type*} {point : V → ℝ × ℝ}
    {u : Fin 5 → V} {r : Fin 5 → ℤ} {c₁ c₂ : V} {K₁ K₂ : ℤ} {e₁ e₂ : Fin 5} {n₁ n₂ : ℕ}
    (P₁ : LastTickTrajectory (thresholdGraph point 1) Set.univ c₁ (u e₁) n₁)
    (P₂ : LastTickTrajectory (thresholdGraph point 1) Set.univ c₂ (u e₂) n₂)
    (h₁ : P₁.vertex n₁ = u e₁) (h₂ : P₂.vertex n₂ = u e₂)
    (b₁ : (n₁ : ℤ) ≤ r e₁ + K₁) (b₂ : (n₂ : ℤ) ≤ r e₂ + K₂)
    (out₁ : ¬GeneralizedBallMem (thresholdGraph point 1) c₁ K₁ (u e₂) (r e₂))
    (out₂ : ¬GeneralizedBallMem (thresholdGraph point 1) c₂ K₂ (u e₁) (r e₁))
    (apart : euclideanCoordinates (point (u e₁)) ≠ euclideanCoordinates (point (u e₂)))
    (contact : (P₁.geometricTrace ∩ P₂.geometricTrace).Nonempty) : False := by
  rcases P₁.sum_of_trace_contact P₂ h₁ h₂ contact with sum | same
  · set G := thresholdGraph point 1
    have fin₁ : G.edist c₁ (u e₂) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_self_add.trans sum)
    have fin₂ : G.edist c₂ (u e₁) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) (le_add_self.trans sum)
    obtain ⟨m₁, hm₁⟩ := ENat.ne_top_iff_exists.mp fin₁
    obtain ⟨m₂, hm₂⟩ := ENat.ne_top_iff_exists.mp fin₂
    have far₁ : r e₂ + K₁ < m₁ := by
      by_contra h
      exact out₁ ⟨m₁, hm₁.symm, by omega⟩
    have far₂ : r e₁ + K₂ < m₂ := by
      by_contra h
      exact out₂ ⟨m₂, hm₂.symm, by omega⟩
    rw [← hm₁, ← hm₂, ← Nat.cast_add, Nat.cast_le] at sum
    omega
  · exact apart same

public theorem unitThreshold_generalizedBall_no_five_pairs {V : Type*}
    (point : V → ℝ × ℝ) (u : Fin 5 → V) (r : Fin 5 → ℤ)
    (pairs : ∀ a b : Fin 5, a ≠ b → ∃ (c : V) (K : ℤ), ∀ l,
      GeneralizedBallMem (thresholdGraph point 1) c K (u l) (r l) ↔ l = a ∨ l = b) :
    False := by
  classical
  set G := thresholdGraph point 1 with hG
  have apart (a b : Fin 5) (hab : a ≠ b) :
      euclideanCoordinates (point (u a)) ≠ euclideanCoordinates (point (u b)) := by
    intro same
    rcases le_total (r a) (r b) with h | h
    · exact twin_contradiction point u r pairs hab same h
    · exact twin_contradiction point u r pairs (Ne.symm hab) same.symm h
  choose center shift member using pairs
  have walks (a b : Fin 5) (h : a ≠ b) :
      ∃ (na nb : ℕ) (P : LastTickTrajectory G Set.univ (center a b h) (u a) na)
        (Q : LastTickTrajectory G Set.univ (center a b h) (u b) nb),
        P.vertex na = u a ∧ Q.vertex nb = u b ∧
          (na : ℤ) ≤ r a + shift a b h ∧ (nb : ℤ) ≤ r b + shift a b h := by
    obtain ⟨na, hna, ba⟩ := (member a b h a).mpr (Or.inl rfl)
    obtain ⟨nb, hnb, bb⟩ := (member a b h b).mpr (Or.inr rfl)
    obtain ⟨P, hP⟩ := exists_settled_trajectory hna
    obtain ⟨Q, hQ⟩ := exists_settled_trajectory hnb
    exact ⟨na, nb, P, Q, hP, hQ, ba, bb⟩
  choose na nb P Q hP hQ ba bb using walks
  have routes (a b : Fin 5) (h : a ≠ b) := (P a b h).exists_pair_route (Q a b h)
  choose route covered using routes
  obtain ⟨i, j, x, y, ij, xy, hix, hiy, hjx, hjy, z, hz₁, hz₂⟩ :=
    k5PolygonalContact (fun l ↦ euclideanCoordinates (point (u l)))
      (fun a b h ↦ route a b h.ne)
  have excluded {a b : Fin 5} (h : a ≠ b) {l : Fin 5} (la : l ≠ a) (lb : l ≠ b) :
      ¬GeneralizedBallMem G (center a b h) (shift a b h) (u l) (r l) :=
    fun mem ↦ ((member a b h l).mp mem).elim la lb
  rcases covered i j ij.ne hz₁ with zl | zl <;> rcases covered x y xy.ne hz₂ with zr | zr
  · exact contact_contradiction (P i j ij.ne) (P x y xy.ne) (hP _ _ _) (hP _ _ _)
      (ba _ _ _) (ba _ _ _) (excluded _ (Ne.symm hix) (Ne.symm hjx))
      (excluded _ hix hiy) (apart _ _ hix) ⟨z, zl, zr⟩
  · exact contact_contradiction (P i j ij.ne) (Q x y xy.ne) (hP _ _ _) (hQ _ _ _)
      (ba _ _ _) (bb _ _ _) (excluded _ (Ne.symm hiy) (Ne.symm hjy))
      (excluded _ hix hiy) (apart _ _ hiy) ⟨z, zl, zr⟩
  · exact contact_contradiction (Q i j ij.ne) (P x y xy.ne) (hQ _ _ _) (hP _ _ _)
      (bb _ _ _) (ba _ _ _) (excluded _ (Ne.symm hix) (Ne.symm hjx))
      (excluded _ hjx hjy) (apart _ _ hjx) ⟨z, zl, zr⟩
  · exact contact_contradiction (Q i j ij.ne) (Q x y xy.ne) (hQ _ _ _) (hQ _ _ _)
      (bb _ _ _) (bb _ _ _) (excluded _ (Ne.symm hiy) (Ne.symm hjy))
      (excluded _ hjx hjy) (apart _ _ hjy) ⟨z, zl, zr⟩

private theorem exists_five_of_shatters {X : Type*} [DecidableEq X]
    {𝒜 : Finset (Finset X)} {s : Finset X} (shatters : 𝒜.Shatters s) (large : 5 ≤ s.card) :
    ∃ e : Fin 5 → X, (∀ l, e l ∈ s) ∧
      ∀ a b : Fin 5, a ≠ b → ∃ T ∈ 𝒜, ∀ l, e l ∈ T ↔ l = a ∨ l = b := by
  have enough : 5 ≤ Fintype.card s := by rw [Fintype.card_coe]; exact large
  let embed : Fin 5 ↪ s := (Fin.castLEEmb enough).trans (Fintype.equivFin s).symm.toEmbedding
  refine ⟨fun l ↦ (embed l).val, fun l ↦ (embed l).property, ?_⟩
  intro a b _
  have sub : ({(embed a).val, (embed b).val} : Finset X) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (embed a).property
    · exact (embed b).property
  obtain ⟨T, hT, cut⟩ := shatters sub
  refine ⟨T, hT, fun l ↦ ?_⟩
  have inj : ∀ p q : Fin 5, (embed p).val = (embed q).val ↔ p = q :=
    fun p q ↦ ⟨fun h ↦ embed.injective (Subtype.ext h), fun h ↦ h ▸ rfl⟩
  have key := Finset.ext_iff.mp cut (embed l).val
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, inj] at key
  simpa [(embed l).property] using key

@[expose] public noncomputable def generalizedBallBit {V : Type*} (G : SimpleGraph V)
    (e : V × ℤ) (column : V × ℤ) : Bool := by
  classical
  exact decide (GeneralizedBallMem G column.1 column.2 e.1 e.2)

public theorem unitThreshold_generalizedBall_shattered_card_le {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (columns : Finset (V × ℤ)) (rows : Finset (V × ℤ))
    (shatters : (dualTraces columns rows (generalizedBallBit (thresholdGraph point 1))).Shatters rows) :
    rows.card ≤ 4 := by
  classical
  by_contra! large
  obtain ⟨e, mem, cut⟩ := exists_five_of_shatters shatters large
  apply unitThreshold_generalizedBall_no_five_pairs point (fun l ↦ (e l).1) (fun l ↦ (e l).2)
  intro a b hab
  obtain ⟨T, hT, hcut⟩ := cut a b hab
  obtain ⟨column, _, rfl⟩ := Finset.mem_image.mp hT
  refine ⟨column.1, column.2, fun l ↦ ?_⟩
  rw [← hcut l]
  simp [mem l, generalizedBallBit]

public theorem unitThreshold_generalizedBall_dualTraceBound {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) (columns : Finset (V × ℤ)) :
    DualTraceBound columns (generalizedBallBit (thresholdGraph point 1)) 5 4 :=
  dualTraceBound_of_shattered_card columns _ 4
    (fun rows ↦ unitThreshold_generalizedBall_shattered_card_le point columns rows)

private theorem sum_choose_le_succ_pow_four (n : ℕ) :
    ∑ k ∈ Finset.Iic 4, n.choose k ≤ (n + 1) ^ 4 := by
  have range : Finset.Iic 4 = Finset.range 5 := by decide
  rw [range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.choose_zero_right,
    Nat.choose_one_right]
  have h2 := Nat.choose_le_pow n 2
  have h3 := Nat.choose_le_pow n 3
  have h4 := Nat.choose_le_pow n 4
  have expand : (n + 1) ^ 4 = n ^ 4 + 4 * n ^ 3 + 6 * n ^ 2 + 4 * n + 1 := by ring
  rw [expand]
  nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]

public theorem unitThreshold_boundaryPattern_card_le {V : Type*} [DecidableEq V]
    (point : V → ℝ × ℝ) {m : ℕ} (boundary : Fin m → V) (base : V) (Δ : ℕ)
    (columns : Finset V)
    (reach : ∀ t ∈ columns, ∀ i, (thresholdGraph point 1).Reachable (boundary i) t)
    (close : ∀ t ∈ columns, ∀ i,
      |((thresholdGraph point 1).dist (boundary i) t : ℤ) -
        (thresholdGraph point 1).dist base t| ≤ 2 * Δ) :
    (columns.image (fun t i ↦ ((thresholdGraph point 1).dist (boundary i) t : ℤ) -
      (thresholdGraph point 1).dist base t)).card ≤ (m * (4 * Δ + 1) + 1) ^ 4 := by
  classical
  set G := thresholdGraph point 1 with hG
  let X := Fin m × Fin (4 * Δ + 1)
  let pattern : V → Fin m → ℤ := fun t i ↦ (G.dist (boundary i) t : ℤ) - G.dist base t
  let level (s : Fin (4 * Δ + 1)) : ℤ := (s.val : ℤ) - 2 * Δ
  let trace (t : V) : Finset X := Finset.univ.filter fun e ↦
    GeneralizedBallMem G t (G.dist base t) (boundary e.1) (level e.2)
  let encode (p : Fin m → ℤ) : Finset X := Finset.univ.filter fun e ↦ p e.1 ≤ level e.2
  let family : Finset (Finset X) := columns.image trace
  change (columns.image pattern).card ≤ _
  have traceEq (t : V) (ht : t ∈ columns) : trace t = encode (pattern t) := by
    ext e
    simp only [trace, encode, pattern, Finset.mem_filter, Finset.mem_univ, true_and]
    have edistEq : G.edist t (boundary e.1) = G.dist (boundary e.1) t := by
      rw [G.dist_comm]
      exact ((reach t ht e.1).symm.coe_dist_eq_edist).symm
    constructor
    · rintro ⟨n, hn, bound⟩
      rw [edistEq] at hn
      have : G.dist (boundary e.1) t = n := by exact_mod_cast hn
      rw [this]
      omega
    · intro bound
      exact ⟨_, edistEq, by omega⟩
  have injOn : Set.InjOn encode (columns.image pattern : Set (Fin m → ℤ)) := by
    intro p hp q hq same
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hq
    have below (p q : Fin m → ℤ) (hp : ∀ i, |p i| ≤ 2 * Δ) (same : encode p = encode q)
        (i : Fin m) : q i ≤ p i := by
      have range := abs_le.mp (hp i)
      let s : Fin (4 * Δ + 1) := ⟨(p i + 2 * Δ).toNat, by omega⟩
      have mem : (i, s) ∈ encode p := by
        simp only [encode, level, s, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [same] at mem
      simp only [encode, level, s, Finset.mem_filter, Finset.mem_univ, true_and] at mem
      omega
    funext i
    exact le_antisymm (below _ _ (close t' ht') same.symm i) (below _ _ (close t ht) same i)
  have count : (columns.image pattern).card = family.card := by
    rw [← Finset.card_image_of_injOn injOn, Finset.image_image]
    congr 1
    exact Finset.image_congr (fun t ht ↦ (traceEq t ht).symm)
  have dimension : family.vcDim ≤ 4 := by
    apply Finset.sup_le
    intro s hs
    by_contra! large
    obtain ⟨e, mem, cut⟩ := exists_five_of_shatters (Finset.mem_shatterer.mp hs) large
    apply unitThreshold_generalizedBall_no_five_pairs point
      (fun l ↦ boundary (e l).1) (fun l ↦ level (e l).2)
    intro a b hab
    obtain ⟨T, hT, hcut⟩ := cut a b hab
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨t, G.dist base t, fun l ↦ ?_⟩
    rw [← hcut l]
    simp [trace, hG]
  have ground : Fintype.card X = m * (4 * Δ + 1) := by
    simp [X, Fintype.card_prod, Fintype.card_fin]
  rw [count]
  calc
    family.card ≤ family.shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic family.vcDim, (Fintype.card X).choose k :=
      Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic 4, (Fintype.card X).choose k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hk).trans dimension))
        (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ (Fintype.card X + 1) ^ 4 := sum_choose_le_succ_pow_four _
    _ = _ := by rw [ground]

#print axioms segmentContact_pivot
#print axioms LastTickTrajectory.sum_of_trace_contact
#print axioms exists_settled_trajectory
#print axioms unitThreshold_generalizedBall_no_five_pairs
#print axioms unitThreshold_generalizedBall_shattered_card_le
#print axioms unitThreshold_generalizedBall_dualTraceBound
#print axioms unitThreshold_boundaryPattern_card_le

end BaselineAudit
