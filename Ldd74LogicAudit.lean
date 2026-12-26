module

public import Bfs74LayerLogicAudit

namespace BaselineAudit

open scoped ENat
open Finset

section Induce

variable {V : Type*} {G : SimpleGraph V} {mask : V → ℕ} {s : Set V}

private def induceToMasked (G : SimpleGraph V) (mask : V → ℕ) (s : Set V)
    (hs : ∀ w, mask w ≠ 2 ↔ w ∈ s) : G.induce s →g maskedGraph G mask where
  toFun := Subtype.val
  map_rel' {u v} h := ⟨h, (hs u.1).2 u.2, (hs v.1).2 v.2⟩

private theorem exists_induce_walk (hs : ∀ w, mask w ≠ 2 ↔ w ∈ s) :
    ∀ {u v : V} (p : (maskedGraph G mask).Walk u v) (hu : u ∈ s) (hv : v ∈ s),
      ∃ q : (G.induce s).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length
  | _, _, .nil, _, _ => ⟨.nil, rfl⟩
  | _, _, .cons h p, hu, hv => by
      obtain ⟨q, hq⟩ := exists_induce_walk hs p ((hs _).1 h.2.2) hv
      exact ⟨.cons (show (G.induce s).Adj ⟨_, hu⟩ ⟨_, (hs _).1 h.2.2⟩ from h.1) q,
        by simp [hq]⟩

public theorem maskedGraph_edist_eq_induce' (hs : ∀ w, mask w ≠ 2 ↔ w ∈ s) {u v : V}
    (hu : u ∈ s) (hv : v ∈ s) :
    (maskedGraph G mask).edist u v = (G.induce s).edist ⟨u, hu⟩ ⟨v, hv⟩ := by
  apply le_antisymm
  · by_cases hr : (G.induce s).Reachable ⟨u, hu⟩ ⟨v, hv⟩
    · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_edist
      rw [← hq]
      calc (maskedGraph G mask).edist u v
          ≤ ((q.map (induceToMasked G mask s hs)).length : ℕ∞) := SimpleGraph.edist_le _
        _ = q.length := by rw [SimpleGraph.Walk.length_map]
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
      exact le_top
  · by_cases hr : (maskedGraph G mask).Reachable u v
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      obtain ⟨q, hq⟩ := exists_induce_walk hs p hu hv
      rw [← hp, ← hq]
      exact SimpleGraph.edist_le q
    · rw [SimpleGraph.edist_eq_top_of_not_reachable hr]
      exact le_top

public theorem maskedGraph_edist_eq_induce {u v : V} (hu : mask u ≠ 2) (hv : mask v ≠ 2) :
    (maskedGraph G mask).edist u v =
      (G.induce {w | mask w ≠ 2}).edist ⟨u, hu⟩ ⟨v, hv⟩ :=
  maskedGraph_edist_eq_induce' (fun _ ↦ Iff.rfl) hu hv

public theorem maskedGraph_dist_eq_induce {u v : V} (hu : mask u ≠ 2) (hv : mask v ≠ 2) :
    (maskedGraph G mask).dist u v =
      (G.induce {w | mask w ≠ 2}).dist ⟨u, hu⟩ ⟨v, hv⟩ := by
  unfold SimpleGraph.dist
  rw [maskedGraph_edist_eq_induce hu hv]

end Induce

section Balls

variable {n : ℕ}

@[expose] public def remMask (S : Finset (Fin n)) (v : Fin n) : ℕ := if v ∈ S then 0 else 2

@[expose] public def remGraph (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    SimpleGraph (Fin n) :=
  maskedGraph G (remMask S)

@[expose] public def carveMask (S : Finset (Fin n)) (s : Fin n) (v : Fin n) : ℕ :=
  if v = s then 1 else remMask S v

@[expose] public noncomputable def carveBall (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (s : Fin n) (j : ℕ) : Finset (Fin n) :=
  open Classical in Finset.univ.filter fun u ↦ (remGraph G S).edist s u ≤ j

variable {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {s : Fin n}

public theorem remMask_ne_two_iff {v : Fin n} : remMask S v ≠ 2 ↔ v ∈ S := by
  unfold remMask
  split_ifs with h <;> simp [h]

public theorem remGraph_le (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : remGraph G S ≤ G :=
  maskedGraph_le G _

public theorem remGraph_adj {u v : Fin n} :
    (remGraph G S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [remGraph, maskedGraph_adj, remMask_ne_two_iff]

public theorem remGraph_edist_eq_induce {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) :
    (remGraph G S).edist u v = (G.induce (S : Set (Fin n))).edist ⟨u, hu⟩ ⟨v, hv⟩ :=
  maskedGraph_edist_eq_induce' (fun _ ↦ remMask_ne_two_iff) hu hv

public theorem maskedGraph_carveMask (hs : s ∈ S) :
    maskedGraph G (carveMask S s) = remGraph G S := by
  have key : ∀ v, carveMask S s v ≠ 2 ↔ remMask S v ≠ 2 := by
    intro v
    unfold carveMask
    by_cases h : v = s
    · subst h
      simp [remMask_ne_two_iff.mp, hs, remMask]
    · simp [h]
  ext u v
  simp only [remGraph, maskedGraph_adj, key]

public theorem maskSeeds_carveMask : maskSeeds (carveMask S s) = {s} := by
  ext v
  simp only [maskSeeds, carveMask, Set.mem_singleton_iff]
  by_cases h : v = s
  · simp [h]
  · show (if v = s then 1 else if v ∈ S then 0 else 2) = 1 ↔ v = s
    rw [ite_eq_right h]
    split_ifs <;> simp [h]

public theorem mem_carveBall {j : ℕ} {u : Fin n} :
    u ∈ carveBall G S s j ↔ (remGraph G S).edist s u ≤ j := by
  unfold carveBall
  simp

public theorem carveBall_mono {j j' : ℕ} (h : j ≤ j') : carveBall G S s j ⊆ carveBall G S s j' :=
  fun _ hu ↦ mem_carveBall.mpr
    ((mem_carveBall.mp hu).trans (by exact_mod_cast h : (j : ℕ∞) ≤ (j' : ℕ∞)))

public theorem seed_mem_carveBall (j : ℕ) : s ∈ carveBall G S s j := by
  rw [mem_carveBall, SimpleGraph.edist_self]
  simp

public theorem carveBall_subset (hs : s ∈ S) (j : ℕ) : carveBall G S s j ⊆ S := by
  intro u hu
  have ne : (remGraph G S).edist s u ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top j) (mem_carveBall.mp hu)
  exact remMask_ne_two_iff.mp (maskedGraph_reachable_survives
    (SimpleGraph.edist_ne_top_iff_reachable.mp ne) (remMask_ne_two_iff.mpr hs))

public theorem mem_carveBall_iff_induce (hs : s ∈ S) {j : ℕ} {u : Fin n} (hu : u ∈ S) :
    u ∈ carveBall G S s j ↔ (G.induce (S : Set (Fin n))).edist ⟨s, hs⟩ ⟨u, hu⟩ ≤ j := by
  rw [mem_carveBall, remGraph_edist_eq_induce hs hu]

public theorem edist_lt_of_ne_top {H : SimpleGraph (Fin n)} {u v : Fin n} (h : H.edist u v ≠ ⊤) :
    H.edist u v < n := by
  have hr := SimpleGraph.edist_ne_top_iff_reachable.mp h
  obtain ⟨p, path, len⟩ := hr.exists_path_of_dist
  have short : p.length < n := by simpa using path.length_lt
  rw [← hr.coe_dist_eq_edist, ← len]
  exact_mod_cast short

public theorem mem_carveBall_succ_of_adj {j : ℕ} {v w : Fin n} (hv : v ∈ carveBall G S s j)
    (hvS : v ∈ S) (hwS : w ∈ S) (adj : G.Adj v w) : w ∈ carveBall G S s (j + 1) := by
  rw [mem_carveBall] at hv ⊢
  have a : (remGraph G S).Adj v w := remGraph_adj.mpr ⟨adj, hvS, hwS⟩
  calc (remGraph G S).edist s w ≤ (remGraph G S).edist s v + (remGraph G S).edist v w :=
        SimpleGraph.edist_triangle
    _ ≤ (j : ℕ∞) + 1 := add_le_add hv (SimpleGraph.edist_eq_one_iff_adj.mpr a).le
    _ = ((j + 1 : ℕ) : ℕ∞) := by push_cast; rfl

public theorem mem_carveBall_iff_seedDist (hs : s ∈ S) {k j : ℕ} (deep : n ≤ k + 1)
    {u : Fin n} :
    u ∈ carveBall G S s j ↔
      seedDist (maskedGraph G (carveMask S s)) (maskSeeds (carveMask S s)) k u ≤ j ∧
        seedDist (maskedGraph G (carveMask S s)) (maskSeeds (carveMask S s)) k u < n := by
  rw [maskedGraph_carveMask hs, maskSeeds_carveMask, mem_carveBall]
  by_cases hr : (remGraph G S).Reachable s u
  · rw [seedDist_singleton_eq_dist_of_le hr deep, ← hr.coe_dist_eq_edist]
    have lt : (remGraph G S).edist s u < n :=
      edist_lt_of_ne_top (SimpleGraph.edist_ne_top_iff_reachable.mpr hr)
    rw [← hr.coe_dist_eq_edist] at lt
    have lt' : (remGraph G S).dist s u < n := by exact_mod_cast lt
    constructor
    · intro h
      exact ⟨by exact_mod_cast h, lt'⟩
    · intro h
      exact_mod_cast h.1
  · have top := SimpleGraph.edist_eq_top_of_not_reachable hr
    have big : seedDist (remGraph G S) {s} k u = n := by
      apply seedDist_eq_of_lt_iInf
      simp only [Set.mem_singleton_iff, iInf_iInf_eq_left, top]
      exact ENat.natCast_lt_top k
    rw [top, big]
    simp

public theorem mem_carveBall_iff_seedDist_le (hs : s ∈ S) {k j : ℕ} (deep : n ≤ k + 1)
    (hj : j < n) {u : Fin n} :
    u ∈ carveBall G S s j ↔
      seedDist (maskedGraph G (carveMask S s)) (maskSeeds (carveMask S s)) k u ≤ j := by
  rw [mem_carveBall_iff_seedDist hs deep]
  constructor
  · exact fun h ↦ h.1
  · exact fun h ↦ ⟨h, by omega⟩

end Balls

section Radius

private theorem grow_pow {f : ℕ → ℕ} {a b t : ℕ}
    (grow : ∀ j, 2 ≤ j → j < t → f (j - 2) * (a + b) ≤ f j * a) (e : ℕ) :
    ∀ q, e + 2 * q < t → f e * (a + b) ^ q ≤ f (e + 2 * q) * a ^ q := by
  intro q
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hq
    have ih' := ih (by omega)
    have g := grow (e + 2 * (q + 1)) (by omega) hq
    have e2 : e + 2 * (q + 1) - 2 = e + 2 * q := by omega
    rw [e2] at g
    calc f e * (a + b) ^ (q + 1) = (f e * (a + b) ^ q) * (a + b) := by ring
      _ ≤ (f (e + 2 * q) * a ^ q) * (a + b) := Nat.mul_le_mul_right _ ih'
      _ = (f (e + 2 * q) * (a + b)) * a ^ q := by ring
      _ ≤ (f (e + 2 * (q + 1)) * a) * a ^ q := Nat.mul_le_mul_right _ g
      _ = f (e + 2 * (q + 1)) * a ^ (q + 1) := by ring

private theorem bernoulli_nat (a b : ℕ) (q : ℕ) : a ^ q * (a + q * b) ≤ a * (a + b) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hp : a ^ q ≤ (a + b) ^ q := Nat.pow_le_pow_left (by omega) q
    calc a ^ (q + 1) * (a + (q + 1) * b) = a * (a ^ q * (a + q * b)) + a * (a ^ q * b) := by
          ring
      _ ≤ a * (a * (a + b) ^ q) + a * ((a + b) ^ q * b) := by gcongr
      _ = a * (a + b) ^ (q + 1) := by ring

private theorem grow_double {f : ℕ → ℕ} {a b t m : ℕ} (ha : 0 < a) (hm : a ≤ m * b)
    (grow : ∀ j, 2 ≤ j → j < t → f (j - 2) * (a + b) ≤ f j * a) {e : ℕ} (he : e + 2 * m < t) :
    2 * f e ≤ f (e + 2 * m) := by
  have h1 := grow_pow grow e m he
  have h2 := bernoulli_nat a b m
  have hpos : 0 < a ^ m * a := by positivity
  have key : 2 * f e * (a ^ m * a) ≤ f (e + 2 * m) * (a ^ m * a) := by
    calc 2 * f e * (a ^ m * a) = f e * (a ^ m * (a + a)) := by ring
      _ ≤ f e * (a ^ m * (a + m * b)) := by gcongr
      _ ≤ f e * (a * (a + b) ^ m) := by gcongr
      _ = (f e * (a + b) ^ m) * a := by ring
      _ ≤ (f (e + 2 * m) * a ^ m) * a := by gcongr
      _ = f (e + 2 * m) * (a ^ m * a) := by ring
  exact Nat.le_of_mul_le_mul_right key hpos

private theorem grow_iter {f : ℕ → ℕ} {a b t m : ℕ} (ha : 0 < a) (hm : a ≤ m * b)
    (grow : ∀ j, 2 ≤ j → j < t → f (j - 2) * (a + b) ≤ f j * a) (q : ℕ) :
    2 * m * q < t → 2 ^ q * f 0 ≤ f (2 * m * q) := by
  induction q with
  | zero => intro _; simp
  | succ q ih =>
    intro hq
    have le : 2 * m * q ≤ 2 * m * (q + 1) := Nat.mul_le_mul_left _ (by omega)
    have ih' := ih (by omega)
    have e : 2 * m * (q + 1) = 2 * m * q + 2 * m := by ring
    rw [e] at hq ⊢
    have d := grow_double ha hm grow hq
    calc 2 ^ (q + 1) * f 0 = 2 * (2 ^ q * f 0) := by ring
      _ ≤ 2 * f (2 * m * q) := by omega
      _ ≤ f (2 * m * q + 2 * m) := d

public theorem ldd74_radius_arith {f : ℕ → ℕ} {Δ ℓ N t : ℕ} (hΔ : 24 * ℓ ≤ Δ) (hN : N < 2 ^ ℓ)
    (hf0 : 1 ≤ f 0) (hfN : ∀ j, f j ≤ N)
    (grow : ∀ j, 2 ≤ j → j < t → f (j - 2) * (Δ + 24 * ℓ) < f j * Δ) : 6 * t ≤ Δ := by
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · rw [h, pow_zero] at hN
      have := hfN 0
      omega
    · exact h
  have hb : 0 < 24 * ℓ := by omega
  have ha : 0 < Δ := by omega
  have dm := Nat.div_add_mod Δ (24 * ℓ)
  have ml := Nat.mod_lt Δ hb
  obtain ⟨m, hm, hm2⟩ : ∃ m, Δ ≤ m * (24 * ℓ) ∧ m * (24 * ℓ) ≤ Δ + 24 * ℓ := by
    refine ⟨Δ / (24 * ℓ) + 1, ?_, ?_⟩
    · have e : (Δ / (24 * ℓ) + 1) * (24 * ℓ) = 24 * ℓ * (Δ / (24 * ℓ)) + 24 * ℓ := by ring
      rw [e]
      omega
    · have e : (Δ / (24 * ℓ) + 1) * (24 * ℓ) = 24 * ℓ * (Δ / (24 * ℓ)) + 24 * ℓ := by ring
      rw [e]
      omega
  have grow' : ∀ j, 2 ≤ j → j < t → f (j - 2) * (Δ + 24 * ℓ) ≤ f j * Δ :=
    fun j h1 h2 ↦ (grow j h1 h2).le
  have ht : t ≤ 2 * m * ℓ := by
    by_contra! h
    have i1 := grow_iter ha hm grow' ℓ h
    have i2 := hfN (2 * m * ℓ)
    have i3 : 2 ^ ℓ ≤ 2 ^ ℓ * f 0 := Nat.le_mul_of_pos_right _ hf0
    omega
  have h12 : 12 * t ≤ m * (24 * ℓ) := by
    calc 12 * t ≤ 12 * (2 * m * ℓ) := Nat.mul_le_mul_left 12 ht
      _ = m * (24 * ℓ) := by ring
  omega

end Radius

public structure Carve74 (n : ℕ) where
  k : ℕ
  seed : Fin k → Fin n
  stop : Fin k → ℕ

namespace Carve74

variable {n : ℕ} (G : SimpleGraph (Fin n)) (C : Carve74 n)

@[expose] public noncomputable def rem (G : SimpleGraph (Fin n)) (C : Carve74 n) :
    ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | i + 1 =>
    if h : i < C.k then
      rem G C i \ carveBall G (rem G C i) (C.seed ⟨i, h⟩) (C.stop ⟨i, h⟩ - 1)
    else rem G C i

@[expose] public noncomputable def ball (i : Fin C.k) (j : ℕ) : Finset (Fin n) :=
  carveBall G (C.rem G i) (C.seed i) j

@[expose] public noncomputable def piece (i : Fin C.k) : Finset (Fin n) :=
  C.ball G i (C.stop i - 1)

@[expose] public noncomputable def newBd (i : Fin C.k) : Finset (Fin n) :=
  C.ball G i (C.stop i) \ C.ball G i (C.stop i - 2)

@[expose] public noncomputable def bdRaw : Finset (Fin n) :=
  Finset.univ.biUnion (C.newBd G)

@[expose] public noncomputable def bdOut : Finset (Fin n) :=
  if C.k = 1 ∧ C.bdRaw G = ∅ then Finset.univ.filter (fun v : Fin n ↦ v.val = 0) else C.bdRaw G

variable (Δ ℓ : ℕ)

public structure Valid : Prop where
  seed_mem : ∀ i : Fin C.k, C.seed i ∈ C.rem G i
  two_le : ∀ i : Fin C.k, 2 ≤ C.stop i
  stop_le : ∀ i : Fin C.k, (C.ball G i (C.stop i)).card * Δ ≤
    (C.ball G i (C.stop i - 2)).card * (Δ + 24 * ℓ)
  grow : ∀ i : Fin C.k, ∀ j, 2 ≤ j → j < C.stop i →
    (C.ball G i (j - 2)).card * (Δ + 24 * ℓ) < (C.ball G i j).card * Δ
  done : C.rem G C.k = ∅

variable {G C Δ ℓ}

public theorem rem_succ (i : Fin C.k) : C.rem G (i + 1) = C.rem G i \ C.piece G i := by
  rw [rem, dite_eq_left i.isLt]
  rfl

public theorem rem_succ_subset (i : ℕ) : C.rem G (i + 1) ⊆ C.rem G i := by
  simp only [rem]
  split_ifs
  · exact Finset.sdiff_subset
  · exact le_rfl

public theorem rem_antitone {i j : ℕ} (h : i ≤ j) : C.rem G j ⊆ C.rem G i := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (rem_succ_subset _).trans ih

public theorem mem_ball {i : Fin C.k} {j : ℕ} {u : Fin n} :
    u ∈ C.ball G i j ↔ (remGraph G (C.rem G i)).edist (C.seed i) u ≤ j := by
  unfold ball
  exact mem_carveBall

public theorem ball_mono {i : Fin C.k} {j j' : ℕ} (h : j ≤ j') : C.ball G i j ⊆ C.ball G i j' :=
  carveBall_mono h

public theorem seed_mem_ball (i : Fin C.k) (j : ℕ) : C.seed i ∈ C.ball G i j :=
  seed_mem_carveBall j

public theorem seed_mem_piece (i : Fin C.k) : C.seed i ∈ C.piece G i :=
  seed_mem_ball i _

public theorem ball_subset_rem (h : C.Valid G Δ ℓ) (i : Fin C.k) (j : ℕ) :
    C.ball G i j ⊆ C.rem G i :=
  carveBall_subset (h.seed_mem i) j

public theorem piece_subset_rem (h : C.Valid G Δ ℓ) (i : Fin C.k) : C.piece G i ⊆ C.rem G i :=
  C.ball_subset_rem h i _

public theorem not_mem_rem_succ {i : Fin C.k} {v : Fin n} (hv : v ∈ C.piece G i) :
    v ∉ C.rem G (i + 1) := by
  rw [rem_succ]
  simp [hv]

public theorem mem_piece_unique (h : C.Valid G Δ ℓ) {i j : Fin C.k} {v : Fin n}
    (hi : v ∈ C.piece G i) (hj : v ∈ C.piece G j) : i = j := by
  have key : ∀ a b : Fin C.k, a < b → v ∈ C.piece G a → v ∈ C.piece G b → False := by
    intro a b lt ha hb
    have sub : C.rem G b ⊆ C.rem G (a + 1) := rem_antitone (by have := Fin.lt_def.mp lt; omega)
    exact not_mem_rem_succ ha (sub (C.piece_subset_rem h b hb))
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (key i j lt hi hj).elim
  · exact eq
  · exact (key j i gt hj hi).elim

public theorem not_mem_rem_iff {i : ℕ} (hi : i ≤ C.k) {v : Fin n} :
    v ∉ C.rem G i ↔ ∃ j : Fin C.k, (j : ℕ) < i ∧ v ∈ C.piece G j := by
  induction i with
  | zero => simp [rem]
  | succ i ih =>
    have hik : i < C.k := by omega
    have e : C.rem G (i + 1) = C.rem G i \ C.piece G ⟨i, hik⟩ := C.rem_succ ⟨i, hik⟩
    rw [e]
    constructor
    · intro hv
      by_cases hA : v ∈ C.rem G i
      · exact ⟨⟨i, hik⟩, by simp, by simpa [hA] using hv⟩
      · obtain ⟨j, hj, hjv⟩ := (ih (by omega)).mp hA
        exact ⟨j, by omega, hjv⟩
    · rintro ⟨j, hj, hjv⟩ hv
      rw [Finset.mem_sdiff] at hv
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with lt | eq
      · exact (ih (by omega)).mpr ⟨j, lt, hjv⟩ hv.1
      · have : j = ⟨i, hik⟩ := Fin.ext eq
        exact hv.2 (this ▸ hjv)

public theorem exists_mem_piece (h : C.Valid G Δ ℓ) (v : Fin n) : ∃ i, v ∈ C.piece G i := by
  obtain ⟨i, hi, hv⟩ := (C.not_mem_rem_iff (G := G) le_rfl (v := v)).mp (by rw [h.done]; simp)
  exact ⟨i, hv⟩

public theorem existsUnique_piece (h : C.Valid G Δ ℓ) (v : Fin n) : ∃! i, v ∈ C.piece G i := by
  obtain ⟨i, hi⟩ := C.exists_mem_piece h v
  exact ⟨i, hi, fun j hj ↦ C.mem_piece_unique h hj hi⟩

@[expose] public noncomputable def pieceOf (C : Carve74 n) {G : SimpleGraph (Fin n)} {Δ ℓ : ℕ}
    (h : C.Valid G Δ ℓ) (v : Fin n) : Fin C.k :=
  Classical.choose (C.exists_mem_piece h v)

public theorem mem_piece_pieceOf (h : C.Valid G Δ ℓ) (v : Fin n) :
    v ∈ C.piece G (C.pieceOf h v) :=
  Classical.choose_spec (C.exists_mem_piece h v)

public theorem pieceOf_eq_iff (h : C.Valid G Δ ℓ) {v : Fin n} {i : Fin C.k} :
    C.pieceOf h v = i ↔ v ∈ C.piece G i :=
  ⟨fun e ↦ e ▸ C.mem_piece_pieceOf h v,
    fun hi ↦ C.mem_piece_unique h (C.mem_piece_pieceOf h v) hi⟩

public theorem sum_card_piece (h : C.Valid G Δ ℓ) : ∑ i, (C.piece G i).card = n := by
  have e := Finset.card_eq_sum_card_fiberwise (f := C.pieceOf h)
    (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ) (fun _ _ ↦ by simp)
  rw [Finset.card_univ, Fintype.card_fin] at e
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans e.symm
  congr 1
  ext v
  simp [C.pieceOf_eq_iff h]

public theorem six_mul_stop_le (h : C.Valid G Δ ℓ) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ)
    (i : Fin C.k) : 6 * C.stop i ≤ Δ :=
  ldd74_radius_arith (f := fun j ↦ (C.ball G i j).card) (N := n) hΔ hn
    (Finset.card_pos.mpr ⟨_, C.seed_mem_ball i 0⟩)
    (fun j ↦ by simpa using Finset.card_le_univ (C.ball G i j))
    (fun j a b ↦ h.grow i j a b)

public theorem edist_le_of_pieceOf_eq (h : C.Valid G Δ ℓ) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ)
    {u v : Fin n} (huv : C.pieceOf h u = C.pieceOf h v) : G.edist u v ≤ Δ := by
  obtain ⟨i, hi⟩ : ∃ i, C.pieceOf h v = i := ⟨_, rfl⟩
  have hu : u ∈ C.piece G i := (C.pieceOf_eq_iff h).mp (huv.trans hi)
  have hv : v ∈ C.piece G i := (C.pieceOf_eq_iff h).mp hi
  have six := C.six_mul_stop_le h hΔ hn i
  have du : (remGraph G (C.rem G i)).edist (C.seed i) u ≤ (C.stop i - 1 : ℕ) := C.mem_ball.mp hu
  have dv : (remGraph G (C.rem G i)).edist (C.seed i) v ≤ (C.stop i - 1 : ℕ) := C.mem_ball.mp hv
  calc G.edist u v ≤ (remGraph G (C.rem G i)).edist u v :=
        SimpleGraph.edist_anti (remGraph_le G _)
    _ ≤ (remGraph G (C.rem G i)).edist u (C.seed i) +
          (remGraph G (C.rem G i)).edist (C.seed i) v := SimpleGraph.edist_triangle
    _ = (remGraph G (C.rem G i)).edist (C.seed i) u +
          (remGraph G (C.rem G i)).edist (C.seed i) v := by rw [SimpleGraph.edist_comm]
    _ ≤ ((C.stop i - 1 : ℕ) : ℕ∞) + ((C.stop i - 1 : ℕ) : ℕ∞) := add_le_add du dv
    _ ≤ Δ := by
        rw [← Nat.cast_add]
        exact_mod_cast (by omega : C.stop i - 1 + (C.stop i - 1) ≤ Δ)

public theorem dist_le_of_pieceOf_eq (h : C.Valid G Δ ℓ) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ)
    {u v : Fin n} (huv : C.pieceOf h u = C.pieceOf h v) : G.dist u v ≤ Δ := by
  have e := C.edist_le_of_pieceOf_eq h hΔ hn huv
  have ne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top Δ) e
  have r := SimpleGraph.edist_ne_top_iff_reachable.mp ne
  rw [← r.coe_dist_eq_edist] at e
  exact_mod_cast e

public theorem mem_bdRaw {v : Fin n} : v ∈ C.bdRaw G ↔ ∃ i, v ∈ C.newBd G i := by
  simp [bdRaw]

public theorem closed (h : C.Valid G Δ ℓ) {s w : Fin n} (hs : s ∉ C.bdRaw G) (adj : G.Adj s w) :
    C.pieceOf h w = C.pieceOf h s := by
  obtain ⟨i, hi⟩ : ∃ i, C.pieceOf h s = i := ⟨_, rfl⟩
  rw [hi]
  have sP : s ∈ C.piece G i := (C.pieceOf_eq_iff h).mp hi
  have sR : s ∈ C.rem G i := C.piece_subset_rem h i sP
  have two := h.two_le i
  by_cases wR : w ∈ C.rem G i
  · have s2 : s ∈ C.ball G i (C.stop i - 2) := by
      by_contra n2
      exact hs (C.mem_bdRaw.mpr ⟨i, Finset.mem_sdiff.mpr ⟨C.ball_mono (by omega) sP, n2⟩⟩)
    have hw := mem_carveBall_succ_of_adj s2 sR wR adj
    have e : C.stop i - 2 + 1 = C.stop i - 1 := by omega
    rw [e] at hw
    exact (C.pieceOf_eq_iff h).mpr hw
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j, C.pieceOf h w = j := ⟨_, rfl⟩
    have wP : w ∈ C.piece G j := (C.pieceOf_eq_iff h).mp hj
    have ji : (j : ℕ) < i := by
      by_contra ge
      exact wR (rem_antitone (by omega) (C.piece_subset_rem h j wP))
    have sR1 : s ∈ C.rem G (j + 1) := rem_antitone (by omega) sR
    have sRj : s ∈ C.rem G j := rem_succ_subset _ sR1
    have snP : s ∉ C.piece G j := fun hp ↦ not_mem_rem_succ hp sR1
    have wRj : w ∈ C.rem G j := C.piece_subset_rem h j wP
    have sb := mem_carveBall_succ_of_adj wP wRj sRj adj.symm
    have two' := h.two_le j
    have e : C.stop j - 1 + 1 = C.stop j := by omega
    rw [e] at sb
    exact hs (C.mem_bdRaw.mpr ⟨j, Finset.mem_sdiff.mpr
      ⟨sb, fun h2 ↦ snP (C.ball_mono (by omega) h2)⟩⟩)

public theorem bdRaw_subset_bdOut : C.bdRaw G ⊆ C.bdOut G := by
  unfold bdOut
  split_ifs with hc
  · rw [hc.2]
    exact Finset.empty_subset _
  · exact le_rfl

public theorem closed_out (h : C.Valid G Δ ℓ) {s w : Fin n} (hs : s ∉ C.bdOut G)
    (adj : G.Adj s w) : C.pieceOf h w = C.pieceOf h s :=
  C.closed h (fun hb ↦ hs (bdRaw_subset_bdOut hb)) adj

public theorem newBd_card_mul_le (h : C.Valid G Δ ℓ) (i : Fin C.k) :
    (C.newBd G i).card * Δ ≤ (C.piece G i).card * (24 * ℓ) := by
  have two := h.two_le i
  have sub : C.ball G i (C.stop i - 2) ⊆ C.ball G i (C.stop i) := C.ball_mono (by omega)
  have sub' : C.ball G i (C.stop i - 2) ⊆ C.piece G i := C.ball_mono (by omega)
  have c1 : (C.newBd G i).card =
      (C.ball G i (C.stop i)).card - (C.ball G i (C.stop i - 2)).card :=
    Finset.card_sdiff_of_subset sub
  have c2 := Finset.card_le_card sub'
  have st := h.stop_le i
  rw [c1, Nat.sub_mul]
  have e1 : (C.ball G i (C.stop i - 2)).card * (Δ + 24 * ℓ) =
      (C.ball G i (C.stop i - 2)).card * Δ + (C.ball G i (C.stop i - 2)).card * (24 * ℓ) := by
    ring
  have e2 : (C.ball G i (C.stop i - 2)).card * (24 * ℓ) ≤ (C.piece G i).card * (24 * ℓ) :=
    Nat.mul_le_mul_right _ c2
  omega

public theorem bdRaw_card_mul_le (h : C.Valid G Δ ℓ) : (C.bdRaw G).card * Δ ≤ 24 * n * ℓ := by
  calc (C.bdRaw G).card * Δ ≤ (∑ i, (C.newBd G i).card) * Δ :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i, (C.newBd G i).card * Δ := Finset.sum_mul _ _ _
    _ ≤ ∑ i, (C.piece G i).card * (24 * ℓ) :=
        Finset.sum_le_sum fun i _ ↦ C.newBd_card_mul_le h i
    _ = (∑ i, (C.piece G i).card) * (24 * ℓ) := (Finset.sum_mul _ _ _).symm
    _ = 24 * n * ℓ := by rw [C.sum_card_piece h]; ring

public theorem bdOut_card_mul_le (h : C.Valid G Δ ℓ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n) :
    (C.bdOut G).card * Δ ≤ 24 * n * ℓ := by
  unfold bdOut
  split_ifs with hc
  · have c1 : (Finset.univ.filter fun v : Fin n ↦ v.val = 0).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by omega)
    rcases Nat.eq_zero_or_pos n with n0 | npos
    · have : (Finset.univ.filter fun v : Fin n ↦ v.val = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x _
        exact absurd x.isLt (by omega)
      rw [this]
      simp
    · have hℓ : 1 ≤ ℓ := by
        rcases Nat.eq_zero_or_pos ℓ with h0 | h0
        · rw [h0, pow_zero] at hn
          omega
        · exact h0
      calc _ ≤ 1 * Δ := Nat.mul_le_mul_right _ c1
        _ ≤ 24 * n * ℓ := by nlinarith
  · exact C.bdRaw_card_mul_le h

public theorem exists_bdOut_of_connected (h : C.Valid G Δ ℓ) (hc : G.Connected) (i : Fin C.k) :
    ∃ v ∈ C.bdOut G, C.pieceOf h v = i := by
  by_cases hk : C.k = 1
  · have one : ∀ a b : Fin C.k, a = b := fun a b ↦
      Fin.ext (by have := a.isLt; have := b.isLt; omega)
    by_cases hb : C.bdRaw G = ∅
    · have n0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (C.seed i).isLt
      refine ⟨⟨0, n0⟩, ?_, one _ _⟩
      unfold bdOut
      rw [ite_eq_left ⟨hk, hb⟩]
      simp
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hb
      exact ⟨v, bdRaw_subset_bdOut hv, one _ _⟩
  · obtain ⟨j, hji⟩ : ∃ j : Fin C.k, j ≠ i := by
      have : 2 ≤ C.k := by have := i.isLt; omega
      by_cases hi0 : (i : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e ↦ by rw [← e] at hi0; simp at hi0⟩
      · exact ⟨⟨0, by omega⟩, fun e ↦ hi0 (by rw [← e])⟩
    obtain ⟨p⟩ := hc.preconnected (C.seed i) (C.seed j)
    have si : C.pieceOf h (C.seed i) = i := (C.pieceOf_eq_iff h).mpr (C.seed_mem_piece i)
    have sj : C.pieceOf h (C.seed j) = j := (C.pieceOf_eq_iff h).mpr (C.seed_mem_piece j)
    obtain ⟨d, -, dS, dnS⟩ :=
      p.exists_boundary_dart {v | C.pieceOf h v = i} si (by simp [sj, hji])
    have dS' : C.pieceOf h d.fst = i := dS
    refine ⟨d.fst, ?_, dS'⟩
    by_contra nb
    exact dnS ((C.closed_out h nb d.adj).trans dS')

public theorem k_le_bdOut_card (h : C.Valid G Δ ℓ) (hc : G.Connected) :
    C.k ≤ (C.bdOut G).card := by
  choose rep hrep hrepP using C.exists_bdOut_of_connected h hc
  have := Finset.card_le_card_of_injOn rep (s := Finset.univ) (t := C.bdOut G)
    (fun i _ ↦ hrep i) (fun a _ b _ e ↦ by rw [← hrepP a, ← hrepP b, e])
  simpa using this

public theorem mem_ball_iff_seedDist (h : C.Valid G Δ ℓ) (i : Fin C.k) {k' j : ℕ}
    (deep : n ≤ k' + 1) (hj : j < n) {u : Fin n} :
    u ∈ C.ball G i j ↔
      seedDist (maskedGraph G (carveMask (C.rem G i) (C.seed i)))
        (maskSeeds (carveMask (C.rem G i) (C.seed i))) k' u ≤ j :=
  mem_carveBall_iff_seedDist_le (h.seed_mem i) deep hj

public theorem static_closed (h : C.Valid G Δ ℓ) {L : StaticData74 n}
    (hbd : L.bd = C.bdOut G) (hp : ∀ v, (L.pieceOf v : ℕ) = C.pieceOf h v) :
    ∀ s, s ∉ L.bd → ∀ w, G.Adj s w → L.pieceOf w = L.pieceOf s := by
  intro s hs w adj
  have hs' : s ∉ C.bdOut G := by rw [← hbd]; exact hs
  have := C.closed_out h hs' adj
  exact Fin.ext (by rw [hp, hp, this])

public theorem static_close (h : C.Valid G Δ ℓ) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ)
    {L : StaticData74 n} (hp : ∀ v, (L.pieceOf v : ℕ) = C.pieceOf h v)
    (rep_mem : ∀ p, L.pieceOf (L.rep p) = p) :
    ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ := by
  intro s
  apply C.dist_le_of_pieceOf_eq h hΔ hn
  apply Fin.ext
  rw [← hp, ← hp, rep_mem]

public theorem static_exists_bd (h : C.Valid G Δ ℓ) (hc : G.Connected) {L : StaticData74 n}
    (hcount : L.count = C.k) (hbd : L.bd = C.bdOut G)
    (hp : ∀ v, (L.pieceOf v : ℕ) = C.pieceOf h v) :
    ∀ p : Fin L.count, ∃ v ∈ L.bd, L.pieceOf v = p := by
  intro p
  obtain ⟨v, hv, hvp⟩ := C.exists_bdOut_of_connected h hc ⟨p, by have := p.isLt; omega⟩
  refine ⟨v, by rw [hbd]; exact hv, Fin.ext ?_⟩
  rw [hp, hvp]

private theorem static_B_eq {L : StaticData74 n} (inj : Function.Injective L.bdAt) :
    L.B = L.bd.card := by
  unfold StaticData74.bd
  rw [Finset.card_image_of_injective _ inj]
  simp

public theorem static_B_mul_le (h : C.Valid G Δ ℓ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n)
    {L : StaticData74 n} (inj : Function.Injective L.bdAt) (hbd : L.bd = C.bdOut G) :
    L.B * Δ ≤ 24 * n * ℓ := by
  rw [static_B_eq inj, hbd]
  exact C.bdOut_card_mul_le h hn hΔn

public theorem static_count_le (h : C.Valid G Δ ℓ) (hc : G.Connected) {L : StaticData74 n}
    (hcount : L.count = C.k) (inj : Function.Injective L.bdAt) (hbd : L.bd = C.bdOut G) :
    L.count ≤ L.B := by
  rw [hcount, static_B_eq inj, hbd]
  exact C.k_le_bdOut_card h hc

end Carve74

section Canonical

variable {n : ℕ} (G : SimpleGraph (Fin n)) (Δ ℓ : ℕ)

public theorem exists_stop (S : Finset (Fin n)) (s : Fin n) :
    ∃ t, 2 ≤ t ∧
      (carveBall G S s t).card * Δ ≤ (carveBall G S s (t - 2)).card * (Δ + 24 * ℓ) := by
  refine ⟨n + 2, by omega, ?_⟩
  have e : carveBall G S s (n + 2) = carveBall G S s (n + 2 - 2) := by
    refine Finset.Subset.antisymm ?_ (carveBall_mono (by omega))
    intro u hu
    rw [mem_carveBall] at hu ⊢
    have ne : (remGraph G S).edist s u ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hu
    exact (edist_lt_of_ne_top ne).le.trans (by simp)
  rw [e]
  exact Nat.mul_le_mul_left _ (by omega)

@[expose] public noncomputable def lddStop (S : Finset (Fin n)) (s : Fin n) : ℕ :=
  Nat.find (exists_stop G Δ ℓ S s)

variable {G Δ ℓ}

public theorem lddStop_two_le {S : Finset (Fin n)} {s : Fin n} : 2 ≤ lddStop G Δ ℓ S s :=
  (Nat.find_spec (exists_stop G Δ ℓ S s)).1

public theorem lddStop_spec {S : Finset (Fin n)} {s : Fin n} :
    (carveBall G S s (lddStop G Δ ℓ S s)).card * Δ ≤
      (carveBall G S s (lddStop G Δ ℓ S s - 2)).card * (Δ + 24 * ℓ) :=
  (Nat.find_spec (exists_stop G Δ ℓ S s)).2

public theorem lddStop_grow {S : Finset (Fin n)} {s : Fin n} {j : ℕ} (h2 : 2 ≤ j)
    (hj : j < lddStop G Δ ℓ S s) :
    (carveBall G S s (j - 2)).card * (Δ + 24 * ℓ) < (carveBall G S s j).card * Δ := by
  have := Nat.find_min (exists_stop G Δ ℓ S s) hj
  exact not_le.mp (not_and.mp this h2)

public theorem six_mul_lddStop_le {S : Finset (Fin n)} {s : Fin n}
    (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) : 6 * lddStop G Δ ℓ S s ≤ Δ :=
  ldd74_radius_arith (f := fun j ↦ (carveBall G S s j).card) (N := n) hΔ hn
    (Finset.card_pos.mpr ⟨_, seed_mem_carveBall 0⟩)
    (fun j ↦ by simpa using Finset.card_le_univ (carveBall G S s j))
    (fun _ a b ↦ lddStop_grow a b)

variable (G Δ ℓ)

@[expose] public noncomputable def canonNext (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then S \ carveBall G S (S.min' h) (lddStop G Δ ℓ S (S.min' h) - 1) else S

@[expose] public noncomputable def canonRem (i : ℕ) : Finset (Fin n) :=
  (canonNext G Δ ℓ)^[i] Finset.univ

public theorem canonRem_succ (i : ℕ) :
    canonRem G Δ ℓ (i + 1) = canonNext G Δ ℓ (canonRem G Δ ℓ i) :=
  Function.iterate_succ_apply' _ _ _

public theorem canonNext_card_lt {S : Finset (Fin n)} (h : S.Nonempty) :
    (canonNext G Δ ℓ S).card < S.card := by
  unfold canonNext
  rw [dite_eq_left h]
  exact Finset.card_lt_card
    (Finset.sdiff_ssubset (carveBall_subset (S.min'_mem h) _) ⟨_, seed_mem_carveBall _⟩)

public theorem canonRem_card_le (i : ℕ) : (canonRem G Δ ℓ i).card ≤ n - i := by
  induction i with
  | zero => simp [canonRem]
  | succ i ih =>
    rw [canonRem_succ]
    by_cases h : (canonRem G Δ ℓ i).Nonempty
    · have := canonNext_card_lt G Δ ℓ h
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      unfold canonNext
      simp

public theorem canonRem_eq_empty : canonRem G Δ ℓ n = ∅ :=
  Finset.card_eq_zero.mp (by have := canonRem_card_le G Δ ℓ n; omega)

public theorem canonRem_exists_empty : ∃ i, canonRem G Δ ℓ i = ∅ :=
  ⟨n, canonRem_eq_empty G Δ ℓ⟩

@[expose] public noncomputable def canonK : ℕ := Nat.find (canonRem_exists_empty G Δ ℓ)

public theorem canonK_le : canonK G Δ ℓ ≤ n :=
  Nat.find_min' _ (canonRem_eq_empty G Δ ℓ)

public theorem canonRem_nonempty {i : ℕ} (hi : i < canonK G Δ ℓ) :
    (canonRem G Δ ℓ i).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr (Nat.find_min _ hi)

@[expose] public noncomputable def canonical : Carve74 n where
  k := canonK G Δ ℓ
  seed i := (canonRem G Δ ℓ i).min' (canonRem_nonempty G Δ ℓ i.isLt)
  stop i := lddStop G Δ ℓ (canonRem G Δ ℓ i)
    ((canonRem G Δ ℓ i).min' (canonRem_nonempty G Δ ℓ i.isLt))

public theorem canonical_rem {i : ℕ} (hi : i ≤ canonK G Δ ℓ) :
    (canonical G Δ ℓ).rem G i = canonRem G Δ ℓ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < canonK G Δ ℓ := by omega
    rw [canonRem_succ, Carve74.rem, dite_eq_left (show i < (canonical G Δ ℓ).k from hi'),
      ih (by omega)]
    unfold canonNext
    rw [dite_eq_left (canonRem_nonempty G Δ ℓ hi')]
    rfl

public theorem canonical_valid : (canonical G Δ ℓ).Valid G Δ ℓ := by
  have hr : ∀ i : Fin (canonical G Δ ℓ).k, (canonical G Δ ℓ).rem G i = canonRem G Δ ℓ i :=
    fun i ↦ canonical_rem G Δ ℓ i.isLt.le
  refine ⟨fun i ↦ ?_, fun i ↦ lddStop_two_le, fun i ↦ ?_, fun i j h2 hj ↦ ?_, ?_⟩
  · rw [hr]
    exact Finset.min'_mem _ (canonRem_nonempty G Δ ℓ i.isLt)
  · unfold Carve74.ball
    rw [hr]
    exact lddStop_spec
  · unfold Carve74.ball
    rw [hr]
    exact lddStop_grow h2 hj
  · show (canonical G Δ ℓ).rem G (canonK G Δ ℓ) = ∅
    rw [canonical_rem G Δ ℓ le_rfl]
    exact Nat.find_spec (canonRem_exists_empty G Δ ℓ)

end Canonical

end BaselineAudit

#print axioms BaselineAudit.maskedGraph_edist_eq_induce'
#print axioms BaselineAudit.maskedGraph_edist_eq_induce
#print axioms BaselineAudit.maskedGraph_dist_eq_induce
#print axioms BaselineAudit.remMask_ne_two_iff
#print axioms BaselineAudit.remGraph_le
#print axioms BaselineAudit.remGraph_adj
#print axioms BaselineAudit.remGraph_edist_eq_induce
#print axioms BaselineAudit.maskedGraph_carveMask
#print axioms BaselineAudit.maskSeeds_carveMask
#print axioms BaselineAudit.mem_carveBall
#print axioms BaselineAudit.carveBall_mono
#print axioms BaselineAudit.seed_mem_carveBall
#print axioms BaselineAudit.carveBall_subset
#print axioms BaselineAudit.mem_carveBall_iff_induce
#print axioms BaselineAudit.edist_lt_of_ne_top
#print axioms BaselineAudit.mem_carveBall_succ_of_adj
#print axioms BaselineAudit.mem_carveBall_iff_seedDist
#print axioms BaselineAudit.mem_carveBall_iff_seedDist_le
#print axioms BaselineAudit.ldd74_radius_arith
#print axioms BaselineAudit.Carve74.rem_succ
#print axioms BaselineAudit.Carve74.rem_succ_subset
#print axioms BaselineAudit.Carve74.rem_antitone
#print axioms BaselineAudit.Carve74.mem_ball
#print axioms BaselineAudit.Carve74.ball_mono
#print axioms BaselineAudit.Carve74.seed_mem_ball
#print axioms BaselineAudit.Carve74.seed_mem_piece
#print axioms BaselineAudit.Carve74.ball_subset_rem
#print axioms BaselineAudit.Carve74.piece_subset_rem
#print axioms BaselineAudit.Carve74.not_mem_rem_succ
#print axioms BaselineAudit.Carve74.mem_piece_unique
#print axioms BaselineAudit.Carve74.not_mem_rem_iff
#print axioms BaselineAudit.Carve74.exists_mem_piece
#print axioms BaselineAudit.Carve74.existsUnique_piece
#print axioms BaselineAudit.Carve74.mem_piece_pieceOf
#print axioms BaselineAudit.Carve74.pieceOf_eq_iff
#print axioms BaselineAudit.Carve74.sum_card_piece
#print axioms BaselineAudit.Carve74.six_mul_stop_le
#print axioms BaselineAudit.Carve74.edist_le_of_pieceOf_eq
#print axioms BaselineAudit.Carve74.dist_le_of_pieceOf_eq
#print axioms BaselineAudit.Carve74.mem_bdRaw
#print axioms BaselineAudit.Carve74.closed
#print axioms BaselineAudit.Carve74.bdRaw_subset_bdOut
#print axioms BaselineAudit.Carve74.closed_out
#print axioms BaselineAudit.Carve74.newBd_card_mul_le
#print axioms BaselineAudit.Carve74.bdRaw_card_mul_le
#print axioms BaselineAudit.Carve74.bdOut_card_mul_le
#print axioms BaselineAudit.Carve74.exists_bdOut_of_connected
#print axioms BaselineAudit.Carve74.k_le_bdOut_card
#print axioms BaselineAudit.Carve74.mem_ball_iff_seedDist
#print axioms BaselineAudit.Carve74.static_closed
#print axioms BaselineAudit.Carve74.static_close
#print axioms BaselineAudit.Carve74.static_exists_bd
#print axioms BaselineAudit.Carve74.static_B_mul_le
#print axioms BaselineAudit.Carve74.static_count_le
#print axioms BaselineAudit.exists_stop
#print axioms BaselineAudit.lddStop_two_le
#print axioms BaselineAudit.lddStop_spec
#print axioms BaselineAudit.lddStop_grow
#print axioms BaselineAudit.six_mul_lddStop_le
#print axioms BaselineAudit.canonRem_succ
#print axioms BaselineAudit.canonNext_card_lt
#print axioms BaselineAudit.canonRem_card_le
#print axioms BaselineAudit.canonRem_eq_empty
#print axioms BaselineAudit.canonRem_exists_empty
#print axioms BaselineAudit.canonK_le
#print axioms BaselineAudit.canonRem_nonempty
#print axioms BaselineAudit.canonical_rem
#print axioms BaselineAudit.canonical_valid
