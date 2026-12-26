module

public import Ldd74LogicAudit
public import Total74Audit
public import Bfs74SpecAudit

namespace BaselineAudit
open UDG.Ram
open Finset

section Counting

variable {n : ℕ}

@[expose] public def cntBelow (f : Fin n → ℕ) (t : ℕ) : ℕ := (univ.filter fun v ↦ f v < t).card

@[expose] public def cntEq (f : Fin n → ℕ) (d : ℕ) : ℕ := (univ.filter fun v ↦ f v = d).card

@[expose] public def cntUpTo (p : Fin n → Bool) (j : ℕ) : ℕ :=
  (univ.filter fun v : Fin n ↦ (v : ℕ) < j ∧ p v = true).card

public theorem cntBelow_zero (f : Fin n → ℕ) : cntBelow f 0 = 0 := by
  simp [cntBelow]

public theorem cntBelow_succ (f : Fin n → ℕ) (t : ℕ) :
    cntBelow f (t + 1) = cntBelow f t + cntEq f t := by
  unfold cntBelow cntEq
  have e : (univ.filter fun v ↦ f v < t + 1) =
      (univ.filter fun v ↦ f v < t) ∪ (univ.filter fun v ↦ f v = t) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union]
    omega
  rw [e, card_union_of_disjoint]
  rw [disjoint_filter]
  intro v _ h
  omega

public theorem cntBelow_le (f : Fin n → ℕ) (t : ℕ) : cntBelow f t ≤ n := by
  unfold cntBelow
  exact (card_le_univ _).trans (by simp)

public theorem cntEq_le (f : Fin n → ℕ) (d : ℕ) : cntEq f d ≤ n := by
  unfold cntEq
  exact (card_le_univ _).trans (by simp)

public theorem cntUpTo_zero (p : Fin n → Bool) : cntUpTo p 0 = 0 := by
  simp [cntUpTo]

public theorem cntUpTo_succ (p : Fin n → Bool) {j : ℕ} (hj : j < n) :
    cntUpTo p (j + 1) = cntUpTo p j + (if p ⟨j, hj⟩ then 1 else 0) := by
  unfold cntUpTo
  by_cases h : p ⟨j, hj⟩ = true
  · have e : (univ.filter fun v : Fin n ↦ (v : ℕ) < j + 1 ∧ p v = true) =
        insert ⟨j, hj⟩ (univ.filter fun v : Fin n ↦ (v : ℕ) < j ∧ p v = true) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hv : (v : ℕ) = j
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (hv | ⟨h1, h2⟩)
        · subst hv
          exact ⟨by simp, h⟩
        · exact ⟨by omega, h2⟩
    rw [e, card_insert_of_notMem (by simp)]
    simp [h]
  · have e : (univ.filter fun v : Fin n ↦ (v : ℕ) < j + 1 ∧ p v = true) =
        (univ.filter fun v : Fin n ↦ (v : ℕ) < j ∧ p v = true) := by
      ext v
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hv
        have : v = ⟨j, hj⟩ := Fin.ext (show (v : ℕ) = j by omega)
        rw [this] at h2
        exact h h2
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    rw [e]
    simp [h]

public theorem cntUpTo_n (p : Fin n → Bool) :
    cntUpTo p n = (univ.filter fun v ↦ p v = true).card := by
  unfold cntUpTo
  congr 1
  ext v
  simp

public theorem cntUpTo_mono (p : Fin n → Bool) {i j : ℕ} (h : i ≤ j) :
    cntUpTo p i ≤ cntUpTo p j := by
  unfold cntUpTo
  apply card_le_card
  intro v
  simp only [mem_filter, mem_univ, true_and]
  rintro ⟨h1, h2⟩
  exact ⟨by omega, h2⟩

public theorem cntUpTo_le (p : Fin n → Bool) (j : ℕ) : cntUpTo p j ≤ n := by
  unfold cntUpTo
  exact (card_le_univ _).trans (by simp)

end Counting

section Scans

variable {n : ℕ}

@[expose] public def topMin (p : Fin n → Bool) : ℕ → ℕ
  | 0 => n
  | c + 1 =>
    if h : c < n then (if p ⟨n - (c + 1), by omega⟩ then n - (c + 1) else topMin p c)
    else topMin p c

public theorem topMin_succ (p : Fin n → Bool) {c : ℕ} (h : c < n) :
    topMin p (c + 1) = if p ⟨n - (c + 1), by omega⟩ then n - (c + 1) else topMin p c := by
  rw [topMin, dite_eq_left h]

public theorem topMin_spec (p : Fin n → Bool) :
    ∀ c, c ≤ n → topMin p c ≤ n ∧
      (∀ h : topMin p c < n, p ⟨topMin p c, h⟩ = true) ∧
      (∀ v : Fin n, n - c ≤ v → p v = true → topMin p c ≤ v) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨by simp [topMin], fun h ↦ by simp [topMin] at h, fun v hv _ ↦ ?_⟩
    have := v.isLt
    omega
  | succ c ih =>
    intro hc
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    rw [topMin_succ p (by omega : c < n)]
    split_ifs with hp
    · refine ⟨by omega, fun _ ↦ hp, fun v hv _ ↦ by omega⟩
    · refine ⟨i1, i2, fun v hv pv ↦ ?_⟩
      by_cases e : (v : ℕ) = n - (c + 1)
      · exfalso
        have : v = ⟨n - (c + 1), by omega⟩ := Fin.ext e
        rw [this] at pv
        exact hp pv
      · exact i3 v (by omega) pv

public theorem topMin_eq_min' {S : Finset (Fin n)} (h : S.Nonempty) :
    topMin (fun v ↦ decide (v ∈ S)) n = ((S.min' h : Fin n) : ℕ) := by
  obtain ⟨i1, i2, i3⟩ := topMin_spec (fun v ↦ decide (v ∈ S)) n le_rfl
  have le : topMin (fun v ↦ decide (v ∈ S)) n ≤ (S.min' h : ℕ) :=
    i3 _ (by omega) (by simpa using S.min'_mem h)
  have lt : topMin (fun v ↦ decide (v ∈ S)) n < n := lt_of_le_of_lt le (S.min' h).isLt
  have mem := i2 lt
  simp only [decide_eq_true_eq] at mem
  have ge := S.min'_le _ mem
  rw [Fin.le_def] at ge
  exact le_antisymm le ge

@[expose] public def firstT (N : ℕ) (p : ℕ → Bool) : ℕ → ℕ
  | 0 => N
  | t + 1 => if (p t && decide (firstT N p t = N)) = true then t else firstT N p t

public theorem firstT_spec (N : ℕ) (p : ℕ → Bool) :
    ∀ c, c ≤ N → (∀ t, t < c → p t = true → firstT N p c ≤ t) ∧
      (firstT N p c ≠ N → p (firstT N p c) = true ∧ firstT N p c < c) ∧
      firstT N p c ≤ N := by
  intro c
  induction c with
  | zero => intro _; exact ⟨fun t ht ↦ by omega, fun h ↦ absurd rfl h, le_rfl⟩
  | succ c ih =>
    intro hc
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    simp only [firstT]
    split_ifs with hb
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      refine ⟨fun t ht pt ↦ ?_, fun _ ↦ ⟨hb.1, by omega⟩, by omega⟩
      by_contra hlt
      have := i1 t (by omega) pt
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hb
      refine ⟨fun t ht pt ↦ ?_, fun hne ↦ ?_, i3⟩
      · by_cases htc : t < c
        · exact i1 t htc pt
        · have tc : t = c := by omega
          subst tc
          have hne := hb pt
          have := (i2 hne).2
          omega
      · exact ⟨(i2 hne).1, by have := (i2 hne).2; omega⟩

public theorem firstT_eq {N L : ℕ} {p : ℕ → Bool} (hL : L < N) (pL : p L = true)
    (lt : ∀ t, t < L → p t = false) : firstT N p N = L := by
  obtain ⟨i1, i2, -⟩ := firstT_spec N p N le_rfl
  have le := i1 L hL pL
  have ne : firstT N p N ≠ N := by omega
  obtain ⟨pf, -⟩ := i2 ne
  by_contra hne
  have : firstT N p N < L := by omega
  rw [lt _ this] at pf
  exact Bool.false_ne_true pf

end Scans

section Arrays

variable {n : ℕ} (G : SimpleGraph (Fin n)) (Δ ℓ : ℕ)

@[expose] public noncomputable def canonBd (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : S.Nonempty then
    carveBall G S (S.min' h) (lddStop G Δ ℓ S (S.min' h)) \
      carveBall G S (S.min' h) (lddStop G Δ ℓ S (S.min' h) - 2)
  else ∅

@[expose] public noncomputable def lddP : ℕ → Fin n → ℕ
  | 0, _ => n
  | i + 1, v =>
    if v ∈ canonRem G Δ ℓ i ∧ v ∉ canonRem G Δ ℓ (i + 1) then i else lddP i v

@[expose] public noncomputable def lddB : ℕ → Fin n → Bool
  | 0, _ => false
  | i + 1, v => lddB i v || decide (v ∈ canonBd G Δ ℓ (canonRem G Δ ℓ i))

public theorem canonK_rem_empty : canonRem G Δ ℓ (canonK G Δ ℓ) = ∅ :=
  Nat.find_spec (canonRem_exists_empty G Δ ℓ)

public theorem canonRem_succ_eq {i : ℕ} (hi : i < canonK G Δ ℓ) :
    canonRem G Δ ℓ (i + 1) = canonRem G Δ ℓ i \
      (canonical G Δ ℓ).piece G ⟨i, hi⟩ := by
  have e := (canonical G Δ ℓ).rem_succ (G := G) ⟨i, hi⟩
  simp only [canonical_rem G Δ ℓ hi.le, canonical_rem G Δ ℓ (Nat.succ_le_of_lt hi)] at e
  exact e

public theorem lddP_inv :
    ∀ i, i ≤ canonK G Δ ℓ → ∀ v : Fin n,
      (v ∈ canonRem G Δ ℓ i → lddP G Δ ℓ i v = n) ∧
      (∀ j : Fin (canonical G Δ ℓ).k, (j : ℕ) < i → v ∈ (canonical G Δ ℓ).piece G j →
        lddP G Δ ℓ i v = j) := by
  have hv := canonical_valid G Δ ℓ
  intro i
  induction i with
  | zero => intro _ v; exact ⟨fun _ ↦ rfl, fun j hj ↦ by omega⟩
  | succ i ih =>
    intro hi v
    have hik : i < canonK G Δ ℓ := by omega
    obtain ⟨i1, i2⟩ := ih hik.le v
    have hr := canonRem_succ_eq G Δ ℓ hik
    have sub : (canonical G Δ ℓ).piece G ⟨i, hik⟩ ⊆ canonRem G Δ ℓ i := by
      have := (canonical G Δ ℓ).piece_subset_rem hv ⟨i, hik⟩
      rwa [canonical_rem G Δ ℓ hik.le] at this
    simp only [lddP]
    split_ifs with hc
    · have vp : v ∈ (canonical G Δ ℓ).piece G ⟨i, hik⟩ := by
        by_contra np
        exact hc.2 (by rw [hr]; exact mem_sdiff.mpr ⟨hc.1, np⟩)
      refine ⟨fun h ↦ absurd h hc.2, fun j hj hjv ↦ ?_⟩
      have := (canonical G Δ ℓ).mem_piece_unique hv hjv vp
      rw [this]
    · refine ⟨fun h ↦ i1 (by rw [hr] at h; exact (mem_sdiff.mp h).1), fun j hj hjv ↦ ?_⟩
      by_cases hji : (j : ℕ) = i
      · exfalso
        have e : j = ⟨i, hik⟩ := Fin.ext hji
        rw [e] at hjv
        apply hc
        refine ⟨sub hjv, ?_⟩
        rw [hr]
        simp [hjv]
      · exact i2 j (by omega) hjv

public theorem lddP_eq_n_iff {i : ℕ} (hi : i ≤ canonK G Δ ℓ) (v : Fin n) :
    lddP G Δ ℓ i v = n ↔ v ∈ canonRem G Δ ℓ i := by
  have hv := canonical_valid G Δ ℓ
  obtain ⟨i1, i2⟩ := lddP_inv G Δ ℓ i hi v
  refine ⟨fun h ↦ ?_, i1⟩
  by_contra nv
  have hk : i ≤ (canonical G Δ ℓ).k := hi
  obtain ⟨j, hj, hjv⟩ := ((canonical G Δ ℓ).not_mem_rem_iff (G := G) hk).mp
    (by rw [canonical_rem G Δ ℓ hi]; exact nv)
  have := i2 j hj hjv
  have := canonK_le G Δ ℓ
  have := j.isLt
  change _ < canonK G Δ ℓ at this
  omega

public theorem lddP_le {i : ℕ} (hi : i ≤ canonK G Δ ℓ) (v : Fin n) : lddP G Δ ℓ i v ≤ n := by
  have hv := canonical_valid G Δ ℓ
  obtain ⟨i1, i2⟩ := lddP_inv G Δ ℓ i hi v
  by_cases h : v ∈ canonRem G Δ ℓ i
  · rw [i1 h]
  · have hk : i ≤ (canonical G Δ ℓ).k := hi
    obtain ⟨j, hj, hjv⟩ := ((canonical G Δ ℓ).not_mem_rem_iff (G := G) hk).mp
      (by rw [canonical_rem G Δ ℓ hi]; exact h)
    rw [i2 j hj hjv]
    have := canonK_le G Δ ℓ
    have := j.isLt
    change _ < canonK G Δ ℓ at this
    omega

public theorem lddP_canonK (v : Fin n) :
    lddP G Δ ℓ (canonK G Δ ℓ) v =
      ((canonical G Δ ℓ).pieceOf (canonical_valid G Δ ℓ) v : ℕ) :=
  (lddP_inv G Δ ℓ _ le_rfl v).2 ((canonical G Δ ℓ).pieceOf (canonical_valid G Δ ℓ) v)
    (Fin.isLt _) ((canonical G Δ ℓ).mem_piece_pieceOf (canonical_valid G Δ ℓ) v)

public theorem canonBd_eq {i : ℕ} (hi : i < canonK G Δ ℓ) :
    canonBd G Δ ℓ (canonRem G Δ ℓ i) = (canonical G Δ ℓ).newBd G ⟨i, hi⟩ := by
  unfold canonBd Carve74.newBd Carve74.ball
  rw [dite_eq_left (canonRem_nonempty G Δ ℓ hi)]
  simp only [canonical_rem G Δ ℓ hi.le]
  rfl

public theorem lddB_inv :
    ∀ i, i ≤ canonK G Δ ℓ → ∀ v : Fin n,
      (lddB G Δ ℓ i v = true ↔
        ∃ j : Fin (canonical G Δ ℓ).k, (j : ℕ) < i ∧ v ∈ (canonical G Δ ℓ).newBd G j) := by
  intro i
  induction i with
  | zero => intro _ v; simp [lddB]
  | succ i ih =>
    intro hi v
    have hik : i < canonK G Δ ℓ := by omega
    simp only [lddB, Bool.or_eq_true, decide_eq_true_eq, ih hik.le v, canonBd_eq G Δ ℓ hik]
    constructor
    · rintro (⟨j, hj, hjv⟩ | h)
      · exact ⟨j, by omega, hjv⟩
      · exact ⟨⟨i, hik⟩, by simp, h⟩
    · rintro ⟨j, hj, hjv⟩
      by_cases hji : (j : ℕ) = i
      · right
        have e : j = ⟨i, hik⟩ := Fin.ext hji
        rwa [e] at hjv
      · exact Or.inl ⟨j, by omega, hjv⟩

public theorem lddB_canonK_iff (v : Fin n) :
    lddB G Δ ℓ (canonK G Δ ℓ) v = true ↔ v ∈ (canonical G Δ ℓ).bdRaw G := by
  rw [lddB_inv G Δ ℓ _ le_rfl v, Carve74.mem_bdRaw]
  exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨j, j.isLt, h⟩⟩

end Arrays

section Round

variable {n : ℕ} {G : SimpleGraph (Fin n)} {Δ ℓ : ℕ} {S : Finset (Fin n)} {s : Fin n}

@[expose] public noncomputable def roundDist (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (s : Fin n) : Fin n → ℕ :=
  seedDist (maskedGraph G (carveMask S s)) (maskSeeds (carveMask S s)) n

@[expose] public def stopRule (f : Fin n → ℕ) (Δ D t : ℕ) : Bool :=
  decide (cntBelow f (t + 1) * Δ ≤ cntBelow f (t - 1) * D)

public theorem roundDist_le (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s v : Fin n) :
    roundDist G S s v ≤ n :=
  seedDist_le _ _ _ v

public theorem round_mem_ball_iff (hs : s ∈ S) {j : ℕ} (hj : j < n) {u : Fin n} :
    u ∈ carveBall G S s j ↔ roundDist G S s u ≤ j :=
  mem_carveBall_iff_seedDist_le hs (by omega) hj

public theorem round_cntBelow (hs : s ∈ S) {j : ℕ} (hj : j < n) :
    cntBelow (roundDist G S s) (j + 1) = (carveBall G S s j).card := by
  unfold cntBelow
  congr 1
  ext u
  simp only [mem_filter, mem_univ, true_and]
  rw [round_mem_ball_iff hs hj]
  omega

public theorem round_stop_lt (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n) :
    lddStop G Δ ℓ S s < n := by
  have six := six_mul_lddStop_le (G := G) (S := S) (s := s) hΔ hn
  have two := lddStop_two_le (G := G) (Δ := Δ) (ℓ := ℓ) (S := S) (s := s)
  omega

public theorem round_stop_eq (hs : s ∈ S) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n) :
    firstT n (stopRule (roundDist G S s) Δ (Δ + 24 * ℓ)) n = lddStop G Δ ℓ S s := by
  have lt := round_stop_lt (G := G) (S := S) (s := s) hΔ hn hΔn
  have two := lddStop_two_le (G := G) (Δ := Δ) (ℓ := ℓ) (S := S) (s := s)
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · rw [h, pow_zero] at hn
      omega
    · exact h
  have Δpos : 0 < Δ := by omega
  apply firstT_eq lt
  · unfold stopRule
    rw [decide_eq_true_eq, round_cntBelow hs lt,
      show lddStop G Δ ℓ S s - 1 = (lddStop G Δ ℓ S s - 2) + 1 by omega,
      round_cntBelow hs (by omega)]
    exact lddStop_spec
  · intro t ht
    unfold stopRule
    rw [decide_eq_false_iff_not, not_le]
    by_cases h2 : 2 ≤ t
    · rw [round_cntBelow hs (by omega : t < n), show t - 1 = (t - 2) + 1 by omega,
        round_cntBelow hs (by omega)]
      exact lddStop_grow h2 ht
    · rw [show t - 1 = 0 by omega, cntBelow_zero, zero_mul, round_cntBelow hs (by omega : t < n)]
      have : 0 < (carveBall G S s t).card := card_pos.mpr ⟨s, seed_mem_carveBall t⟩
      exact Nat.mul_pos this Δpos

public theorem round_piece_iff (hs : s ∈ S) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n)
    (u : Fin n) :
    roundDist G S s u < lddStop G Δ ℓ S s ↔ u ∈ carveBall G S s (lddStop G Δ ℓ S s - 1) := by
  have lt := round_stop_lt (G := G) (S := S) (s := s) hΔ hn hΔn
  have two := lddStop_two_le (G := G) (Δ := Δ) (ℓ := ℓ) (S := S) (s := s)
  rw [round_mem_ball_iff hs (by omega)]
  omega

public theorem round_bd_iff (hS : S.Nonempty) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n)
    (u : Fin n) :
    (decide (roundDist G S (S.min' hS) u ≤ lddStop G Δ ℓ S (S.min' hS)) &&
      decide (lddStop G Δ ℓ S (S.min' hS) ≤ roundDist G S (S.min' hS) u + 1)) =
      decide (u ∈ canonBd G Δ ℓ S) := by
  have lt := round_stop_lt (G := G) (S := S) (s := S.min' hS) hΔ hn hΔn
  have two := lddStop_two_le (G := G) (Δ := Δ) (ℓ := ℓ) (S := S) (s := S.min' hS)
  have hs := S.min'_mem hS
  unfold canonBd
  rw [dite_eq_left hS]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, mem_sdiff,
    round_mem_ball_iff hs lt, round_mem_ball_iff hs (by omega)]
  omega

public theorem canonNext_eq (hS : S.Nonempty) :
    canonNext G Δ ℓ S = S \ carveBall G S (S.min' hS) (lddStop G Δ ℓ S (S.min' hS) - 1) := by
  unfold canonNext
  rw [dite_eq_left hS]

public theorem round_card (hS : S.Nonempty) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n) :
    cntUpTo (fun v ↦ decide (roundDist G S (S.min' hS) v < lddStop G Δ ℓ S (S.min' hS))) n ≤
      S.card ∧
    (canonNext G Δ ℓ S).card = S.card -
      cntUpTo (fun v ↦ decide (roundDist G S (S.min' hS) v < lddStop G Δ ℓ S (S.min' hS))) n := by
  have hs := S.min'_mem hS
  have e : (univ.filter fun v ↦
      decide (roundDist G S (S.min' hS) v < lddStop G Δ ℓ S (S.min' hS)) = true) =
      carveBall G S (S.min' hS) (lddStop G Δ ℓ S (S.min' hS) - 1) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
    exact round_piece_iff hs hΔ hn hΔn u
  rw [cntUpTo_n, e, canonNext_eq hS]
  have sub := carveBall_subset (G := G) hs (lddStop G Δ ℓ S (S.min' hS) - 1)
  exact ⟨card_le_card sub, card_sdiff_of_subset sub⟩

public theorem lddP_succ_eq {i : ℕ} (hi : i < canonK G Δ ℓ) (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ)
    (hΔn : Δ ≤ n) (v : Fin n) :
    lddP G Δ ℓ (i + 1) v =
      if roundDist G (canonRem G Δ ℓ i) ((canonRem G Δ ℓ i).min' (canonRem_nonempty G Δ ℓ hi)) v
          < lddStop G Δ ℓ (canonRem G Δ ℓ i)
            ((canonRem G Δ ℓ i).min' (canonRem_nonempty G Δ ℓ hi))
      then i else lddP G Δ ℓ i v := by
  have hS := canonRem_nonempty G Δ ℓ hi
  have hs := (canonRem G Δ ℓ i).min'_mem hS
  have sub := carveBall_subset (G := G) hs
    (lddStop G Δ ℓ (canonRem G Δ ℓ i) ((canonRem G Δ ℓ i).min' hS) - 1)
  simp only [lddP]
  congr 1
  apply propext
  rw [round_piece_iff hs hΔ hn hΔn, canonRem_succ, canonNext_eq hS, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h1, h3⟩
  · intro h
    exact ⟨sub h, fun h' ↦ h'.2 h⟩

end Round

section Helpers

public theorem ldEval_mul (w a b : ℕ) :
    evalWordBinary .mul (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a * b))) := by
  simp only [evalWordBinary]
  congr 2
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mul_mod]

public theorem ldEval_add (w a b : ℕ) :
    evalWordBinary .add (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem ldEval_add_bit (w : ℕ) (b : Bool) :
    evalWordBinary .add (.word (bitWord w b) : Value w) (.word (bitWord w b)) =
      some (.word (BitVec.ofNat w (if b then 2 else 0))) := by
  rw [bitWord_eq_ofNat_ite, ldEval_add]
  cases b <;> rfl

public theorem ldBit_holds {w a : ℕ} {m : Mem w} {b : Bool}
    (h : m (BitVec.ofNat w a) = some (.word (bitWord w b))) : Holds m a (if b then 1 else 0) := by
  rw [bitWord_eq_ofNat_ite] at h
  exact h

public theorem ldCondCopy_spec {w flag src dst x y : ℕ} {c : Bool} {m : Mem w}
    (hf : m (BitVec.ofNat w flag) = some (.word (bitWord w c)))
    (hs : Holds m src x) (hd : Holds m dst y) (one : 1 < 2 ^ w) (ff : flag < 2 ^ w)
    (fs : src < 2 ^ w) (fd : dst < 2 ^ w) :
    MemSpec (iteCell flag skipStmt (copyWordCell src dst)) m fun k m' ↦
      m' = cellUpdate m dst (.word (BitVec.ofNat w (if c then x else y))) ∧ k ≤ 8 := by
  cases c
  · refine MemSpec.iteCell_zero (by rw [hf]; rfl) (MemSpec.mono (skipStmt_spec m) ?_) ff
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨?_, by omega⟩
    funext z
    unfold cellUpdate
    by_cases e : z = BitVec.ofNat w dst
    · rw [ite_eq_left e, e, ite_eq_right Bool.false_ne_true]
      exact hd
    · rw [ite_eq_right e]
  · refine MemSpec.iteCell_nonzero hf (one_ne_zero_bitvec one)
      (MemSpec.mono (copyWordCell_spec hs) ?_) ff
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨rfl, by omega⟩

public theorem ldCondStore_spec {w flag src ptr p x y : ℕ} {c : Bool} {m : Mem w}
    (hf : m (BitVec.ofNat w flag) = some (.word (bitWord w c)))
    (hs : Holds m src x) (hp : Holds m ptr p) (hd : Holds m p y) (one : 1 < 2 ^ w)
    (ff : flag < 2 ^ w) (fs : src < 2 ^ w) (fp : ptr < 2 ^ w) :
    MemSpec (iteCell flag skipStmt (storeWordDeref src ptr 0)) m fun k m' ↦
      m' = cellUpdate m p (.word (BitVec.ofNat w (if c then x else y))) ∧ k ≤ 11 := by
  cases c
  · refine MemSpec.iteCell_zero (by rw [hf]; rfl) (MemSpec.mono (skipStmt_spec m) ?_) ff
    rintro k m' ⟨rfl, rfl⟩
    refine ⟨?_, by omega⟩
    funext z
    unfold cellUpdate
    by_cases e : z = BitVec.ofNat w p
    · rw [ite_eq_left e, e, ite_eq_right Bool.false_ne_true]
      exact hd
    · rw [ite_eq_right e]
  · refine MemSpec.iteCell_nonzero hf (one_ne_zero_bitvec one)
      (MemSpec.mono (storeWordDeref_spec (off := 0) hs hp) ?_) ff
    rintro k m' ⟨rfl, rfl⟩
    exact ⟨by rw [Nat.add_zero]; rfl, by omega⟩

end Helpers

section Loops

@[expose] public def ldInitBody : Stmt :=
  .seq (storeWordDeref dir74N 181 0)
  (.seq (storeWordDeref 183 182 0)
  (.seq (addConstCell 181 181 1)
  (.seq (addConstCell 182 182 1) (subConstCell 180 180 1))))

public theorem ldInitLoop_spec {w n Pb Bb : ℕ} {m : Mem w}
    (ctl : 256 ≤ Pb) (ord : Pb + n ≤ Bb) (fit : Bb + n < 2 ^ w)
    (nCell : Holds m dir74N n) (zCell : Holds m 183 0)
    (cnt : Holds m 180 n) (p1 : Holds m 181 Pb) (p2 : Holds m 182 Bb) :
    MemSpec (whileCell 180 ldInitBody) m fun k m' ↦
      (∀ v : Fin n, Holds m' (Pb + v) n) ∧ (∀ v : Fin n, Holds m' (Bb + v) 0) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 183) ∨ (Pb ≤ a ∧ a < Pb + n) ∨ (Bb ≤ a ∧ a < Bb + n))
        m m' ∧
      k ≤ 40 * n + 3 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 32)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Pb + (n - i)) ∧
      Holds m' 182 (Bb + (n - i)) ∧
      (∀ v : Fin n, (v : ℕ) < n - i → Holds m' (Pb + v) n ∧ Holds m' (Bb + v) 0) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 183) ∨ (Pb ≤ a ∧ a < Pb + n) ∨ (Bb ≤ a ∧ a < Bb + n))
        m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, h2, done, f⟩
    have rN : Holds m₁ dir74N n := by
      rw [Holds, f.read (i := dir74N) (by omega) (by omega)]
      exact nCell
    have rZ : Holds m₁ 183 0 := by
      rw [Holds, f.read (i := 183) (by omega) (by omega)]
      exact zCell
    unfold ldInitBody
    mstep storeWordDeref_spec (p := Pb + (n - (i + 1))) rN h1
    mstep storeWordDeref_spec (p := Bb + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro u hu
      by_cases huv : (u : ℕ) = n - (i + 1)
      · rw [huv]
        exact ⟨by vr_val, by vr_val⟩
      · have old := done u (by omega)
        constructor
        · simp (disch := omega) only [Holds, cellUpdate_other]
          exact old.1
        · simp (disch := omega) only [Holds, cellUpdate_other]
          exact old.2
    · vr_frame
  · exact ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact p1,
      by rw [Nat.sub_self, Nat.add_zero]; exact p2, fun v hv ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f⟩, hk⟩
    exact ⟨fun v ↦ (done v (by omega)).1, fun v ↦ (done v (by omega)).2, f, by omega⟩

@[expose] public def ldMarkBody : Stmt :=
  .seq (subConstCell 181 181 1)
  (.seq (subConstCell 182 182 1)
  (.seq (subConstCell 183 180 1)
  (.seq (derefWordCell 181 0 184)
  (.seq (wordOpCell .lt 185 184 dir74N)
  (.seq (wordOpCell .add 186 185 185)
  (.seq (storeWordDeref 186 182 0)
  (.seq (wordOpCell .eq 185 184 dir74N)
  (.seq (iteCell 185 skipStmt (copyWordCell 183 178))
        (subConstCell 180 180 1)))))))))

public theorem topMin_step {n : ℕ} (p : Fin n → Bool) {i : ℕ} (h : i < n) :
    topMin p (n - i) = if p ⟨i, h⟩ then i else topMin p (n - (i + 1)) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, topMin_succ p (by omega)]
  have e : (⟨n - (n - (i + 1) + 1), by omega⟩ : Fin n) = ⟨i, h⟩ := Fin.ext (by simp; omega)
  rw [e, show n - (n - (i + 1) + 1) = i by omega]

public theorem ldMarkLoop_spec {w n Pb Sd : ℕ} {m : Mem w} {a : Fin n → ℕ}
    (ctl : 256 ≤ Sd) (ord : Sd + n ≤ Pb) (fit : Pb + n < 2 ^ w) (ale : ∀ v, a v ≤ n)
    (nCell : Holds m dir74N n) (pCells : ∀ v : Fin n, Holds m (Pb + v) (a v))
    (cnt : Holds m 180 n) (p1 : Holds m 181 (Pb + n)) (p2 : Holds m 182 (Sd + n))
    (sd : Holds m 178 n) :
    MemSpec (whileCell 180 ldMarkBody) m fun k m' ↦
      Holds m' 178 (topMin (fun v ↦ decide (a v = n)) n) ∧
      (∀ v : Fin n, Holds m' (Sd + v) (if a v < n then 2 else 0)) ∧
      Holds m' 180 0 ∧ Holds m' 182 Sd ∧
      FrameOn (fun x ↦ x = 178 ∨ (180 ≤ x ∧ x < 187) ∨ (Sd ≤ x ∧ x < Sd + n)) m m' ∧
      k ≤ 80 * n + 3 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 76)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Pb + i) ∧ Holds m' 182 (Sd + i) ∧
      Holds m' 178 (topMin (fun v ↦ decide (a v = n)) (n - i)) ∧
      (∀ v : Fin n, i ≤ (v : ℕ) → Holds m' (Sd + v) (if a v < n then 2 else 0)) ∧
      FrameOn (fun x ↦ x = 178 ∨ (180 ≤ x ∧ x < 187) ∨ (Sd ≤ x ∧ x < Sd + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, h2, h178, done, f⟩
    have hi : i < n := by omega
    let v : Fin n := ⟨i, hi⟩
    have av := ale v
    have rN : Holds m₁ dir74N n := by
      rw [Holds, f.read (i := dir74N) (by omega) (by omega)]
      exact nCell
    have rP : Holds m₁ (Pb + i) (a v) := by
      rw [Holds, f.read (i := Pb + i) (by omega) (by omega)]
      exact pCells v
    unfold ldMarkBody
    mstep subConstCell_spec h1
    mstep subConstCell_spec (by cell_read)
    mstep subConstCell_spec (by cell_read)
    mstep derefWordCell_spec (p := Pb + i) (by vr_val) (by rw [Nat.add_zero]; vr_read rP)
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by vr_read rN)
      (evalWordBinary_lt_ofNat (w := w) (a := a v) (b := n) (by omega) (by omega))
    mstep wordOpCell_spec (op := .add) (by cell_read) (by cell_read) (ldEval_add_bit w _)
    mstep storeWordDeref_spec (p := Sd + i) (by cell_read) (by vr_val)
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by vr_read rN)
      (evalWordBinary_eq_ofNat (w := w) (a := a v) (b := n) (by omega) (by omega))
    refine MemSpec.bind (ldCondCopy_spec (x := i) (y := topMin (fun v ↦ decide (a v = n))
      (n - (i + 1))) (cellUpdate_same _ _ _) (by vr_val) (by vr_read h178) (by omega) (by omega)
      (by omega) (by omega)) ?_
    rintro k₉ m₉ ⟨rfl, hk₉⟩
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, ?_, ?_⟩, by omega⟩
    · rw [topMin_step _ hi]
      vr_read
    · intro u hu
      by_cases huv : (u : ℕ) = i
      · have e : u = v := Fin.ext huv
        subst e
        show Holds _ (Sd + i) _
        simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero,
          decide_eq_true_eq]
      · have old := done u (by omega)
        simp (disch := omega) only [Holds, cellUpdate_other]
        exact old
    · vr_frame
  · refine ⟨le_rfl, cnt, p1, p2, by rw [Nat.sub_self]; exact sd, fun v hv ↦ by omega,
      FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, h0, -, h2, h178, done, f⟩, hk⟩
    rw [Nat.sub_zero] at h178
    rw [Nat.add_zero] at h2
    exact ⟨h178, fun v ↦ done v (Nat.zero_le _), h0, h2, f, by omega⟩

@[expose] public def ldClearBody : Stmt :=
  .seq (storeWordDeref 185 181 0) (.seq (addConstCell 181 181 1) (subConstCell 180 180 1))

public theorem ldClearLoop_spec {w N Cb : ℕ} {m : Mem w}
    (ctl : 256 ≤ Cb) (fit : Cb + N < 2 ^ w) (zCell : Holds m 185 0)
    (cnt : Holds m 180 N) (p1 : Holds m 181 Cb) :
    MemSpec (whileCell 180 ldClearBody) m fun k m' ↦
      (∀ d, d < N → Holds m' (Cb + d) 0) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 182) ∨ (Cb ≤ x ∧ x < Cb + N)) m m' ∧
      k ≤ 30 * N + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 19)
    (fun i m' ↦ i ≤ N ∧ Holds m' 180 i ∧ Holds m' 181 (Cb + (N - i)) ∧
      (∀ d, d < N - i → Holds m' (Cb + d) 0) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 182) ∨ (Cb ≤ x ∧ x < Cb + N)) m m')
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, done, f⟩
    have rZ : Holds m₁ 185 0 := by
      rw [Holds, f.read (i := 185) (by omega) (by omega)]
      exact zCell
    unfold ldClearBody
    mstep storeWordDeref_spec (p := Cb + (N - (i + 1))) rZ h1
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro d hd
      by_cases hdd : d = N - (i + 1)
      · rw [hdd]
        vr_val
      · have old := done d (by omega)
        simp (disch := omega) only [Holds, cellUpdate_other]
        exact old
    · vr_frame
  · exact ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact p1, fun d hd ↦ by omega,
      FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, done, f⟩, hk⟩
    exact ⟨fun d hd ↦ done d (by omega), f, by omega⟩

public theorem cntUpTo_succ_dec {n : ℕ} (q : Fin n → Prop) [DecidablePred q] {j : ℕ}
    (hj : j < n) :
    cntUpTo (fun v ↦ decide (q v)) (j + 1) =
      cntUpTo (fun v ↦ decide (q v)) j + (if q ⟨j, hj⟩ then 1 else 0) := by
  rw [cntUpTo_succ _ hj]
  simp only [decide_eq_true_eq]

@[expose] public def ldCountBody : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (wordOpCell .add 184 182 183)
  (.seq (derefWordCell 184 0 185)
  (.seq (addConstCell 185 185 1)
  (.seq (storeWordDeref 185 184 0)
  (.seq (addConstCell 181 181 1) (subConstCell 180 180 1))))))

public theorem ldCountLoop_spec {w n Db Cb : ℕ} {m : Mem w} {f : Fin n → ℕ}
    (ctl : 256 ≤ Db) (ord : Db + n ≤ Cb) (fit : Cb + n + 1 < 2 ^ w) (fle : ∀ v, f v ≤ n)
    (dCells : ∀ v : Fin n, Holds m (Db + v) (f v))
    (zero : ∀ d, d ≤ n → Holds m (Cb + d) 0)
    (cnt : Holds m 180 n) (p1 : Holds m 181 Db) (cb : Holds m 182 Cb) :
    MemSpec (whileCell 180 ldCountBody) m fun k m' ↦
      (∀ d, d ≤ n → Holds m' (Cb + d) (cntEq f d)) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 182) ∨ (183 ≤ x ∧ x < 186) ∨
        (Cb ≤ x ∧ x < Cb + n + 1)) m m' ∧
      k ≤ 50 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 46)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Db + (n - i)) ∧
      (∀ d, d ≤ n → Holds m' (Cb + d) (cntUpTo (fun v ↦ decide (f v = d)) (n - i))) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 182) ∨ (183 ≤ x ∧ x < 186) ∨
        (Cb ≤ x ∧ x < Cb + n + 1)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, arr, f₁⟩
    have hv : n - (i + 1) < n := by omega
    have fv := fle ⟨n - (i + 1), hv⟩
    have rD : Holds m₁ (Db + (n - (i + 1)) + 0) (f ⟨n - (i + 1), hv⟩) := by
      rw [Nat.add_zero, Holds, f₁.read (i := Db + (n - (i + 1))) (by omega) (by omega)]
      exact dCells ⟨n - (i + 1), hv⟩
    have rC : Holds m₁ 182 Cb := by
      rw [Holds, f₁.read (i := 182) (by omega) (by omega)]
      exact cb
    have old := arr (f ⟨n - (i + 1), hv⟩) fv
    have oldLe := cntUpTo_le (fun v ↦ decide (f v = f ⟨n - (i + 1), hv⟩)) (n - (i + 1))
    unfold ldCountBody
    mstep derefWordCell_spec (p := Db + (n - (i + 1))) h1 rD
    mstep wordOpCell_spec (op := .add) (by vr_read rC) (by cell_read) (ldEval_add w _ _)
    mstep derefWordCell_spec (p := Cb + f ⟨n - (i + 1), hv⟩) (by cell_read)
      (by vr_read old)
    mstep addConstCell_spec (by cell_read)
    mstep storeWordDeref_spec (p := Cb + f ⟨n - (i + 1), hv⟩) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro d hd
      rw [show n - i = n - (i + 1) + 1 by omega, cntUpTo_succ_dec _ hv]
      by_cases hdd : f ⟨n - (i + 1), hv⟩ = d
      · subst hdd
        rw [ite_eq_left (Eq.refl (f ⟨n - (i + 1), hv⟩))]
        vr_val
      · have od := arr d hd
        rw [ite_eq_right hdd]
        simp only [Nat.add_zero]
        simp (disch := omega) only [Holds, cellUpdate_other]
        exact od
    · vr_frame
  · refine ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact p1, fun d hd ↦ ?_,
      FrameOn.refl _ _⟩
    rw [Nat.sub_self, cntUpTo_zero]
    exact zero d hd
  · rintro k m' ⟨⟨-, -, -, arr, f'⟩, hk⟩
    refine ⟨fun d hd ↦ ?_, f', by omega⟩
    have := arr d hd
    rw [Nat.sub_zero, cntUpTo_n] at this
    simpa only [decide_eq_true_eq, cntEq] using this

@[expose] public def ldSearchBody : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (wordOpCell .add 186 187 183)
  (.seq (wordOpCell .mul 184 186 dir74Delta)
  (.seq (wordOpCell .mul 185 188 190)
  (.seq (wordOpCell .le 184 184 185)
  (.seq (wordOpCell .eq 185 189 dir74N)
  (.seq (wordOpCell .and 184 184 185)
  (.seq (iteCell 184 skipStmt (copyWordCell 182 189))
  (.seq (copyWordCell 187 188)
  (.seq (copyWordCell 186 187)
  (.seq (addConstCell 181 181 1)
  (.seq (addConstCell 182 182 1) (subConstCell 180 180 1))))))))))))

public theorem ldSearchLoop_spec {w n Cb Δ D : ℕ} {m : Mem w} {f : Fin n → ℕ}
    (ctl : 256 ≤ Cb) (fit : Cb + n < 2 ^ w) (hΔ : n * Δ < 2 ^ w) (hD : n * D < 2 ^ w)
    (cCells : ∀ d, d < n → Holds m (Cb + d) (cntEq f d))
    (nCell : Holds m dir74N n) (dCell : Holds m dir74Delta Δ) (DCell : Holds m 190 D)
    (cnt : Holds m 180 n) (p1 : Holds m 181 Cb) (t0 : Holds m 182 0)
    (b1 : Holds m 187 0) (b2 : Holds m 188 0) (st : Holds m 189 n) :
    MemSpec (whileCell 180 ldSearchBody) m fun k m' ↦
      Holds m' 189 (firstT n (stopRule f Δ D) n) ∧
      FrameOn (fun x ↦ 180 ≤ x ∧ x < 190) m m' ∧ k ≤ 120 * n + 3 := by
  have hN : dir74N = 193 := rfl
  have hDl : dir74Delta = 196 := rfl
  refine MemSpec.mono (MemSpec.countdown_const (c := 110)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Cb + (n - i)) ∧ Holds m' 182 (n - i) ∧
      Holds m' 187 (cntBelow f (n - i)) ∧ Holds m' 188 (cntBelow f (n - i - 1)) ∧
      Holds m' 189 (firstT n (stopRule f Δ D) (n - i)) ∧
      FrameOn (fun x ↦ 180 ≤ x ∧ x < 190) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, h2, h7, h8, h9, f₁⟩
    have ht : n - (i + 1) < n := by omega
    have rN : Holds m₁ dir74N n := by
      rw [Holds, f₁.read (i := dir74N) (by omega) (by omega)]
      exact nCell
    have rΔ : Holds m₁ dir74Delta Δ := by
      rw [Holds, f₁.read (i := dir74Delta) (by omega) (by omega)]
      exact dCell
    have rD : Holds m₁ 190 D := by
      rw [Holds, f₁.read (i := 190) (by omega) (by omega)]
      exact DCell
    have rc : Holds m₁ (Cb + (n - (i + 1)) + 0) (cntEq f (n - (i + 1))) := by
      rw [Nat.add_zero, Holds, f₁.read (i := Cb + (n - (i + 1))) (by omega) (by omega)]
      exact cCells _ ht
    have bS := cntBelow_succ f (n - (i + 1))
    have bLe := cntBelow_le f (n - (i + 1) + 1)
    have bLe' := cntBelow_le f (n - (i + 1) - 1)
    have m1 := Nat.mul_le_mul_right Δ bLe
    have m2 := Nat.mul_le_mul_right D bLe'
    have fLe := (firstT_spec n (stopRule f Δ D) (n - (i + 1)) (by omega)).2.2
    have ceLe := cntEq_le f (n - (i + 1))
    have cbLe := cntBelow_le f (n - (i + 1))
    unfold ldSearchBody
    mstep derefWordCell_spec (p := Cb + (n - (i + 1))) h1 rc
    mstep wordOpCell_spec (op := .add) (by cell_read) (by cell_read) (ldEval_add w _ _)
    mstep wordOpCell_spec (op := .mul) (by cell_read) (by vr_read rΔ) (ldEval_mul w _ _)
    mstep wordOpCell_spec (op := .mul) (by cell_read) (by vr_read rD) (ldEval_mul w _ _)
    mstep wordOpCell_spec (op := .le) (by cell_read) (by cell_read)
      (evalWordBinary_le_ofNat (w := w)
        (a := (cntBelow f (n - (i + 1)) + cntEq f (n - (i + 1))) * Δ)
        (b := cntBelow f (n - (i + 1) - 1) * D) (by rw [← bS]; omega) (by omega))
    mstep wordOpCell_spec (op := .eq) (by cell_read) (by vr_read rN)
      (evalWordBinary_eq_ofNat (w := w) (a := firstT n (stopRule f Δ D) (n - (i + 1))) (b := n)
        (by omega) (by omega))
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    refine MemSpec.bind (ldCondCopy_spec (x := n - (i + 1))
      (y := firstT n (stopRule f Δ D) (n - (i + 1))) (cellUpdate_same _ _ _) (by vr_read h2)
      (by vr_read h9) (by omega) (by omega) (by omega) (by omega)) ?_
    rintro k₈ m₈ ⟨rfl, hk₈⟩
    mstep copyWordCell_spec (by cell_read)
    mstep copyWordCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    rw [show n - i = n - (i + 1) + 1 by omega]
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [bS]
      vr_read
    · rw [show n - (i + 1) + 1 - 1 = n - (i + 1) by omega]
      vr_read
    · have e : firstT n (stopRule f Δ D) (n - (i + 1) + 1) =
          if (decide ((cntBelow f (n - (i + 1)) + cntEq f (n - (i + 1))) * Δ ≤
              cntBelow f (n - (i + 1) - 1) * D) &&
            decide (firstT n (stopRule f Δ D) (n - (i + 1)) = n)) = true
          then n - (i + 1) else firstT n (stopRule f Δ D) (n - (i + 1)) := by
        simp only [firstT, stopRule, ← bS]; rfl
      rw [e]
      vr_read
    · vr_frame
  · refine ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact p1,
      by rw [Nat.sub_self]; exact t0, by rw [Nat.sub_self, cntBelow_zero]; exact b1,
      by rw [Nat.sub_self, Nat.zero_sub, cntBelow_zero]; exact b2,
      by rw [Nat.sub_self]; exact st, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, -, -, h9, f'⟩, hk⟩
    rw [Nat.sub_zero] at h9
    exact ⟨h9, f', by omega⟩

@[expose] public def ldAssignBody : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (wordOpCell .lt 184 183 189)
  (.seq (iteCell 184 skipStmt (storeWordDeref 177 182 0))
  (.seq (subCells 176 176 184)
  (.seq (wordOpCell .le 185 183 189)
  (.seq (addConstCell 186 183 1)
  (.seq (wordOpCell .le 187 189 186)
  (.seq (wordOpCell .and 185 185 187)
  (.seq (derefWordCell 191 0 186)
  (.seq (wordOpCell .or 186 186 185)
  (.seq (storeWordDeref 186 191 0)
  (.seq (addConstCell 181 181 1)
  (.seq (addConstCell 182 182 1)
  (.seq (addConstCell 191 191 1) (subConstCell 180 180 1))))))))))))))

public theorem ldAssignLoop_spec {w n Db Pb Bb r st L : ℕ} {m : Mem w} {f : Fin n → ℕ}
    {a : Fin n → ℕ} {b : Fin n → Bool}
    (ctl : 256 ≤ Db) (o1 : Db + n ≤ Pb) (o2 : Pb + n ≤ Bb) (fit : Bb + n < 2 ^ w)
    (fle : ∀ v, f v ≤ n) (stle : st ≤ n) (alt : ∀ v, a v < 2 ^ w)
    (hL : cntUpTo (fun v ↦ decide (f v < st)) n ≤ L)
    (dCells : ∀ v : Fin n, Holds m (Db + v) (f v))
    (pCells : ∀ v : Fin n, Holds m (Pb + v) (a v))
    (bCells : ∀ v : Fin n, m (BitVec.ofNat w (Bb + v)) = some (.word (bitWord w (b v))))
    (rCell : Holds m 177 r) (sCell : Holds m 189 st) (lCell : Holds m 176 L)
    (cnt : Holds m 180 n) (p1 : Holds m 181 Db) (p2 : Holds m 182 Pb) (p3 : Holds m 191 Bb) :
    MemSpec (whileCell 180 ldAssignBody) m fun k m' ↦
      (∀ v : Fin n, Holds m' (Pb + v) (if f v < st then r else a v)) ∧
      (∀ v : Fin n, m' (BitVec.ofNat w (Bb + v)) = some (.word (bitWord w
        (b v || (decide (f v ≤ st) && decide (st ≤ f v + 1)))))) ∧
      Holds m' 176 (L - cntUpTo (fun v ↦ decide (f v < st)) n) ∧
      FrameOn (fun x ↦ x = 176 ∨ (180 ≤ x ∧ x < 189) ∨ x = 191 ∨ (Pb ≤ x ∧ x < Pb + n) ∨
        (Bb ≤ x ∧ x < Bb + n)) m m' ∧
      k ≤ 130 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 120)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Db + (n - i)) ∧
      Holds m' 182 (Pb + (n - i)) ∧ Holds m' 191 (Bb + (n - i)) ∧
      Holds m' 176 (L - cntUpTo (fun v ↦ decide (f v < st)) (n - i)) ∧
      (∀ v : Fin n, Holds m' (Pb + v)
        (if (v : ℕ) < n - i then (if f v < st then r else a v) else a v)) ∧
      (∀ v : Fin n, m' (BitVec.ofNat w (Bb + v)) = some (.word (bitWord w
        (if (v : ℕ) < n - i then (b v || (decide (f v ≤ st) && decide (st ≤ f v + 1)))
          else b v)))) ∧
      FrameOn (fun x ↦ x = 176 ∨ (180 ≤ x ∧ x < 189) ∨ x = 191 ∨ (Pb ≤ x ∧ x < Pb + n) ∨
        (Bb ≤ x ∧ x < Bb + n)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, h1, h2, h3, h6, pArr, bArr, f₁⟩
    have hj : n - (i + 1) < n := by omega
    have fv := fle ⟨n - (i + 1), hj⟩
    have av := alt ⟨n - (i + 1), hj⟩
    have rD : Holds m₁ (Db + (n - (i + 1)) + 0) (f ⟨n - (i + 1), hj⟩) := by
      rw [Nat.add_zero, Holds, f₁.read (i := Db + (n - (i + 1))) (by omega) (by omega)]
      exact dCells ⟨n - (i + 1), hj⟩
    have rS : Holds m₁ 189 st := by
      rw [Holds, f₁.read (i := 189) (by omega) (by omega)]
      exact sCell
    have rR : Holds m₁ 177 r := by
      rw [Holds, f₁.read (i := 177) (by omega) (by omega)]
      exact rCell
    have oldP : Holds m₁ (Pb + (n - (i + 1))) (a ⟨n - (i + 1), hj⟩) := by
      have := pArr ⟨n - (i + 1), hj⟩
      rw [ite_eq_right (lt_irrefl _)] at this
      exact this
    have oldB : m₁ (BitVec.ofNat w (Bb + (n - (i + 1)) + 0)) =
        some (.word (bitWord w (b ⟨n - (i + 1), hj⟩))) := by
      have := bArr ⟨n - (i + 1), hj⟩
      rw [ite_eq_right (lt_irrefl _)] at this
      rw [Nat.add_zero]
      exact this
    have cS := cntUpTo_succ_dec (fun v ↦ f v < st) hj
    have cLe : cntUpTo (fun v ↦ decide (f v < st)) (n - (i + 1) + 1) ≤ L :=
      (cntUpTo_mono _ (by omega)).trans hL
    have xLe : (if f ⟨n - (i + 1), hj⟩ < st then 1 else 0) ≤
        L - cntUpTo (fun v ↦ decide (f v < st)) (n - (i + 1)) := by
      rw [cS] at cLe
      omega
    unfold ldAssignBody
    mstep derefWordCell_spec (p := Db + (n - (i + 1))) h1 rD
    mstep wordOpCell_spec (op := .lt) (by cell_read) (by vr_read rS)
      (evalWordBinary_lt_ofNat (w := w) (a := f ⟨n - (i + 1), hj⟩) (b := st) (by omega)
        (by omega))
    refine MemSpec.bind (ldCondStore_spec (x := r) (y := a ⟨n - (i + 1), hj⟩)
      (p := Pb + (n - (i + 1))) (cellUpdate_same _ _ _) (by vr_read rR) (by vr_read h2)
      (by vr_read oldP) (by omega) (by omega) (by omega) (by omega)) ?_
    rintro k₃ m₃ ⟨rfl, hk₃⟩
    have x184 : Holds (cellUpdate (cellUpdate (cellUpdate m₁ 183
        (.word (BitVec.ofNat w (f ⟨n - (i + 1), hj⟩)))) 184
        (.word (bitWord w (decide (f ⟨n - (i + 1), hj⟩ < st))))) (Pb + (n - (i + 1)))
        (.word (BitVec.ofNat w (if decide (f ⟨n - (i + 1), hj⟩ < st) = true then r
          else a ⟨n - (i + 1), hj⟩)))) 184 (if f ⟨n - (i + 1), hj⟩ < st then 1 else 0) := by
      have := ldBit_holds (a := 184) (b := decide (f ⟨n - (i + 1), hj⟩ < st))
        (m := cellUpdate (cellUpdate (cellUpdate m₁ 183
        (.word (BitVec.ofNat w (f ⟨n - (i + 1), hj⟩)))) 184
        (.word (bitWord w (decide (f ⟨n - (i + 1), hj⟩ < st))))) (Pb + (n - (i + 1)))
        (.word (BitVec.ofNat w (if decide (f ⟨n - (i + 1), hj⟩ < st) = true then r
          else a ⟨n - (i + 1), hj⟩)))) (by cell_read)
      simpa only [decide_eq_true_eq, cntEq] using this
    mstep subCells_spec (by vr_read h6) x184 (by omega) (by omega) (by omega)
      (by split_ifs <;> omega) xLe
    mstep wordOpCell_spec (op := .le) (by cell_read) (by vr_read rS)
      (evalWordBinary_le_ofNat (w := w) (a := f ⟨n - (i + 1), hj⟩) (b := st) (by omega)
        (by omega))
    mstep addConstCell_spec (by cell_read)
    mstep wordOpCell_spec (op := .le) (by vr_read rS) (by cell_read)
      (evalWordBinary_le_ofNat (w := w) (a := st) (b := f ⟨n - (i + 1), hj⟩ + 1) (by omega)
        (by omega))
    mstep wordOpCell_spec (op := .and) (by cell_read) (by cell_read)
      (evalWordBinary_and_bitWord w _ _)
    mstep derefWordCell_spec (p := Bb + (n - (i + 1))) (by vr_read h3) (by vr_read oldB)
    mstep wordOpCell_spec (op := .or) (by cell_read) (by cell_read)
      (evalWordBinary_or_bitWord w _ _)
    mstep storeWordDeref_spec (p := Bb + (n - (i + 1))) (by cell_read) (by vr_read h3)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    rw [show n - i = n - (i + 1) + 1 by omega]
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, by vr_val, ?_, ?_, ?_, ?_⟩,
      by omega⟩
    · have e176 : L - cntUpTo (fun v ↦ decide (f v < st)) (n - (i + 1) + 1) =
          L - cntUpTo (fun v ↦ decide (f v < st)) (n - (i + 1)) -
            (if f ⟨n - (i + 1), hj⟩ < st then 1 else 0) := by
        rw [cS]
        omega
      rw [e176]
      vr_read
    · intro u
      by_cases huv : (u : ℕ) = n - (i + 1)
      · have e : u = ⟨n - (i + 1), hj⟩ := Fin.ext huv
        subst e
        rw [ite_eq_left (show n - (i + 1) < n - (i + 1) + 1 by omega)]
        show Holds _ (Pb + (n - (i + 1))) _
        simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, decide_eq_true_eq]
      · have old := pArr u
        simp (disch := omega) only [Holds, cellUpdate_other]
        by_cases hlt : (u : ℕ) < n - (i + 1)
        · rw [ite_eq_left hlt] at old
          rw [ite_eq_left (show (u : ℕ) < n - (i + 1) + 1 by omega)]
          exact old
        · rw [ite_eq_right hlt] at old
          rw [ite_eq_right (show ¬ (u : ℕ) < n - (i + 1) + 1 by omega)]
          exact old
    · intro u
      by_cases huv : (u : ℕ) = n - (i + 1)
      · have e : u = ⟨n - (i + 1), hj⟩ := Fin.ext huv
        subst e
        rw [ite_eq_left (show n - (i + 1) < n - (i + 1) + 1 by omega)]
        show cellUpdate _ _ _ (BitVec.ofNat w (Bb + (n - (i + 1)))) = _
        simp (disch := omega) only [cellUpdate_other, cellUpdate_same, Nat.add_zero]
      · have old := bArr u
        simp (disch := omega) only [cellUpdate_other]
        by_cases hlt : (u : ℕ) < n - (i + 1)
        · rw [ite_eq_left hlt] at old
          rw [ite_eq_left (show (u : ℕ) < n - (i + 1) + 1 by omega)]
          exact old
        · rw [ite_eq_right hlt] at old
          rw [ite_eq_right (show ¬ (u : ℕ) < n - (i + 1) + 1 by omega)]
          exact old
    · vr_frame
  · refine ⟨le_rfl, cnt, by rw [Nat.sub_self, Nat.add_zero]; exact p1,
      by rw [Nat.sub_self, Nat.add_zero]; exact p2, by rw [Nat.sub_self, Nat.add_zero]; exact p3,
      by rw [Nat.sub_self, cntUpTo_zero, Nat.sub_zero]; exact lCell, fun v ↦ ?_, fun v ↦ ?_,
      FrameOn.refl _ _⟩
    · rw [Nat.sub_self, ite_eq_right (Nat.not_lt_zero _)]
      exact pCells v
    · rw [Nat.sub_self, ite_eq_right (Nat.not_lt_zero _)]
      exact bCells v
  · rintro k m' ⟨⟨-, -, -, -, -, h6, pArr, bArr, f'⟩, hk⟩
    rw [Nat.sub_zero] at h6
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, h6, f', by omega⟩
    · have := pArr v
      rw [Nat.sub_zero, ite_eq_left v.isLt] at this
      exact this
    · have := bArr v
      rw [Nat.sub_zero, ite_eq_left v.isLt] at this
      exact this

end Loops

section Phases

public theorem ld_layout (n : ℕ) :
    segBase n 27 = 27 * seg n ∧ 28 * seg n ≤ 2 ^ wordWidth 96 n ∧
    regionBase n .bfsWork = 4 * seg n ∧ n * (25 * n + 24) + 4 * n + 400 ≤ seg n ∧
    n < 2 ^ Nat.clog 2 (n + 2) := by
  have q := quadratic_le_seg n
  have fit := segments_fit n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  refine ⟨rfl, by omega, bB, by nlinarith, ?_⟩
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (n + 2)
  omega

@[expose] public def ldPre : Stmt :=
  .seq (copyWordCell dir74N 180)
  (.seq (bumpCell 181 179 dir74N 1)
  (.seq (addConstCell 182 (dir74Base .bfsWork) 16)
  (.seq (bumpCell 182 182 dir74N 1)
  (.seq (copyWordCell dir74N 178)
  (.seq (whileCell 180 ldMarkBody)
  (.seq (addConstCell 183 180 1)
  (.seq (wordOpCell .add 184 182 178)
  (.seq (storeWordDeref 183 184 0)
        (storeWordDeref dir74N (dir74Base .bfsWork) 0)))))))))

public theorem ldPre_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} {a : Fin n → ℕ}
    {S : Finset (Fin n)} (hS : S.Nonempty) (dir : Dir74 m n Δ)
    (rCell : Holds m 179 (segBase n 27))
    (pCells : ∀ v : Fin n, Holds m (segBase n 27 + v) (a v)) (ale : ∀ v, a v ≤ n)
    (aS : ∀ v, a v = n ↔ v ∈ S) :
    MemSpec ldPre m fun k m' ↦
      (∀ v : Fin n, Holds m' (bfsSeed74 n + v) (carveMask S (S.min' hS) v)) ∧
      Holds m' (bfsDepth74 n) n ∧
      FrameOn (fun x ↦ x = 178 ∨ (180 ≤ x ∧ x < 187) ∨
        (regionBase n .bfsWork ≤ x ∧ x < regionBase n .bfsWork + 16 + n)) m m' ∧
      k ≤ 80 * n + 100 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  unfold ldPre
  mstep copyWordCell_spec (by vr_read dN)
  mstep bumpCell_spec (by vr_read rCell) (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  mstep copyWordCell_spec (by vr_read dN)
  refine MemSpec.bind (ldMarkLoop_spec (Pb := segBase n 27) (Sd := regionBase n .bfsWork + 16)
    (a := a) (by omega) (by omega) (by omega) ale (by vr_read dN)
    (fun v ↦ by vr_read (pCells v)) (by vr_val) (by vr_val) (by vr_val) (by vr_val)) ?_
  rintro k₆ m₆ ⟨h178, marks, h180, h182, f₆, c₆⟩
  have e : (fun v ↦ decide (a v = n)) = (fun v ↦ decide (v ∈ S)) :=
    funext fun v ↦ by simp only [aS v]
  rw [e, topMin_eq_min' hS] at h178
  have nr : Holds m₆ dir74N n := by
    rw [Holds, f₆.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have wr : Holds m₆ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    rw [Holds, f₆.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW
  have sl := (S.min' hS).isLt
  mstep addConstCell_spec h180
  mstep wordOpCell_spec (op := .add) (by vr_read h182) (by vr_read h178) (ldEval_add _ _ _)
  mstep storeWordDeref_spec (p := regionBase n .bfsWork + 16 + (S.min' hS : ℕ)) (by cell_read)
    (by cell_read)
  mlast storeWordDeref_spec (p := regionBase n .bfsWork) (by vr_read nr) (by vr_read wr)
  have fA : FrameOn (fun x ↦ x = 178 ∨ (180 ≤ x ∧ x < 187) ∨
      (regionBase n .bfsWork ≤ x ∧ x < regionBase n .bfsWork + 16 + n)) m m₆ :=
    FrameOn.trans (by vr_frame) (f₆.mono fun x h ↦ by omega)
  refine ⟨fun v ↦ ?_, ?_, by vr_frame, by omega⟩
  · unfold bfsSeed74 carveMask remMask
    have av := ale v
    by_cases hv : v = S.min' hS
    · subst hv
      rw [ite_eq_left (rfl : S.min' hS = S.min' hS)]
      simp (disch := omega) only [Holds, cellUpdate_other, cellUpdate_same, Nat.add_zero]
    · have hv' : (v : ℕ) ≠ (S.min' hS : ℕ) := fun h ↦ hv (Fin.ext h)
      rw [ite_eq_right hv]
      have mk := marks v
      simp (disch := omega) only [Holds, cellUpdate_other]
      by_cases hmem : v ∈ S
      · have := (aS v).2 hmem
        rw [ite_eq_left hmem]
        rw [ite_eq_right (by omega)] at mk
        exact mk
      · have : a v ≠ n := fun h ↦ hmem ((aS v).1 h)
        rw [ite_eq_right hmem]
        rw [ite_eq_left (by omega)] at mk
        exact mk
  · unfold bfsDepth74
    simp (disch := omega) only [Holds, cellUpdate_same, Nat.add_zero]

public theorem ldHolds_of_frame {w a v : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a v) (fa : a < 2 ^ w) (na : ¬ W a) : Holds m' a v := by
  rw [Holds, f.read fa na]
  exact h

@[expose] public def ldClearSetup : Stmt :=
  .seq (subCells 185 dir74N dir74N)
  (.seq (addConstCell 180 dir74N 1)
  (.seq (bumpCell 181 179 dir74N 2) (addConstCell 181 181 2)))

public theorem ldClearSetup_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} (dir : Dir74 m n Δ)
    (rCell : Holds m 179 (segBase n 27)) :
    MemSpec ldClearSetup m fun k m' ↦
      Holds m' 185 0 ∧ Holds m' 180 (n + 1) ∧ Holds m' 181 (segBase n 27 + 2 * (n + 1)) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 182) ∨ x = 185) m m' ∧ k ≤ 30 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hN : dir74N = 193 := rfl
  obtain ⟨dN, -⟩ := id dir
  unfold ldClearSetup
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep addConstCell_spec (by vr_read dN)
  mstep bumpCell_spec (by vr_read rCell) (by vr_read dN)
  mlast addConstCell_spec (by vr_read)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def ldCountSetup : Stmt :=
  .seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1)
  (.seq (bumpCell 182 179 dir74N 2) (addConstCell 182 182 2))))

public theorem ldCountSetup_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} (dir : Dir74 m n Δ)
    (rCell : Holds m 179 (segBase n 27)) :
    MemSpec ldCountSetup m fun k m' ↦
      Holds m' 180 n ∧ Holds m' 181 (bfsDist74 n) ∧ Holds m' 182 (segBase n 27 + 2 * (n + 1)) ∧
      FrameOn (fun x ↦ 180 ≤ x ∧ x < 183) m m' ∧ k ≤ 40 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  unfold ldCountSetup bfsDist74
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  mstep bumpCell_spec (by vr_read rCell) (by vr_read dN)
  mlast addConstCell_spec (by vr_read)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def ldCount : Stmt :=
  .seq ldClearSetup (.seq (whileCell 180 ldClearBody)
    (.seq ldCountSetup (whileCell 180 ldCountBody)))

public theorem ldCount_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} {f : Fin n → ℕ}
    (dir : Dir74 m n Δ) (rCell : Holds m 179 (segBase n 27)) (fle : ∀ v, f v ≤ n)
    (dCells : ∀ v : Fin n, Holds m (bfsDist74 n + v) (f v)) :
    MemSpec ldCount m fun k m' ↦
      (∀ d, d ≤ n → Holds m' (segBase n 27 + 2 * (n + 1) + d) (cntEq f d)) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 186) ∨
        (segBase n 27 + 2 * (n + 1) ≤ x ∧ x < segBase n 27 + 3 * (n + 1))) m m' ∧
      k ≤ 90 * n + 150 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hDb : bfsDist74 n = regionBase n .bfsWork + 16 + (n + 1) := rfl
  unfold ldCount
  refine MemSpec.bind (ldClearSetup_spec dir rCell) ?_
  rintro k₁ m₁ ⟨z1, c1, p1, f₁, ck₁⟩
  refine MemSpec.bind (ldClearLoop_spec (N := n + 1) (Cb := segBase n 27 + 2 * (n + 1))
    (by omega) (by omega) z1 c1 p1) ?_
  rintro k₂ m₂ ⟨zero, f₂, ck₂⟩
  have f12 : FrameOn (fun x ↦ (180 ≤ x ∧ x < 186) ∨
      (segBase n 27 + 2 * (n + 1) ≤ x ∧ x < segBase n 27 + 3 * (n + 1))) m m₂ :=
    (f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega)
  have dir₂ : Dir74 m₂ n Δ := dir.of_same (f12.same fun x h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  refine MemSpec.bind (ldCountSetup_spec dir₂ (ldHolds_of_frame f12 rCell (by omega) (by omega)))
    ?_
  rintro k₃ m₃ ⟨c3, d3, p3, f₃, ck₃⟩
  refine MemSpec.mono (ldCountLoop_spec (Db := bfsDist74 n)
    (Cb := segBase n 27 + 2 * (n + 1)) (f := f) (by omega) (by omega) (by omega) fle
    (fun v ↦ ldHolds_of_frame f₃ (ldHolds_of_frame f12 (dCells v) (by omega) (by omega))
      (by omega) (by omega))
    (fun d hd ↦ ldHolds_of_frame f₃ (zero d (by omega)) (by omega) (by omega)) c3 d3 p3) ?_
  rintro k m' ⟨cnts, f', c'⟩
  exact ⟨cnts, f12.trans ((f₃.mono fun x h ↦ by omega).trans (f'.mono fun x h ↦ by omega)),
    by omega⟩

@[expose] public def ldSearch : Stmt :=
  .seq (copyWordCell dir74N 180)
  (.seq (bumpCell 181 179 dir74N 2)
  (.seq (addConstCell 181 181 2)
  (.seq (subCells 182 dir74N dir74N)
  (.seq (subCells 187 dir74N dir74N)
  (.seq (subCells 188 dir74N dir74N)
  (.seq (copyWordCell dir74N 189) (whileCell 180 ldSearchBody)))))))

public theorem ldSearch_spec {n Δ D : ℕ} {m : Mem (wordWidth 96 n)} {f : Fin n → ℕ}
    (dir : Dir74 m n Δ) (rCell : Holds m 179 (segBase n 27)) (DCell : Holds m 190 D)
    (hΔ : n * Δ < 2 ^ wordWidth 96 n) (hD : n * D < 2 ^ wordWidth 96 n)
    (cCells : ∀ d, d ≤ n → Holds m (segBase n 27 + 2 * (n + 1) + d) (cntEq f d)) :
    MemSpec ldSearch m fun k m' ↦
      Holds m' 189 (firstT n (stopRule f Δ D) n) ∧
      FrameOn (fun x ↦ 180 ≤ x ∧ x < 190) m m' ∧ k ≤ 120 * n + 60 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hN : dir74N = 193 := rfl
  have hDl : dir74Delta = 196 := rfl
  obtain ⟨dN, -, -, dD, -⟩ := id dir
  unfold ldSearch
  mstep copyWordCell_spec (by vr_read dN)
  mstep bumpCell_spec (by vr_read rCell) (by vr_read dN)
  mstep addConstCell_spec (by vr_read)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep copyWordCell_spec (by vr_read dN)
  refine MemSpec.mono (ldSearchLoop_spec (Cb := segBase n 27 + 2 * (n + 1)) (f := f) (Δ := Δ)
    (D := D) (by omega) (by omega) hΔ hD (fun d hd ↦ by vr_read (cCells d (by omega)))
    (by vr_read dN) (by vr_read dD) (by vr_read DCell) (by vr_val) (by vr_val) (by vr_val)
    (by vr_val) (by vr_val) (by vr_val)) ?_
  rintro k m' ⟨h189, f', c'⟩
  exact ⟨h189, FrameOn.trans (by vr_frame) f', by omega⟩

@[expose] public def ldAssignSetup : Stmt :=
  .seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1)
  (.seq (copyWordCell 179 182)
  (.seq (bumpCell 191 179 dir74N 1) (addConstCell 191 191 1)))))

public theorem ldAssignSetup_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} (dir : Dir74 m n Δ)
    (rCell : Holds m 179 (segBase n 27)) :
    MemSpec ldAssignSetup m fun k m' ↦
      Holds m' 180 n ∧ Holds m' 181 (bfsDist74 n) ∧ Holds m' 182 (segBase n 27) ∧
      Holds m' 191 (segBase n 27 + (n + 1)) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 183) ∨ x = 191) m m' ∧ k ≤ 50 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  unfold ldAssignSetup bfsDist74
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  mstep copyWordCell_spec (by vr_read rCell)
  mstep bumpCell_spec (by vr_read rCell) (by vr_read dN)
  mlast addConstCell_spec (by vr_read)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def ldAssign : Stmt :=
  .seq ldAssignSetup (.seq (whileCell 180 ldAssignBody) (addConstCell 177 177 1))

public theorem ldAssign_spec {n Δ r st L : ℕ} {m : Mem (wordWidth 96 n)} {f : Fin n → ℕ}
    {a : Fin n → ℕ} {b : Fin n → Bool}
    (dir : Dir74 m n Δ) (rCell : Holds m 179 (segBase n 27)) (fle : ∀ v, f v ≤ n)
    (stle : st ≤ n) (ale : ∀ v, a v ≤ n)
    (hL : cntUpTo (fun v ↦ decide (f v < st)) n ≤ L)
    (dCells : ∀ v : Fin n, Holds m (bfsDist74 n + v) (f v))
    (pCells : ∀ v : Fin n, Holds m (segBase n 27 + v) (a v))
    (bCells : ∀ v : Fin n, m (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) =
      some (.word (bitWord _ (b v))))
    (iCell : Holds m 177 r) (sCell : Holds m 189 st) (lCell : Holds m 176 L) :
    MemSpec ldAssign m fun k m' ↦
      (∀ v : Fin n, Holds m' (segBase n 27 + v) (if f v < st then r else a v)) ∧
      (∀ v : Fin n, m' (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) = some (.word (bitWord _
        (b v || (decide (f v ≤ st) && decide (st ≤ f v + 1)))))) ∧
      Holds m' 176 (L - cntUpTo (fun v ↦ decide (f v < st)) n) ∧ Holds m' 177 (r + 1) ∧
      FrameOn (fun x ↦ (176 ≤ x ∧ x < 178) ∨ (180 ≤ x ∧ x < 189) ∨ x = 191 ∨
        (segBase n 27 ≤ x ∧ x < segBase n 27 + 2 * (n + 1))) m m' ∧
      k ≤ 130 * n + 60 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hDb : bfsDist74 n = regionBase n .bfsWork + 16 + (n + 1) := rfl
  unfold ldAssign
  refine MemSpec.bind (ldAssignSetup_spec dir rCell) ?_
  rintro k₁ m₁ ⟨c1, p1, p2, p3, f₁, ck₁⟩
  refine MemSpec.bind (ldAssignLoop_spec (Db := bfsDist74 n) (Pb := segBase n 27)
    (Bb := segBase n 27 + (n + 1)) (r := r) (st := st) (L := L) (f := f)
    (a := a) (b := b) (by omega) (by omega) (by omega) (by omega) fle stle
    (fun v ↦ by have := ale v; omega) hL
    (fun v ↦ ldHolds_of_frame f₁ (dCells v) (by omega) (by omega))
    (fun v ↦ ldHolds_of_frame f₁ (pCells v) (by omega) (by omega))
    (fun v ↦ (f₁.read (by omega) (by omega)).trans (bCells v))
    (ldHolds_of_frame f₁ iCell (by omega) (by omega))
    (ldHolds_of_frame f₁ sCell (by omega) (by omega))
    (ldHolds_of_frame f₁ lCell (by omega) (by omega)) c1 p1 p2 p3) ?_
  rintro k₂ m₂ ⟨pNew, bNew, h176, f₂, ck₂⟩
  have r177 : Holds m₂ 177 r :=
    ldHolds_of_frame f₂ (ldHolds_of_frame f₁ iCell (by omega) (by omega)) (by omega) (by omega)
  mlast addConstCell_spec r177
  refine ⟨fun v ↦ by vr_read (pNew v),
    fun v ↦ (cellUpdate_other _ _ (by omega) (by omega) (by omega)).trans (bNew v),
    by vr_read h176, by vr_val, ?_, by omega⟩
  exact FrameOn.update ((f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega))
    (by omega) (by omega)

end Phases

section Main

@[expose] public def LdFrame (n : ℕ) (x : ℕ) : Prop :=
  x < 128 ∨ (176 ≤ x ∧ x < 192) ∨ (256 ≤ x ∧ x < seg n) ∨
    (regionBase n .bfsWork ≤ x ∧ x < regionBase n .bfsWork + seg n) ∨
    (segBase n 27 ≤ x ∧ x < segBase n 27 + 3 * (n + 1))

@[expose] public def LdState {n : ℕ} (ctx : Section74Context n) (m₀ : Mem (wordWidth 96 n))
    (i : ℕ) (m : Mem (wordWidth 96 n)) : Prop :=
  i ≤ canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) ∧
  Holds m 176 (canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i).card ∧
  Holds m 177 i ∧ Holds m 179 (segBase n 27) ∧
  Holds m 190 (ctx.Δ + 24 * Nat.clog 2 (n + 2)) ∧
  (∀ v : Fin n, Holds m (segBase n 27 + v) (lddP ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i v)) ∧
  (∀ v : Fin n, m (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) =
    some (.word (bitWord _ (lddB ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i v)))) ∧
  BfsReady74 ctx.point m ∧ FrameOn (LdFrame n) m₀ m

public theorem ldPreBfs_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)} {a : Fin n → ℕ}
    {S : Finset (Fin n)} (hS : S.Nonempty)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (rCell : Holds m 179 (segBase n 27))
    (pCells : ∀ v : Fin n, Holds m (segBase n 27 + v) (a v)) (ale : ∀ v, a v ≤ n)
    (aS : ∀ v, a v = n ↔ v ∈ S) :
    MemSpec (.seq ldPre bfs) m fun k m' ↦
      (∀ v : Fin n, Holds m' (bfsDist74 n + v) (roundDist ctx.graph S (S.min' hS) v)) ∧
      BfsReady74 ctx.point m' ∧
      FrameOn (fun x ↦ x < 128 ∨ x = 178 ∨ (180 ≤ x ∧ x < 187) ∨ (256 ≤ x ∧ x < seg n) ∨
        (regionBase n .bfsWork ≤ x ∧ x < regionBase n .bfsWork + seg n)) m m' ∧
      k ≤ T n + 80 * n + 100 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  obtain ⟨bI, -, -, -, -⟩ := static74_bases n
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have hDb : bfsDist74 n = regionBase n .bfsWork + 16 + (n + 1) := rfl
  refine MemSpec.bind (ldPre_spec hS dir rCell pCells ale aS) ?_
  rintro k₁ m₁ ⟨marks, depth, f₁, c₁⟩
  have dir₁ : Dir74 m₁ n ctx.Δ := dir.of_same (f₁.same fun x h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₁ := input.of_frame f₁ (by omega) (fun x h1 h2 ↦ by omega)
  have ready₁ := ready.of_same (f₁.same fun x h1 h2 ↦ by omega)
  have bound : ∀ v, carveMask S (S.min' hS) v ≤ 2 := fun v ↦ by
    unfold carveMask remMask
    split_ifs <;> omega
  refine MemSpec.mono (hbfs.spec ctx m₁ (carveMask S (S.min' hS)) n (by omega) bound dir₁ input₁
    ready₁ depth marks) ?_
  rintro k₂ m₂ ⟨dist, stat, sLow, sMid, sHigh, cB⟩
  have fB := FrameOn.of_bfs sLow sMid sHigh
  exact ⟨fun v ↦ dist v, ready₁.of_same stat,
    (f₁.mono fun x h ↦ by omega).trans (fB.mono fun x h ↦ by omega), by omega⟩

public theorem ldPost_spec {n Δ D r st L : ℕ} {m : Mem (wordWidth 96 n)} {f : Fin n → ℕ}
    {a : Fin n → ℕ} {b : Fin n → Bool}
    (dir : Dir74 m n Δ) (rCell : Holds m 179 (segBase n 27)) (DCell : Holds m 190 D)
    (hΔ : n * Δ < 2 ^ wordWidth 96 n) (hD : n * D < 2 ^ wordWidth 96 n)
    (fle : ∀ v, f v ≤ n) (hst : firstT n (stopRule f Δ D) n = st) (stle : st ≤ n)
    (ale : ∀ v, a v ≤ n) (hL : cntUpTo (fun v ↦ decide (f v < st)) n ≤ L)
    (dCells : ∀ v : Fin n, Holds m (bfsDist74 n + v) (f v))
    (pCells : ∀ v : Fin n, Holds m (segBase n 27 + v) (a v))
    (bCells : ∀ v : Fin n, m (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) =
      some (.word (bitWord _ (b v))))
    (iCell : Holds m 177 r) (lCell : Holds m 176 L) :
    MemSpec (.seq ldCount (.seq ldSearch ldAssign)) m fun k m' ↦
      (∀ v : Fin n, Holds m' (segBase n 27 + v) (if f v < st then r else a v)) ∧
      (∀ v : Fin n, m' (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) = some (.word (bitWord _
        (b v || (decide (f v ≤ st) && decide (st ≤ f v + 1)))))) ∧
      Holds m' 176 (L - cntUpTo (fun v ↦ decide (f v < st)) n) ∧ Holds m' 177 (r + 1) ∧
      FrameOn (fun x ↦ (176 ≤ x ∧ x < 178) ∨ (180 ≤ x ∧ x < 190) ∨ x = 191 ∨
        (segBase n 27 ≤ x ∧ x < segBase n 27 + 3 * (n + 1))) m m' ∧
      k ≤ 340 * n + 300 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hDb : bfsDist74 n = regionBase n .bfsWork + 16 + (n + 1) := rfl
  refine MemSpec.bind (ldCount_spec dir rCell fle dCells) ?_
  rintro k₁ m₁ ⟨cnts, f₁, c₁⟩
  have dir₁ : Dir74 m₁ n Δ := dir.of_same (f₁.same fun x h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  refine MemSpec.bind (ldSearch_spec dir₁ (ldHolds_of_frame f₁ rCell (by omega) (by omega))
    (ldHolds_of_frame f₁ DCell (by omega) (by omega)) hΔ hD cnts) ?_
  rintro k₂ m₂ ⟨h189, f₂, c₂⟩
  rw [hst] at h189
  have f12 : FrameOn (fun x ↦ (180 ≤ x ∧ x < 190) ∨
      (segBase n 27 + 2 * (n + 1) ≤ x ∧ x < segBase n 27 + 3 * (n + 1))) m m₂ :=
    (f₁.mono fun x h ↦ by omega).trans (f₂.mono fun x h ↦ by omega)
  have dir₂ : Dir74 m₂ n Δ := dir.of_same (f12.same fun x h1 h2 ↦ by
    simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  refine MemSpec.mono (ldAssign_spec dir₂ (ldHolds_of_frame f12 rCell (by omega) (by omega)) fle
    stle ale hL (fun v ↦ ldHolds_of_frame f12 (dCells v) (by omega) (by omega))
    (fun v ↦ ldHolds_of_frame f12 (pCells v) (by omega) (by omega))
    (fun v ↦ (f12.read (by omega) (by omega)).trans (bCells v))
    (ldHolds_of_frame f12 iCell (by omega) (by omega)) h189
    (ldHolds_of_frame f12 lCell (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨pN, bN, l, i, f₃, c₃⟩
  exact ⟨pN, bN, l, i, (f12.mono fun x h ↦ by omega).trans (f₃.mono fun x h ↦ by omega),
    by omega⟩

@[expose] public def ldRoundBody (bfs : Stmt) : Stmt :=
  .seq (.seq ldPre bfs) (.seq ldCount (.seq ldSearch ldAssign))

public theorem ldRound_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {m₀ m₁ : Mem (wordWidth 96 n)} {i : ℕ}
    (dir : Dir74 m₀ n ctx.Δ) (input : InputAt m₀ (regionBase n .input) ctx.point)
    (hΔ : 24 * Nat.clog 2 (n + 2) ≤ ctx.Δ) (hΔn : ctx.Δ ≤ n)
    (inv : LdState ctx m₀ i m₁) (hi : i < canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) :
    MemSpec (ldRoundBody bfs) m₁ fun k m' ↦
      LdState ctx m₀ (i + 1) m' ∧ k ≤ T n + 600 * (n + 1) := by
  obtain ⟨-, h176, h177, h179, h190, pArr, bArr, ready₁, f₁⟩ := inv
  obtain ⟨hR, h28, bB, big, hn⟩ := ld_layout n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨bI, -, -, -, -⟩ := static74_bases n
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have hl := clog_two_le_succ n
  have pf := bfs74_private_fits n
  have sc := bp74Static_le_cells n
  have hS := canonRem_nonempty ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) hi
  have hs := (canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i).min'_mem hS
  have dir₁ : Dir74 m₁ n ctx.Δ := dir.of_same (f₁.same fun x h1 h2 ↦ by
    simp only [LdFrame, low74Dir, cstackBase] at h1 h2 ⊢; omega) (by unfold cstackBase; omega)
  have input₁ := input.of_frame f₁ (by omega) (fun x h1 h2 ↦ by simp only [LdFrame]; omega)
  unfold ldRoundBody
  refine MemSpec.bind (ldPreBfs_spec hbfs hS dir₁ input₁ ready₁ h179 pArr
    (lddP_le _ _ _ hi.le) (fun v ↦ lddP_eq_n_iff _ _ _ hi.le v)) ?_
  rintro k₂ m₂ ⟨dist, ready₂, f₂, c₂⟩
  have stEq := round_stop_eq (G := ctx.graph) hs hΔ hn hΔn
  have stLt := round_stop_lt (G := ctx.graph)
    (S := canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i)
    (s := (canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i).min' hS) hΔ hn hΔn
  have card := round_card (G := ctx.graph) hS hΔ hn hΔn
  have f12 : FrameOn (LdFrame n) m₀ m₂ :=
    f₁.trans (f₂.mono fun x h ↦ by simp only [LdFrame]; omega)
  have dir₂ : Dir74 m₂ n ctx.Δ := dir.of_same (f12.same fun x h1 h2 ↦ by
    simp only [LdFrame, low74Dir, cstackBase] at h1 h2 ⊢; omega) (by unfold cstackBase; omega)
  have m1 : n * ctx.Δ ≤ n * (25 * n + 24) := Nat.mul_le_mul_left _ (by omega)
  have m2 : n * (ctx.Δ + 24 * Nat.clog 2 (n + 2)) ≤ n * (25 * n + 24) :=
    Nat.mul_le_mul_left _ (by omega)
  refine MemSpec.mono (ldPost_spec (r := i) dir₂ (ldHolds_of_frame f₂ h179 (by omega) (by omega))
    (ldHolds_of_frame f₂ h190 (by omega) (by omega)) (by omega) (by omega)
    (fun v ↦ roundDist_le _ _ _ v) stEq stLt.le (lddP_le _ _ _ hi.le) card.1 dist
    (fun v ↦ ldHolds_of_frame f₂ (pArr v) (by omega) (by omega))
    (fun v ↦ (f₂.read (by omega) (by omega)).trans (bArr v))
    (ldHolds_of_frame f₂ h177 (by omega) (by omega))
    (ldHolds_of_frame f₂ h176 (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨pN, bN, l, i', f₃, c₃⟩
  refine ⟨⟨by omega, ?_, i', ?_, ?_, fun v ↦ ?_, fun v ↦ ?_, ?_, ?_⟩, by omega⟩
  · rw [canonRem_succ, card.2]
    exact l
  · exact ldHolds_of_frame f₃ (ldHolds_of_frame f₂ h179 (by omega) (by omega)) (by omega) (by omega)
  · exact ldHolds_of_frame f₃ (ldHolds_of_frame f₂ h190 (by omega) (by omega)) (by omega) (by omega)
  · rw [lddP_succ_eq hi hΔ hn hΔn v]
    exact pN v
  · have e : lddB ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) (i + 1) v =
        (lddB ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i v ||
          decide (v ∈ canonBd ctx.graph ctx.Δ (Nat.clog 2 (n + 2))
            (canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) i))) := rfl
    rw [e, ← round_bd_iff hS hΔ hn hΔn v]
    exact bN v
  · exact ready₂.of_same (f₃.same fun x h1 h2 ↦ by omega)
  · exact f12.trans (f₃.mono fun x h ↦ by simp only [LdFrame]; omega)

public theorem ld_cost_mono (K T n : ℕ) :
    K * (T + 600 * (n + 1) + 4) ≤ K * (T + 604 * (n + 1)) :=
  Nat.mul_le_mul_left _ (by omega)

@[expose] public def ldInit : Stmt :=
  .seq (subCells 183 dir74N dir74N)
  (.seq (bumpCell 179 183 dir74Seg 27)
  (.seq (bumpCell 190 dir74Delta dir74Clog 24)
  (.seq (copyWordCell dir74N 176)
  (.seq (subCells 177 dir74N dir74N)
  (.seq (copyWordCell dir74N 180)
  (.seq (copyWordCell 179 181)
  (.seq (bumpCell 182 179 dir74N 1)
  (.seq (addConstCell 182 182 1) (whileCell 180 ldInitBody)))))))))

public theorem ldInit_spec {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (ready : BfsReady74 ctx.point m) :
    MemSpec ldInit m fun k m' ↦ LdState ctx m 0 m' ∧ k ≤ 40 * n + 120 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have fits := static74_fits n
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have pf := bfs74_private_fits n
  have sc := bp74Static_le_cells n
  have hN : dir74N = 193 := rfl
  have hC : dir74Clog = 194 := rfl
  have hSg : dir74Seg = 195 := rfl
  have hDl : dir74Delta = 196 := rfl
  obtain ⟨dN, dC, dS, dD, -⟩ := id dir
  unfold ldInit
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep bumpCell_spec (by vr_read) (by vr_read dS)
  mstep bumpCell_spec (by vr_read dD) (by vr_read dC)
  mstep copyWordCell_spec (by vr_read dN)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep copyWordCell_spec (by vr_read dN)
  mstep copyWordCell_spec (by vr_read)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  mstep addConstCell_spec (by vr_read)
  refine MemSpec.mono (ldInitLoop_spec (n := n) (Pb := segBase n 27) (Bb := segBase n 27 + (n + 1))
    (by omega) (by omega) (by omega) (by vr_read dN) (by vr_val) (by vr_val) (by vr_val)
    (by vr_val)) ?_
  rintro k m' ⟨pA, bA, f', c'⟩
  have card0 : (canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) 0).card = n := by
    simp [canonRem]
  have fr : FrameOn (fun x ↦ (176 ≤ x ∧ x < 192) ∨
      (segBase n 27 ≤ x ∧ x < segBase n 27 + 3 * (n + 1))) m m' :=
    FrameOn.trans (by vr_frame) (f'.mono fun x h ↦ by omega)
  refine ⟨⟨Nat.zero_le _, ?_, ?_, ?_, ?_, fun v ↦ pA v, fun v ↦ ?_, ?_, ?_⟩, by omega⟩
  · rw [card0]
    exact ldHolds_of_frame f' (by vr_val) (by omega) (by omega)
  · exact ldHolds_of_frame f' (by vr_val) (by omega) (by omega)
  · exact ldHolds_of_frame f' (by vr_val) (by omega) (by omega)
  · exact ldHolds_of_frame f' (by vr_val) (by omega) (by omega)
  · rw [bitWord_eq_ofNat_ite]
    exact bA v
  · exact ready.of_same (fr.same fun x h1 h2 ↦ by omega)
  · exact fr.mono fun x h ↦ by unfold LdFrame; omega

@[expose] public def ldd74Carve (bfs : Stmt) : Stmt :=
  .seq ldInit (whileCell 176 (ldRoundBody bfs))

public theorem ldd74Carve_spec {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m)
    (hΔ : 24 * Nat.clog 2 (n + 2) ≤ ctx.Δ) (hΔn : ctx.Δ ≤ n) :
    MemSpec (ldd74Carve bfs) m fun k m' ↦
      (∀ v : Fin n, Holds m' (segBase n 27 + v)
        ((canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).pieceOf
          (canonical_valid ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) v)) ∧
      (∀ v : Fin n, m' (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) =
        some (.word (bitWord _ (decide
          (v ∈ (canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).bdRaw ctx.graph))))) ∧
      Holds m' 177 (canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) ∧
      BfsReady74 ctx.point m' ∧ Dir74 m' n ctx.Δ ∧
      InputAt m' (regionBase n .input) ctx.point ∧ FrameOn (LdFrame n) m m' ∧
      k ≤ canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) * (T n + 604 * (n + 1)) + 40 * n + 130 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have fits := static74_fits n
  obtain ⟨bI, -, -, -, -⟩ := static74_bases n
  have kle := canonK_le ctx.graph ctx.Δ (Nat.clog 2 (n + 2))
  unfold ldd74Carve
  refine MemSpec.bind (ldInit_spec dir ready) ?_
  rintro k₁ m₁ ⟨st₁, c₁⟩
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) (fun g m' ↦ LdState ctx m g m')
    (fun g ↦ canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) - g)
    (fun g ↦ (canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) - g) * (T n + 600 * (n + 1) + 4))
    (by omega) ?_ ?_ st₁) ?_
  · rintro g m' ⟨-, h176, -⟩
    exact ⟨_, h176⟩
  · intro g m' v inv hv hz
    have hg : g < canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) := by
      obtain ⟨hle, h176, -⟩ := inv
      by_contra hge
      have e : g = canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) := by omega
      rw [e, canonK_rem_empty, Finset.card_empty] at h176
      rw [h176] at hv
      exact hz (by rw [← Value.word.inj (Option.some.inj hv)]; rfl)
    refine MemSpec.mono (ldRound_spec hbfs dir input hΔ hΔn inv hg) ?_
    rintro k m'' ⟨inv', hk⟩
    refine ⟨g + 1, inv', by omega, ?_⟩
    have e : canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) - g =
        (canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) - (g + 1)) + 1 := by omega
    rw [e, Nat.add_mul, one_mul]
    omega
  · rintro k m' ⟨g', inv', h0, hk⟩
    obtain ⟨hle, h176, h177, -, -, pArr, bArr, ready', f'⟩ := inv'
    have hgK : g' = canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) := by
      by_contra hne
      have hlt : g' < canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) := by omega
      have pos := Finset.card_pos.mpr (canonRem_nonempty ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) hlt)
      have cle : (canonRem ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) g').card ≤ n :=
        (Finset.card_le_univ _).trans (by simp)
      rw [h176] at h0
      exact ofNat_word_ne_zero pos (by omega) (Value.word.inj (Option.some.inj h0))
    subst hgK
    have mono : canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) * (T n + 600 * (n + 1) + 4) ≤
        canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) * (T n + 604 * (n + 1)) :=
      ld_cost_mono _ _ _
    refine ⟨fun v ↦ ?_, fun v ↦ ?_, h177, ready', ?_, ?_, f', ?_⟩
    · rw [← lddP_canonK]
      exact pArr v
    · have e : lddB ctx.graph ctx.Δ (Nat.clog 2 (n + 2))
          (canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) v =
          decide (v ∈ (canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).bdRaw ctx.graph) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact lddB_canonK_iff _ _ _ v
      rw [← e]
      exact bArr v
    · exact dir.of_same (f'.same fun x h1 h2 ↦ by
        simp only [LdFrame, low74Dir, cstackBase] at h1 h2 ⊢; omega) (by unfold cstackBase; omega)
    · exact input.of_frame f' (by omega) (fun x h1 h2 ↦ by simp only [LdFrame]; omega)
    · simp only [Nat.sub_zero] at hk
      omega

public theorem ldd74_rounds_le_bd {n : ℕ} {G : SimpleGraph (Fin n)} {Δ ℓ : ℕ}
    (hc : G.Connected) (hn : n < 2 ^ ℓ) (hΔn : Δ ≤ n) :
    canonK G Δ ℓ ≤ ((canonical G Δ ℓ).bdOut G).card ∧
      ((canonical G Δ ℓ).bdOut G).card * Δ ≤ 24 * n * ℓ :=
  ⟨(canonical G Δ ℓ).k_le_bdOut_card (canonical_valid G Δ ℓ) hc,
    (canonical G Δ ℓ).bdOut_card_mul_le (canonical_valid G Δ ℓ) hn hΔn⟩

end Main

end BaselineAudit

#print axioms BaselineAudit.cntBelow_zero
#print axioms BaselineAudit.cntBelow_succ
#print axioms BaselineAudit.cntBelow_le
#print axioms BaselineAudit.cntEq_le
#print axioms BaselineAudit.cntUpTo_zero
#print axioms BaselineAudit.cntUpTo_succ
#print axioms BaselineAudit.cntUpTo_n
#print axioms BaselineAudit.cntUpTo_mono
#print axioms BaselineAudit.cntUpTo_le
#print axioms BaselineAudit.topMin_succ
#print axioms BaselineAudit.topMin_spec
#print axioms BaselineAudit.topMin_eq_min'
#print axioms BaselineAudit.firstT_spec
#print axioms BaselineAudit.firstT_eq
#print axioms BaselineAudit.canonK_rem_empty
#print axioms BaselineAudit.canonRem_succ_eq
#print axioms BaselineAudit.lddP_inv
#print axioms BaselineAudit.lddP_eq_n_iff
#print axioms BaselineAudit.lddP_le
#print axioms BaselineAudit.lddP_canonK
#print axioms BaselineAudit.canonBd_eq
#print axioms BaselineAudit.lddB_inv
#print axioms BaselineAudit.lddB_canonK_iff
#print axioms BaselineAudit.roundDist_le
#print axioms BaselineAudit.round_mem_ball_iff
#print axioms BaselineAudit.round_cntBelow
#print axioms BaselineAudit.round_stop_lt
#print axioms BaselineAudit.round_stop_eq
#print axioms BaselineAudit.round_piece_iff
#print axioms BaselineAudit.round_bd_iff
#print axioms BaselineAudit.canonNext_eq
#print axioms BaselineAudit.round_card
#print axioms BaselineAudit.lddP_succ_eq
#print axioms BaselineAudit.ldEval_mul
#print axioms BaselineAudit.ldEval_add
#print axioms BaselineAudit.ldEval_add_bit
#print axioms BaselineAudit.ldBit_holds
#print axioms BaselineAudit.ldCondCopy_spec
#print axioms BaselineAudit.ldCondStore_spec
#print axioms BaselineAudit.ldInitLoop_spec
#print axioms BaselineAudit.topMin_step
#print axioms BaselineAudit.ldMarkLoop_spec
#print axioms BaselineAudit.ldClearLoop_spec
#print axioms BaselineAudit.cntUpTo_succ_dec
#print axioms BaselineAudit.ldCountLoop_spec
#print axioms BaselineAudit.ldSearchLoop_spec
#print axioms BaselineAudit.ldAssignLoop_spec
#print axioms BaselineAudit.ld_layout
#print axioms BaselineAudit.ldPre_spec
#print axioms BaselineAudit.ldHolds_of_frame
#print axioms BaselineAudit.ldClearSetup_spec
#print axioms BaselineAudit.ldCountSetup_spec
#print axioms BaselineAudit.ldCount_spec
#print axioms BaselineAudit.ldSearch_spec
#print axioms BaselineAudit.ldAssignSetup_spec
#print axioms BaselineAudit.ldAssign_spec
#print axioms BaselineAudit.ldPreBfs_spec
#print axioms BaselineAudit.ldPost_spec
#print axioms BaselineAudit.ldRound_spec
#print axioms BaselineAudit.ld_cost_mono
#print axioms BaselineAudit.ldInit_spec
#print axioms BaselineAudit.ldd74Carve_spec
#print axioms BaselineAudit.ldd74_rounds_le_bd
