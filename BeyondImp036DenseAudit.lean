module

public import BeyondImp033OrderAudit
public import GridSeedBfsAudit

set_option autoImplicit false

namespace BeyondImp036Dense

open Finset BaselineAudit BeyondImp033D BeyondImp033S4 BeyondImp033Order
open scoped ENat

variable {V : Type*}

@[expose] public def activeShell (G : SimpleGraph V) (a : V) (r : ℤ) : Set V :=
  {x | ∃ d : ℕ, G.edist a x = d ∧ r - 2 ≤ (d : ℤ) ∧ (d : ℤ) ≤ r + 1}

@[expose] public def DeepInside (G : SimpleGraph V) (a : V) (r : ℤ) (x : V) : Prop :=
  ∃ d : ℕ, G.edist a x = d ∧ (d : ℤ) + 3 ≤ r

@[expose] public def FarOutside (G : SimpleGraph V) (a : V) (r : ℤ) (x : V) : Prop :=
  ∀ d : ℕ, G.edist a x = d → r + 2 ≤ (d : ℤ)

public theorem deep_or_far_of_not_active {G : SimpleGraph V} {a : V} {r : ℤ} {x : V}
    (h : x ∉ activeShell G a r) : DeepInside G a r x ∨ FarOutside G a r x := by
  by_cases top : G.edist a x = ⊤
  · right
    intro d hd
    rw [top] at hd
    exact absurd hd.symm (ENat.natCast_ne_top d)
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 top
    by_cases h1 : (d : ℤ) + 3 ≤ r
    · exact Or.inl ⟨d, hd.symm, h1⟩
    · right
      intro d' hd'
      rw [← hd] at hd'
      have e : d = d' := by exact_mod_cast hd'
      subst e
      by_contra h2
      exact h ⟨d, hd.symm, by omega, by omega⟩

public theorem mem_signedTypedBall_of_deep (G : SimpleGraph V) (M : Set V) {r : ℤ} {a s x : V}
    (near : G.edist a s ≤ 1) (live : Live G M s) (deep : DeepInside G a r x) :
    x ∈ signedTypedBall G M r s := by
  obtain ⟨d, hd, hr⟩ := deep
  apply signedBall_sub_two_subset_signedTypedBall G M r s live
  refine ⟨by omega, ?_⟩
  have h2 : 1 + d ≤ (r - 2).toNat := by omega
  calc G.edist s x ≤ G.edist s a + G.edist a x := SimpleGraph.edist_triangle
    _ ≤ 1 + (d : ℕ∞) := add_le_add (by rwa [SimpleGraph.edist_comm]) hd.le
    _ = ((1 + d : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ((r - 2).toNat : ℕ∞) := by exact_mod_cast h2

public theorem not_mem_signedTypedBall_of_far (G : SimpleGraph V) (M : Set V) {r : ℤ}
    {a s x : V} (near : G.edist a s ≤ 1) (far : FarOutside G a r x) :
    x ∉ signedTypedBall G M r s := by
  intro hx
  obtain ⟨hr, hd⟩ := signedTypedBall_subset_signedBall G M r s hx
  have h1 : G.edist a x ≤ ((1 + r.toNat : ℕ) : ℕ∞) := by
    calc G.edist a x ≤ G.edist a s + G.edist s x := SimpleGraph.edist_triangle
      _ ≤ 1 + (r.toNat : ℕ∞) := add_le_add near hd
      _ = ((1 + r.toNat : ℕ) : ℕ∞) := by push_cast; rfl
  have fin : G.edist a x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1
  obtain ⟨d, hd'⟩ := ENat.ne_top_iff_exists.1 fin
  have hfar := far d hd'.symm
  rw [← hd'] at h1
  have hle : d ≤ 1 + r.toNat := by exact_mod_cast h1
  omega

public theorem pairSymbol_eq_true_true {G : SimpleGraph V} {M₁ M₂ : Set V} {r : ℤ} {s x : V}
    (l1 : Live G M₁ s) (l2 : Live G M₂ s) (m1 : x ∈ signedTypedBall G M₁ r s)
    (m2 : x ∈ signedTypedBall G M₂ r s) : pairSymbol G M₁ M₂ r s x = (true, true) := by
  simp [pairSymbol, auxWord, l1, l2, m1, m2]

public theorem pairSymbol_eq_false_false {G : SimpleGraph V} {M₁ M₂ : Set V} {r : ℤ} {s x : V}
    (n1 : x ∉ signedTypedBall G M₁ r s) (n2 : x ∉ signedTypedBall G M₂ r s) :
    pairSymbol G M₁ M₂ r s x = (false, false) := by
  unfold pairSymbol auxWord
  split_ifs <;> simp [n1, n2]

public theorem pairSymbol_const_of_not_active (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    (a : V) {x : V} (hx : x ∉ activeShell G a r) :
    ∃ c : Bool, ∀ s, G.edist a s ≤ 1 → Live G M₁ s → Live G M₂ s →
      pairSymbol G M₁ M₂ r s x = (c, c) := by
  rcases deep_or_far_of_not_active hx with deep | far
  · exact ⟨true, fun s near l1 l2 => pairSymbol_eq_true_true l1 l2
      (mem_signedTypedBall_of_deep G M₁ near l1 deep)
      (mem_signedTypedBall_of_deep G M₂ near l2 deep)⟩
  · exact ⟨false, fun s near _ _ => pairSymbol_eq_false_false
      (not_mem_signedTypedBall_of_far G M₁ near far)
      (not_mem_signedTypedBall_of_far G M₂ near far)⟩

public theorem dense_inactive_pair_constant_of_agree (G : SimpleGraph V) (M₁ M₂ : Set V)
    (r : ℤ) (a : V) (S : Set V)
    (hS : ∀ s ∈ S, G.edist a s ≤ 1 ∧ Live G M₁ s ∧ Live G M₂ s) {x y : V}
    (hx : x ∉ activeShell G a r) (hy : y ∉ activeShell G a r) {s₀ : V} (hs₀ : s₀ ∈ S)
    (agree : pairSymbol G M₁ M₂ r s₀ x = pairSymbol G M₁ M₂ r s₀ y) :
    ∀ s ∈ S, pairSymbol G M₁ M₂ r s x = pairSymbol G M₁ M₂ r s y := by
  obtain ⟨c, hc⟩ := pairSymbol_const_of_not_active G M₁ M₂ r a hx
  obtain ⟨c', hc'⟩ := pairSymbol_const_of_not_active G M₁ M₂ r a hy
  obtain ⟨n₀, l₀, l₀'⟩ := hS s₀ hs₀
  have e : (c, c) = (c', c') := by rw [← hc s₀ n₀ l₀ l₀', ← hc' s₀ n₀ l₀ l₀', agree]
  intro s hs
  obtain ⟨n, l, l'⟩ := hS s hs
  rw [hc s n l l', hc' s n l l', e]

public theorem dense_inactive_pair_constant (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    (a : V) (S : Set V) (hS : ∀ s ∈ S, G.edist a s ≤ 1 ∧ Live G M₁ s ∧ Live G M₂ s)
    {k : ℕ} (hk : 0 < k) (u : Fin k → V) (hu : ∀ i, u i ∈ S) {x y : V}
    (hx : x ∉ activeShell G a r) (hy : y ∉ activeShell G a r)
    (hkey : auxWord G M₁ M₂ r u x = auxWord G M₁ M₂ r u y) :
    ∀ s ∈ S, pairSymbol G M₁ M₂ r s x = pairSymbol G M₁ M₂ r s y := by
  have h0 := congrFun hkey ⟨0, hk⟩
  rw [auxWord_eq_pairSymbol, auxWord_eq_pairSymbol] at h0
  exact dense_inactive_pair_constant_of_agree G M₁ M₂ r a S hS hx hy (hu ⟨0, hk⟩) h0

@[expose] public noncomputable def pairMatrix (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ)
    (S : Finset V) (s : ↥S) (x : V) : Fin 4 :=
  sym4 (pairSymbol G M₁ M₂ r s x)

public theorem dense_inactive_pair_constant_sampleKey [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V) (S : Finset V)
    (hS : ∀ s ∈ S, G.edist a s ≤ 1 ∧ Live G M₁ s ∧ Live G M₂ s)
    {k : ℕ} (hk : 0 < k) (u : Fin k → ↥S) {x y : V}
    (hx : x ∉ activeShell G a r) (hy : y ∉ activeShell G a r)
    (hkey : sampleKey (pairMatrix G M₁ M₂ r S) u x = sampleKey (pairMatrix G M₁ M₂ r S) u y) :
    ∀ s ∈ S, pairSymbol G M₁ M₂ r s x = pairSymbol G M₁ M₂ r s y := by
  have h0 := congrFun (List.ofFn_injective hkey) ⟨0, hk⟩
  have h1 : pairSymbol G M₁ M₂ r (u ⟨0, hk⟩) x = pairSymbol G M₁ M₂ r (u ⟨0, hk⟩) y :=
    sym4_injective h0
  exact dense_inactive_pair_constant_of_agree G M₁ M₂ r a (S : Set V) hS hx hy
    (u ⟨0, hk⟩).2 h1

public theorem equalKey_posDist_active [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V) (S : Finset V)
    (hS : ∀ s ∈ S, G.edist a s ≤ 1 ∧ Live G M₁ s ∧ Live G M₂ s)
    {k : ℕ} (hk : 0 < k) (u : Fin k → ↥S) {x y : V}
    (hkey : sampleKey (pairMatrix G M₁ M₂ r S) u x = sampleKey (pairMatrix G M₁ M₂ r S) u y)
    (hpos : colDist (pairMatrix G M₁ M₂ r S) x y ≠ 0) :
    x ∈ activeShell G a r ∨ y ∈ activeShell G a r := by
  by_contra h
  rw [not_or] at h
  have hsame := dense_inactive_pair_constant_sampleKey G M₁ M₂ r a S hS hk u h.1 h.2 hkey
  apply hpos
  rw [colDist, card_eq_zero, filter_eq_empty_iff]
  intro s _ hne
  exact hne (congrArg sym4 (hsame s s.2))

section ListLemma

variable {α : Type*} [DecidableEq α]

public theorem countP_mem_le_card (X : Finset α) {l : List α} (hl : l.Nodup) :
    l.countP (fun x => decide (x ∈ X)) ≤ X.card := by
  rw [List.countP_eq_length_filter]
  have hnd : (l.filter fun x => decide (x ∈ X)).Nodup := hl.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine card_le_card fun x hx => ?_
  simpa using (List.mem_filter.1 (List.mem_toFinset.1 hx)).2

theorem countP_zip_aux (counted : α → α → Bool) (X : Finset α) :
    ∀ (t : List α) (a : α),
      (∀ p ∈ (a :: t).zip t, counted p.1 p.2 = true → p.1 ∈ X ∨ p.2 ∈ X) →
      ((a :: t).zip t).countP (fun p => counted p.1 p.2) + (if a ∈ X then 1 else 0) ≤
        2 * (a :: t).countP (fun x => decide (x ∈ X))
  | [], a => by
    intro _
    by_cases ha : a ∈ X <;> simp [ha]
  | b :: t, a => by
    intro h
    have ih := countP_zip_aux counted X t b (fun p hp => h p (by simp [hp]))
    have hab := h (a, b) (by simp)
    simp only [List.zip_cons_cons, List.countP_cons] at ih ⊢
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> by_cases hc : counted a b = true <;>
      simp_all <;> omega

public theorem equalKey_positive_edges_le_twice_active (l : List α) (hl : l.Nodup)
    (X : Finset α) (counted : α → α → Bool)
    (hX : ∀ p ∈ l.zip l.tail, counted p.1 p.2 = true → p.1 ∈ X ∨ p.2 ∈ X) :
    (l.zip l.tail).countP (fun p => counted p.1 p.2) ≤ 2 * X.card := by
  cases l with
  | nil => simp
  | cons a t =>
    have h := countP_zip_aux counted X t a hX
    have h2 := countP_mem_le_card X hl
    simp only [List.tail_cons] at h ⊢
    omega

theorem adjSum_aux (g : α → α → ℝ) {B : ℝ} (hB : 0 ≤ B) (hg : ∀ x y, g x y ≤ B)
    (X : Finset α) :
    ∀ (t : List α) (a : α),
      (∀ p ∈ (a :: t).zip t, g p.1 p.2 ≠ 0 → p.1 ∈ X ∨ p.2 ∈ X) →
      adjSum g (a :: t) + (if a ∈ X then B else 0) ≤
        2 * ((a :: t).countP (fun x => decide (x ∈ X)) : ℝ) * B
  | [], a => by
    intro _
    by_cases ha : a ∈ X
    · simp only [ha, ↓reduceIte, adjSum_single, List.countP_nil, List.countP_cons, decide_true]
      push_cast
      linarith
    · simp [ha]
  | b :: t, a => by
    intro h
    have ih := adjSum_aux g hB hg X t b (fun p hp => h p (by simp [hp]))
    have hab := h (a, b) (by simp)
    have hgab := hg a b
    rw [adjSum_cons_cons, List.countP_cons]
    by_cases ha : a ∈ X
    · have hbX : (if b ∈ X then B else 0) ≥ 0 := by split_ifs <;> linarith
      simp only [ha, decide_true, ↓reduceIte] at ih ⊢
      push_cast
      linarith
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
      push_cast
      by_cases hb : b ∈ X
      · simp only [hb, ↓reduceIte] at ih
        linarith
      · simp only [hb, ↓reduceIte] at ih
        have g0 : g a b = 0 := by
          by_contra hne
          rcases hab hne with h' | h'
          · exact ha h'
          · exact hb h'
        linarith

public theorem adjSum_le_two_mul_card_mul (g : α → α → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ x y, g x y ≤ B) (l : List α) (hl : l.Nodup) (X : Finset α)
    (hX : ∀ p ∈ l.zip l.tail, g p.1 p.2 ≠ 0 → p.1 ∈ X ∨ p.2 ∈ X) :
    adjSum g l ≤ 2 * (X.card : ℝ) * B := by
  cases l with
  | nil => simp; positivity
  | cons a t =>
    have h := adjSum_aux g hB hg X t a hX
    have h2 : ((a :: t).countP (fun x => decide (x ∈ X)) : ℝ) ≤ X.card := by
      exact_mod_cast countP_mem_le_card X hl
    have h3 : (0 : ℝ) ≤ if a ∈ X then B else 0 := by split_ifs <;> linarith
    have h4 : 2 * ((a :: t).countP (fun x => decide (x ∈ X)) : ℝ) * B ≤ 2 * (X.card : ℝ) * B :=
      by gcongr
    linarith

end ListLemma

open Classical in

@[expose] public noncomputable def activeShellFinset [Fintype V] (G : SimpleGraph V) (a : V)
    (r : ℤ) : Finset V :=
  univ.filter fun x => x ∈ activeShell G a r

public theorem dense_equalKey_adjSum_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (M₁ M₂ : Set V) (r : ℤ) (a : V) (S : Finset V)
    (hS : ∀ s ∈ S, G.edist a s ≤ 1 ∧ Live G M₁ s ∧ Live G M₂ s)
    {k : ℕ} (hk : 0 < k) (u : Fin k → ↥S) (l : List V) (hl : l.Nodup) {τ : ℝ} (hτ : 0 ≤ τ) :
    adjSum (fun x y =>
        if sampleKey (pairMatrix G M₁ M₂ r S) u x = sampleKey (pairMatrix G M₁ M₂ r S) u y ∧
            (colDist (pairMatrix G M₁ M₂ r S) x y : ℝ) ≤ τ then
          (colDist (pairMatrix G M₁ M₂ r S) x y : ℝ) else 0) l ≤
      2 * ((activeShellFinset G a r).card : ℝ) * τ := by
  refine adjSum_le_two_mul_card_mul _ hτ ?_ l hl _ ?_
  · intro x y
    split_ifs with h
    · exact h.2
    · exact hτ
  · intro p _ hne
    have hc : (if sampleKey (pairMatrix G M₁ M₂ r S) u p.1 =
          sampleKey (pairMatrix G M₁ M₂ r S) u p.2 ∧
          (colDist (pairMatrix G M₁ M₂ r S) p.1 p.2 : ℝ) ≤ τ then
        (colDist (pairMatrix G M₁ M₂ r S) p.1 p.2 : ℝ) else 0) ≠ 0 := hne
    split_ifs at hc with h
    · have hpos : colDist (pairMatrix G M₁ M₂ r S) p.1 p.2 ≠ 0 := by
        intro h0
        apply hc
        rw [h0]
        simp
      rcases equalKey_posDist_active G M₁ M₂ r a S hS hk u h.1 hpos with h' | h'
      · left
        simp [activeShellFinset, h']
      · right
        simp [activeShellFinset, h']
    · exact absurd rfl hc

open Classical in

public theorem card_radii_active_le_four (G : SimpleGraph V) (a x : V) (R : Finset ℤ) :
    (R.filter fun r => x ∈ activeShell G a r).card ≤ 4 := by
  by_cases top : G.edist a x = ⊤
  · have : R.filter (fun r => x ∈ activeShell G a r) = ∅ := by
      refine filter_eq_empty_iff.2 fun r _ h => ?_
      obtain ⟨d, hd, -⟩ := h
      rw [top] at hd
      exact ENat.natCast_ne_top d hd.symm
    simp [this]
  · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 top
    have sub : R.filter (fun r => x ∈ activeShell G a r) ⊆ Icc ((d : ℤ) - 1) ((d : ℤ) + 2) := by
      intro r hr
      obtain ⟨d', hd', h1, h2⟩ := (mem_filter.1 hr).2
      rw [← hd] at hd'
      have e : d = d' := by exact_mod_cast hd'
      subst e
      rw [mem_Icc]
      omega
    refine (card_le_card sub).trans ?_
    simp only [Int.card_Icc]
    omega

open Classical in

public theorem sum_card_activeShell_le (G : SimpleGraph V) (a : V) (R : Finset ℤ)
    (C : Finset V) :
    ∑ r ∈ R, (C.filter fun x => x ∈ activeShell G a r).card ≤ 4 * C.card := by
  have swap : ∑ r ∈ R, (C.filter fun x => x ∈ activeShell G a r).card =
      ∑ x ∈ C, (R.filter fun r => x ∈ activeShell G a r).card := by
    simp only [card_filter]
    exact sum_comm
  rw [swap]
  calc ∑ x ∈ C, (R.filter fun r => x ∈ activeShell G a r).card ≤ ∑ _x ∈ C, 4 :=
        sum_le_sum fun x _ => card_radii_active_le_four G a x R
    _ = 4 * C.card := by rw [sum_const, smul_eq_mul, mul_comm]

public theorem sum_card_activeShellFinset_le [Fintype V] (G : SimpleGraph V) (a : V)
    (R : Finset ℤ) :
    ∑ r ∈ R, (activeShellFinset G a r).card ≤ 4 * Fintype.card V := by
  classical
  have := sum_card_activeShell_le G a R univ
  simpa [activeShellFinset, card_univ] using this

public theorem sum_card_activeShell_le_of_injective [Fintype V] (G : SimpleGraph V) (a : V)
    {m : ℕ} (ρ : Fin m → ℤ) (hρ : Function.Injective ρ) :
    ∑ j, (activeShellFinset G a (ρ j)).card ≤ 4 * Fintype.card V := by
  classical
  have := sum_card_activeShellFinset_le G a (univ.image ρ)
  rwa [sum_image fun i _ j _ h => hρ h] at this

public theorem sum_card_activeShell_radius_le {n : ℕ} (ctx : Section74Context n) (a : Fin n)
    (m : ℕ) :
    ∑ j : Fin m, (activeShellFinset ctx.graph a (ctx.radius j)).card ≤ 4 * n := by
  have := sum_card_activeShell_le_of_injective ctx.graph a (fun j : Fin m => ctx.radius j)
    (fun i j h => by
      simp only [Section74Context.radius] at h
      exact Fin.ext (by omega))
  simpa using this

open Classical in

public theorem sum_groups_card_activeShell_le {ι : Type*} (G : SimpleGraph V) (groups : Finset ι)
    (anchor : ι → V) (radii : ι → Finset ℤ) (w : ι → ℕ) (C : Finset V) :
    ∑ g ∈ groups, w g * ∑ r ∈ radii g, (C.filter fun x => x ∈ activeShell G (anchor g) r).card ≤
      4 * C.card * ∑ g ∈ groups, w g := by
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  rw [mul_comm (4 * C.card)]
  exact Nat.mul_le_mul_left _ (sum_card_activeShell_le G (anchor g) (radii g) C)

public theorem edist_le_one_of_halfUnitCell_eq (point : V → ℝ × ℝ) {a s : V}
    (h : halfUnitCell (point a) = halfUnitCell (point s)) :
    (thresholdGraph point 1).edist a s ≤ 1 := by
  rw [thresholdGraph_edist_le_one_iff]
  have hsq := squaredSeparation_lt_one_of_halfUnitCell_eq h
  rw [← euclideanCoordinates_dist_sq] at hsq
  have hnn := dist_nonneg (x := euclideanCoordinates (point a)) (y := euclideanCoordinates (point s))
  nlinarith

public theorem dense_inactive_pair_constant_cell (point : V → ℝ × ℝ) (M₁ M₂ : Set V) (r : ℤ)
    (a : V) (S : Set V)
    (hS : ∀ s ∈ S, halfUnitCell (point s) = halfUnitCell (point a) ∧
      Live (thresholdGraph point 1) M₁ s ∧ Live (thresholdGraph point 1) M₂ s)
    {k : ℕ} (hk : 0 < k) (u : Fin k → V) (hu : ∀ i, u i ∈ S) {x y : V}
    (hx : x ∉ activeShell (thresholdGraph point 1) a r)
    (hy : y ∉ activeShell (thresholdGraph point 1) a r)
    (hkey : auxWord (thresholdGraph point 1) M₁ M₂ r u x =
      auxWord (thresholdGraph point 1) M₁ M₂ r u y) :
    ∀ s ∈ S, pairSymbol (thresholdGraph point 1) M₁ M₂ r s x =
      pairSymbol (thresholdGraph point 1) M₁ M₂ r s y :=
  dense_inactive_pair_constant _ M₁ M₂ r a S
    (fun s hs => ⟨edist_le_one_of_halfUnitCell_eq point (hS s hs).1.symm, (hS s hs).2⟩)
    hk u hu hx hy hkey

public theorem sample_outside_S_counterexample :
    let G : SimpleGraph (Fin 3) := ⊥
    let M : Set (Fin 3) := {0}
    let u : Fin 1 → Fin 3 := fun _ => 1
    (∀ s ∈ ({0} : Set (Fin 3)), G.edist 0 s ≤ 1 ∧ Live G M s ∧ Live G M s) ∧
      (0 : Fin 3) ∉ activeShell G 0 3 ∧ (2 : Fin 3) ∉ activeShell G 0 3 ∧
      auxWord G M M 3 u 0 = auxWord G M M 3 u 2 ∧
      pairSymbol G M M 3 0 0 ≠ pairSymbol G M M 3 0 2 := by
  intro G M u
  have live0 : Live G M 0 := ⟨0, rfl, Or.inl rfl⟩
  have notLive1 : ¬Live G M 1 := by
    rintro ⟨w, hw, h⟩
    have hw' : w = 0 := hw
    subst hw'
    rcases h with h | h
    · exact absurd h (by decide)
    · exact h
  have d00 : G.edist 0 0 = 0 := SimpleGraph.edist_self
  have d02 : G.edist 0 2 = ⊤ := by
    apply SimpleGraph.edist_eq_top_of_not_reachable
    rw [SimpleGraph.reachable_bot]
    decide
  have deep : DeepInside G 0 3 0 := ⟨0, by rw [d00]; rfl, by norm_num⟩
  have far : FarOutside G 0 3 2 := by
    intro d hd
    rw [d02] at hd
    exact absurd hd.symm (ENat.natCast_ne_top d)
  have near : G.edist 0 0 ≤ 1 := by rw [d00]; exact zero_le_one
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s = 0 := hs
    subst hs'
    exact ⟨near, live0, live0⟩
  · rintro ⟨d, hd, h1, -⟩
    rw [d00] at hd
    have : d = 0 := by exact_mod_cast hd.symm
    subst this
    norm_num at h1
  · rintro ⟨d, hd, -⟩
    rw [d02] at hd
    exact ENat.natCast_ne_top d hd.symm
  · funext i
    simp [auxWord, u, notLive1]
  · rw [pairSymbol_eq_true_true live0 live0 (mem_signedTypedBall_of_deep G M near live0 deep)
      (mem_signedTypedBall_of_deep G M near live0 deep),
      pairSymbol_eq_false_false (not_mem_signedTypedBall_of_far G M near far)
      (not_mem_signedTypedBall_of_far G M near far)]
    decide

end BeyondImp036Dense

#print axioms BeyondImp036Dense.deep_or_far_of_not_active
#print axioms BeyondImp036Dense.mem_signedTypedBall_of_deep
#print axioms BeyondImp036Dense.not_mem_signedTypedBall_of_far
#print axioms BeyondImp036Dense.pairSymbol_eq_true_true
#print axioms BeyondImp036Dense.pairSymbol_eq_false_false
#print axioms BeyondImp036Dense.pairSymbol_const_of_not_active
#print axioms BeyondImp036Dense.dense_inactive_pair_constant_of_agree
#print axioms BeyondImp036Dense.dense_inactive_pair_constant
#print axioms BeyondImp036Dense.dense_inactive_pair_constant_sampleKey
#print axioms BeyondImp036Dense.equalKey_posDist_active
#print axioms BeyondImp036Dense.countP_mem_le_card
#print axioms BeyondImp036Dense.equalKey_positive_edges_le_twice_active
#print axioms BeyondImp036Dense.adjSum_le_two_mul_card_mul
#print axioms BeyondImp036Dense.dense_equalKey_adjSum_le
#print axioms BeyondImp036Dense.card_radii_active_le_four
#print axioms BeyondImp036Dense.sum_card_activeShell_le
#print axioms BeyondImp036Dense.sum_card_activeShellFinset_le
#print axioms BeyondImp036Dense.sum_card_activeShell_le_of_injective
#print axioms BeyondImp036Dense.sum_card_activeShell_radius_le
#print axioms BeyondImp036Dense.sum_groups_card_activeShell_le
#print axioms BeyondImp036Dense.edist_le_one_of_halfUnitCell_eq
#print axioms BeyondImp036Dense.dense_inactive_pair_constant_cell
#print axioms BeyondImp036Dense.sample_outside_S_counterexample
