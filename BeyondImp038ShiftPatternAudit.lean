module

public import BeyondImp037SmallPatternAudit
public import VcPatternAudit
public import Section74ShatterAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp038ShiftPattern

open BaselineAudit UDG.Ram BeyondImp035Partition BeyondImp035SmallCost
  BeyondImp037SmallPattern

private theorem card_image_le_of_factor {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (P : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ P, ∀ y ∈ P, g x = g y → f x = f y) :
    (P.image f).card ≤ (P.image g).card := by
  classical
  let gf : α → γ × β := fun x ↦ (g x, f x)
  have e1 : P.image f = (P.image gf).image Prod.snd := by
    rw [Finset.image_image]; rfl
  have e2 : P.image g = (P.image gf).image Prod.fst := by
    rw [Finset.image_image]; rfl
  have inj : Set.InjOn Prod.fst (P.image gf : Set (γ × β)) := by
    intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hg : g x = g y := huv
    simp only [gf, hg, h x hx y hy hg]
  rw [e1, e2, Finset.card_image_of_injOn inj]
  exact Finset.card_image_le

private theorem ballMem_iff {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (c v : V)
    (K r : ℤ) : GeneralizedBallMem G c K v r ↔ (G.dist v c : ℤ) ≤ r + K := by
  have e : (G.dist c v : ℕ∞) = G.edist c v := (hc.preconnected c v).coe_dist_eq_edist
  constructor
  · rintro ⟨m, hm, hb⟩
    have hd : G.dist c v = m := by
      rw [hm] at e
      exact_mod_cast e
    rw [G.dist_comm, hd]
    exact hb
  · intro hb
    refine ⟨G.dist c v, e.symm, ?_⟩
    rw [G.dist_comm]
    exact hb

private theorem ballBit_iff {V : Type*} (G : SimpleGraph V) (e column : V × ℤ) :
    generalizedBallBit G e column = true ↔ GeneralizedBallMem G column.1 column.2 e.1 e.2 := by
  simp [generalizedBallBit]

section Shift

variable {n : ℕ} (L : StaticData74 n) {G : SimpleGraph (Fin n)} {Δ : ℕ}

public theorem projClass_shift_mul_le (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {A : Finset (Fin L.B)} (hA : A ⊆ L.pieceBd p)
    (T : Finset (Fin n)) :
    Δ * (T.image (projKey L G Δ i0 A)).card ≤ 5 * (5 * Δ * (A.card + 1) + 1) ^ 4 := by
  classical
  set b0 := L.bdAt i0 with hb0

  set R : Finset (Fin n × ℤ) :=
    (insert b0 (A.image L.bdAt)) ×ˢ Finset.Icc (1 - 3 * (Δ : ℤ)) (2 * (Δ : ℤ)) with hR
  let col : Fin n × ℕ → Fin n × ℤ := fun x ↦ (x.1, (G.dist b0 x.1 : ℤ) + (x.2 : ℤ))
  set P : Finset (Fin n × ℕ) := T ×ˢ Finset.range Δ with hP
  let tr : Fin n × ℕ → Finset (Fin n × ℤ) :=
    fun x ↦ R.filter fun e ↦ generalizedBallBit G e (col x) = true
  have memTr (x : Fin n × ℕ) (e : Fin n × ℤ) :
      e ∈ tr x ↔ e ∈ R ∧ (G.dist e.1 x.1 : ℤ) ≤ e.2 + ((G.dist b0 x.1 : ℤ) + (x.2 : ℤ)) := by
    simp only [tr, Finset.mem_filter, ballBit_iff, col]
    rw [ballMem_iff hc]
  have memR (v : Fin n) (z : ℤ) (hv : v = b0 ∨ ∃ i ∈ A, L.bdAt i = v)
      (lo : 1 - 3 * (Δ : ℤ) ≤ z) (hi : z ≤ 2 * (Δ : ℤ)) : (v, z) ∈ R := by
    rw [hR, Finset.mem_product, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    exact ⟨hv, lo, hi⟩

  have below : ∀ x ∈ P, ∀ y ∈ P, tr x ⊆ tr y → x.2 ≤ y.2 ∧ ∀ i ∈ A,
      (G.dist (L.bdAt i) y.1 : ℤ) - G.dist b0 y.1 + x.2 ≤
        (G.dist (L.bdAt i) x.1 : ℤ) - G.dist b0 x.1 + y.2 := by
    rintro ⟨t, h⟩ hx ⟨t', h'⟩ _ sub
    rw [hP, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨_, hh⟩ := hx
    dsimp only
    constructor
    · have m : (b0, -(h : ℤ)) ∈ tr (t, h) := by
        refine (memTr _ _).2 ⟨memR _ _ (Or.inl rfl) (by omega) (by omega), ?_⟩
        dsimp only
        omega
      have m' := ((memTr _ _).1 (sub m)).2
      dsimp only at m'
      omega
    · intro i hi
      have a1 := L.bd_dist_le hc hclose hi0 (hA hi) t
      have a2 := L.bd_dist_le hc hclose (hA hi) hi0 t
      rw [← hb0] at a1 a2
      have m : (L.bdAt i, (G.dist (L.bdAt i) t : ℤ) - G.dist b0 t - h) ∈ tr (t, h) := by
        refine (memTr _ _).2 ⟨memR _ _ (Or.inr ⟨i, hi, rfl⟩) (by omega) (by omega), ?_⟩
        dsimp only
        omega
      have m' := ((memTr _ _).1 (sub m)).2
      dsimp only at m'
      omega

  let key : Fin n × ℕ → (Fin L.B → ℕ) × ℕ := fun x ↦ (projKey L G Δ i0 A x.1, x.2)
  have fac : ∀ x ∈ P, ∀ y ∈ P, tr x = tr y → key x = key y := by
    rintro ⟨t, h⟩ hx ⟨t', h'⟩ hy same
    obtain ⟨b1, b2⟩ := below _ hx _ hy same.le
    obtain ⟨c1, c2⟩ := below _ hy _ hx same.ge
    dsimp only at b1 b2 c1 c2
    have hh : h = h' := le_antisymm b1 c1
    simp only [key, Prod.mk.injEq]
    refine ⟨?_, hh⟩
    funext i
    by_cases hiA : i ∈ A
    · have k1 := L.classKey_add hc hclose hi0 (hA hiA) t
      have k2 := L.classKey_add hc hclose hi0 (hA hiA) t'
      rw [← hb0] at k1 k2
      have d1 := b2 i hiA
      have d2 := c2 i hiA
      simp only [projKey, hiA, ↓reduceIte]
      omega
    · simp [projKey, hiA]

  have c1 : (T.image (projKey L G Δ i0 A)).card * Δ ≤ (P.image key).card := by
    have cp : ((T.image (projKey L G Δ i0 A)) ×ˢ Finset.range Δ).card =
        (T.image (projKey L G Δ i0 A)).card * Δ := by
      rw [Finset.card_product, Finset.card_range]
    rw [← cp]
    refine Finset.card_le_card ?_
    intro u hu
    rw [Finset.mem_product] at hu
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨t, ht, ht'⟩ := Finset.mem_image.mp hu1
    refine Finset.mem_image.mpr ⟨(t, u.2), ?_, ?_⟩
    · rw [hP, Finset.mem_product]
      exact ⟨ht, hu2⟩
    · simp only [key, ht']
  have c2 := card_image_le_of_factor P key tr fac
  have c3 : P.image tr = dualTraces (P.image col) R (generalizedBallBit G) := by
    simp only [dualTraces, Finset.image_image]
    rfl

  have c4 := unitThreshold_generalizedBall_dualTraceBound point (P.image col) R
  rw [← hG] at c4
  have cZ : (Finset.Icc (1 - 3 * (Δ : ℤ)) (2 * (Δ : ℤ))).card = 5 * Δ := by
    rw [Int.card_Icc]
    omega
  have cB : (insert b0 (A.image L.bdAt)).card ≤ A.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have cR : R.card ≤ 5 * Δ * (A.card + 1) := by
    rw [hR, Finset.card_product, cZ, mul_comm]
    exact Nat.mul_le_mul_left _ cB
  calc Δ * (T.image (projKey L G Δ i0 A)).card
      = (T.image (projKey L G Δ i0 A)).card * Δ := mul_comm _ _
    _ ≤ (P.image key).card := c1
    _ ≤ (P.image tr).card := c2
    _ = (dualTraces (P.image col) R (generalizedBallBit G)).card := by rw [c3]
    _ ≤ 5 * (R.card + 1) ^ 4 := c4
    _ ≤ 5 * (5 * Δ * (A.card + 1) + 1) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right cR 1) 4)

public theorem projClass_card_le_shift (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {A : Finset (Fin L.B)} (hA : A ⊆ L.pieceBd p)
    (T : Finset (Fin n)) (hΔ : 1 ≤ Δ) (hm : 1 ≤ A.card) :
    (T.image (projKey L G Δ i0 A)).card ≤ 73205 * A.card ^ 4 * Δ ^ 3 := by
  have main := projClass_shift_mul_le L point hG hc hclose hi0 hA T
  set m := A.card
  set π := (T.image (projKey L G Δ i0 A)).card
  have h1 : 5 * Δ * (m + 1) + 1 ≤ 11 * (Δ * m) := by nlinarith
  have h2 : 5 * (5 * Δ * (m + 1) + 1) ^ 4 ≤ Δ * (73205 * m ^ 4 * Δ ^ 3) := by
    calc 5 * (5 * Δ * (m + 1) + 1) ^ 4 ≤ 5 * (11 * (Δ * m)) ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 4)
      _ = Δ * (73205 * m ^ 4 * Δ ^ 3) := by ring
  exact Nat.le_of_mul_le_mul_left (main.trans h2) (by omega)

public theorem projClass_card_le_shift_ref_outside (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {A : Finset (Fin L.B)} (hA : A ⊆ L.pieceBd p)
    (_hout : i0 ∉ A) (T : Finset (Fin n)) (hΔ : 1 ≤ Δ) (hm : 1 ≤ A.card) :
    (T.image (projKey L G Δ i0 A)).card ≤ 73205 * A.card ^ 4 * Δ ^ 3 :=
  projClass_card_le_shift L point hG hc hclose hi0 hA T hΔ hm

public theorem projClass_empty_block (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) (T : Finset (Fin n)) :
    Δ * (T.image (projKey L G Δ i0 ∅)).card ≤ 5 * (5 * Δ + 1) ^ 4 ∧
      (T.image (projKey L G Δ i0 ∅)).card ≤ 1 := by
  refine ⟨?_, ?_⟩
  · have h := projClass_shift_mul_le L point hG hc hclose hi0 (Finset.empty_subset _) T
    simpa using h
  · refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hb
    funext i
    simp [projKey]

public theorem projClass_empty_T (i0 : Fin L.B) (A : Finset (Fin L.B)) :
    ((∅ : Finset (Fin n)).image (projKey L G Δ i0 A)).card = 0 := by
  simp

public theorem projClass_card_le_shift_one (point : Fin n → ℝ × ℝ)
    (hG : G = thresholdGraph point 1) (hc : G.Connected)
    (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ 1) {p : Fin L.count}
    {i0 : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) {A : Finset (Fin L.B)} (hA : A ⊆ L.pieceBd p)
    (T : Finset (Fin n)) (hm : 1 ≤ A.card) :
    (T.image (projKey L G 1 i0 A)).card ≤ 73205 * A.card ^ 4 := by
  simpa using projClass_card_le_shift L (Δ := 1) point hG hc hclose hi0 hA T le_rfl hm

end Shift

example : 5 * (5 * 1 * (1 + 1) + 1) ^ 4 = 73205 * 1 ^ 4 * 1 ^ 3 := by norm_num

end BeyondImp038ShiftPattern

#print axioms BeyondImp038ShiftPattern.projClass_shift_mul_le
#print axioms BeyondImp038ShiftPattern.projClass_card_le_shift
#print axioms BeyondImp038ShiftPattern.projClass_card_le_shift_ref_outside
#print axioms BeyondImp038ShiftPattern.projClass_empty_block
#print axioms BeyondImp038ShiftPattern.projClass_empty_T
#print axioms BeyondImp038ShiftPattern.projClass_card_le_shift_one
