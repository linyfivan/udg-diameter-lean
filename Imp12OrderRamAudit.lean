module

public import Imp10TopLevelAudit
public import Cache74ParamsAudit
public import Layout74Audit

namespace ImproveAudit

open BaselineAudit UDG.Ram

public theorem ord_le_shrinkU_iff {c d K v : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    v ≤ shrinkU c d K ↔ 2 * c * v ^ d ≤ K := by
  have P0 : 2 * c * 0 ^ d ≤ K := by rw [zero_pow (by omega)]; simp
  unfold shrinkU
  constructor
  · intro hv
    have hU : 2 * c * Nat.findGreatest (fun u => 2 * c * u ^ d ≤ K) K ^ d ≤ K :=
      Nat.findGreatest_spec (P := fun u => 2 * c * u ^ d ≤ K) (Nat.zero_le K) P0
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)) hU
  · intro h
    have hvK : v ≤ K := by
      have h1 : v ≤ v ^ d := Nat.le_self_pow (by omega) v
      have h2 : v ^ d ≤ 2 * c * v ^ d := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact Nat.le_findGreatest hvK h

public theorem ord_shrinkU_succ_pow_le {c d K : ℕ} (hc : 1 ≤ c) (hd : 1 ≤ d) :
    2 * c * (shrinkU c d K + 1) ^ d ≤ 2 ^ d * K + 2 * c := by
  rcases Nat.eq_zero_or_pos (shrinkU c d K) with h | h
  · rw [h]; simp
  · have hU := (ord_le_shrinkU_iff (K := K) hc hd).mp le_rfl
    calc 2 * c * (shrinkU c d K + 1) ^ d ≤ 2 * c * (2 * shrinkU c d K) ^ d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2 ^ d * (2 * c * shrinkU c d K ^ d) := by rw [mul_pow]; ring
      _ ≤ 2 ^ d * K := Nat.mul_le_mul_left _ hU
      _ ≤ _ := Nat.le_add_right _ _

public theorem ord_shrinkU_succ_le {c d K : ℕ} : shrinkU c d K + 1 ≤ shrinkS c d K + 2 := by
  unfold shrinkS; omega

public theorem ord_shrink_cost_le_charge {c d K : ℕ} :
    (17 * d + 34) * (shrinkU c d K + 1) + 5 ≤ 18 * ((shrinkS c d K + 3) * (d + 2)) := by
  have h := ord_shrinkU_succ_le (c := c) (d := d) (K := K)
  have e : 17 * d + 34 = 17 * (d + 2) := by ring
  rw [e]
  have h1 : 17 * (d + 2) * (shrinkU c d K + 1) ≤ 17 * (d + 2) * (shrinkS c d K + 2) :=
    Nat.mul_le_mul_left _ h
  have h2 : 6 ≤ (shrinkS c d K + 3) * (d + 2) := by nlinarith
  nlinarith

@[expose] public def ordPowBody (C : ℕ) : Stmt :=
  .seq (mulCells (C + 5) (C + 5) (C + 4)) (subConstCell (C + 6) (C + 6) 1)

@[expose] public def ordShrinkTest (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 4) (C + 3) 1)
  (.seq (copyWordCell (C + 1) (C + 5))
  (.seq (copyWordCell (C + 2) (C + 6))
  (.seq (whileCell (C + 6) (ordPowBody C))
    (wordOpCells .le (C + 7) (C + 5) C))))

@[expose] public def ordShrinkBody (C : ℕ) : Stmt :=
  .seq (addConstCell (C + 3) (C + 3) 1) (ordShrinkTest C)

@[expose] public def ordShrinkProgram (C : ℕ) : Stmt :=
  .seq (storeConstCell 0 (C + 3))
  (.seq (ordShrinkTest C)
  (.seq (whileCell (C + 7) (ordShrinkBody C))
    (iteCell (C + 3) (storeConstCell 0 (C + 8)) (subConstCell (C + 8) (C + 3) 1))))

@[expose] public def OrdPowInv {w : ℕ} (C a x d : ℕ) (m₀ : Mem w) (i : ℕ) (m : Mem w) : Prop :=
  i ≤ d ∧
  m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w i)) ∧
  m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (a * x ^ (d - i)))) ∧
  m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w x)) ∧
  Keeps 0 (C + 5) (C + 7) m₀ m

public theorem ordPowLoop_spec {w C a x d : ℕ} {m : Mem w} (cfit : C + 9 < 2 ^ w)
    (dfit : d < 2 ^ w)
    (cntCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w d)))
    (pCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (xCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w x))) :
    MemSpec (whileCell (C + 6) (ordPowBody C)) m fun k m' ↦
      m' (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w (a * x ^ d))) ∧
      Keeps 0 (C + 5) (C + 7) m m' ∧ k ≤ 17 * d + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 13) (OrdPowInv C a x d m) (by omega) ?_ ?_
    (N := d) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hp, hx, f⟩
    unfold ordPowBody
    mstep mulCells_spec hp hx
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, by cell_read, ?_⟩, by omega⟩
    · have e : a * x ^ (d - (i + 1)) * x = a * x ^ (d - i) := by
        rw [mul_assoc, ← pow_succ, show d - (i + 1) + 1 = d - i by omega]
      rw [← e]
      cell_read
    · refine Keeps.update ?_ (by omega) (by omega)
      refine Keeps.update ?_ (by omega) (by omega)
      exact f
  · exact ⟨le_rfl, cntCell, by simpa using pCell, xCell, Keeps.refl _ _ _ _⟩
  · rintro k m' ⟨⟨-, -, hp, -, f⟩, hk⟩
    exact ⟨by simpa using hp, f, by omega⟩

public theorem ordShrinkTest_spec {w C K a d u : ℕ} {m : Mem w} (cfit : C + 9 < 2 ^ w)
    (dfit : d < 2 ^ w) (Kfit : K < 2 ^ w) (pfit : a * (u + 1) ^ d < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w K)))
    (aCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w a)))
    (dCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w d)))
    (uCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w u))) :
    MemSpec (ordShrinkTest C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 7)) =
        some (.word (BitVec.ofNat w (if a * (u + 1) ^ d ≤ K then 1 else 0))) ∧
      m' (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (u + 1))) ∧
      Keeps 0 (C + 4) (C + 8) m m' ∧ k ≤ 17 * d + 24 := by
  unfold ordShrinkTest
  mstep addConstCell_spec uCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.bind (ordPowLoop_spec (a := a) (x := u + 1) (d := d) cfit dfit (by cell_read)
    (by cell_read) (by cell_read)) ?_
  rintro k₁ m₁ ⟨hp, f₁, hk₁⟩
  have hK : m₁ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w K)) := by
    rw [f₁.read (by omega) (by omega) (by omega)]
    cell_read
  mlast wordOpCells_spec hp hK (eval_le_ofNat pfit Kfit)
  refine ⟨by cell_read, ?_, ?_, by omega⟩
  · have : m₁ (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w (u + 1))) := by
      rw [f₁.read (by omega) (by omega) (by omega)]
      cell_read
    cell_read
  · refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.trans ?_ (f₁.mono le_rfl (by omega) (by omega))
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    refine Keeps.update ?_ (by omega) (by omega)
    exact Keeps.refl _ _ _ _

public theorem ordShrinkProgram_spec {w C K c d : ℕ} {m : Mem w} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (cfit : C + 9 < 2 ^ w) (dfit : d < 2 ^ w) (Kfit : K < 2 ^ w)
    (pfit : 2 * c * (shrinkU c d K + 1) ^ d < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w K)))
    (aCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (2 * c))))
    (dCell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w d))) :
    MemSpec (ordShrinkProgram C) m fun k m' ↦
      m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w (shrinkU c d K))) ∧
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (shrinkS c d K))) ∧
      Keeps 0 (C + 3) (C + 9) m m' ∧ k ≤ (17 * d + 34) * (shrinkU c d K + 1) + 5 := by
  have iff := fun v : ℕ ↦ ord_le_shrinkU_iff (K := K) (v := v) hc hd
  have hS : shrinkS c d K = shrinkU c d K - 1 := rfl
  rw [hS]
  generalize shrinkU c d K = U at pfit iff ⊢
  have pfit' : ∀ v, v ≤ U → 2 * c * (v + 1) ^ d < 2 ^ w := fun v hv ↦
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) pfit
  have Ufit : U < 2 ^ w := by
    have h1 : U + 1 ≤ (U + 1) ^ d := Nat.le_self_pow (by omega) _
    have h2 : (U + 1) ^ d ≤ 2 * c * (U + 1) ^ d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  unfold ordShrinkProgram
  mstep storeConstCell_spec
  refine MemSpec.bind (ordShrinkTest_spec (u := 0) cfit dfit Kfit (pfit' 0 (by omega))
    (by cell_read) (by cell_read) (by cell_read) (by cell_read)) ?_
  rintro k₁ m₁ ⟨flag₁, -, K₁, hk₁⟩
  have c₀ : m₁ (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w 0)) := by
    rw [K₁.read (by omega) (by omega) (by omega)]
    cell_read
  have F₀ : Keeps 0 (C + 3) (C + 9) m m₁ :=
    (Keeps.cellUpdate m _ (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans
      (K₁.mono le_rfl (by omega) (by omega))
  refine MemSpec.bind (MemSpec.whileCell (G := ℕ)
    (fun u m' ↦ u ≤ U ∧ m' (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w u)) ∧
      m' (BitVec.ofNat w (C + 7)) =
        some (.word (BitVec.ofNat w (if 2 * c * (u + 1) ^ d ≤ K then 1 else 0))) ∧
      Keeps 0 (C + 3) (C + 9) m m')
    (fun u ↦ U - u) (fun u ↦ (17 * d + 34) * (U - u)) (by omega) (fun _ _ h ↦ ⟨_, h.2.2.1⟩) ?_
    (g := 0) ⟨by omega, c₀, flag₁, F₀⟩) ?_
  · rintro u m₂ v ⟨hu, hc3, hf, hK⟩ hv hz
    have hcond : 2 * c * (u + 1) ^ d ≤ K := by
      by_contra h
      rw [hf] at hv
      simp only [h, ↓reduceIte] at hv
      exact hz (Value.word.inj (Option.some.inj hv)).symm
    have hu1 : u + 1 ≤ U := (iff _).mpr hcond
    have rd : ∀ i, i < 3 → m₂ (BitVec.ofNat w (C + i)) = m (BitVec.ofNat w (C + i)) :=
      fun i hi ↦ hK.read (by omega) (by omega) (by omega)
    have k₂ : m₂ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w K)) := (rd 0 (by omega)).trans kCell
    have a₂ : m₂ (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w (2 * c))) :=
      (rd 1 (by omega)).trans aCell
    have d₂ : m₂ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w d)) :=
      (rd 2 (by omega)).trans dCell
    unfold ordShrinkBody
    mstep addConstCell_spec hc3
    refine MemSpec.mono (ordShrinkTest_spec (u := u + 1) cfit dfit Kfit (pfit' _ hu1)
      (by cell_read) (by cell_read) (by cell_read) (by cell_read)) ?_
    rintro k₃ m₃ ⟨f₃, -, K₃, hk₃⟩
    refine ⟨u + 1, ⟨hu1, ?_, f₃, ?_⟩, by omega, ?_⟩
    · rw [K₃.read (by omega) (by omega) (by omega)]
      cell_read
    · exact (hK.update (by omega) (Or.inr ⟨le_rfl, by omega⟩)).trans
        (K₃.mono le_rfl (by omega) (by omega))
    · have e : (17 * d + 34) * (U - u) = (17 * d + 34) * (U - (u + 1)) + (17 * d + 34) := by
        rw [show U - u = U - (u + 1) + 1 by omega, Nat.mul_succ]
      omega
  · rintro k₂ m₂ ⟨g, ⟨hg, hc3, hf, hK⟩, hzero, hk₂⟩
    have hnot : ¬ 2 * c * (g + 1) ^ d ≤ K := by
      intro h
      have e := Value.word.inj (Option.some.inj (hf.symm.trans hzero))
      simp only [h, ↓reduceIte] at e
      exact ofNat_word_ne_zero one_pos (by omega) e
    have hgU : g = U := by
      have := mt (iff (g + 1)).mp hnot
      omega
    subst hgU
    have e0 : (17 * d + 34) * (g + 1) = (17 * d + 34) * (g - 0) + (17 * d + 34) := by
      rw [Nat.sub_zero, Nat.mul_succ]
    rcases Nat.eq_zero_or_pos g with h0 | hpos
    · subst h0
      refine MemSpec.iteCell_zero (by rw [hc3]; rfl) ?_ (by omega)
      mlast storeConstCell_spec
      refine ⟨by cell_read, by cell_read, hK.update (by omega) (Or.inr ⟨by omega, by omega⟩), ?_⟩
      omega
    · refine MemSpec.iteCell_nonzero hc3 (ofNat_word_ne_zero hpos Ufit) ?_ (by omega)
      mlast subConstCell_spec hc3
      refine ⟨by cell_read, by cell_read, hK.update (by omega) (Or.inr ⟨by omega, by omega⟩), ?_⟩
      omega

public theorem ordShrink_word_fit {n K : ℕ} (hK : K ≤ n) :
    2 * 25 * (shrinkU 25 8 K + 1) ^ 8 < 2 ^ wordWidth 96 n := by
  have h1 := ord_shrinkU_succ_pow_le (c := 25) (d := 8) (K := K) (by norm_num) (by norm_num)
  have h2 := quadratic_le_seg n
  have h3 := segments_fit n
  have h4 : 2 ^ 8 * K + 2 * 25 < 256 * (512 * (n + 2) ^ 2) := by nlinarith
  calc 2 * 25 * (shrinkU 25 8 K + 1) ^ 8 ≤ 2 ^ 8 * K + 2 * 25 := h1
    _ < 256 * (512 * (n + 2) ^ 2) := h4
    _ ≤ 256 * seg n := Nat.mul_le_mul_left _ h2
    _ ≤ 2 ^ wordWidth 96 n := h3

public theorem ordShrinkProgram_spec_word {n C K : ℕ} {m : Mem (wordWidth 96 n)}
    (ctrl : C + 9 ≤ 256) (hK : K ≤ n)
    (kCell : m (BitVec.ofNat _ C) = some (.word (BitVec.ofNat _ K)))
    (aCell : m (BitVec.ofNat _ (C + 1)) = some (.word (BitVec.ofNat _ 50)))
    (dCell : m (BitVec.ofNat _ (C + 2)) = some (.word (BitVec.ofNat _ 8))) :
    MemSpec (ordShrinkProgram C) m fun k m' ↦
      m' (BitVec.ofNat _ (C + 3)) = some (.word (BitVec.ofNat _ (shrinkU 25 8 K))) ∧
      m' (BitVec.ofNat _ (C + 8)) = some (.word (BitVec.ofNat _ (shrinkS 25 8 K))) ∧
      Keeps 0 (C + 3) (C + 9) m m' ∧ k ≤ 170 * (shrinkS 25 8 K + 2) + 5 := by
  have big : 256 + n < 2 ^ wordWidth 96 n := lt_of_le_of_lt (low_le_seg n) (seg_lt n)
  refine MemSpec.mono (ordShrinkProgram_spec (c := 25) (d := 8) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (ordShrink_word_fit hK) kCell aCell dCell) ?_
  rintro k m' ⟨h3, h8, f, hk⟩
  refine ⟨h3, h8, f, ?_⟩
  have := ord_shrinkU_succ_le (c := 25) (d := 8) (K := K)
  have : 170 * (shrinkU 25 8 K + 1) ≤ 170 * (shrinkS 25 8 K + 2) := Nat.mul_le_mul_left _ this
  norm_num at hk
  omega

section Choices

variable {X : Type*} [DecidableEq X] [LinearOrder X]

@[expose] public def ordChoices (x0 : X) : OrderChoices X where
  arrange Y := Y.sort (· ≤ ·)
  arrange_nodup Y := Y.sort_nodup _
  arrange_toFinset Y := Y.sort_toFinset _
  pick C := if h : C.Nonempty then C.min' h else x0
  pick_mem C h := by simp only [h, ↓reduceDIte]; exact C.min'_mem h

public theorem ordChoices_arrange (x0 : X) (Y : Finset X) :
    (ordChoices x0).arrange Y = Y.sort (· ≤ ·) := rfl

public theorem ordChoices_pick (x0 : X) {C : Finset X} (h : C.Nonempty) :
    (ordChoices x0).pick C = C.min' h := by
  simp only [ordChoices, h, ↓reduceDIte]

public theorem ordChoices_sorted (x0 : X) (Y : Finset X) :
    ((ordChoices x0).arrange Y).Pairwise (· < ·) :=
  ((Y.pairwise_sort (· ≤ ·)).and (Y.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2

public theorem ord_repsOf_le {M S : ℕ} (x0 : X) (membership : Fin M → X → Bool)
    (σ : Fin S → Fin M) (J : Finset (Fin S)) (Y : Finset X) {r y : X}
    (hr : r ∈ repsOf (ordChoices x0) membership σ J Y)
    (hy : y ∈ blockOf membership σ J Y r) : r ≤ y := by
  obtain ⟨hrY, hp⟩ := repsOf_spec (ordChoices x0) membership σ J Y hr
  have hne : (blockOf membership σ J Y r).Nonempty := ⟨y, hy⟩
  rw [ordChoices_pick x0 hne] at hp
  rw [← hp]
  exact Finset.min'_le _ _ hy

public theorem ord_repsK_le {κT : Type*} [DecidableEq κT] (x0 : X) (κ : X → κT) (Y : Finset X)
    {r y : X} (hr : r ∈ repsK (ordChoices x0) κ Y) (hy : y ∈ blockK κ Y r) : r ≤ y := by
  obtain ⟨hrY, hp⟩ := repsK_spec (ordChoices x0) κ Y hr
  have hne : (blockK κ Y r).Nonempty := ⟨y, hy⟩
  rw [ordChoices_pick x0 hne] at hp
  rw [← hp]
  exact Finset.min'_le _ _ hy

public theorem ord_finalOrder_perm_exec {M S : ℕ} (x0 : X) (membership : Fin M → X → Bool)
    (c d : ℕ) (b : Fin M → Bool) (ω : ℕ → Fin S → Fin M) (Y : Finset X) :
    (finalOrder (ordChoices x0) membership c d b ω Y).Nodup ∧
      (finalOrder (ordChoices x0) membership c d b ω Y).toFinset = Y :=
  finalOrder_perm (ordChoices x0) membership c d b ω Y

public theorem ord_finalOrder_respects_exec {M S : ℕ} (x0 : X) (membership : Fin M → X → Bool)
    (c d : ℕ) (b : Fin M → Bool) (ω : ℕ → Fin S → Fin M) (Y : Finset X) {x : X} (hx : x ∈ Y) :
    ∃ A B : List X, finalOrder (ordChoices x0) membership c d b ω Y =
        A ++ (blockK (topKey membership b) Y x).sort (· ≤ ·) ++ B ∧
      ∀ y ∈ A ++ B, topKey membership b y ≠ topKey membership b x :=
  finalOrder_respects (ordChoices x0) membership c d b ω Y hx

end Choices

#print axioms ord_le_shrinkU_iff
#print axioms ord_shrinkU_succ_pow_le
#print axioms ord_shrinkU_succ_le
#print axioms ord_shrink_cost_le_charge
#print axioms ordPowLoop_spec
#print axioms ordShrinkTest_spec
#print axioms ordShrinkProgram_spec
#print axioms ordShrink_word_fit
#print axioms ordShrinkProgram_spec_word
#print axioms ordChoices_arrange
#print axioms ordChoices_pick
#print axioms ordChoices_sorted
#print axioms ord_repsOf_le
#print axioms ord_repsK_le
#print axioms ord_finalOrder_perm_exec
#print axioms ord_finalOrder_respects_exec

end ImproveAudit
