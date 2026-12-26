module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

namespace ImproveAudit

open Finset

@[expose] public def BlockEq (h : ℕ) (v : ℕ → Bool) (o : ℕ) (w : ℕ → Bool) (o' : ℕ) : Prop :=
  ∀ t < 2 ^ h, v (o * 2 ^ h + t) = w (o' * 2 ^ h + t)

public instance (h : ℕ) (v : ℕ → Bool) (o : ℕ) (w : ℕ → Bool) (o' : ℕ) :
    Decidable (BlockEq h v o w o') := by
  unfold BlockEq; infer_instance

public theorem blockEq_zero {v w : ℕ → Bool} {o o' : ℕ} : BlockEq 0 v o w o' ↔ v o = w o' := by
  unfold BlockEq
  constructor
  · intro h; simpa using h 0 (by norm_num)
  · intro h t ht
    have : t = 0 := by simpa using ht
    subst this; simpa using h

public theorem blockEq_succ {h : ℕ} {v w : ℕ → Bool} {o o' : ℕ} :
    BlockEq (h + 1) v o w o' ↔
      BlockEq h v (2 * o) w (2 * o') ∧ BlockEq h v (2 * o + 1) w (2 * o' + 1) := by
  unfold BlockEq
  have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [pow_succ]; ring
  constructor
  · intro H
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have := H t (by omega)
      rwa [show o * 2 ^ (h + 1) + t = 2 * o * 2 ^ h + t by rw [pow_succ]; ring,
        show o' * 2 ^ (h + 1) + t = 2 * o' * 2 ^ h + t by rw [pow_succ]; ring] at this
    · have := H (2 ^ h + t) (by omega)
      rwa [show o * 2 ^ (h + 1) + (2 ^ h + t) = (2 * o + 1) * 2 ^ h + t by rw [pow_succ]; ring,
        show o' * 2 ^ (h + 1) + (2 ^ h + t) = (2 * o' + 1) * 2 ^ h + t by rw [pow_succ]; ring]
        at this
  · rintro ⟨H1, H2⟩ t ht
    by_cases hlt : t < 2 ^ h
    · have := H1 t hlt
      rwa [show o * 2 ^ (h + 1) + t = 2 * o * 2 ^ h + t by rw [pow_succ]; ring,
        show o' * 2 ^ (h + 1) + t = 2 * o' * 2 ^ h + t by rw [pow_succ]; ring]
    · have := H2 (t - 2 ^ h) (by omega)
      have e1 : o * 2 ^ (h + 1) + t = (2 * o + 1) * 2 ^ h + (t - 2 ^ h) := by
        rw [pow_succ]; have : 2 ^ h ≤ t := by omega
        zify [this]; ring
      have e2 : o' * 2 ^ (h + 1) + t = (2 * o' + 1) * 2 ^ h + (t - 2 ^ h) := by
        rw [pow_succ]; have : 2 ^ h ≤ t := by omega
        zify [this]; ring
      rwa [e1, e2]

@[expose] public def diffList (v w : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, o => if v o = w o then [] else [o]
  | h + 1, o =>
    if BlockEq (h + 1) v o w o then [] else diffList v w h (2 * o) ++ diffList v w h (2 * o + 1)

@[expose] public def diffVisits (v w : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h + 1, o =>
    if BlockEq (h + 1) v o w o then 1 else 1 + diffVisits v w h (2 * o) + diffVisits v w h (2 * o + 1)

public theorem block_split (h o : ℕ) :
    List.range' (o * 2 ^ (h + 1)) (2 ^ (h + 1)) =
      List.range' (2 * o * 2 ^ h) (2 ^ h) ++ List.range' ((2 * o + 1) * 2 ^ h) (2 ^ h) := by
  rw [show (2 * o + 1) * 2 ^ h = 2 * o * 2 ^ h + 2 ^ h by ring, List.range'_append_1,
    show o * 2 ^ (h + 1) = 2 * o * 2 ^ h by rw [pow_succ]; ring,
    show 2 ^ (h + 1) = 2 ^ h + 2 ^ h by rw [pow_succ]; ring]

public theorem diffList_eq_filter (v w : ℕ → Bool) :
    ∀ h o, diffList v w h o =
      (List.range' (o * 2 ^ h) (2 ^ h)).filter (fun i => decide (v i ≠ w i))
  | 0, o => by
    by_cases e : v o = w o <;> simp [diffList, e]
  | h + 1, o => by
    unfold diffList
    split_ifs with hb
    · symm
      rw [List.filter_eq_nil_iff]
      intro i hi
      rw [List.mem_range'_1] at hi
      have := hb (i - o * 2 ^ (h + 1)) (by omega)
      rw [show o * 2 ^ (h + 1) + (i - o * 2 ^ (h + 1)) = i by omega] at this
      simp [this]
    · rw [diffList_eq_filter v w h (2 * o), diffList_eq_filter v w h (2 * o + 1), block_split,
        List.filter_append]

public theorem blockEq_iff_diffList_nil {v w : ℕ → Bool} {h o : ℕ} :
    BlockEq h v o w o ↔ diffList v w h o = [] := by
  rw [diffList_eq_filter, List.filter_eq_nil_iff]
  constructor
  · intro hb i hi
    rw [List.mem_range'_1] at hi
    have := hb (i - o * 2 ^ h) (by omega)
    rw [show o * 2 ^ h + (i - o * 2 ^ h) = i by omega] at this
    simp [this]
  · intro hn t ht
    have := hn (o * 2 ^ h + t) (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simpa using this

public theorem diffVisits_le (v w : ℕ → Bool) :
    ∀ h o, diffVisits v w h o ≤ 2 * h * (diffList v w h o).length + 1
  | 0, o => by simp [diffVisits]
  | h + 1, o => by
    unfold diffVisits diffList
    split_ifs with hb
    · omega
    · have hl := diffVisits_le v w h (2 * o)
      have hr := diffVisits_le v w h (2 * o + 1)
      have hk : 1 ≤ (diffList v w h (2 * o)).length + (diffList v w h (2 * o + 1)).length := by
        have hne : diffList v w (h + 1) o ≠ [] := fun e => hb (blockEq_iff_diffList_nil.mpr e)
        unfold diffList at hne
        simp only [hb, ↓reduceIte] at hne
        have := List.length_pos_of_ne_nil hne
        rw [List.length_append] at this
        omega
      rw [List.length_append]
      nlinarith

public theorem diffList_root (v w : ℕ → Bool) (H : ℕ) :
    diffList v w H 0 = (List.range (2 ^ H)).filter (fun i => decide (v i ≠ w i)) := by
  rw [diffList_eq_filter, List.range_eq_range', zero_mul]

@[expose] public def CanonicalAt {ι : Type*} (vs : ι → ℕ → Bool) (H h : ℕ) (I : ι → ℕ → ℕ) : Prop :=
  ∀ j j' o o', o < 2 ^ (H - h) → o' < 2 ^ (H - h) → (I j o = I j' o' ↔ BlockEq h (vs j) o (vs j') o')

public theorem canonicalAt_zero {ι : Type*} (vs : ι → ℕ → Bool) (H : ℕ) :
    CanonicalAt vs H 0 (fun j o => (vs j o).toNat) := by
  intro j j' o o' _ _
  rw [blockEq_zero]
  constructor
  · intro h
    simp only at h
    revert h
    cases vs j o <;> cases vs j' o' <;> simp
  · intro h
    simp only [h]

public theorem canonicalAt_succ {ι : Type*} {vs : ι → ℕ → Bool} {H h : ℕ} {I J : ι → ℕ → ℕ}
    (hH : h < H) (hI : CanonicalAt vs H h I)
    (hJ : ∀ j j' o o', o < 2 ^ (H - (h + 1)) → o' < 2 ^ (H - (h + 1)) →
      (J j o = J j' o' ↔ (I j (2 * o), I j (2 * o + 1)) = (I j' (2 * o'), I j' (2 * o' + 1)))) :
    CanonicalAt vs H (h + 1) J := by
  intro j j' o o' ho ho'
  have hpow : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
    rw [← pow_succ']; congr 1; omega
  rw [hJ j j' o o' ho ho', Prod.mk.injEq, blockEq_succ,
    hI j j' (2 * o) (2 * o') (by omega) (by omega),
    hI j j' (2 * o + 1) (2 * o' + 1) (by omega) (by omega)]

public theorem exists_dense_ids {ι : Type*} [Fintype ι] [DecidableEq ι] (I : ι → ℕ → ℕ) (B : ℕ) :
    ∃ J : ι → ℕ → ℕ,
      (∀ j j' o o', o < B → o' < B →
        (J j o = J j' o' ↔ (I j (2 * o), I j (2 * o + 1)) = (I j' (2 * o'), I j' (2 * o' + 1)))) ∧
      ∀ j o, o < B → J j o < Fintype.card ι * B := by
  classical
  let pairOf : ι × ℕ → ℕ × ℕ := fun p => (I p.1 (2 * p.2), I p.1 (2 * p.2 + 1))
  let P : Finset (ℕ × ℕ) := (univ ×ˢ range B).image pairOf
  let e := P.equivFin
  let J : ι → ℕ → ℕ := fun j o =>
    if hm : pairOf (j, o) ∈ P then (e ⟨pairOf (j, o), hm⟩ : ℕ) else 0
  have mem : ∀ j o, o < B → pairOf (j, o) ∈ P := fun j o ho =>
    mem_image.mpr ⟨(j, o), mem_product.mpr ⟨mem_univ _, mem_range.mpr ho⟩, rfl⟩
  refine ⟨J, fun j j' o o' ho ho' => ?_, fun j o ho => ?_⟩
  · simp only [J, mem j o ho, mem j' o' ho', ↓reduceDIte]
    constructor
    · intro h
      have := e.injective (Fin.ext h)
      exact congrArg Subtype.val this
    · intro h
      have : (⟨pairOf (j, o), mem j o ho⟩ : P) = ⟨pairOf (j', o'), mem j' o' ho'⟩ :=
        Subtype.ext h
      rw [this]
  · simp only [J, mem j o ho, ↓reduceDIte]
    calc (e ⟨pairOf (j, o), mem j o ho⟩ : ℕ) < P.card := Fin.isLt _
      _ ≤ (univ ×ˢ range B).card := card_image_le
      _ = Fintype.card ι * B := by rw [card_product, card_univ, card_range]

@[expose] public def diffIds {ι : Type*} (ids : ℕ → ι → ℕ → ℕ) (j j' : ι) : ℕ → ℕ → List ℕ
  | 0, o => if ids 0 j o = ids 0 j' o then [] else [o]
  | h + 1, o =>
    if ids (h + 1) j o = ids (h + 1) j' o then [] else diffIds ids j j' h (2 * o) ++ diffIds ids j j' h (2 * o + 1)

public theorem diffIds_eq_diffList {ι : Type*} {vs : ι → ℕ → Bool} {H : ℕ} {ids : ℕ → ι → ℕ → ℕ}
    (hc : ∀ h ≤ H, CanonicalAt vs H h (ids h)) (j j' : ι) :
    ∀ h o, h ≤ H → o < 2 ^ (H - h) → diffIds ids j j' h o = diffList (vs j) (vs j') h o
  | 0, o, hH, ho => by
    have := hc 0 hH j j' o o ho ho
    rw [blockEq_zero] at this
    simp only [diffIds, diffList, this]
  | h + 1, o, hH, ho => by
    have hpow : 2 ^ (H - h) = 2 * 2 ^ (H - (h + 1)) := by
      rw [← pow_succ']; congr 1; omega
    simp only [diffIds, diffList, hc (h + 1) hH j j' o o ho ho]
    rw [diffIds_eq_diffList hc j j' h (2 * o) (by omega) (by omega),
      diffIds_eq_diffList hc j j' h (2 * o + 1) (by omega) (by omega)]

public theorem sum_level_sizes (H : ℕ) : ∑ h ∈ range (H + 1), 2 ^ (H - h) + 1 = 2 ^ (H + 1) := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ i ∈ range (n + 1), 2 ^ (n + 1 - (i + 1)) = ∑ i ∈ range (n + 1), 2 ^ (n - i) :=
      Finset.sum_congr rfl fun i _ => by congr 1; omega
    rw [e, Nat.sub_zero, pow_succ 2 (n + 1)]
    omega

#print axioms blockEq_succ
#print axioms diffList_eq_filter
#print axioms diffVisits_le
#print axioms diffList_root
#print axioms canonicalAt_zero
#print axioms canonicalAt_succ
#print axioms exists_dense_ids
#print axioms diffIds_eq_diffList
#print axioms sum_level_sizes

end ImproveAudit
