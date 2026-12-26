module

public import BeyondImp037ConvMathAudit
public import Imp12CanonTreeRamAudit
public import BeyondImp033NPSafeAudit
import all RealRam

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037PairRank

open BaselineAudit UDG.Ram ImproveAudit Finset BeyondImp037ConvMath

section Math

@[expose] public def enc37 (U : ℕ) (p : ℕ × ℕ) : ℕ := p.1 * U + p.2

@[expose] public def pairs37 (a b : ℕ → ℕ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k).image fun i ↦ (a i, b i)

public theorem mem_pairs37 {a b : ℕ → ℕ} {k i : ℕ} (hi : i < k) : (a i, b i) ∈ pairs37 a b k :=
  mem_image_of_mem _ (mem_range.mpr hi)

public theorem enc37_lt_iff {U a b a' b' : ℕ} (hb : b < U) (hb' : b' < U) :
    a * U + b < a' * U + b' ↔ a < a' ∨ (a = a' ∧ b < b') := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy a a' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : (a' + 1) * U ≤ a * U := Nat.mul_le_mul_right _ h1
      rw [Nat.succ_mul] at this
      omega
  · rintro (h | ⟨rfl, h⟩)
    · have : (a + 1) * U ≤ a' * U := Nat.mul_le_mul_right _ h
      rw [Nat.succ_mul] at this
      omega
    · omega

public theorem enc37_lt_iff_lexLt {U : ℕ} {p q : ℕ × ℕ} (hp : p.2 < U) (hq : q.2 < U) :
    enc37 U p < enc37 U q ↔ lexLt p q := by
  unfold enc37 lexLt
  exact enc37_lt_iff hp hq

public theorem enc37_needs_bound : enc37 2 (0, 2) = enc37 2 (1, 0) ∧ (0, 2) ≠ ((1, 0) : ℕ × ℕ) := by
  refine ⟨rfl, by decide⟩

theorem enc37_injOn {a b : ℕ → ℕ} {k U : ℕ} (bLt : ∀ i, i < k → b i < U) :
    Set.InjOn (enc37 U) (pairs37 a b k : Set (ℕ × ℕ)) := by
  intro p hp q hq e
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
  obtain ⟨h1, h2⟩ := (pack_eq_iff (bLt i (mem_range.mp hi)) (bLt j (mem_range.mp hj))).mp e
  exact Prod.ext h1 h2

theorem image_keys37 (a b : ℕ → ℕ) (k U : ℕ) :
    (range k).image (fun i ↦ a i * U + b i) = (pairs37 a b k).image (enc37 U) := by
  rw [pairs37, image_image]
  rfl

public theorem card_keys37 {a b : ℕ → ℕ} {k U : ℕ} (bLt : ∀ i, i < k → b i < U) :
    ((range k).image (fun i ↦ a i * U + b i)).card = (pairs37 a b k).card := by
  rw [image_keys37, card_image_of_injOn (enc37_injOn bLt)]

public theorem card_filter_keys37 {a b : ℕ → ℕ} {k U : ℕ} (bLt : ∀ i, i < k → b i < U) {i : ℕ}
    (hi : i < k) :
    (((range k).image (fun i ↦ a i * U + b i)).filter (· < a i * U + b i)).card =
      rnk (pairs37 a b k) (a i, b i) := by
  rw [image_keys37, filter_image,
    card_image_of_injOn ((enc37_injOn bLt).mono (by simp only [coe_filter]; intro x hx; exact hx.1))]
  unfold rnk
  congr 1
  refine filter_congr fun p hp ↦ ?_
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
  exact enc37_lt_iff_lexLt (p := (a j, b j)) (q := (a i, b i)) (bLt j (mem_range.mp hj)) (bLt i hi)

public theorem pairRank37_exact {a b : ℕ → ℕ} {k U : ℕ} (bLt : ∀ i, i < k → b i < U)
    {ord : List ℕ} (hord : IsStableOrder (fun i ↦ a i * U + b i) k ord) {J : ℕ → ℕ}
    (hJ : ∀ r (hr : r < ord.length),
      J ord[r] = denseCount (fun t ↦ (fun i ↦ a i * U + b i) (ord.getD t 0)) r) :
    ∀ i, i < k → J i = rnk (pairs37 a b k) (a i, b i) := by
  intro i hi
  rw [dense_eq_card hord hJ i hi]
  exact card_filter_keys37 bLt hi

public theorem pairRank37_top {a b : ℕ → ℕ} {k U : ℕ} (bLt : ∀ i, i < k → b i < U)
    {ord : List ℕ} (hord : IsStableOrder (fun i ↦ a i * U + b i) k ord) (kPos : 0 < k)
    (h : k - 1 < ord.length) :
    rnk (pairs37 a b k) (a ord[k - 1], b ord[k - 1]) + 1 = (pairs37 a b k).card := by
  have hlen := hord.length
  have memLt : ∀ r (h : r < ord.length), ord[r] < k := fun r h ↦
    List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem h))
  have tlt := memLt (k - 1) h
  rw [← card_filter_keys37 bLt tlt, ← card_keys37 bLt]
  set S := (range k).image (fun i ↦ a i * U + b i)
  set M := a ord[k - 1] * U + b ord[k - 1]
  have hM : M ∈ S := mem_image_of_mem _ (mem_range.mpr tlt)
  have hmax : ∀ x ∈ S, x ≤ M := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨t, ht, he⟩ := List.mem_iff_getElem.mp (hord.1.mem_iff.mpr (List.mem_range.mpr
      (mem_range.mp hi)))
    have := stableOrder_keys_mono hord t (k - 1) (by omega) (by omega)
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ h, he] at this
    exact this
  have e : S.filter (· < M) = S.erase M := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, lt_of_le_of_ne (hmax x h2) h1⟩
  rw [e, card_erase_of_mem hM]
  have := card_pos.mpr ⟨M, hM⟩
  omega

public theorem pairRank37_inj {a b : ℕ → ℕ} {k i j : ℕ} (hi : i < k) (hj : j < k) :
    rnk (pairs37 a b k) (a i, b i) = rnk (pairs37 a b k) (a j, b j) ↔
      (a i, b i) = (a j, b j) :=
  rnk_inj (mem_pairs37 hi) (mem_pairs37 hj)

public theorem pairRank37_lt_q {a b : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    rnk (pairs37 a b k) (a i, b i) < (pairs37 a b k).card :=
  rnk_lt_card (mem_pairs37 hi)

public theorem pairRank37_dup {a b : ℕ → ℕ} {k i j : ℕ} (e : (a i, b i) = (a j, b j)) :
    rnk (pairs37 a b k) (a i, b i) = rnk (pairs37 a b k) (a j, b j) := by
  rw [e]

public theorem pairRank37_zero {a b : ℕ → ℕ} {k i : ℕ} (ha : a i = 0) (hb : b i = 0) :
    rnk (pairs37 a b k) (a i, b i) = 0 := by
  rw [ha, hb]
  exact rnk_zero _

public theorem pairRank37_example_reverse :
    rnk (pairs37 (fun i ↦ [2, 1, 0].getD i 0) (fun i ↦ [1, 5, 3].getD i 0) 3) (2, 1) = 2 ∧
    rnk (pairs37 (fun i ↦ [2, 1, 0].getD i 0) (fun i ↦ [1, 5, 3].getD i 0) 3) (1, 5) = 1 ∧
    rnk (pairs37 (fun i ↦ [2, 1, 0].getD i 0) (fun i ↦ [1, 5, 3].getD i 0) 3) (0, 3) = 0 := by
  decide

public theorem pairRank37_example_dup :
    rnk (pairs37 (fun i ↦ [0, 1, 1, 1].getD i 0) (fun i ↦ [0, 1, 2, 1].getD i 0) 4) (0, 0) = 0 ∧
    rnk (pairs37 (fun i ↦ [0, 1, 1, 1].getD i 0) (fun i ↦ [0, 1, 2, 1].getD i 0) 4) (1, 1) = 1 ∧
    rnk (pairs37 (fun i ↦ [0, 1, 1, 1].getD i 0) (fun i ↦ [0, 1, 2, 1].getD i 0) 4) (1, 2) = 2 ∧
    (pairs37 (fun i ↦ [0, 1, 1, 1].getD i 0) (fun i ↦ [0, 1, 2, 1].getD i 0) 4).card = 3 := by
  decide

public theorem pairRank37_room {n k ℓ : ℕ} (hk : k ≤ (n + 2) ^ 2) (hℓ : n + 2 ≤ 2 ^ ℓ) :
    (n + 2) ^ 2 * (n + 2) ^ 2 * k ≤ 2 ^ (6 * ℓ) := by
  have h6 : (n + 2) ^ 6 ≤ (2 ^ ℓ) ^ 6 := Nat.pow_le_pow_left hℓ 6
  calc (n + 2) ^ 2 * (n + 2) ^ 2 * k ≤ (n + 2) ^ 2 * (n + 2) ^ 2 * (n + 2) ^ 2 :=
        Nat.mul_le_mul_left _ hk
    _ = (n + 2) ^ 6 := by ring
    _ ≤ (2 ^ ℓ) ^ 6 := h6
    _ = 2 ^ (6 * ℓ) := by rw [← pow_mul, mul_comm]

public theorem pairRank37_room_wordWidth {n k : ℕ} (hk : k ≤ (n + 2) ^ 2) :
    (n + 2) ^ 2 * (n + 2) ^ 2 * k ≤ 2 ^ wordWidth 6 n ∧ wordWidth 6 n ≤ wordWidth 96 n := by
  refine ⟨?_, ?_⟩
  · unfold wordWidth
    exact pairRank37_room hk (Nat.le_pow_clog (by norm_num) _)
  · unfold wordWidth
    exact Nat.mul_le_mul_right _ (by norm_num)

end Math

@[expose] public def prInvBody37 (E : ℕ) : Stmt :=
  .seq (derefWordCell (E + 1) 0 (E + 6))
  (.seq (derefWordCell (E + 2) 0 (E + 8))
  (.seq (bumpCell (E + 7) (E + 4) (E + 6) 1)
  (.seq (storeWordDeref (E + 8) (E + 7) 0)
  (.seq (derefWordCell (E + 3) 0 (E + 8))
  (.seq (bumpCell (E + 7) (E + 5) (E + 6) 1)
  (.seq (storeWordDeref (E + 8) (E + 7) 0)
  (.seq (addConstCell (E + 1) (E + 1) 1)
  (.seq (addConstCell (E + 2) (E + 2) 1)
  (.seq (addConstCell (E + 3) (E + 3) 1) (subConstCell E E 1))))))))))

@[expose] public def prInvLoop37 (E : ℕ) : Stmt := whileCell E (prInvBody37 E)

@[expose] public def PrInvInv37 {w : ℕ} (E k Jb A B Lb Rb : ℕ) (J a b : ℕ → ℕ) (m : Mem w)
    (i : ℕ) (m' : Mem w) : Prop :=
  i ≤ k ∧
  m' (BitVec.ofNat w E) = some (.word (BitVec.ofNat w i)) ∧
  m' (BitVec.ofNat w (E + 1)) = some (.word (BitVec.ofNat w (Jb + (k - i)))) ∧
  m' (BitVec.ofNat w (E + 2)) = some (.word (BitVec.ofNat w (A + (k - i)))) ∧
  m' (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w (B + (k - i)))) ∧
  m' (BitVec.ofNat w (E + 4)) = some (.word (BitVec.ofNat w Lb)) ∧
  m' (BitVec.ofNat w (E + 5)) = some (.word (BitVec.ofNat w Rb)) ∧
  (∀ t, t < k - i →
    m' (BitVec.ofNat w (Lb + J t)) = some (.word (BitVec.ofNat w (a t))) ∧
    m' (BitVec.ofNat w (Rb + J t)) = some (.word (BitVec.ofNat w (b t)))) ∧
  Keeps (E + 9) Lb (Rb + k) m m' ∧ Same 0 E m m'

public theorem prInvLoop37_spec {w E k Jb A B Lb Rb : ℕ} {J a b : ℕ → ℕ} {m : Mem w}
    (ctrl : E + 9 ≤ A) (hAB : A + k ≤ B) (hBJ : B + k ≤ Jb) (hJL : Jb + k ≤ Lb)
    (hLR : Lb + k ≤ Rb) (fits : Rb + k < 2 ^ w)
    (JLt : ∀ t, t < k → J t < k)
    (Jcons : ∀ t t', t < k → t' < k → J t = J t' → a t = a t' ∧ b t = b t')
    (cntCell : m (BitVec.ofNat w E) = some (.word (BitVec.ofNat w k)))
    (jCell : m (BitVec.ofNat w (E + 1)) = some (.word (BitVec.ofNat w Jb)))
    (aCell : m (BitVec.ofNat w (E + 2)) = some (.word (BitVec.ofNat w A)))
    (bCell : m (BitVec.ofNat w (E + 3)) = some (.word (BitVec.ofNat w B)))
    (lCell : m (BitVec.ofNat w (E + 4)) = some (.word (BitVec.ofNat w Lb)))
    (rCell : m (BitVec.ofNat w (E + 5)) = some (.word (BitVec.ofNat w Rb)))
    (JCells : ∀ t, t < k → m (BitVec.ofNat w (Jb + t)) = some (.word (BitVec.ofNat w (J t))))
    (ACells : ∀ t, t < k → m (BitVec.ofNat w (A + t)) = some (.word (BitVec.ofNat w (a t))))
    (BCells : ∀ t, t < k → m (BitVec.ofNat w (B + t)) = some (.word (BitVec.ofNat w (b t)))) :
    MemSpec (prInvLoop37 E) m fun c m' ↦
      (∀ t, t < k →
        m' (BitVec.ofNat w (Lb + J t)) = some (.word (BitVec.ofNat w (a t))) ∧
        m' (BitVec.ofNat w (Rb + J t)) = some (.word (BitVec.ofNat w (b t)))) ∧
      Keeps (E + 9) Lb (Rb + k) m m' ∧ Same 0 E m m' ∧ c ≤ 79 * k + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 75)
    (PrInvInv37 E k Jb A B Lb Rb J a b m) (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hi, hc, hj, ha, hb, hl, hr, done, f, same⟩
    have tk : k - (i + 1) < k := by omega
    have Jt := JLt _ tk
    have rdJ : m₁ (BitVec.ofNat w (Jb + (k - (i + 1)))) =
        some (.word (BitVec.ofNat w (J (k - (i + 1))))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact JCells _ tk
    have rdA : m₁ (BitVec.ofNat w (A + (k - (i + 1)))) =
        some (.word (BitVec.ofNat w (a (k - (i + 1))))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact ACells _ tk
    have rdB : m₁ (BitVec.ofNat w (B + (k - (i + 1)))) =
        some (.word (BitVec.ofNat w (b (k - (i + 1))))) := by
      rw [f.read (by omega) (by omega) (Or.inl (by omega))]; exact BCells _ tk
    unfold prInvBody37
    mstep derefWordCell_spec (p := Jb + (k - (i + 1))) (off := 0) hj (by cell_read)
    mstep derefWordCell_spec (p := A + (k - (i + 1))) (off := 0) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (a := Lb) (b := J (k - (i + 1))) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := Lb + 1 * J (k - (i + 1))) (by cell_read) (by cell_read)
    mstep derefWordCell_spec (p := B + (k - (i + 1))) (off := 0) (by cell_read) (by cell_read)
    mstep bumpCell_spec (mult := 1) (a := Rb) (b := J (k - (i + 1))) (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := Rb + 1 * J (k - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by cell_read, ?_, ?_, ?_, by cell_read, by cell_read, ?_, ?_, ?_⟩, by omega⟩
    · cell_read [show Jb + (k - (i + 1)) + 1 = Jb + (k - i) by omega]
    · cell_read [show A + (k - (i + 1)) + 1 = A + (k - i) by omega]
    · cell_read [show B + (k - (i + 1)) + 1 = B + (k - i) by omega]
    · intro t ht
      have tk' : t < k := by omega
      have Jt' := JLt t tk'
      by_cases hJ : J t = J (k - (i + 1))
      · obtain ⟨ea, eb⟩ := Jcons t _ tk' tk hJ
        rw [hJ, ea, eb]
        exact ⟨by cell_read, by cell_read⟩
      · by_cases htt : t = k - (i + 1)
        · exact absurd (congrArg J htt) hJ
        obtain ⟨d1, d2⟩ := done t (by omega)
        exact ⟨by cell_read, by cell_read⟩
    · iterate 11 refine Keeps.update ?_ (by omega) (by omega)
      exact f
    · iterate 11 refine Same.update ?_ (by omega) (by omega)
      exact same
  · refine ⟨le_rfl, cntCell, by simpa using jCell, by simpa using aCell, by simpa using bCell,
      lCell, rCell, fun t ht ↦ by omega, Keeps.refl _ _ _ m, Same.refl _ _ _⟩
  · rintro c m' ⟨⟨-, -, -, -, -, -, -, done, f, same⟩, hc⟩
    exact ⟨fun t ht ↦ done t (by omega), f, same, by omega⟩

@[expose] public def prDensePhase37 (C : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 18))
  (.seq (copyWordCell (C + 7) (C + 19))
  (.seq (copyWordCell (C + 14) (C + 21)) (denseFromSortedProgram (C + 18))))

@[expose] public def prCountPhase37 (C : ℕ) : Stmt :=
  .seq (bumpCell (C + 17) (C + 7) C 1)
  (.seq (subConstCell (C + 17) (C + 17) 1)
  (.seq (derefWordCell (C + 17) 0 (C + 17))
  (.seq (bumpCell (C + 17) (C + 14) (C + 17) 1)
  (.seq (derefWordCell (C + 17) 0 (C + 17)) (addConstCell (C + 17) (C + 17) 1)))))

@[expose] public def prInvPhase37 (C : ℕ) : Stmt :=
  .seq (copyWordCell C (C + 27))
  (.seq (copyWordCell (C + 14) (C + 28))
  (.seq (copyWordCell (C + 2) (C + 29))
  (.seq (copyWordCell (C + 3) (C + 30))
  (.seq (copyWordCell (C + 15) (C + 31))
  (.seq (copyWordCell (C + 16) (C + 32)) (prInvLoop37 (C + 27)))))))

@[expose] public def pairRank37 (C : ℕ) : Stmt :=
  .seq (order74SortProgram C)
    (.seq (prDensePhase37 C) (.seq (prCountPhase37 C) (prInvPhase37 C)))

public theorem prDensePhase37_spec {w C k Jb out : ℕ} {key : ℕ → ℕ} {ord : List ℕ} {m : Mem w}
    (hord : IsStableOrder key k ord) (kPos : 0 < k)
    (ctrl : C + 27 ≤ Jb) (hJo : Jb + k ≤ out) (fits : out + 3 * k < 2 ^ w)
    (keyLt : ∀ i, i < k → key i < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (JbCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w Jb)))
    (ordCells : ∀ r (h : r < ord.length),
      m (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w ord[r])))
    (ksCells : ∀ r (h : r < ord.length),
      m (BitVec.ofNat w (out + 2 * k + r)) = some (.word (BitVec.ofNat w (key ord[r])))) :
    MemSpec (prDensePhase37 C) m fun c m' ↦
      ∃ J : ℕ → ℕ,
        (∀ i, i < k → m' (BitVec.ofNat w (Jb + i)) = some (.word (BitVec.ofNat w (J i)))) ∧
        (∀ r (hr : r < ord.length), J ord[r] = denseCount (fun t ↦ key (ord.getD t 0)) r) ∧
        (∀ i, i < k → J i < k) ∧
        Keeps (C + 27) Jb (Jb + k) m m' ∧ Same 0 (C + 18) m m' ∧ c ≤ 75 * k + 38 := by
  have hlen := hord.length
  unfold prDensePhase37
  mstep copyWordCell_spec kCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (denseFromSorted_hJ (C := C + 18) (Jb := Jb) (out := out) (key := key) hord
    kPos (by omega) hJo fits keyLt (by cell_read) (by cell_read) (by cell_read)
    (fun r hr ↦ by have := ordCells r hr; cell_read)
    (fun r hr ↦ by have := ksCells r hr; cell_read)) ?_
  rintro c m' ⟨J, hJc, hJ, -, hJlt, f, same, hc⟩
  refine ⟨J, hJc, hJ, hJlt, ?_, ?_, by omega⟩
  · refine Keeps.trans ?_ (f.mono (by omega) le_rfl le_rfl)
    iterate 3 refine Keeps.update ?_ (by omega) (by omega)
    exact Keeps.refl _ _ _ m
  · refine Same.trans ?_ same
    iterate 3 refine Same.update ?_ (by omega) (by omega)
    exact Same.refl _ _ m

public theorem prCountPhase37_spec {w C k Jb out t v : ℕ} {m : Mem w}
    (kPos : 0 < k) (ctrl : C + 18 ≤ Jb) (hJo : Jb + k ≤ out) (fits : out + k < 2 ^ w)
    (tLt : t < k)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (JbCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w Jb)))
    (topCell : m (BitVec.ofNat w (out + k - 1)) = some (.word (BitVec.ofNat w t)))
    (vCell : m (BitVec.ofNat w (Jb + t)) = some (.word (BitVec.ofNat w v))) :
    MemSpec (prCountPhase37 C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w (v + 1))) ∧
      Same 0 (C + 17) m m' ∧ (∀ i, i < 2 ^ w → C + 18 ≤ i →
        m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧ c ≤ 42 := by
  unfold prCountPhase37
  mstep bumpCell_spec (mult := 1) outCell kCell
  mstep subConstCell_spec (by cell_read)
  mstep derefWordCell_spec (p := out + 1 * k - 1) (off := 0) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := Jb) (b := t) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := Jb + 1 * t) (off := 0) (by cell_read) (by cell_read)
  mlast addConstCell_spec (by cell_read)
  refine ⟨by cell_read, ?_, fun i fi ci ↦ ?_, by omega⟩
  · iterate 6 refine Same.update ?_ (by omega) (by omega)
    exact Same.refl _ _ m
  · cell_read

public theorem prInvPhase37_spec {w C k A B Jb Lb Rb : ℕ} {J a b : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 36 ≤ A) (hAB : A + k ≤ B) (hBJ : B + k ≤ Jb) (hJL : Jb + k ≤ Lb)
    (hLR : Lb + k ≤ Rb) (fits : Rb + k < 2 ^ w)
    (JLt : ∀ t, t < k → J t < k)
    (Jcons : ∀ t t', t < k → t' < k → J t = J t' → a t = a t' ∧ b t = b t')
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (JbCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w Jb)))
    (LbCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Lb)))
    (RbCell : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w Rb)))
    (JCells : ∀ t, t < k → m (BitVec.ofNat w (Jb + t)) = some (.word (BitVec.ofNat w (J t))))
    (ACells : ∀ t, t < k → m (BitVec.ofNat w (A + t)) = some (.word (BitVec.ofNat w (a t))))
    (BCells : ∀ t, t < k → m (BitVec.ofNat w (B + t)) = some (.word (BitVec.ofNat w (b t)))) :
    MemSpec (prInvPhase37 C) m fun c m' ↦
      (∀ t, t < k →
        m' (BitVec.ofNat w (Lb + J t)) = some (.word (BitVec.ofNat w (a t))) ∧
        m' (BitVec.ofNat w (Rb + J t)) = some (.word (BitVec.ofNat w (b t)))) ∧
      Keeps (C + 36) Lb (Rb + k) m m' ∧ Same 0 (C + 27) m m' ∧ c ≤ 79 * k + 27 := by
  unfold prInvPhase37
  mstep copyWordCell_spec kCell
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  refine MemSpec.mono (prInvLoop37_spec (E := C + 27) (J := J) (a := a) (b := b) (by omega) hAB
    hBJ hJL hLR fits JLt Jcons (by cell_read) (by cell_read) (by cell_read) (by cell_read)
    (by cell_read) (by cell_read)
    (fun t ht ↦ by have := JCells t ht; cell_read) (fun t ht ↦ by have := ACells t ht; cell_read)
    (fun t ht ↦ by have := BCells t ht; cell_read)) ?_
  rintro c m' ⟨inv, f, same, hc⟩
  refine ⟨inv, ?_, ?_, by omega⟩
  · refine Keeps.trans ?_ f
    iterate 6 refine Keeps.update ?_ (by omega) (by omega)
    exact Keeps.refl _ _ _ m
  · refine Same.trans ?_ same
    iterate 6 refine Same.update ?_ (by omega) (by omega)
    exact Same.refl _ _ m

public theorem pairRank37_spec {w C k U R A B ra rb Jb out Lb Rb : ℕ} {a b : ℕ → ℕ} {m : Mem w}
    (kPos : 0 < k) (ctrl : C + 36 ≤ A) (hAB : A + k ≤ B) (hBr : B + k + 1 ≤ ra)
    (bufs : ra + k + 3 ≤ rb) (hrJ : rb + k + 2 ≤ Jb) (hJo : Jb + k ≤ out)
    (hoL : out + 3 * k ≤ Lb) (hLR : Lb + k ≤ Rb) (fits : Rb + k < 2 ^ w) (digits : R ≤ w)
    (aLt : ∀ i, i < k → a i < U) (bLt : ∀ i, i < k → b i < U) (room : U * U * k ≤ 2 ^ R)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (UCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w U)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (raCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w ra)))
    (rbCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w rb)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (JbCell : m (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w Jb)))
    (LbCell : m (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Lb)))
    (RbCell : m (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w Rb)))
    (ACells : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (a i))))
    (BCells : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (b i)))) :
    MemSpec (pairRank37 C) m fun c m' ↦
      (∀ i, i < k → m' (BitVec.ofNat w (Jb + i)) =
        some (.word (BitVec.ofNat w (rnk (pairs37 a b k) (a i, b i))))) ∧
      m' (BitVec.ofNat w (C + 17)) = some (.word (BitVec.ofNat w (pairs37 a b k).card)) ∧
      (∀ i, i < k →
        m' (BitVec.ofNat w (Lb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (a i))) ∧
        m' (BitVec.ofNat w (Rb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (b i)))) ∧
      Same 0 (C + 8) m m' ∧ Same (C + 14) (C + 17) m m' ∧
      Keeps (C + 36) (ra - 1) (Rb + k) m m' ∧
      c ≤ (20 * k + 23) * R + 340 * k + 148 := by
  have pow : 2 ^ R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have keyLt : ∀ i, i < k → a i * U + b i < 2 ^ w := fun i hi ↦ by
    have := pairKey_fits (k := 1) (t := 0) (aLt i hi) (bLt i hi) (by omega)
      (le_trans (Nat.mul_le_mul_left _ kPos) room)
    simp only [Nat.mul_one, Nat.add_zero] at this
    omega
  unfold pairRank37
  refine MemSpec.bind (order74Sort_spec (C := C) (k := k) (s := U) (A := A) (B := B) (R := R)
    (a := ra) (b := rb) (out := out) (hi := a) (lo := b) (by omega) (by omega) (by omega) hBr
    bufs (by omega) (by omega) digits (fun i hi ↦ pairKey_fits (aLt i hi) (bLt i hi) hi room)
    kCell UCell ACell BCell RCell raCell rbCell outCell ACells BCells) ?_
  rintro c₁ m₁ ⟨ord, hord, outs, same₁, frame₁, cost₁⟩
  have hlen := hord.length
  have memLt : ∀ r (h : r < ord.length), ord[r] < k := fun r h ↦
    List.mem_range.mp (hord.1.mem_iff.mp (List.getElem_mem h))
  have lo₁ : ∀ i, i < 2 ^ w → C + 14 ≤ i → i < ra - 1 →
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i fi ci hi ↦ frame₁ i fi ci (Or.inl hi) (Or.inl (by omega))
  have m₁k : m₁ (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)) := by
    rw [same₁.read (by omega) (by omega) (by omega)]; exact kCell
  have m₁A : m₁ (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)) := by
    rw [same₁.read (by omega) (by omega) (by omega)]; exact ACell
  have m₁B : m₁ (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)) := by
    rw [same₁.read (by omega) (by omega) (by omega)]; exact BCell
  have m₁o : m₁ (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)) := by
    rw [same₁.read (by omega) (by omega) (by omega)]; exact outCell
  have m₁J : m₁ (BitVec.ofNat w (C + 14)) = some (.word (BitVec.ofNat w Jb)) := by
    rw [lo₁ _ (by omega) (by omega) (by omega)]; exact JbCell
  have m₁L : m₁ (BitVec.ofNat w (C + 15)) = some (.word (BitVec.ofNat w Lb)) := by
    rw [lo₁ _ (by omega) (by omega) (by omega)]; exact LbCell
  have m₁R : m₁ (BitVec.ofNat w (C + 16)) = some (.word (BitVec.ofNat w Rb)) := by
    rw [lo₁ _ (by omega) (by omega) (by omega)]; exact RbCell

  refine MemSpec.bind (prDensePhase37_spec (key := fun i ↦ a i * U + b i) hord kPos (by omega)
    hJo (by omega) keyLt m₁k m₁o m₁J (fun r hr ↦ (outs r hr).1) (fun r hr ↦ (outs r hr).2.2)) ?_
  rintro c₂ m₂ ⟨J, hJc, hJ, hJlt, f₂, same₂, cost₂⟩
  have hJr := pairRank37_exact bLt hord hJ
  have hk1 : k - 1 < ord.length := by omega
  have topLt := memLt (k - 1) hk1
  have rd₂ : ∀ i, i < 2 ^ w → i < C + 18 → m₂ (BitVec.ofNat w i) = m₁ (BitVec.ofNat w i) :=
    fun i fi hi ↦ same₂.read fi (by omega) hi

  refine MemSpec.bind (prCountPhase37_spec (C := C) (k := k) (Jb := Jb) (out := out)
    (t := ord[k - 1]) (v := J ord[k - 1]) kPos (by omega) hJo (by omega) topLt
    ((rd₂ _ (by omega) (by omega)).trans m₁k) ((rd₂ _ (by omega) (by omega)).trans m₁o)
    ((rd₂ _ (by omega) (by omega)).trans m₁J)
    (by
      rw [f₂.read (by omega) (by omega) (Or.inr (by omega)),
        show out + k - 1 = out + (k - 1) by omega]
      exact (outs (k - 1) hk1).1)
    (hJc _ topLt)) ?_
  rintro c₃ m₃ ⟨q₃, same₃, f₃, cost₃⟩
  have rd₃ : ∀ i, i < 2 ^ w → i < C + 17 → m₃ (BitVec.ofNat w i) = m₂ (BitVec.ofNat w i) :=
    fun i fi hi ↦ same₃.read fi (by omega) hi

  refine MemSpec.mono (prInvPhase37_spec (C := C) (k := k) (A := A) (B := B) (Jb := Jb) (Lb := Lb)
    (Rb := Rb) (J := J) (a := a) (b := b) ctrl hAB (by omega) (by omega) hLR fits hJlt
    (fun t t' ht ht' e ↦ by
      rw [hJr t ht, hJr t' ht', pairRank37_inj ht ht'] at e
      exact Prod.mk.inj e)
    ((rd₃ _ (by omega) (by omega)).trans ((rd₂ _ (by omega) (by omega)).trans m₁k))
    ((rd₃ _ (by omega) (by omega)).trans ((rd₂ _ (by omega) (by omega)).trans m₁A))
    ((rd₃ _ (by omega) (by omega)).trans ((rd₂ _ (by omega) (by omega)).trans m₁B))
    ((rd₃ _ (by omega) (by omega)).trans ((rd₂ _ (by omega) (by omega)).trans m₁J))
    ((rd₃ _ (by omega) (by omega)).trans ((rd₂ _ (by omega) (by omega)).trans m₁L))
    ((rd₃ _ (by omega) (by omega)).trans ((rd₂ _ (by omega) (by omega)).trans m₁R))
    (fun t ht ↦ (f₃ _ (by omega) (by omega)).trans (hJc t ht))
    (fun t ht ↦ by
      rw [f₃ _ (by omega) (by omega), f₂.read (by omega) (by omega) (Or.inl (by omega)),
        lo₁ _ (by omega) (by omega) (by omega)]
      exact ACells t ht)
    (fun t ht ↦ by
      rw [f₃ _ (by omega) (by omega), f₂.read (by omega) (by omega) (Or.inl (by omega)),
        lo₁ _ (by omega) (by omega) (by omega)]
      exact BCells t ht)) ?_
  rintro c₄ m₄ ⟨inv, f₄, same₄, cost₄⟩
  refine ⟨fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [f₄.read (by omega) (by omega) (Or.inl (by omega)), f₃ _ (by omega) (by omega), ← hJr i hi]
    exact hJc i hi
  · rw [same₄.read (by omega) (by omega) (by omega), q₃, hJr _ topLt,
      pairRank37_top bLt hord kPos hk1]
  · rw [← hJr i hi]; exact inv i hi
  · exact same₁.trans ((same₂.mono le_rfl (by omega)).trans
      ((same₃.mono le_rfl (by omega)).trans (same₄.mono le_rfl (by omega))))
  · refine Same.trans (fun i fi li ui ↦ lo₁ i fi li (by omega)) ?_
    exact (same₂.mono (by omega) (by omega)).trans
      ((same₃.mono (by omega) (by omega)).trans (same₄.mono (by omega) (by omega)))
  · refine Keeps.trans (fun i fi ci wi ↦ frame₁ i fi (by omega) (by omega) (by omega)) ?_
    refine Keeps.trans (f₂.mono (by omega) (by omega) (by omega)) ?_
    refine Keeps.trans (fun i fi ci wi ↦ f₃ i fi (by omega)) ?_
    exact f₄.mono le_rfl (by omega) le_rfl
  · clear * - cost₁ cost₂ cost₃ cost₄
    generalize (20 * k + 23) * R = X at cost₁ ⊢
    omega

public theorem pairRank37_cost_le {k R c : ℕ} (h : c ≤ (20 * k + 23) * R + 340 * k + 148) :
    c ≤ 340 * (k + 1) * (R + 1) := by
  nlinarith

public theorem pairRank37_inverse {w k Lb Rb : ℕ} {a b : ℕ → ℕ} {m' : Mem w}
    (inv : ∀ i, i < k →
      m' (BitVec.ofNat w (Lb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (a i))) ∧
        m' (BitVec.ofNat w (Rb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (b i))))
    {i : ℕ} (hi : i < k) :
    m' (BitVec.ofNat w (Lb + rnk (pairs37 a b k) (a i, b i))) =
        some (.word (BitVec.ofNat w (a i))) ∧
      m' (BitVec.ofNat w (Rb + rnk (pairs37 a b k) (a i, b i))) =
        some (.word (BitVec.ofNat w (b i))) :=
  inv i hi

public theorem pairRank37_inverse_dense {w k Lb Rb : ℕ} {a b : ℕ → ℕ} {m' : Mem w}
    (inv : ∀ i, i < k →
      m' (BitVec.ofNat w (Lb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (a i))) ∧
        m' (BitVec.ofNat w (Rb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (b i))))
    {c : ℕ} (hc : c < (pairs37 a b k).card) :
    m' (BitVec.ofNat w (Lb + c)) =
        some (.word (BitVec.ofNat w (unrk (pairs37 a b k) c).1)) ∧
      m' (BitVec.ofNat w (Rb + c)) =
        some (.word (BitVec.ofNat w (unrk (pairs37 a b k) c).2)) := by
  obtain ⟨p, hp, rfl⟩ := rnk_surj hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  rw [unrk_rnk hp]
  exact inv i (mem_range.mp hi)

public theorem pairRank37_zero_inverse {w k Lb Rb : ℕ} {a b : ℕ → ℕ} {m' : Mem w}
    (kPos : 0 < k) (ha : a 0 = 0) (hb : b 0 = 0)
    (inv : ∀ i, i < k →
      m' (BitVec.ofNat w (Lb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (a i))) ∧
        m' (BitVec.ofNat w (Rb + rnk (pairs37 a b k) (a i, b i))) =
          some (.word (BitVec.ofNat w (b i)))) :
    m' (BitVec.ofNat w Lb) = some (.word (BitVec.ofNat w 0)) ∧
      m' (BitVec.ofNat w Rb) = some (.word (BitVec.ofNat w 0)) := by
  have h := inv 0 kPos
  rw [pairRank37_zero ha hb, Nat.add_zero, Nat.add_zero, ha, hb] at h
  exact h

public theorem pairRank37_realFree (C : ℕ) : (pairRank37 C).RealFree = true := rfl

public theorem pairRank37_safe {w C : ℕ} {Cat : Catalogue w} {m : Mem w} {Q : ℕ → Mem w → Prop}
    (hs : MemSpec (pairRank37 C) m Q) : SafeAtG Cat (pairRank37 C) m :=
  SafeAtG.of_realFree_memSpec (pairRank37_realFree C) hs

end BeyondImp037PairRank

#print axioms BeyondImp037PairRank.mem_pairs37
#print axioms BeyondImp037PairRank.enc37_lt_iff
#print axioms BeyondImp037PairRank.enc37_lt_iff_lexLt
#print axioms BeyondImp037PairRank.enc37_needs_bound
#print axioms BeyondImp037PairRank.card_keys37
#print axioms BeyondImp037PairRank.card_filter_keys37
#print axioms BeyondImp037PairRank.pairRank37_exact
#print axioms BeyondImp037PairRank.pairRank37_top
#print axioms BeyondImp037PairRank.pairRank37_inj
#print axioms BeyondImp037PairRank.pairRank37_lt_q
#print axioms BeyondImp037PairRank.pairRank37_dup
#print axioms BeyondImp037PairRank.pairRank37_zero
#print axioms BeyondImp037PairRank.pairRank37_example_reverse
#print axioms BeyondImp037PairRank.pairRank37_example_dup
#print axioms BeyondImp037PairRank.pairRank37_room
#print axioms BeyondImp037PairRank.pairRank37_room_wordWidth
#print axioms BeyondImp037PairRank.prInvLoop37_spec
#print axioms BeyondImp037PairRank.prDensePhase37_spec
#print axioms BeyondImp037PairRank.prCountPhase37_spec
#print axioms BeyondImp037PairRank.prInvPhase37_spec
#print axioms BeyondImp037PairRank.pairRank37_spec
#print axioms BeyondImp037PairRank.pairRank37_cost_le
#print axioms BeyondImp037PairRank.pairRank37_inverse
#print axioms BeyondImp037PairRank.pairRank37_inverse_dense
#print axioms BeyondImp037PairRank.pairRank37_zero_inverse
#print axioms BeyondImp037PairRank.pairRank37_realFree
#print axioms BeyondImp037PairRank.pairRank37_safe
